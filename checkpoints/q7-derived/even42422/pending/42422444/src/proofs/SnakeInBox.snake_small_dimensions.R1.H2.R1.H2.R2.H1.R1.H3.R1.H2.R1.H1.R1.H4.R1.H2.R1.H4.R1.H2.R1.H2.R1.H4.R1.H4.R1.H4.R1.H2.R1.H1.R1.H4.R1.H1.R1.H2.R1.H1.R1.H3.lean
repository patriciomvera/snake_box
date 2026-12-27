import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 909808495837659156) (lf 57349)) (node (lf 52231030431759) (lf 6715371534432717832222) (lf 945864778902454340) (lf 52231030431759)) (node (lf 47834058006599) (lf 1157555955514064908) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 1125974681821560840) (lf 778329) (lf 778329))) (node (node (lf 13624369291) (lf 3187075) (lf 909809595349286934) (lf 13624369291)) (node (lf 1342104577880981514) (lf 8043600163634562908200) (lf 130849803452524) (lf 1342104577880981514)) (node (lf 120960239378634) (lf 1157540563290570778) (lf 120960239378634) (lf 120960239378634)) (node (lf 1153054011731607728) (lf 909804095509250060) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10403111059) (lf 6641539518842936737816) (lf 1125984577426096154) (lf 10403111059)) (node (lf 33538661720085) (lf 9298276001523035996206) (lf 33538661720085) (lf 33538661720085)) (node (lf 119860996235410) (lf 141300532576326) (lf 119860996235410) (lf 119860996235410)) (node (lf 1056895) (lf 7748326143371455447054) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576596) (lf 6862900449926877265948) (lf 909818389160558630) (lf 7969822190145161576596)) (node (lf 4094124077) (lf 9298113888429124780108) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 6124994647185017716744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 675621310382129172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 693636810550755350) (lf 1006706695)) (node (lf 270361) (lf 8043564129339985739806) (lf 7919697988) (lf 270361)) (node (lf 44535120453701) (lf 141296774479886) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 666609715228344332) (lf 2105553) (lf 2105553))) (node (node (lf 112711552868493) (lf 7526956208386795044880) (lf 84665751076890) (lf 112711552868493)) (node (lf 11812577420) (lf 9372080988917983051816) (lf 11812577420) (lf 11812577420)) (node (lf 61028197523471) (lf 141300800765988) (lf 61028197523471) (lf 61028197523471)) (node (lf 1745077) (lf 7748524300655548481548) (lf 1745077) (lf 1745077))) (node (node (lf 99516339626131) (lf 6862945483724127797272) (lf 6979731492) (lf 99516339626131)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217428) (lf 115459526295634) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293443) (lf 1125977980355772430) (lf 3293443) (lf 3293443))) (node (node (lf 87421711769739) (lf 8043537106642709839900) (lf 8781596026274342125606) (lf 87421711769739)) (node (lf 16980091037) (lf 9150566961834990714964) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 74771354386440) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 82471291224086) (lf 22541666230281)) (node (lf 25841275035655) (lf 7527172388865490616350) (lf 9224317901636362715206) (lf 25841275035655)) (node (lf 118761216090248) (lf 141297177133076) (lf 118761216090248) (lf 118761216090248)) (node (lf 1639371844329504812) (lf 675616917838544908) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 81604190059559036492267526) (lf 7527046280379342618640) (lf 747682208457998362) (lf 81604190059559036492267526)) (node (lf 131404458746023) (lf 9371846803936382615596) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 17247535154) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827377979483) (lf 1125976880844734476) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447049751) (lf 9150368770466037219352) (lf 108858899480612) (lf 47832447049751)) (node (lf 3825541145) (lf 9150485882748046737466) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 141304022384748) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 891790796243107854) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 6862999529118679597084) (lf 130849266237490) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 1157502079175065608) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 945830694041829384) (lf 6241755165) (lf 6241755165)) (node (lf 3506479) (lf 81371779596308) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138699) (lf 3285391) (lf 82471291338774) (lf 1138699)) (node (lf 57727112241161) (lf 9298140884738121613342) (lf 1071967769908330570) (lf 57727112241161)) (node (lf 119860459298954) (lf 82472030011414) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957436039342) (lf 891789696731217932) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 44531361898509) (lf 9298275985030361579536) (lf 1125984577425801242) (lf 44531361898509)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 137449758998578) (lf 16174948557) (lf 16174948557)) (node (lf 14020102025499227553852) (lf 5682272792713718054926) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 963870386017198226) (lf 9150422813661565763608) (lf 7919697956) (lf 963870386017198226)) (node (lf 4228341787) (lf 9372026955618059157562) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 639585917232857096) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 909805197973864462) (lf 3227927) (lf 3227927))) (node (node (lf 121508719730829) (lf 8043699236229295472668) (lf 115455700910130) (lf 121508719730829)) (node (lf 1548449) (lf 725164211797442572) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 891787500258377736) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 81371779710996) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 8781596016378737475604) (lf 1204363)) (node (lf 86441664369572614550798350) (lf 7822176178857304195102) (lf 1126008766681628740) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 1157507577135939598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 639588116256112652) (lf 1827037) (lf 1827037))) (node (node (lf 42333143965709) (lf 3416479) (lf 945838392099880982) (lf 42333143965709)) (node (lf 163831125229578) (lf 7896044225443127574568) (lf 163831125229578) (lf 163831125229578)) (node (lf 120960038027404) (lf 1157555956453589018) (lf 120960038027404) (lf 120960038027404)) (node (lf 974899) (lf 1071933684510507020) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 7526983234382605828120) (lf 91262820859940) (lf 1220629)) (node (lf 12416622741) (lf 7896044232040197341236) (lf 12416622741) (lf 12416622741)) (node (lf 51132995625029) (lf 1126008769299300422) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105599) (lf 693632415859687438) (lf 2105599) (lf 2105599))) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 1071947978161815590) (lf 32437673631771)) (node (lf 4094074909) (lf 9371927886321861476428) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 675614718144200712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359007) (lf 7305586274501646270484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 693636812966674454) (lf 1543626759)) (node (lf 1319065) (lf 6863008537417445982238) (lf 137447141638212) (lf 1319065)) (node (lf 48933166964745) (lf 88520216461326) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642281) (lf 666609717644263436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891648401546) (lf 6862891436130552741904) (lf 945840589646364698) (lf 918828891648401546)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 17247862820) (lf 131405666967755) (lf 131405666967755)) (node (lf 69827109511255) (lf 9224263826554996965388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117110136316053) (lf 7895963151853741735960) (lf 137447141163044) (lf 117110136316053)) (node (lf 104465954168982) (lf 9371873831031705026614) (lf 104465954168982) (lf 104465954168982)) (node (lf 52232641470535) (lf 115459526410322) (lf 52232641470535) (lf 52232641470535)) (node (lf 3416479) (lf 7453232281387094294542) (lf 3416479) (lf 3416479))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 1071947978162110502) (lf 120407060603027)) (node (lf 4228341791) (lf 9298239994716249522262) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 74773770305544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408169) (lf 693635713723482132) (lf 3408169) (lf 3408169)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 7305658333195195957270) (lf 79791760533807327459983364)) (node (lf 1324087979945549830) (lf 8043681222930297585694) (lf 108859570880582) (lf 1324087979945549830)) (node (lf 1486237360290627659) (lf 88520619114516) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574767) (lf 693631312992616460) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 9297933711458680799248) (lf 945840589646479386) (lf 96216999387275)) (node (lf 1071961176731410574) (lf 9150503889449974857772) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465169) (lf 111059332055090) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 5682263785514463297550) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256777044239291965446) (lf 7896017195049270280216) (lf 945866977925742628) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 9371864826031473524794) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 137449758998646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 78072573886478) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 945864778902454322) (lf 33537051025421)) (node (lf 17114325167) (lf 1157533965012746248) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 74774709944328) (lf 16980353243) (lf 16980353243)) (node (lf 3391797) (lf 7305658332095684329492) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033271307) (lf 3457393) (lf 82470351962134) (lf 5033271307)) (node (lf 57727649128457) (lf 9372080983420424912926) (lf 115456640614482) (lf 57727649128457)) (node (lf 51132458688581) (lf 141297311465494) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 76973061996556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072136) (lf 6346382606463792283672) (lf 9224263834251578359834) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 7600959373956556062766) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 141300800766020) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153060609606779068) (lf 7305586271203111387150) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13745439023113) (lf 7822338305145354944536) (lf 1126030756914511908) (lf 13745439023113)) (node (lf 8254873627) (lf 8855365006862502707272) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 639585920856735752) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 8781596013080202592270) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 8043735265026314502172) (lf 1126015363751493682) (lf 8117414157133615939724)) (node (lf 2105529) (lf 747686058225090572) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 909801898767892488) (lf 8523603999) (lf 8523603999)) (node (lf 3227973) (lf 81370840334356) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 2483101701) (lf 3490125) (lf 81371780153364) (lf 2483101701)) (node (lf 7010483411371519295630) (lf 7379472335485979164702) (lf 111058593857604) (lf 7010483411371519295630)) (node (lf 1468220762757849094) (lf 747686058359308302) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1826977) (lf 7748272099076415275020) (lf 1826977) (lf 1826977))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 82470620692502) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 9371846801737359360040) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806735) (lf 91270269943844) (lf 61028331806735) (lf 61028331806735)) (node (lf 1666398940255895602) (lf 909804095509397516) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 46732801187861) (lf 8043492068447412797464) (lf 945847186716147748) (lf 46732801187861)) (node (lf 31339772796951) (lf 8855355988668131672116) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 141300801011786) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162371) (lf 78069889269774) (lf 3162371) (lf 3162371))) (node (node (lf 50029859659787) (lf 9150296715071022415900) (lf 891803993603883046) (lf 50029859659787)) (node (lf 8389107741) (lf 9298276018015710412876) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 7305604282303086018568) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178789) (lf 675621315213967380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 82466727821334) (lf 4764917767)) (node (lf 29140078338053) (lf 7527109338470707314718) (lf 909835983359918150) (lf 29140078338053)) (node (lf 99135754527527676485861384) (lf 725164212334313492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 675616912335618060) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 17043571204103) (lf 9371648630159615164432) (lf 84670314479642) (lf 17043571204103)) (node (lf 4228243471) (lf 9371765739143089799212) (lf 4228243471) (lf 4228243471)) (node (lf 131405532717255) (lf 137449758998564) (lf 131405532717255) (lf 131405532717255)) (node (lf 13798732086666477617206) (lf 9224281840953506480140) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 954862087250813074) (lf 9297915701458217795608) (lf 6979878948) (lf 954862087250813074)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 17247862888) (lf 65426781003799) (lf 65426781003799)) (node (lf 3547567) (lf 891790796242960398) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 8855211860285916020764) (lf 91267384836134) (lf 120407194820755)) (node (lf 8523341879) (lf 9298276037806919712880) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 747672309497905160) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 747678904554389524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 747680009434742806) (lf 110511187435657)) (node (lf 11678318759) (lf 7822338308443889827870) (lf 945866979402203210) (lf 11678318759)) (node (lf 1486237360290619402) (lf 88520752775190) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1648379043718479918) (lf 693631315408535564) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 783713206245908618) (lf 9371765723749927010320) (lf 84670314594330) (lf 783713206245908618)) (node (lf 3288719377) (lf 9298086849239174463532) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 6979731489) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140443) (lf 666610814739972110) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 100615985504407) (lf 6863008534118911098904) (lf 111058593857572) (lf 100615985504407)) (node (lf 12416622745) (lf 8043744288718243676218) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 630578717038575624) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3440913) (lf 7453376396575170412558) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 7896044218846057807900) (lf 108859570569266) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 141296371859464) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 74773770567688) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 8781397857995132813332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3252619) (lf 1125982378402545686) (lf 221195)) (node (lf 101716168335497) (lf 7379508369780556333096) (lf 1071972167954841682) (lf 101716168335497)) (node (lf 59928820162629) (lf 141297579343898) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 747674508521160716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697043081) (lf 6862891440528599253016) (lf 909811795043631130) (lf 114908697043081)) (node (lf 32439284441139) (lf 9298077843139431333934) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846528083) (lf 17247862852) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 115457138711704186634616894) (lf 675618016679084046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84122774184073) (lf 9150548914451132366872) (lf 909818389160411174) (lf 84122774184073)) (node (lf 104466222637210) (lf 9298239987019668127816) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 5682263782215928414216) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 1071934784022577166) (lf 3522841) (lf 3522841))) (node (node (lf 34636696870935) (lf 9150566931048665137180) (lf 137447141605426) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 891801246301208588) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 945830695786921992) (lf 17114587355) (lf 17114587355)) (node (lf 3162439) (lf 1125981278890917908) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 4630618117) (lf 3195219) (lf 1125981278891245588) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 9371720695450234617886) (lf 1071972167417741380) (lf 8191210140627843072142)) (node (lf 13826064583) (lf 891801246435426318) (lf 13826064583) (lf 13826064583)) (node (lf 1810593) (lf 5534689831825006821388) (lf 1810593) (lf 1810593))) (node (node (lf 112709673787531) (lf 3441023) (lf 82471291813910) (lf 112709673787531)) (node (lf 59926403915789) (lf 9298239969427482083368) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330891) (lf 10805084196) (lf 61029271330891) (lf 61029271330891)) (node (lf 16711852213) (lf 1071933684510654476) (lf 16711852213) (lf 16711852213))) (node (node (lf 10182981059645553156100) (lf 9371657641756916432920) (lf 4563812388) (lf 10182981059645553156100)) (node (lf 65424633258007) (lf 7527109351664846848054) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530389) (lf 111061479899210) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227907) (lf 78072305188878) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033204142090) (lf 6420223628153316507676) (lf 8781559997477323096102) (lf 10404368998033204142090)) (node (lf 12685058221) (lf 9372026966613175435342) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 693629116653715464) (lf 138003676356811) (lf 138003676356811)) (node (lf 3309861) (lf 693635708891643924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338247) (lf 3342687) (lf 945838390623109142) (lf 40133315338247)) (node (lf 1315079681179164676) (lf 8855274911780210950174) (lf 945864780378947654) (lf 1315079681179164676)) (node (lf 972891882211819656) (lf 88520618557460) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129722466349) (lf 7748308127873434304524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789811215) (lf 8043492064049366286352) (lf 7305658335394219212826) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 8855274919476792344620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 945847192018108454) (lf 131406606491847) (lf 131406606491847)) (node (lf 13872528070709319761976) (lf 945832895481266188) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 17044108140551) (lf 7600833261072361553944) (lf 137447141310500) (lf 17044108140551)) (node (lf 8120639543) (lf 7822320309438543102010) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 141304022384744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 78072573739022) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 7527055294175667142684) (lf 111055641018418) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 88520216551438) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 9224119709167897591816) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 945837291111481364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109961364504713) (lf 3342701) (lf 945838390623223830) (lf 109961364504713)) (node (lf 26940786663461) (lf 9371873817837565493278) (lf 1071967769371410506) (lf 26940786663461)) (node (lf 120410416439435) (lf 1157533965952270358) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507191861423) (lf 9224065668171392303116) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927837191354310794) (lf 9298077826646756917264) (lf 84669375217690) (lf 927837191354310794)) (node (lf 7583703085) (lf 9298239971626505338924) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 17247862834) (lf 14027448521) (lf 14027448521)) (node (lf 1144052860663316666) (lf 666610817155891214) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118208171532435) (lf 9297978751853001097240) (lf 1071972167417741348) (lf 118208171532435)) (node (lf 16711622809) (lf 9150566947541339553850) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 5460875831733246869512) (lf 8120901719) (lf 8120901719)) (node (lf 3178773) (lf 891790799464349710) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 111057922768946) (lf 121506572230797)) (node (lf 1564833) (lf 725160913262510092) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1125974681821151240) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 945837291111596052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3424633) (lf 891795196839772182) (lf 10403029131)) (node (lf 101166412513416) (lf 8043591156435308150824) (lf 7919730792) (lf 101166412513416)) (node (lf 100344827939109294114947084) (lf 1157533966220705818) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 8781397853597086302220) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674638256168252833928) (lf 8043483061248158040088) (lf 8781596019677272358938) (lf 7674638256168252833928)) (node (lf 1378133375436881971) (lf 8855392014166615818286) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953375891) (lf 137449758998596) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204578824383) (lf 693632411296284686) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101715094446217) (lf 6198817663272125448220) (lf 1071947978161668134) (lf 101715094446217)) (node (lf 137451571470490) (lf 9372081006510169096264) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711884953) (lf 7305577260705321746440) (lf 16711884953) (lf 16711884953)) (node (lf 3277083) (lf 1125977980356362254) (lf 3277083) (lf 3277083))) (node (node (lf 52231030431771) (lf 9372080982320913285148) (lf 130849803452466) (lf 52231030431771)) (node (lf 1459208065542299652) (lf 1157540562351046668) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038111) (lf 74774710386696) (lf 14967038111) (lf 14967038111)) (node (lf 3293511) (lf 8781541973183208931348) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 909808496508747796) (lf 90117)) (node (lf 86440483642843358226989070) (lf 6862945487022662680606) (lf 108858631045188) (lf 86440483642843358226989070)) (node (lf 43435608825863) (lf 88520082243596) (lf 43435608825863) (lf 43435608825863)) (node (lf 778321) (lf 5534662810227242549260) (lf 778321) (lf 778321))) (node (node (lf 909811796654784651) (lf 3219847) (lf 8781559988681230073878) (lf 909811796654784651)) (node (lf 163831125229612) (lf 9371765736944066543656) (lf 137447141720172) (lf 163831125229612)) (node (lf 990906280989769868) (lf 141297579786266) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663295664) (lf 945832893065084940) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14161207443) (lf 6715326495137909162008) (lf 84670315069466) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 9372080992216517935150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119861130453138) (lf 108862456561734) (lf 119861130453138) (lf 119861130453138)) (node (lf 1056893) (lf 693632414920163342) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161576584) (lf 7379409283991684235292) (lf 945847186716393510) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 9298122895628379537484) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 675614714251886600) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440925) (lf 6124994653782087483412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 7305604289999667413014) (lf 1543577607)) (node (lf 270353) (lf 6862999530218191224862) (lf 137447141605444) (lf 270353)) (node (lf 48933166964805) (lf 88520216379406) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 7305577262904345001996) (lf 1712289) (lf 1712289))) (node (node (lf 112711552966797) (lf 5829873768000938803216) (lf 84666959036442) (lf 112711552966797)) (node (lf 103365905588364) (lf 7527055302971760164908) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330831) (lf 115459526115364) (lf 61029271330831) (lf 61029271330831)) (node (lf 138555109834932) (lf 891789699013197836) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 117108525670547) (lf 7379454317788934766616) (lf 7248166948) (lf 117108525670547)) (node (lf 105015642742935) (lf 8043681236124437119030) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 115455969345569) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 747675606824828942) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 6420241642551826022428) (lf 945847189132427302) (lf 102815008792731)) (node (lf 1564735) (lf 9372026969911710318676) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 891787497707962376) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260711) (lf 7453178241490100633620) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 1125982378402283542) (lf 40133852274697)) (node (lf 30239724199943) (lf 7600959365160463040542) (lf 108858899759174) (lf 30239724199943)) (node (lf 1663051) (lf 81371108483092) (lf 1663051) (lf 1663051)) (node (lf 1639378441399271468) (lf 693631310845132812) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 81605370723237347941498886) (lf 7600833256674315042832) (lf 84666959151130) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 7600977387255553949740) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 108862456250418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827377979451) (lf 1071933685047869452) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10256632915856673923078) (lf 9371729699350954491928) (lf 1071965570347876388) (lf 10256632915856673923078)) (node (lf 8120639529) (lf 9371846811632964010042) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 141303217045614) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 909805195021025294) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 8043591149838238384156) (lf 7919403058) (lf 1286173)) (node (lf 12819292319) (lf 88519813136392) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 74773770420232) (lf 8389369885) (lf 8389369885)) (node (lf 3162419) (lf 1125981278890655764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006739467) (lf 3309935) (lf 1125982378402398230) (lf 1006739467)) (node (lf 57727649128485) (lf 9371927861033094037534) (lf 1126010965705277514) (lf 57727649128485)) (node (lf 119860593516682) (lf 141297311383574) (lf 119860593516682) (lf 119860593516682)) (node (lf 1144046262788145326) (lf 909804095509135372) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 26939175854089) (lf 9372080975723843518480) (lf 7748524308352129875994) (lf 26939175854089)) (node (lf 11879702697) (lf 8855274920576303972398) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 141304022384690) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025499227422780) (lf 675618011847245838) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 963870386419859607) (lf 9297996766251510611992) (lf 137447141605412) (lf 963870386419859607)) (node (lf 3959840795) (lf 9372080998813587701818) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 639585918440816648) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 9224281842053018107918) (lf 3277079) (lf 3277079))) (node (node (lf 6936696433977169445004) (lf 9298077833243826683932) (lf 115455969345586) (lf 6936696433977169445004)) (node (lf 2105533) (lf 1157509776025010188) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 891787500929466376) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1125981278890770452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1196170) (lf 3342667) (lf 945837293527777300) (lf 1196170)) (node (lf 86441664369572614550765582) (lf 8043537107742221467678) (lf 945866977925742660) (lf 86441664369572614550765582)) (node (lf 12027664488512367419398) (lf 725164211931660302) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827033) (lf 639588117464072204) (lf 1827033) (lf 1827033))) (node (node (lf 42334217707533) (lf 3441021) (lf 945838392368316438) (lf 42334217707533)) (node (lf 1417261) (lf 8043618178033072422952) (lf 1417261) (lf 1417261)) (node (lf 120960239378572) (lf 88521021767706) (lf 120960239378572) (lf 120960239378572)) (node (lf 1007699) (lf 76973733199884) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 7600770210677578252312) (lf 91264028819492) (lf 29139004497941)) (node (lf 12685058197) (lf 7822320306140008218676) (lf 12685058197) (lf 12685058197)) (node (lf 46734814781461) (lf 1157562556476244038) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105597) (lf 9224065669270903930894) (lf 2105597) (lf 2105597))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 91267384508454) (lf 50029859676187)) (node (lf 8389107765) (lf 9150666036628746534988) (lf 8389107765) (lf 8389107765)) (node (lf 104576584816600607743361050) (lf 675614718815289352) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408159) (lf 7453160227091591118868) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 693636813235109910) (lf 2617368583)) (node (lf 1319057) (lf 8043600158137004769310) (lf 130849803452484) (lf 1319057)) (node (lf 57729259986953) (lf 141296774594574) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 666609717912698892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828892453707914) (lf 7600761199080276983824) (lf 84669374955546) (lf 918828892453707914)) (node (lf 7449485359) (lf 9297942734051098345516) (lf 7449485359) (lf 7449485359)) (node (lf 131405666967751) (lf 141303216980004) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511223) (lf 7748542315054057996300) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117110136348821) (lf 8043537104443686584344) (lf 108856349327396) (lf 117110136348821)) (node (lf 101167352037526) (lf 9371900852629469298742) (lf 101167352037526) (lf 101167352037526)) (node (lf 52232641470487) (lf 141301337997394) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 7748380186566983991310) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558603) (lf 7600833263271384809500) (lf 91267384803366) (lf 102814874558603)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 74774709829640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424553) (lf 8781343814799604269076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 7453232285785140805654) (lf 79791760605864921497911300)) (node (lf 1324087980348203014) (lf 9150485867354883948574) (lf 1126008766681940038) (lf 1324087980348203014)) (node (lf 12175256455500821782538) (lf 82465788272662) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129856700463) (lf 7305604284502109274124) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113809185431691) (lf 9371720687753653223440) (lf 84669375070234) (lf 113809185431691)) (node (lf 1071961176664227982) (lf 9298077842039919706156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 141300800766002) (lf 5436448841) (lf 5436448841)) (node (lf 8523833435) (lf 666610812592488462) (lf 8523833435) (lf 8523833435))) (node (node (lf 87421443301523) (lf 8043591147639215128600) (lf 111057654333476) (lf 87421443301523)) (node (lf 12416639145) (lf 8043708259921224646714) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 141304022384758) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293455) (lf 1071934784022282254) (lf 3293455) (lf 3293455))) (node (node (lf 51129237069837) (lf 7379535384781250838556) (lf 108858631045170) (lf 51129237069837)) (node (lf 17114325151) (lf 945830694041690120) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1125974681821003784) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 7748380189865518874644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812062219) (lf 3482023) (lf 82470620397590) (lf 1812062219)) (node (lf 89464347790445215167578120) (lf 6641611585233067819048) (lf 1126015363751673938) (lf 89464347790445215167578120)) (node (lf 59928551710789) (lf 84665751052314) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946257) (lf 76973733085196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82209907429036952849055752) (lf 6420169582758764707864) (lf 7748542322750639390746) (lf 82209907429036952849055752)) (node (lf 11879653521) (lf 8855337970971087274030) (lf 11879653521) (lf 11879653521)) (node (lf 5839167571) (lf 115459526115396) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7453160223793056235534) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210772) (lf 8043708241229526974488) (lf 137447141720100) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 9371873840927309676616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 639585921125171208) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 945833994992893966) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615890572) (lf 9298113862040845713436) (lf 7248609330) (lf 8117414157133615890572)) (node (lf 1450145) (lf 88520081686540) (lf 1450145) (lf 1450145)) (node (lf 105785658223678075989245982) (lf 909801899438981128) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260741) (lf 81371108769812) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 4630585349) (lf 3539277) (lf 1125981278891212820) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 7527046288075924013086) (lf 1126010965704917060) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 88520215904270) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 639588119879991308) (lf 1810649) (lf 1810649))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 1071939182069088278) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 8855355982071061905448) (lf 7315234853) (lf 7315234853)) (node (lf 52232104534087) (lf 3355738145) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980582613) (lf 945832893065232396) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182836931263069331460) (lf 8855148807692109463576) (lf 91266713174052) (lf 10182836931263069331460)) (node (lf 34638307680279) (lf 9372026952319524274228) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544200349672429731860) (lf 111061479817290) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3187075) (lf 891790796242845710) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 9224263840848648126502) (lf 50031738740763)) (node (lf 12685107381) (lf 9372062994310682837068) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 7453178234893030866952) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195173) (lf 8781325800401094754324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3162463) (lf 82467935780886) (lf 4765048839)) (node (lf 10773132750418941878276) (lf 7600896314765679738910) (lf 909835983628353606) (lf 10773132750418941878276)) (node (lf 114912455614601) (lf 88520618442772) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598065704) (lf 6124994649384040972300) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25839664226311) (lf 6346391609265000529936) (lf 1125984577425539098) (lf 25839664226311)) (node (lf 7449600047) (lf 7527109346167288709164) (lf 7449600047) (lf 7449600047)) (node (lf 113813078204559) (lf 141304022384676) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259417176) (lf 945832894541742092) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 954862087519248530) (lf 9371702677753190219800) (lf 7248314404) (lf 954862087519248530)) (node (lf 3825655861) (lf 9372062982216054931510) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 141303216980072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 909805195020877838) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776331) (lf 9297933718055750565916) (lf 1071947978699030566) (lf 102815008776331)) (node (lf 4228243487) (lf 9372063014101892137072) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 7748380183268449107976) (lf 6241869901) (lf 6241869901)) (node (lf 3309867) (lf 81367216193556) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261177481) (lf 3195245) (lf 82467935895574) (lf 110512261177481)) (node (lf 12215189671) (lf 8043699237328807100446) (lf 945866979670638666) (lf 12215189671)) (node (lf 120410416455883) (lf 141297310908438) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 693631315676971020) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 927828394321764490) (lf 8043618164838932889616) (lf 1125984577425653786) (lf 927828394321764490)) (node (lf 7583703087) (lf 9371873825534146887724) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 10805379122) (lf 5436416017) (lf 5436416017)) (node (lf 140204578660539) (lf 7305577264003856629774) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118208171548823) (lf 7600878297068635340824) (lf 1126010965704917028) (lf 118208171548823)) (node (lf 16711622837) (lf 9298122885732774887482) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 7748524301755060109326) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 8043618171436002656284) (lf 1126008766681628722) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 88519813808136) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 74774039003144) (lf 16980353229) (lf 16980353229)) (node (lf 3391803) (lf 81368424267796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033385995) (lf 3342711) (lf 7453376400973216923670) (lf 5033385995)) (node (lf 828759099802173576) (lf 7600869298665473605672) (lf 9224444009022999085138) (lf 828759099802173576)) (node (lf 44535388872717) (lf 88521021358106) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 7305658327697637818380) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559497) (lf 7379400274593406222360) (lf 9224281848650087874586) (lf 114910844559497)) (node (lf 3691421747) (lf 8043708253324154880046) (lf 3691421747) (lf 3691421747)) (node (lf 120410953392339) (lf 141303216980036) (lf 120410953392339) (lf 120410953392339)) (node (lf 115457138711704186097745982) (lf 8781325797102559870990) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101715094462613) (lf 9372026936926361485336) (lf 945847186716246054) (lf 101715094462613)) (node (lf 137451705696443) (lf 9372026963314640552008) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 666607514057605128) (lf 14564368537) (lf 14564368537)) (node (lf 3162395) (lf 78073245270030) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915351) (lf 9298140883638609985564) (lf 130849266565170) (lf 52228882915351)) (node (lf 46734412161093) (lf 909815644810723340) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 8781596009781667708936) (lf 14967070879) (lf 14967070879)) (node (lf 3211591) (lf 7748524305053594992660) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 2483200005) (lf 3277139) (lf 1125981278891327508) (lf 2483200005)) (node (lf 1318945) (lf 6715398556030482104350) (lf 115456640434244) (lf 1318945)) (node (lf 14362935495) (lf 1157533965415399438) (lf 14362935495) (lf 14362935495)) (node (lf 1777873) (lf 5682263784414951669772) (lf 1777873) (lf 1777873))) (node (node (lf 95118293049483) (lf 3506559) (lf 1125982378402873366) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 9372026945722454507560) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556239) (lf 17247535140) (lf 61028197556239) (lf 61028197556239)) (node (lf 2072789) (lf 76973733347340) (lf 2072789) (lf 2072789))) (node (node (lf 86321931657363) (lf 6420223625954293252120) (lf 108856349179940) (lf 86321931657363)) (node (lf 65425170161687) (lf 8043618185729653817398) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832804051) (lf 141300801126474) (lf 14832804051) (lf 14832804051)) (node (lf 3252619) (lf 78072573624334) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426366930954) (lf 6862945485923151052828) (lf 909818392113397798) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 9298276019115222040654) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 9224065665972369047560) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326245) (lf 6125012668180596998164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 82470351699990) (lf 13745036271621)) (node (lf 1315079681447600132) (lf 9150422816960100646942) (lf 945864780647383110) (lf 1315079681447600132)) (node (lf 114362699792520) (lf 88520618704916) (lf 114362699792520) (lf 114362699792520)) (node (lf 68726792233005) (lf 675616916899020812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 7748380193164053757978) (lf 43433863553039)) (node (lf 131403519221927) (lf 9297996777246626889772) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 141298385125414) (lf 122609439662223) (lf 122609439662223)) (node (lf 140754200232120) (lf 76973062553612) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 30238650343447) (lf 6715398552731947221016) (lf 909835981346619428) (lf 30238650343447)) (node (lf 3825639465) (lf 7896107285733515526202) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 141303216980076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 1071934784022134798) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263826) (lf 7600842270470639566876) (lf 115454224400434) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 88520619204628) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 74771354501128) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 81370840072212) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109962438246537) (lf 3162479) (lf 82470351814678) (lf 109962438246537)) (node (lf 31338833174565) (lf 8043735266125826129950) (lf 111058594103370) (lf 31338833174565)) (node (lf 119860593524939) (lf 88520753217558) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773255855) (lf 747674506507878412) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 84669643653146) (lf 1187857)) (node (lf 3288670225) (lf 9372026947921477763116) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 141303216980018) (lf 16174948559) (lf 16174948559)) (node (lf 138555311210682) (lf 666610817424326670) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 118209782210711) (lf 9371765728147973521432) (lf 115456640434212) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 9298140900131284402234) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385289) (lf 5534662808028219293704) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 9224263827654508593166) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 9371783744745506291740) (lf 1071967769371164722) (lf 103914386137229)) (node (lf 2105535) (lf 1157506477490077708) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 7453376393276635529224) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 81370840186900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 8781541974282720559126) (lf 13624254603)) (node (lf 828759099802173576) (lf 7379517376979811090472) (lf 137447141638248) (lf 828759099802173576)) (node (lf 100344827939109294114897932) (lf 909815645750247450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663541456) (lf 747674511876603916) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 6198817661073102192664) (lf 945840592062660634) (lf 10134659219)) (node (lf 1482805) (lf 8855419035764380090414) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 141304022384708) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153061709118423230) (lf 693632412504244238) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 119307280490633) (lf 6346391615862070296604) (lf 91267384360998) (lf 119307280490633)) (node (lf 137451705688218) (lf 8855365009061525962828) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 1071934784559497230) (lf 3293467) (lf 3293467))) (node (node (lf 34636696838159) (lf 6346436652957855711262) (lf 1126030756914511922) (lf 34636696838159)) (node (lf 1459212463588810756) (lf 141296640262156) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587343) (lf 1125974681821446152) (lf 17114587343) (lf 17114587343)) (node (lf 3342663) (lf 891794097999233044) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3244363) (lf 945837292588253204) (lf 90119)) (node (lf 86441664234464075638292494) (lf 7379454321087469649950) (lf 1071965570347876420) (lf 86441664234464075638292494)) (node (lf 47833655336967) (lf 1125988426924900364) (lf 47833655336967) (lf 47833655336967)) (node (lf 1056861) (lf 5682236762817187397644) (lf 1056861) (lf 1056861))) (node (node (lf 1155085) (lf 3375485) (lf 909809596020375574) (lf 1155085)) (node (lf 163830319906826) (lf 7379535391378320605224) (lf 1126030756914577518) (lf 163830319906826)) (node (lf 114362968260748) (lf 88521021685786) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007735) (lf 76972793675788) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 6862900447727854010392) (lf 1125984577426128922) (lf 14161240211)) (node (lf 11363464596172608782356) (lf 9371765743541136310324) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1744981) (lf 141300532609094) (lf 1744981) (lf 1744981)) (node (lf 1056889) (lf 693632415188598798) (lf 1056889) (lf 1056889))) (node (node (lf 7969822190145161560200) (lf 7526983236581629083676) (lf 91266444984358) (lf 7969822190145161560200)) (node (lf 8389107771) (lf 8855419052257054507084) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 675614715459846152) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 675621311321653268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 7453178242589612261398) (lf 2617319431)) (node (lf 1319071) (lf 7379508364282998194206) (lf 130849266565188) (lf 1319071)) (node (lf 57729259987013) (lf 141296774512654) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 7453151215494289850380) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 774704907479523466) (lf 6346382602065745772560) (lf 891797393312612378) (lf 774704907479523466)) (node (lf 12617883788) (lf 7600842279266732589100) (lf 12617883788) (lf 12617883788)) (node (lf 100949364644900102929432590) (lf 17247830052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523817079) (lf 891789699281633292) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339658901) (lf 7600815246673852039192) (lf 130849266090020) (lf 99516339658901)) (node (lf 855785096552431766) (lf 9371846809433940754486) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106587159) (lf 115457378844754) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326211) (lf 747675608032788494) (lf 3326211) (lf 3326211))) (node (node (lf 120407194837147) (lf 6715389547731715719196) (lf 9224317884044176670758) (lf 120407194837147)) (node (lf 4228341815) (lf 9298140915524447191126) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 909801896485879816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 7748326146669990330388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 747680004871340054) (lf 40134926016521)) (node (lf 1324087980348211239) (lf 7822320294045380313118) (lf 1071965570348154950) (lf 1324087980348211239)) (node (lf 50033081294923) (lf 81372518383636) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044522893318) (lf 7822194185559232315408) (lf 891797393312727066) (lf 81605370723245044522893318)) (node (lf 855780697969049742) (lf 8043699245025388494892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 111055640870945) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615707) (lf 1125976880844816396) (lf 8389615707) (lf 8389615707))) (node (node (lf 10256777031044749778950) (lf 6862999526919656341528) (lf 108859570569252) (lf 10256777031044749778950)) (node (lf 8120639513) (lf 8043699252721969889338) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 1126030759531855982) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326221) (lf 945833992576860174) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 137447141310514) (lf 15944730714125)) (node (lf 17114325175) (lf 88519813251080) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 74774038855688) (lf 14832853205) (lf 14832853205)) (node (lf 3277107) (lf 747678905359712276) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812045835) (lf 3342703) (lf 891795194289618966) (lf 1812045835)) (node (lf 57728185999397) (lf 9298239963929923944478) (lf 115455969525842) (lf 57728185999397)) (node (lf 1679437) (lf 1157555956185153558) (lf 1679437) (lf 1679437)) (node (lf 139654017433774) (lf 945832893064970252) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 44531361898505) (lf 5829873772398985314328) (lf 891797395594592282) (lf 44531361898505)) (node (lf 16174686383) (lf 9297996778346138517550) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 141300532297796) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025498287898684) (lf 675618012786769934) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870386419851410) (lf 9371783742546483036184) (lf 7919730724) (lf 963870386419851410)) (node (lf 8254873651) (lf 9298077857433082495048) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 7453124191697502322696) (lf 8120901657) (lf 8120901657)) (node (lf 3293463) (lf 945833994053369870) (lf 3293463) (lf 3293463))) (node (node (lf 8117288054694580748428) (lf 8043708243428550230044) (lf 1071972167417741362) (lf 8117288054694580748428)) (node (lf 1515697) (lf 88520081571852) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 7748542312855034740744) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 909808493555908628) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 872488965) (lf 3391821) (lf 9224317874148572020756) (lf 872488965)) (node (lf 87421577519247) (lf 9150341752166807830558) (lf 111057922768964) (lf 87421577519247)) (node (lf 1468216364308684806) (lf 1157509776159227918) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827025) (lf 7305550241306580729868) (lf 1827025) (lf 1827025))) (node (node (lf 42334217805837) (lf 3473789) (lf 8781596017478249103382) (lf 42334217805837)) (node (lf 7315267629) (lf 7822320299542938452008) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 141297579900954) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1125976880844259340) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 7822131139562495524888) (lf 891803990382395428) (lf 46731190542357)) (node (lf 103366442524820) (lf 7896107282434980642868) (lf 103366442524820) (lf 103366442524820)) (node (lf 48933972254741) (lf 945866983227408458) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105593) (lf 747675606019506190) (lf 2105593) (lf 2105593))) (node (node (lf 32437539397643) (lf 8043492070646436053020) (lf 7748524314949199642662) (lf 32437539397643)) (node (lf 4094009373) (lf 9298239989218691383372) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 693629112761401352) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440927) (lf 7748308132271480815636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 693636813906198550) (lf 4764852231)) (node (lf 29140078370853) (lf 9371765731446508404766) (lf 137447141720132) (lf 29140078370853)) (node (lf 57729259970569) (lf 1125988427059118094) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 666609718583787532) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828892453732493) (lf 7822122127965194256400) (lf 84669643391002) (lf 918828892453732493)) (node (lf 3154436111) (lf 9371729710346070769708) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 10805493796) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 909804097791148044) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 810733705035423890) (lf 8855193843688383250456) (lf 111055641018404) (lf 810733705035423890)) (node (lf 855785096552431766) (lf 9371909859828724056118) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 1126015363751493665) (lf 65426781003847) (lf 65426781003847)) (node (lf 3482023) (lf 747675611388231694) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603019) (lf 7822194192156302082076) (lf 1125991174495862822) (lf 120407060603019)) (node (lf 4228309039) (lf 9372081014206750490710) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1125974681820889096) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 693635714394570772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 7748380190965030502422) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 9298059819944828796958) (lf 1071965570885075014) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 141297310793750) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826438094895) (lf 7453178237092054122508) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198713999) (lf 7527055287578597376016) (lf 84669643505690) (lf 113811198713999)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 115459526115378) (lf 7583965261) (lf 7583965261)) (node (lf 8523833403) (lf 6124985643284297842702) (lf 8523833403) (lf 8523833403))) (node (node (lf 100615582834835) (lf 9150395792063801491480) (lf 111057922768932) (lf 100615582834835)) (node (lf 12416639129) (lf 8855364999165921312826) (lf 12416639129) (lf 12416639129)) (node (lf 972895731106496662) (lf 5239505895649074839560) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3375377) (lf 78073244975118) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 7600896313666168111132) (lf 108858899480626) (lf 85835946946058649289785356)) (node (lf 516153) (lf 945830697196208136) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 909801896486141960) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 747678908983590932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 122891) (lf 3506545) (lf 1071939182068793366) (lf 122891)) (node (lf 89464347826477860678582280) (lf 6715398561528040243240) (lf 1071972167417954386) (lf 89464347826477860678582280)) (node (lf 42336231399437) (lf 88521021210650) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946225) (lf 1125976880844144652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724190736521) (lf 6641530511643681980440) (lf 909811794104107034) (lf 79724190736521)) (node (lf 16174686377) (lf 9371846805035894243374) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 17247830084) (lf 6107603027) (lf 6107603027)) (node (lf 69827243729007) (lf 7748308128972945932302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 84628054252200188107210760) (lf 9371873814539030609944) (lf 91264028917798) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 9150539933640156676168) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 639585921796259848) (lf 14564384921) (lf 14564384921)) (node (lf 3473689) (lf 9224317870850037137422) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 8043744272225569259548) (lf 130849266532402) (lf 1302559)) (node (lf 2105521) (lf 88520081833996) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 9224281838754483224584) (lf 14967070935) (lf 14967070935)) (node (lf 3293509) (lf 1071938082557165588) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1409392645) (lf 3359055) (lf 1071938082557493268) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 7600833264370896437278) (lf 115455700910148) (lf 8191210140627843104918)) (node (lf 117661570236615) (lf 88520216051726) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 639588120148426764) (lf 1810641) (lf 1810641))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 82471291781142) (lf 81000834017453136196747268)) (node (lf 7315234829) (lf 9298077839840896450600) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556295) (lf 10804936740) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582581) (lf 76972793823244) (lf 16980582581) (lf 16980582581))) (node (node (lf 10182981046451145187332) (lf 9150296712871999160344) (lf 1071947978161569828) (lf 10182981046451145187332)) (node (lf 30239992635415) (lf 9372080995515052818484) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429617172) (lf 141300801044554) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3195139) (lf 909805195020763150) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707979) (lf 9371657643955939688476) (lf 7748542329347709157414) (lf 50031738707979)) (node (lf 12685107373) (lf 9372081008709192351820) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 7748326140072920563720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 675621315885056020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3293535) (lf 891795194289356822) (lf 1122313)) (node (lf 1315079681447624741) (lf 7896044219945569435678) (lf 909835984299442246) (lf 1315079681447624741)) (node (lf 119310502125705) (lf 141297176576020) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 675616913275142156) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43431850270727) (lf 6862900443329807499280) (lf 747682203894595610) (lf 43431850270727)) (node (lf 7449468943) (lf 7896044227642150830124) (lf 7449468943) (lf 7449468943)) (node (lf 122609439694991) (lf 91262820859937) (lf 122609439694991) (lf 122609439694991)) (node (lf 13872528070710259286072) (lf 945832894810177548) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 954862087519273109) (lf 6420241640352802766872) (lf 130849266237476) (lf 954862087519273109)) (node (lf 3825655849) (lf 9372080996614564446262) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 17247944808) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178761) (lf 945833992576712718) (lf 3178761) (lf 3178761))) (node (node (lf 120407194820747) (lf 9371720694350722990108) (lf 1125991174495977510) (lf 120407194820747)) (node (lf 8523341871) (lf 9372081028500401651824) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 747672312182259720) (lf 8389369947) (lf 8389369947)) (node (lf 3326251) (lf 81368424153108) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 891795194289471510) (lf 110512261243017)) (node (lf 12215238823) (lf 8043708244528061857822) (lf 945866980341727306) (lf 12215238823)) (node (lf 113813212455051) (lf 88520752922646) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203907735759) (lf 8781343810401557757964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837190414786698) (lf 7600977371862391160848) (lf 909811792090791962) (lf 927837190414786698)) (node (lf 3288703017) (lf 8855392013067104190508) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 17247830066) (lf 7583965201) (lf 7583965201)) (node (lf 139654890217690) (lf 7453151216593801478158) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 115455700910116) (lf 118209782161559)) (node (lf 12416524441) (lf 9371909862027747311674) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 630578717978099720) (lf 5973401685) (lf 5973401685)) (node (lf 3490065) (lf 891790798524825614) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 8855274910680699322396) (lf 945866977925742642) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 725157614727577612) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1071931485487398920) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 891794094777843732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3375481) (lf 7748524306153106620438) (lf 614411)) (node (lf 101166882300070) (lf 7822230227550390878248) (lf 1126015363751788626) (lf 101166882300070)) (node (lf 59929625468997) (lf 141297579491354) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991998988336) (lf 747674510937079820) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674638256168252850316) (lf 7526974227183351070744) (lf 945840591123136538) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 118211795902611) (lf 10805493828) (lf 118211795902611) (lf 118211795902611)) (node (lf 115457138711701987074490430) (lf 675618017350172686) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 101715094462601) (lf 9372062965723380514840) (lf 91266444836902) (lf 101715094462601)) (node (lf 1126004373065261210) (lf 9298276015816687157320) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 666607514997129224) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 1125977980356329486) (lf 3195163) (lf 3195163))) (node (node (lf 34636696870927) (lf 9371927859933582409756) (lf 7919730738) (lf 34636696870927)) (node (lf 42336097181701) (lf 1157536164304470028) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967038159) (lf 945830696458010632) (lf 14967038159) (lf 14967038159)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 4630683653) (lf 3342675) (lf 693636808403271702) (lf 4630683653)) (node (lf 270367) (lf 7379481342685233922078) (lf 1126015363751493700) (lf 270367)) (node (lf 14362984647) (lf 909815644944941070) (lf 14362984647) (lf 14362984647)) (node (lf 2105561) (lf 666609713080860684) (lf 2105561) (lf 2105561))) (node (node (lf 112710479093899) (lf 3539327) (lf 1125982378402955286) (lf 112710479093899)) (node (lf 103365905588364) (lf 9298275998224501112872) (lf 103365905588364) (lf 103365905588364)) (node (lf 61029271330887) (lf 141300532297764) (lf 61029271330887) (lf 61029271330887)) (node (lf 2072757) (lf 1125976880844406796) (lf 2072757) (lf 2072757))) (node (node (lf 99516071190675) (lf 6641584554839210524696) (lf 111055640870948) (lf 99516071190675)) (node (lf 65424633159703) (lf 9371783759039157452854) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785941) (lf 1126010968322555978) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260675) (lf 1071934784022020110) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426501148682) (lf 7379454319987958022172) (lf 945847188192903206) (lf 10404369013426501148682)) (node (lf 12684992669) (lf 9372081009808703979598) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 747672307484622856) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162407) (lf 693635709831168020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 82470620135446) (lf 22541129293829)) (node (lf 1368103) (lf 9297996769550045495326) (lf 8781596043866528170054) (lf 1368103)) (node (lf 118760746303624) (lf 141297176838164) (lf 118760746303624) (lf 118760746303624)) (node (lf 1639378441600868428) (lf 675616917167456268) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789794823) (lf 6715389541134645952528) (lf 747682207518474266) (lf 43432789794823)) (node (lf 131403519221903) (lf 9371783753541599313964) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1125991177113255974) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 76973733642252) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 6862972505321892069400) (lf 945864778902454308) (lf 47830836387863)) (node (lf 3825639449) (lf 8043681238323460374586) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 17247944812) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 78073244827662) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 8043564128240474112028) (lf 6979878962) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 17247862817) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 891787497708077064) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 81371108507668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 109962438312073) (lf 3211631) (lf 82470620250134) (lf 109962438312073)) (node (lf 22542605918217) (lf 8855419026968287068190) (lf 1071967769371443274) (lf 22542605918217)) (node (lf 981897982156300426) (lf 141297311350806) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139654084813006) (lf 76969169682444) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 9346855575561) (lf 8043735258429244735504) (lf 1071941381092048922) (lf 9346855575561)) (node (lf 7583703081) (lf 9372080991117006307372) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 10805493810) (lf 14027448465) (lf 14027448465)) (node (lf 139654822838458) (lf 666610818095415310) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 819742003801809042) (lf 7600896311467144855576) (lf 1126015363751493668) (lf 819742003801809042)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 5682236760618164142088) (lf 8120901717) (lf 8120901717)) (node (lf 3293461) (lf 7748542316153569624078) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 8043681221830785957916) (lf 111058593857586) (lf 121506572181645)) (node (lf 1548473) (lf 725162012774154252) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 7748524298456525225992) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 81371108622356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403045515) (lf 3506553) (lf 7748542320551616135190) (lf 10403045515)) (node (lf 101166882300040) (lf 7822239234749645635624) (lf 130849803452520) (lf 101166882300040)) (node (lf 114912724082829) (lf 1157536165243994138) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663541424) (lf 76970377756684) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10403094675) (lf 6346391613663047041048) (lf 84669643948058) (lf 10403094675)) (node (lf 33538661834789) (lf 9298239972726016966702) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739747986) (lf 1157536168196784198) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153061708313116862) (lf 7305604285601620901902) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6789122479188201341064) (lf 6420178592157042720796) (lf 1125991174495420454) (lf 6789122479188201341064)) (node (lf 1548349) (lf 9298086866831360507980) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 666607518889443336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 1125977980356444174) (lf 3326235) (lf 3326235))) (node (node (lf 52228882882575) (lf 6420223629252828135454) (lf 137447141720114) (lf 52228882882575)) (node (lf 1459212463857246212) (lf 88520082161676) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14966972575) (lf 1071931485487726600) (lf 14966972575) (lf 14966972575)) (node (lf 3424585) (lf 7748542319452104507412) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 141837671120900) (lf 3260747) (lf 945837292856688660) (lf 141837671120900)) (node (lf 86441664369572614550798358) (lf 7527028273677414498334) (lf 108859570569284) (lf 86441664369572614550798358)) (node (lf 47834057990151) (lf 1157562552583929868) (lf 47834057990151) (lf 47834057990151)) (node (lf 106390194915959185433296928) (lf 639588115316588556) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 24740957921293) (lf 3391869) (lf 9224281846451064619030) (lf 24740957921293)) (node (lf 163831125213194) (lf 7822257249148155150376) (lf 163831125213194) (lf 163831125213194)) (node (lf 990906280989769868) (lf 141297579819034) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 76973062111244) (lf 974931) (lf 974931))) (node (node (lf 945840594210685075) (lf 7379409281792660979736) (lf 1125984577426210842) (lf 945840594210685075)) (node (lf 11363464596172608667668) (lf 7379535397975390371892) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972369477) (lf 108862456643654) (lf 48933972369477) (lf 48933972369477)) (node (lf 1056881) (lf 8781343811501069385742) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 91266713419814) (lf 1269787)) (node (lf 4094074925) (lf 9298140910026889052236) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 7748308125674411048968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 675621312529612820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 7748326147769501958166) (lf 4764803079)) (node (lf 1319069) (lf 8043591150937750011934) (lf 7919730756) (lf 1319069)) (node (lf 40136939708425) (lf 1157555955648282638) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7748299120674179547148) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918820095555379338) (lf 6420169578360718196752) (lf 909811792090529818) (lf 918820095555379338)) (node (lf 103365905588364) (lf 7822203208151649861676) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300615) (lf 10805411876) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 891789699952721932) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525703317) (lf 7822176175558769311768) (lf 7919255588) (lf 117108525703317)) (node (lf 104465954168998) (lf 9371864823832450269238) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106488855) (lf 141301337915474) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 6862963500321660567580) (lf 91266713714726) (lf 102814874558611)) (node (lf 4228341807) (lf 9371927891819419615318) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 945830694041714696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326247) (lf 693635713455046676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 747680006079299606) (lf 40134926082057)) (node (lf 1324083581899038726) (lf 7896107270340352737310) (lf 108859570847814) (lf 1324083581899038726)) (node (lf 50033081278475) (lf 141297177165844) (lf 50033081278475) (lf 50033081278475)) (node (lf 69826572574799) (lf 693631311784656908) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365067) (lf 9150359758868735950864) (lf 909811792090644506) (lf 87420906365067)) (node (lf 1071953480082833550) (lf 8855355984270085161004) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 111061479538738) (lf 5436465225) (lf 5436465225)) (node (lf 8389615675) (lf 5534689832924518449166) (lf 8389615675) (lf 8389615675))) (node (node (lf 10256777044238889312262) (lf 7379508360984463310872) (lf 1126008766681628708) (lf 10256777044238889312262)) (node (lf 94300641405253634983526424) (lf 8855355991966666555450) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 999917878962176198) (lf 1157562559160598638) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211535) (lf 78072305451022) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 909835981346619442) (lf 51129237069845)) (node (lf 12819226783) (lf 141296371531784) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1071931485487251464) (lf 14832853197) (lf 14832853197)) (node (lf 3309875) (lf 747678906567671828) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106507) (lf 3408241) (lf 945838390623371286) (lf 106507)) (node (lf 57727112224777) (lf 9372026940224896368670) (lf 1071972167417921618) (lf 57727112224777)) (node (lf 44535388921925) (lf 88520753332246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 76972793561100) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 6198808653873847435288) (lf 891797396534116378) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 9371783754641110941742) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 111061479538756) (lf 1728595) (lf 1728595)) (node (lf 16980599005) (lf 675618013994729486) (lf 16980599005) (lf 16980599005))) (node (node (lf 1253401) (lf 9150485864056349065240) (lf 130849803452452) (lf 1253401)) (node (lf 67623924949019) (lf 9371864833728054919240) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 7748272096877392019464) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 945833994321805326) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939732) (lf 9371873816738053865500) (lf 115456640434226) (lf 8117414157133615939732)) (node (lf 1515681) (lf 141296639705100) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 909801898499457032) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 945837291111743508) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1409359877) (lf 3457357) (lf 81371109064724) (lf 1409359877)) (node (lf 122606218076303) (lf 6862963501421172195358) (lf 1071967769371164740) (lf 122606218076303)) (node (lf 1468220762355195910) (lf 88520215789582) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105567) (lf 7453124193896525578252) (lf 2105567) (lf 2105567))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 945838393039405078) (lf 80999653353768227677749252)) (node (lf 4094009381) (lf 9150485872852442087464) (lf 4094009381) (lf 4094009381)) (node (lf 44535523106831) (lf 1157562553523453978) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 891789696731480076) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 7895918115857467949080) (lf 909818389160312868) (lf 46732801155093)) (node (lf 1499191) (lf 8043681235024925491252) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 111061479784522) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105585) (lf 78068681310222) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 8855148809891132719132) (lf 891803992932794406) (lf 50031738724379)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 693629113969360904) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522847) (lf 675621314945531924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 747680004066017302) (lf 2617434119)) (node (lf 24741763391493) (lf 7379535385880762466334) (lf 7748542346939895201862) (lf 24741763391493)) (node (lf 99135754527527676485877768) (lf 1157562552718147598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098120) (lf 5682272791614206427148) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1171471) (lf 8043483056850111528976) (lf 1071941381091786778) (lf 1171471)) (node (lf 7449468967) (lf 7527091331768779194412) (lf 7449468967) (lf 7449468967)) (node (lf 122609439695047) (lf 17247944740) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826975031351) (lf 909804098462236684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954848893111279762) (lf 9150341748868272947224) (lf 115454224400420) (lf 954848893111279762)) (node (lf 104465886920854) (lf 9371927874227233570870) (lf 104465886920854) (lf 104465886920854)) (node (lf 47834326425623) (lf 1126015364221583442) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 78069889384462) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 8043555121041219354652) (lf 1071947978162143270) (lf 102815008776339)) (node (lf 4228309023) (lf 9372026973210245202010) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 747672308289945608) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 9224065672569438814228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3342697) (lf 747680008495218710) (lf 92919001391241)) (node (lf 100067236446375) (lf 7600977379558972555294) (lf 1126008766682021958) (lf 100067236446375)) (node (lf 1486237360156401674) (lf 1157516373765963798) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1648386740367253582) (lf 7748326142271943819276) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938911371) (lf 9371729694952907980816) (lf 1071941381091901466) (lf 96217938911371)) (node (lf 3288719401) (lf 8855364991469339918380) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 141301337702450) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 666610813532012558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118207768879251) (lf 9371756720948718764056) (lf 1071967769371164708) (lf 118207768879251)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962077846) (lf 5460866824533992112136) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3408145) (lf 1125977980356034574) (lf 3408145) (lf 3408145))) (node (node (lf 85837127537679366701088780) (lf 7822257242551085383708) (lf 1071965570347876402) (lf 85837127537679366701088780)) (node (lf 516145) (lf 141296371826696) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 945830694041976840) (lf 16980353237) (lf 16980353237)) (node (lf 3227961) (lf 747678909252026388) (lf 3227961) (lf 3227961)))) (node (node (node (lf 5033287691) (lf 3424627) (lf 82471291486230) (lf 5033287691)) (node (lf 97318121824393) (lf 9150368779262130241576) (lf 115456640647250) (lf 97318121824393)) (node (lf 59928551710733) (lf 84671052791834) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913457) (lf 747674507313201164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97316511015053) (lf 6715317487938654404632) (lf 909811794372542490) (lf 97316511015053)) (node (lf 16174686353) (lf 8855355985369596788782) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 10805411908) (lf 6107619411) (lf 6107619411)) (node (lf 69826975227999) (lf 675618016410648590) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84628054252200188107194376) (lf 8043735262827291246616) (lf 891803990382493734) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 9371900862525073948744) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 9224011622776840503304) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 78072574181390) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 8855419025868775440412) (lf 7919697970) (lf 17044242358287)) (node (lf 2105505) (lf 141296639967244) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 945830695518486536) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 81371779858452) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 2483134469) (lf 3162451) (lf 81371780186132) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 8043555122140730982430) (lf 115455969345604) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 141296774184974) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 8781289767206029213708) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743115) (lf 3408255) (lf 1125982378402840598) (lf 95117487743115)) (node (lf 59927477723173) (lf 9371864816135868874792) (lf 59927477723173) (lf 59927477723173)) (node (lf 43435743043599) (lf 8657453092) (lf 43435743043599) (lf 43435743043599)) (node (lf 2040021) (lf 76973062258700) (lf 2040021) (lf 2040021))) (node (node (lf 10182981059645284720644) (lf 9297870665461944008728) (lf 91267384262692) (lf 10182981059645284720644)) (node (lf 65424633258023) (lf 7379535399074901999670) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 1157555959674814538) (lf 14564368595) (lf 14564368595)) (node (lf 3219847) (lf 945833992576598030) (lf 3219847) (lf 3219847))) (node (node (lf 10404224882845128286218) (lf 6346436651858344083484) (lf 909818391442309158) (lf 10404224882845128286218)) (node (lf 12685107357) (lf 9298239990318203011150) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 693629116385280008) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260709) (lf 9224047658170929299476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 909809593067274262) (lf 13745036271623)) (node (lf 1315075283132653572) (lf 8043618172535514284062) (lf 9224281872839343685702) (lf 1315075283132653572)) (node (lf 118761216090310) (lf 747686058761961492) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727060930605) (lf 675616914483101708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 747682205102555162) (lf 25840603766799)) (node (lf 61026049777679) (lf 8043618180232095678508) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 91270270042150) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445145505848) (lf 8781596011980690964492) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 7527046284777389129752) (lf 7919403044) (lf 1237015)) (node (lf 3825655833) (lf 7600959380553625829434) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 137449758998632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 78072305303566) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 6862972507520915324956) (lf 108856349327410) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 9372081032898448162936) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 747672312853348360) (lf 6241869853) (lf 6241869853)) (node (lf 3440941) (lf 909808493555646484) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92369178460297) (lf 3309933) (lf 909809593067388950) (lf 92369178460297)) (node (lf 1384489) (lf 8855364983772758523934) (lf 111057923014730) (lf 1384489)) (node (lf 120410282221707) (lf 141297311055894) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203907735727) (lf 693631316348059660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354318991) (lf 7822338300747308433424) (lf 945840589646626842) (lf 927837191354318991)) (node (lf 3288702993) (lf 9371927868729675431980) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 10805411890) (lf 14027448525) (lf 14027448525)) (node (lf 139654890217658) (lf 7748299121773691174926) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100615985488019) (lf 9150404799263056248856) (lf 115455969345572) (lf 100615985488019)) (node (lf 16711622825) (lf 8855419042361449857082) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 630578719186059272) (lf 5973401673) (lf 5973401673)) (node (lf 3522833) (lf 891790798793261070) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 111057654333490) (lf 86322065875085)) (node (lf 1564849) (lf 1157503178955145228) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 74774710091784) (lf 16980353181) (lf 16980353181)) (node (lf 3375425) (lf 909808493555761172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3408249) (lf 891795196571336726) (lf 9597722763)) (node (lf 96768366002312) (lf 7896017203845363302440) (lf 130849266565224) (lf 96768366002312)) (node (lf 59928551661581) (lf 891801247240732698) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991730552880) (lf 747674511205515276) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252850312) (lf 7600761203478323494936) (lf 945840591391571994) (lf 7674638256168252850312)) (node (lf 3959873587) (lf 9371873826633658515502) (lf 3959873587) (lf 3959873587)) (node (lf 120410819158163) (lf 17247944772) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204578824415) (lf 693632410356760590) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 119307280507017) (lf 9372080980121890029592) (lf 91266713272358) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 9372062992111659581512) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 666607516205088776) (lf 14564270233) (lf 14564270233)) (node (lf 3244315) (lf 78073245302798) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915343) (lf 9372026939125384740892) (lf 137447141638194) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 945844441829752844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 9224317867551502254088) (lf 17114587351) (lf 17114587351)) (node (lf 3260743) (lf 891794097328144404) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 4630814725) (lf 3375445) (lf 693636809342795798) (lf 4630814725)) (node (lf 270365) (lf 7600842271570151194654) (lf 7248609348) (lf 270365)) (node (lf 1646665) (lf 945844441963970574) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 666609714020384780) (lf 1777825) (lf 1777825))) (node (node (lf 112711552835723) (lf 6346364587667236257808) (lf 747682203089272858) (lf 112711552835723)) (node (lf 12617908397) (lf 9372062974519473537064) (lf 12617908397) (lf 12617908397)) (node (lf 52232104501263) (lf 111061479538724) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980287669) (lf 7453376395475658784780) (lf 16980287669) (lf 16980287669))) (node (node (lf 117108257235091) (lf 6715371531134182948888) (lf 115454224252964) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 7822320307239519846454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 1157562556744679498) (lf 14295916693) (lf 14295916693)) (node (lf 3285391) (lf 78073244712974) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 7600815248872875294748) (lf 945847188461338662) (lf 87421711769747)) (node (lf 16980091053) (lf 8855419056655101018196) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 74770146426888) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 693635711039127572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 1071939182068531222) (lf 40133315338245)) (node (lf 30239724216359) (lf 9371783745845017919518) (lf 945864781318471750) (lf 30239724216359)) (node (lf 972891882211819656) (lf 909815645347594260) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1639378441600868396) (lf 8781325796003048243212) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863667727) (lf 6862963493724590800912) (lf 747682207786909722) (lf 43433863667727)) (node (lf 105015105872015) (lf 8855337969871575646252) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 10805084210) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523849851) (lf 76973733675020) (lf 8523849851) (lf 8523849851))) (node (node (lf 47832447000599) (lf 8043564126041450856472) (lf 108858631045156) (lf 47832447000599)) (node (lf 8120639541) (lf 8855337977568157040698) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 137449758998636) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 1125977980355887118) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 9371729701549977747484) (lf 7248314418) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 725156514947497992) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 909801896485994504) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 1071938082556903444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294652559497) (lf 3244399) (lf 1071939182068645910) (lf 900812294652559497)) (node (lf 57727112241189) (lf 9150566932148176764958) (lf 111058594136138) (lf 57727112241189)) (node (lf 113263389532298) (lf 82470620110870) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654084812974) (lf 76970377641996) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 26939175854093) (lf 9372026932528314974224) (lf 84670314741786) (lf 26939175854093)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 17247944754) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 9224038647673139658766) (lf 2072701) (lf 2072701))) (node (node (lf 963857191877664914) (lf 8043618169236979400728) (lf 7248609316) (lf 963857191877664914)) (node (lf 4094124059) (lf 9298239979323086733370) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 639585916293333000) (lf 5973385241) (lf 5973385241)) (node (lf 3211543) (lf 909805197034340366) (lf 3211543) (lf 3211543))) (node (node (lf 121508719730837) (lf 7822338307344378200092) (lf 1126010965704917042) (lf 121508719730837)) (node (lf 1548465) (lf 1157507577001721868) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 891787499989942280) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 1071938082557018132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624270987) (lf 3539321) (lf 909809595080851478) (lf 13624270987)) (node (lf 3959808045) (lf 7896026211044618059816) (lf 137447141720168) (lf 3959808045)) (node (lf 121509793849485) (lf 945844442769276954) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011731607728) (lf 891789696731332620) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161191059) (lf 6420178589958019465240) (lf 84670315036698) (lf 14161191059)) (node (lf 29140480991253) (lf 9372026949020989390894) (lf 29140480991253) (lf 29140480991253)) (node (lf 117661972979858) (lf 945864784204152902) (lf 117661972979858) (lf 117661972979858)) (node (lf 2105473) (lf 7453178238191565750286) (lf 2105473) (lf 2105473))) (node (node (lf 7969714099905612644488) (lf 6641539521041959993372) (lf 891803990382641190) (lf 7969714099905612644488)) (node (lf 4094124085) (lf 8855392030659290234956) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 675614713312362504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 5682272796012252938260) (lf 3375389) (lf 3375389))) (node (node (lf 52231030431767) (lf 6641584558137745408030) (lf 909835981346619460) (lf 52231030431767)) (node (lf 1630279) (lf 141296640294924) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 74774710419464) (lf 17114587295) (lf 17114587295)) (node (lf 3490121) (lf 909808495569223700) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p34193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28944728227120e23ec09b80db07e20b9c17682e311fa244c47f83870e0e02ec48586af03ba07a42d785d50bae242448b863b05361b943dc886b1119077611381dd14811abe3838387000600042ec85fb0bea246448783b50c921abc0a1875f0e2e1dd413f81968d5f0ccc35783d10dea29163eb88951125290626c89010c4a154c2b485750ade243c48a8131121a0cfc00480ff26be02a42d8891108a6169a512c00f0022000c00086ff0e121c2c3868919122e24541c5833f060e1f2439487d907a20eac1d88197028628463ba897191061d7a108c0350022004c007822301ca038c01e803b007e061c0f78393056204dc05782250422084c1e385fd12e2246c05d892492e30f5c4b6c03504f91aae35586af12e1254e1bf833305e20f449b08302928722243e4493b928602ec4b648f7927602ec4a948eb91d602ec47b42b1826e02bc114817d267a154c30586130c3a15cc2bb85790ada084c5028a47148a292c4c18705024a289419f82b126be16e42dd8a41149a0e841f881e90746028c5088387060e0f449b0c7c911121f629afc7050a2a2084394883d10ee181c29a86b485630b9c1718a1111fe0e1c18387c90e521f6415883d08eef21c43bb535d867e4cba64dcc9b19320fc29adc61308814d66009800d2693004472f43938022003400983931cbd25ae0968e20927f2f9c5f283f0927b0b9c1cc829c872707bc0c38137007e00ec01e80e3044602bc007800d002200d41c9893d06620f541ee895d127e23ec1a7834b1202240c3028371269118161c48604927f0f741ea835512d60dc4501493d81b6070c00480a7014a088c057893d26b224fa9a9c3d704f932c66588cb307e14d2e114933d0c3a0fc249fc1c3030e4d2c1c1893f11f6241c9a982e726b60e6414f535b89be04d42b78440927f08a40be933d023a047c2bb8579144a2914525833f0b7a0754183878310f61f2a49ec187015e08941088187127a063c49f5353830e4d2c1b18fb28727070c0f78187026e00ec01e80e3044602bc007800d00220e4c1ea83dd12ba0dc49a4896b11f60d3c1a5812d1202240c1788fb292d70e0c198835106aa0d344ff8a010c0b0bc41d2860506050e4e007801300223ed40e181ef030e04dc01f803b007a036c0578013002200d49a980ad014a01ec1c9896b025e147c88c912d225e0d8c2c0893d120a1c7c1dd80bb11fd25ae1ec83d7030e04dc99e860b0aee084c13e8a048727070c0c3895d072604bc48385cd09be12021c9c18712ba070c99e85730aee04cc4b5818f268a0e4c5175353830e02bc9a9935987a64d5e1eb829ea6a725749a988fb26ab0b9c13e535384524cf430e85730aee04cc502935187324d3e17383f0a69725749a2839526954d36114817c92d704a499e856d09fe182c30985770b4e292249fc3d9015e084c1e3860b0be617f499e893f017625aa4aec225042124f61ec80af04260ef41e3860b0bfa4cf44ae80bb12794d161b8934504224d2e4828183145d4d26501835512094d1e3c283d10e5e1f7a9a2c225045224129a1c36322d94d061dc837091ff28740c188fea67f11349648286830708a42bb8182a67b08a40c1533b844a0ef41085339818a14ac3fa5337818a4cd63d0852b90e21d22292c52b0a4a181a999c51f0a014cc644a87d08deb1c0437a532f8e06170c1e881d50fb222243c0532d8e0e19dc995c3d110d221ac3ee53298e061c1c31f471f800606743bc871f100e1142993c6071056225441d4815912a2052992c7ad10a322044285323a5924b42990d2d30f5d18163e487cb0e521cac3ec878307a218140ea531f8f461d8e4308762a63b1c3c3858709173a19245cb531b8c2e183c1f783db036216a408182148ff320dc3fc5319a5b2114238cc719000d4c5e03a845125920a2298ac06d055a0a22989d2dd0f394c4696b87768f6b07b40ce47278e4e1ed2987c7270fdd4c363d98723800e1c863918720a617114496492a0a6134af420653078e4e1e9a982c7a708224c0e39387faa60307bc0ce80c50eea1d1e441874690331fcc4418818900b21c440252ff803e08ea97ec01704751ec600f871b8f6208dc38d8794a5f71c9c3cd52f986e21b5a97bc23b25eb4b743d648178fca205a979c06525e3071400a8094a55b001c956823a8ee701940e28015033604643b9875991021d62695c6891a55206e430881aa5df00cc12452ed855e0a12975c0fb00154ba601582b704954b9e3858709256a1b5a972c42508194b8e0e2801502314b86344831518d14b7e3e192dd91021e4239ec8810e791f1643087c4a5b7113c96cc007100a4b5e4388718a5ab03b403b80d4a5a71e7c12352d180ea113a967c01f046d4b369638450a5974aec1fc52c98f664b1e41b8808a58b11ac22752c3892a4b0622892bf88224af694e8802a57720043f2c8810fc94ae600e83fca56f346c665c68919954ad61ed83e306e14ace017831d04914ac611c92af800e4ab63c888810e214aae00d8073053211bc954c1c501294a9e03b800aa54b11ac1fe52a384964a5414452a180e20a2294fc0710f660a2294ec8830fe54a6e43887b0a53315142815297855e4a4412592958f5e1e7e441879ea5271254208529180e20abc144528f8066092a946c52309e1134626882dd0c5619da945c3ed07d24a261268274a50f188430e8413086d) (ReplayFast.packedGroup 6 0x186c305822902fa068c09993511c86029403d841b098106be0d281af017602e450e41af948602dc57441a585c609f20d1c00926aa0294721419f813604dc01d803d01c60394057800f0026003400881a3034a0f544ae819f035d073652283d0835f04dc057822507aa08642ff85f90be6176411181af11ce24cc49589290e0216dc18d81cf124e1dfc3c087330e5220ac41e86070a4a15642c38387125d06be09b80af044a0f5410c85ff0bf22574111834b06ae14441a781cd01fa06bc1088fc10d56255435489568423253c4b2821112b507361a7812d001601e470e41a58346089409b803b007a02bc0d283c7039a0c0c48d80bb124a17f40cf8212839b06941e583c707860ef41ed83a30346089404d803f007600f40718223001e0034181892311ce24cc490891f12361c041c180bb039a24943bf87810bfa136439987290fa21f641e88339062224bc1b585750d9e1b0c312892b0b9224c21bec37d00150c0e0d283c707860f5c01a83028763197c262437d80f23882181c25504f50ac61998604834b04dc057895d034a067e0cf81a10015069609b80af044a08642ff85f90be617640d1809b007600f40728223001e004c00681a50562239c499892b12521c042db831b039e249c3c08729107a181c2ac8699125d0ac609b80af044a08642ff860f0c16068c01d82b10d761442158c2b1006a003400780e3007604dc04d81a3034a02bc11282190c1e17fc2fe85f90bb20ca49a8822304fa0b8c49d88eb060623dc1c681cd0efe1e04399872911261f641be439f80f202921bec3b10d561bd41e882b506722502181c935017624e20d2c137015e089410c85ff0bf217cc2ec81a3013600ec01e80e50446003c00682b10a22069448e88e7125e24ac49483890605069601d81a3026e02bc11282190bfe00440068013001e0394071809b056214442fc85f30c1e17644ae822301b606941da80fd073e0df2288c7010e0a25d21cfc13706510df62d7934f06fa14441cf85d70422256c4ab88ef12b20eac9ae45d791e225844a8896512c60cfc1d8932e8b5f00240528e1c8a23252c4768949129a0c0e2db81cd0ab20c0a23dc731108d0ed60068013001e036c0d180af026e257411282190c1e06942f981bf00f225aa158c13705610e1e360869312610ac605782250432183c30586ba834b08940d781b3034a0b9c1ca83f0834b02944b541a3844a026c09b803f007a038c0728223015e003c009800d002200d40d2833107aa0f941a88355069a0d644ae82190c1617cc2fc85fd0bfe05fc1c382b10346049c1da847b04222a0453f831b14f911ee5448a8b06362a1a1daca7914ea0c6c53b42b1807a0e1c04d80e3015e003c006801105620e4e12982c4870f1c043828a9e86271cac43c4307839e0c0e3038781111220f2158c22305620c1c1c481cd0f021e0c394872b0fb21f2c1e8830306262a0c1da8a6c860f267c05d8998856329ac05d8a72834b089409b817d267a182c2b985770af215b4109821907460ef41e183cb060e0694092838707260ac4380870516ed0ac623d85b105622c344a98b2088f72c3c4a98b2287272db45858b1f0e0a254a1c3cb410e0a2ce459d8b3d063716c4158430787464d4c5428a8f14f626741c18705067204ae9a381cc813704dc01f803b007a038c0728223015e003c0098011000600040c381ef072604ac1ea83dd07ce257418388e511f60d3c1a583571202240c48a87050422065c3ba87170ebe051404d81e70b5e172c2e88911121a0ac62ed847a8137088c07280e3007a00ec01f81ef072604ac0578137030e0f544ae830711f60d5c48a800100060044007834f12020d2c48187050422065c3ba87170ebe05142ac833101360ac2108c3a512a5026e11180e501c600f401d803f03de0e4c09580af026e061c1ea895d060e23ec1ab8915069e240447283e707ba0cc40078013000600041c3838b06fe23f448b81970422175c3ba890903d21c5c04d875f028a156418d890d0b724d7a18dc12300150c1e1f383dd0662061c09b800f0026004401a800300020d441aa834d06b225e45028a0113fe28342bb817f024e28242ae82b1070e0dfc4fd819704221dd450387170b721d7c9af814485631c1418387c90e521f6443b83d106361ad2108c2270baa028c0f4412b806a0044009800f04460394071803d007600fc0c381ef07260ac4108812b07ae09f447d447b8aaa13a43038511107a0a6e444882083bb1cbc4218606825707bc01d803500220034009800f04460394071803d007e061c1c982b10422239411388fb03ba0e6c09581e70baa175c3dc8909122e23f41c786ae825707bc01d803500220034009800f04460394071803d007e061c1c982b1042223940ee839b044e23ec0578121025624343dc88fd05360fc417689130f6e11ec48485d50f7607a223dc5b90c7211ea3ddc09d00151ede01a803b007e04dc01e88fb11ca0e6c00880130f7223f40c3838126890a6e385870d0e1e245c48a89130b760e3c2ae86370a2a0a6c411887b0f6d1ee61cd82e7193507760088013001e3ed40f7803b006a00440068013001e088c07280e3007a00fc0c383930562084447281dd03b6397a357c5bf0c7611ee14d847b0f76211440841dd8446038c01d81ef072600d4008800d0026003c072803d007e061c15882111202)) (q (ReplayFast.packedGroup 6 0x1dd630282368e2f1e0444487688deb1cb443444998d7a1c243858b950c2e183c1f183db06ee16ac5a486c917110b761f683e3053d08ce5e48bc7084a2f3a0d3c1050015028624c85050e121c3c598870d1666069c59286270ac21c2c59a86210c2e34c431b863515622c9c24580850142028c46889c905ba0d0c1a2833f12b62c14094823289331c2459586170c421c243858b350e1e2cc40d38b250dea2c9c2458085090201ec3868b330c4e0fa41f18d310c6e2ac405080a311a2272424c8345067e256c582800b023a0c3237ac63507e633c235dc07b001514d6080800a834f069c01a86210c3a110216ec70b0e122cd41c885c30e1e2cc426a82df04461c3459986ff07de0b7224cc70b0e122cd41c885c30e1e2cc426a82df04461c3459986ff07de157416ec6b910ee21e4394872b0f021d4441f81d301ce181c0c381f7015e067c51641a78c42187422087090e1e2cc43868b330d7618a4541870b166a1bfc16e871700aa014c4ad88d10442159426a81a7164e16fc31a86f5010a03ac3a787510ea61d54394872b0e5a1cbc406876b108221b423c816d0c0e19d424c8b29250e2cb429a8d3c8deb1c243878b310e162cd431a83ed07c62ffc04582a31561069e384870f16621c3459986bb0c522a0c02988d100aa256c38b82dd0c42185c0d3848a83ff020400541a78e121c3c59884d50e1a2ccc2b282210e162cd437f861707de0f8c04280eb0e9e1d443a987290e561cb43c088870ed61f74420816f02da04240ff89c9014602740f38ab10016069c31b838f19b22c741b286e083ff04dc3858709166a1bfc30783ef07b6170c1c8860703a60f440ff8187042a28b235dc7090e1a2ccc3878b310e162cd4310861d0c2e34c431b863515622c9c3cd87750902122c03d80850142028c46889c904460b7c2e183910dea1d3c394878103a6075408486bb0a42156459684f500151e6e384870f16621c2c59a8635164e18dc558870d166618741f783ed07d20f8c1a2871712b6061499e82a701f6027c0054775979e1c243868b33165615743858b350dfe1ae443c872b0ea21c3c5988d310c6a2c9c31b8ab10c42185c16e848b0deb021405088d104461bd23b8c40f0ebf0fec39ac7e50fe11c5e1a18345150601544ad42dd85ba0b7c541805311a11aee0c387090e1a2ccc3878b310e162cd437f86210c2e0fbc1f1810903ce272435c86bb038a21e431b86350e562ac459387510916028446882df0deb135407546bb8722170c35c86e50d5f21dc355c889110d1a0e00f83fd0d031fbc97d823a8baf4c4c1244233994a33b4620801b0bae08ca302c7990bb320dc3f645d78f364c3c1fe45c990f6222a2d7c7310ee115e63648c8e8aa72ffc1488ca88a4b185c1f783e303d603f40f4451180de11321e0cd0b092a351a1d8c07d03810e8e69386871a790e7e003804d06b21c421c9c46d05220374460435991021cd21abc7a72606103a198cd410d1a336218dc54508390c46082830780fa002a158cd470d1a336a0d6c5cb035a07a20d9c3bd0366085a108c7050ab2176c30341fd86261f6a0fdc60f0e120ec20d5c6ad0d52272458e818f165d067e1ed860f042d026e03c80a8807b00f404d800f0026003400890a31cbe075c7da41838e1a1aea0bec1a70356002a095cb1702822cea01fc4ff0b4d00f60cf809b007e00ec01e80e30446003c006817d066204ac0c18923140a26741a8835903f629c40fe8a8e83070cc41a7835506ae251c48388f30422259a095c17d0662067c04d8137007600f40718223001e00340c182b111f6239c05b81fb0172246c492830702560e2448e83490a210c1e26c83e907ca1c043838933125a196c34042b1866202bc1a8834d06b20ac41f283d507250ac611182b1016e07ec535899903fa29ba158c97913fe283450089fd07121c141d6812a830705f404d800f001a00440c18f991c3a036c1cf83e507ba0a7a108c1fb03fb0e24382812a830705f41aa834f0136004c0088211214505f60cf809b026e00fc01d803d01ca088c007800d006a05f40c18923140a267499e81fd0aa615cc2bc8a8d151e16f43828306830705f40cf809b026e00ec01e80e30446036c0078013001a004401a818311f602dc05c891b07463884008800f006a04dc0c188fb124a3e6426c8079014e0ac448e831107b20f6c1dd83c10376247c2f785c7028218942b4892886230e7c1cc82e1001e004418842b191ce003c006801106360eec1e089210562247a18dc39f05c2239c007800d00220c6c49082b10652247a288c91f028224a42b485f50826153a1d1c3a31cbd130617082a28747428c1c3c0fd034701e4005417d82fa0e1c0d183a2876b387c3478e2687470f4c18641a38346003400981bd00f24d220dec0fd001506ee0de800903750e1e0be81a30026003400880db070e397a1cacbed17de0fc21c3c39f05ce0e6464d437d8e1e1a0a0bec0db06fa068c0be82110022003400785af05ce25b218dc00f00260c6a1bec17d0346003c009800d04220df218dc395187a30ec1f84311986a30cc1f8430388a61302108c0fd0259073e3ec83d0835f19a432841a38136004c00890a282fb00d49a98035026e4cf42b9861d045205f40cf809b007e036c0068011034603f40999351073e4d620d1d33d0aee036c05781af267a15b42bb85730c3a) (ReplayFast.packedGroup 6 0x1dac03c872b06e21f6c5b0838507520f4416d82d511be025c56d431f922a042412b82fb0e121c3c04c8a67024a25cc1f483db0a52119418f832509eb04ec3dc43258e121c343878bb3068a1594110870b176a05ac6298c4d18ae1da400f87ed0e5216ec410868f0a250c7e29481090e121c343878bb3024a25cc1a2856504421c2c5da813701f605ac0058769013a1ca44fb85c311f509ce08081a283570f440b687db02af21ec3b5409983560fa41ed80990652055c0054099814206ac04c800a84d327dc2e1810b10621c5c0b541598fb60f4204cc7090e1a1c3c5d9861d0c1e0fbc1ed80990d5a2eac0ac854b020a08520d5c3ef00ee23b204cc7090e1e04944b9861d0c1e0264080810518d2152c48b40998c1e0fbc1ed8215026e011c11e87090e1a1c3c5d9812512e60d142b2870b176a1bfc30b83ef07c60f6c07d81e713ee1ad42e1839110ea21dc39987290f9a221c18f86e3074a2432023c70f0e121c345d980470132002c08081ab14ce055c0ac80a117561ab46468cdf25ce4ad46a5836716c106ae38587090e1e2ed41f180470132002c080861707de03ec0f389f7072204944b981370e1a2ecc1a2856504421bfc1f683e907b606ac39487690fb221dc0b686b9006a09ec1938a9b014209a443441ab8e161c243878bb507c6011c04c800b0202185c1f780fb03ce27dc1c885c3024a25cc0818221010a1bfc3078781110e074c371818b0d7a16a45d740998e1e1c241f783ed07b601dc03c8913058a067c57f8a67016e237c04c80970932048c4878cba808f049448487090e1e25cc3bf89130016240448a80470e1a2ecc385861d0c2e0fbc1f683e907c60f6c35182750a42015c27b810509ea03b436a81e706ea2eac1928c0d035630aa023c6210c3a0fb41f482730882011a48bc13f175524561f483e30619240638787090c1e0fbc1f483db01fa2402489c70b0e121c3c5da86170c1e0f8c1ed807700f201ec97383770b5630bc5b086c9175d1dfe48487090e1e04944b9860f07de0fa41ed80af04321dfa487c70f0e120fb41ed80af055a0b1457f41fd8d7207f41e84909989e0fa41ed832518a64b8405049078e1e1c2431081fb0cc5240e3b5887b0ea1240610a877f94ce04ec19280a08403188430b84810a510496092877f0e1e1c243868bb3029608040a7814d0202299c4fb8bab01421ab44838c8c8eff049409b80850e1e1c241f783e307b6002c03b807900f624040cf89f714ce2424050815517561794481870b0e121c3c5da83910b86087c37f83e307b6074c3bf87850e661cbc3c4888f040e1b8c1d4890d8d7a242e1bb8b6092131c2c384870f176a0e442e1821f0dfe185c30783af1212074c3bf87850e661cbc3c4888f040e1b8c2f086bd0b562eba484c7090e1e241e1f183db120706241b88b60824b0fb41f483e307b604949a542018c2e0fbc1f1811b040204040f349018c2e0fbc1f18079013a14a40f34125824a002c100c3ef07d218740c0870b0e1a047c08e86a2824b0fbc1f4861d03020424384870f0c1e0f6c03b821914ce080409289f68403087403c80850e161c243878bb50e1a2ecc37f83e30b860e4441887810e521f6416e8adb04022a6c1a182d507a20ebc1d480a126822d82100c7090e1a1c3c5d98055009e2dcc46f82d70e1e1c243858bb50b86134c37f8561043e20f430385e517561f643a783910c3a0fa407580e7006a010c100897307a24cf419c8155014123fe310861711fa01ec24048fd8e1e1c24310861707de0fb41f1848308ae01fc0408455175e03d40f4819f1732237c4fb8a670172062c60648fb8c42185c3c08831010a122a3b7c8450edd23ce03f800a908718ac42148e79a02344424a8d3291b7055499e4869875e0f42418c39103a9203607f84fe846720341198ce5085633b23c8c70f0e121e4431388da8f231c3c384886916e51d4e090800a8e5b1cb43a947318e6220c2389c8950f1117262e488228a53042424c870f0e1a1c2c38486ff0c42187447986a305f6239c6788bbd195234c400f88fb1a0a10dc2128b6f16ee2dcc5bc85b90aba133431482390f221c4c3f8852905ba2b02294c2d9071e1b94443888b0e521cac41e88671046181c33a8513093a14a420448fb91ce23cc1d180ff09fe151447748e791ce126247bc16f0e2e0752479c49911ce147c1d148ef98c633641f483db065234f418c80a091db01e40cf481182e203ec0b0480d846610b440641238e1e1c2c384812310222ed2473c70b0e12239c31a863911d70b7456e48e78e1e1c2c3848bb505ba048a46dc62d153523461f683e904f9224e69e887999ee11ac68d48698c522a42092c70d0e16049c09286a2908701145e748118c722b72091c70f0e12048a406c4271a01011e387870d0e122ecc4b98a9b16e618b40238bce824718d431d8ada82431c34385812302421a8a3f6c3fd0c0a08e23abc7310ead1f461f687090e162e543878b8f07c60a9c56687cb8c6e154a24cc2dd0e121c345c9870b172a1c3c5c783ed07d22b3431b8d310c4e18a45b38a9704fa00d402985530e1e1c245c788db09aa1c2c5ca8acd0c6e2ef41c782d90dfe021405480eb00f601e43a784990e52221c37047c999aa1a2469a47bb8c420fbc1f680ad015601dc07b47b9865202823dbc62107de0fb402980f88f4f1a14371479b87f2))) (q (q (ReplayFast.packedGroup 6 0xd14086816f0e2e0742028c0510e1e1c2408f8baf0102015400585a3026e1c3c384861d07de0fa407e931b0302299c4b9813b029a028208fc055026e1c24387861d0c1e0fbc1ed811f0bba17842ed8b9914ce2eac10c81258966153a08fc70b0e121c3c5da811f16c21b24092411f823e0f8c1ed8372829b0fa41ed8328824b01440c384430e161c243878bb50722170c37f858910561ccc44286e2823f15ec38587090da903960c0897280a3015409b870f0e161c2430783ef07b608545338051175e062c07286d5191d039638587090e1e2ed41f183db0d7a1b24485405180aa04dc384870f008e188430e861707de0fa402889730302122c29440518e121c3c3868bb30aca01443858bb50722170c10f811d174604340e8878318e21cac34788230a250146384870f07b6183c02a813707de085453383e303e606245b080e51746047c4b9810d00a1047e387870901ca2e8c1ed860f00aa04dc1f7821514ce06245b081f30c3a0fa41f181810212014602886bd06ed0396384870f00aa04dc1f7861d07d204744b9818101ca115c29440e581ca002a08ec7090e1e0f6c3078055026e0fbc10a8a670c3a04f45d584f30a950396384870f07b6183c02a813707de0854533818916c207cc30e83e306ea1af42ce8107021201445d1811f12e604f42a58baa80a31c2c384870f176a0e442e1821f008e1c345d986ff0c420fbc1f6855d0dc6221c445888f0e521cac3978769107a208c3c286070a2a20c423987d108a62e6426484c711be2dcc07c87b700a200d454d8973068605ba04cc4f30a410156023870f0e120fb41f483e307b60a9c56d805501320a4c49f409980aa1c24387804707c60fb4153809880ab1c2438780550e52221c3858bb50722170c37f86e481c7188430b83ed07c60204070c2a3090e037e0918498819f01f429a4099852a2b6a02ac7090e1e087c023870d176618841f783ed0ed201544b98565068a05b401a80f911be010407140558e121c3c04c8b130c3a0fbc1f480550302047429488ff0015015643b80470e121c343878bb30dfe18841f783ed01be2eac2ac805511be03e418f8171009e2a6c1a18bfb18821adc0e2820480ab1c24386870f1766037c5d5855901322c4c41e878b0e162ed42e1821f008e1bfc09280cf079a0d0c19c8a9b014201540a8817114ce1794303820b01ca03845e040cf8e121c3c04c8b1301be2eac3ec821f0e161c243878bb507221bfc43b812507a220f4384870d0e1e2ecc2ac86ff019e002c0a686b4819f1c24386870f176615643858bb50b86087c02386ff019e299c2f284cf0c0d033e38787090c1e0fbc0a880a1074a0eb45b08aff019e06ca02ac3ef07d218740c280350e121c343878bb30ab220f43a7870b176a170c10f86ff00aa2dcc2698607042203a42f28baf015e299c0a5819f029f06d400541258e1e1c241f483e305b62a6c186817111a1037e384870f0fb21c2c5da8391043e011c3868bb30dfe18841f783ed02a6055453380a106720ebc1e880df02e203e446f82db01c7234454d40df8e121c3c04c8b130f16087c023870d1766188430e83ef07da0fa40c280df11be03d418f80af18822fec0e2820281bf011c387870905b60b5c54d893d15b502663ec878b0ed21c2c384870f176a0e4410f80470e1a2ecc37f862107de0fb419f809912e6049430085590aba15845d58ba316e6053c134815302aa299c05083af07a2082c05780f511be037c0714269808e18741f783e903020274294414f8c3a0fbc1f4814f023e060206fc70f0e1218741f483cf05b6037c54d820b00aa299c0a9933c81c71c24387870d176604942b08b730ab22eac3008769013225cc19f87d90f161c2c5da8391043e011c37f8bdf02a6055453380a1075e0f4410582db01c62a6c02a8bc0824b1c24387870d17661da404c8973067e21dc3a7821f0dfe18741f783e90d6a1ae40928109030a060401a814d001609a418f88df09ee13d407544f7808e133e26788fd0fa113d6023870f0e120fb41f182d7064b0a7456d431f809e01443c8426987de0fa4384870f0e1a2ecc3b4809912e61874092810903020cfc3858bb50dfe21dc35a87d90f160e4410f80470c420fb40e282051756054c0aa8a6701420ebc10183d1015e037c1344205907a1e2c38587090e1e2ed42e1821f008e1c345d986ff0c420fbc1f686ad0142054453385e50c0e081405780e104d303d446f414d8e121c34387814d17650496384870d0e1e2ecc19f86ff10ee1ad43b4809912e618741f783e9024a0604134814d829e05345d586ad014109a6005804711fa126416e8123188d0496385870d05f6011c3518529023e027647e800a81330cfc10f8565021605aa023c70b0e121c3c5da870d176602140928973044215941a2804716260c7c134831f0e121c3c04c8a67024a25cc110861707de0f8c04e81e7030e01e40be832500162d8444281a907521ccc5d787890bc2081a192c70b0e121c3c5da804716260e2c37f807902fa002c5b081a9175e16d436486e2863f1c24387809914ce04944b983e907b604dc27a409d8ea602742944097831615e2023c31f0e121c3c54d804707d20f8c129809706190b5611088f6812f0fa41ed832902121c24387809914ce1c345d9812512e60d142b282210e162ed437f83e307b604dc07d816b0016) (ReplayFast.packedGroup 6 0x8da3c0c0330f011fb6438885f0ca51f6603a930a8fa314bc3e6c0310f6d1d4e387870d0e161d4a3e5c101041a05923ddc0310a6e1eda3dcc5890e1e1c245a68649169d1ede20887a7800e1fcc44187148f231a2466d478f95c61b0c57e478b8dda194a3c4c20d01b11e1640488370f661d241444783910621723c0d30504951dfe5d286c3174d1dae6a5868919c51d5629184108ea72ec454c862d16e11b2636786c9009d1d2636686c7009d1cce35f8b5a8e6311ac63a472f80ea4cfa395caa90c8e2a92394cab309eb269c04488be833f0fb405783db0592110c30b860f07c60ddc2d584f5033e2b7c5a582b50af1067e22186170c1e16ac1f780af033e126c2bc8a37017e2b8227ac4430c2e183c2d583ef015e067c38587090ab20ad424d84f515ee2bd457986c301911c5e14a8ac68dff10941fc46e598020a5469d46b7980211bc69d467995661b3c5624677980e11bc6a0464da6460a1a2c4c64d0c96011a2bccc890b06351a2accc8906d2351a294c8cd11aa02fc45b45259a3e1a1468d44f7817202ec51044f58e1e1c2452c8a570c92287a267cb87170a18dc562447389321c3c3858b7b0c8e2b0c31b8b7c88af2ba45b5864916d110f60f780290877031400392d70e910f36328844d258e218a1d6c5f10df905e60bc81308747070428185f904310d5e21d861b08790c0e26b8302864b137c2e38624863f1c1c33b41eb844e07aa16bc5ff07961bf216ac5690bea13643124207840e161c398878e83ab088c04485c103a909a60039311032d081607f9332840301ec22e41b386ae09220d3c77507f5048e03d80a681f304342de82d481cb21b4050c8450ea9025e16f84d501cd013e385870911d61c2438581230d422c5407280a1012e0fbc30b83e301f2013c0f3815180f2069a07cc70b0e121c345db86210c3a0fb41f4827d08822a843c88150809f039414586210c2e03e4240807b014a1c2c38489f902461a8458a80970e1a2edc02381b316f2189c6528c41045a042c550804f12ed06ce38587090e1a2edc023805302462a843508629162a05461168ca481f30a2c38587090e1a2edc0238b950f7602b431c8d310c4e18a45bc80531541039604b870b0e120fbc30b83e301f206cc0f58add172a039404689f882470f8c04b83e90e161c3410240a1812e1c2c386861d0c2e0fa41f1809f8a42081204bc09701f214a4385870907de183c1ed809f0246002c07f80fb042a0282091c529013e06f204bc051012e01ec10041218c42185c240409780a20e1c08480850e161c2437f86170c1e0fbc1f183db0016048407f80fb042a048c56e89b50722087c2e181d50f0a1cbc44786e30d7a0dd42d4809682470f6c30783ef042a011c3858709074618dc050ca690e161c243868bb70c3a183c1f483db0a960ca45d680a10d5a0504634405182a2014429a8122842315140af40e581ca1262102c30d0d45048e07c81b30932048c47741d3911e06d642287848367188430b848a82a34ad40a8411d823a27d44ed81931329047608e8a3f03162d720a9cc890cd2320a0a8c15300aa05420a9c70b0e121b5a0a8c3e307da0a74023870b0e122d8c3e58abc829b12cc23140cb82064a6202ac05506d20d8c671405187da0f8c15180508193064c6474055991e0d94638405182a2015402840978e161c2456e8a1915ae025c55e405180fe014430b83e307de07a43848621090e126404e8123029a032c06489bf008e1c240708d3b0c96279a0a8c61707c60fbc02a81e90c420fb41ed80f501f2020c04e845708aa038416481510c2e0f8c1f781e9008e1c2c384815313f218dc4da415387de067c31083ed01ea011c385870902a618dc4718b03173a021c05d8bd682a7011c3848ad3155a286456b864b031632220a8c3ed07b60b2431083ef01ea1c245ff8c251a760ad446789bf010e2ab204ec499024602720a6cc8717fe0714623411fa65619e208ec18f0312298a07cc3ed07c60a8a071c369050d038638787090cb90156310861707de0fb41f180e3010201f407a805103d6015424c809d8e120fb41f18bff05460274458808d11950276044808b1369015630b80810c42121a028c6210c2e0532023c055008e1c24387805113ee149404e40558e121c3c1f780470c2e0f8c02889f70a5207aa028c0470e121c3c31083ef07da0fa41f183db00aa04dc07080f92696237c4b98051093202245e081690a522f6a072c12317fd0146310804700a2185c24140e180a2011c310861701c2121c3e840e1843e1c2c384870f176a170c1c8803501ca2e8c08e80e103a6011c1f683e3011a0c92070c7850e5e223c3c0872910ee1c24387803501ca2e8c07089730e162ed42e183910e1a2ecc2b283450dfe1e9c35a40e1823a014402a81370e161c243878bb50722170c10f80470dfe188430e861707de0fb41f483e3030204240e887850e5e223c07086e4823b014402a81370e1e1c2430e860f07de0fa41ed8187042a299c0c58baf023a25cc100818081cb014402a81370e161c243878bb50722170c3868bb30dfe187430b860f07de0fa41ed855d023e061c10a8a6703162ebc2d585a70d7a139c371888b0e56208c2898109021a039208fc7090e1a1c3c5d9870b176a014402a81370722170c02386210c3a185c1f783e9023e25cc0c0814d890614a208fc55d043e)) (q (ReplayFast.packedGroup 6 0x1c245544ac18dda34d2558cd1119fa10946744aad9a1633ec2128d388d971b14365804e95532a943958aac954b16243878709159e192456944578e1e1c2422b858915d6191c5764aa180ce0a1254fc02715092a6e21283f915331cd42064a9783ca07a41cd813095230b1c16482e304a52a3e1e38216951b15bc2b384149513305460b8624950f16840828500950b1e9c206489585522252541c64b05092a0624a844c94ff0aa43284a7d98ba316c1f84a7b870a1b8c35581ce94f311ac1fe844f14ef14142bd850094eb0c3c1294a73a61a0a1a538c1c5012a29be39f871894db21ec04a4a6b8206417a534c52314cf141427f4a638b4204142814a598052272252bc71d0ef206621ccc39905c20fc2526c2e10591292e5fc8bf707e1291e6408c7f07e12916986828489c313841be4a4388de11ac73e4a41800e1f949524a2d9e5e109c6b04a2586261ae250fd3270b0d28760f68148941b00bc1244a09884e365a503d05b084a414a502c4db083107360e686f2921f10b44874a01900a113a4ffc01d125223fa4fec295012527ee20f8523083525264a4880a93f3004c6ce49f78e4e21924acc959217927d61fe85050a01279e00980230e31276e154828893931c644ab8805109126fe3e2871c936b26d4009800f1f6926d66d0801d1ae5267e28084ff0a7625824ced2af046d244e36d86d7078a0eb2197c02312261e62195c32f07aa0caa4ccc01d1f652656154824a92ef029c170839d053d25d636f86eb0da925ce2f0820692d724a41fe451d81fe14742804849883e21224b3c57b12cb148c281496389b210dc2b7856909f525862c785970c4925761aa827492b7006c7e3495986c645d24abc92907f12556011800f0e39254e334863083b306e411381d90c4925463a587b2929f1d143f7494d883a106c246841f259611324a5c31d005e092a4a4c727050923ee12e88fa928f0ad4142464b889a192c32049418022220249ec4650c8124ee24681ed01b124e62bd8450926b0ab4015824a926700cc2074931a5ea0a12497c17100b924b695d844c9257007c0088db092531f940034927802a1c8a492c2930475248e156828492431b7c31e491f8856103a477c35d11dd2476187825704a5246e2168d90923300b424b92bf0899245e0a387630e390dbe010872286db0db41b783f090ef21dc48ac6ab0dc5244e0078722921f11ac00983f8921b0a4c47e490b8062103a484cd7f002640ca480c4db12012126424841892030bb41be48ff88d6142c95c48fd84ce23ee0088236912b0c3c12a48898a46123420e488784ae0942441c57b0db52206011872290f71d0c3d9487185860942435c25504a60aa412b886a90df0aa4142486b8e360a12373c6e70db521a6333866090c31e643d9823710ab0a14425c2570ce70aa4128428d8ce60a3432047bf85721efc3884849891a1132423c715253a103a41bc02d106d2116237844c908318ac3204837892e10421d1c1050745081e10e82068fff00c444340f98abe03e216bc70905ad1f8e04088688d731c1435c46b38e0a1aca0e8c21f03a11bc638086f08de71c0437946b58e0a1ad2370c7030dc103ae11180ea81cf088c073416f844205ba0b5c22102d505b6110816c8dc71c0c37146758e0e19d23c3c7e30f0d1f5642287fe8e4b1f54392477d8faa1df23b3c7d50ecd1d163ea87448e771f5439d47cf906e1f3a3bdc8370ef51d9641b87648ebb20dc3ae4743906e1d0a39cc8370e71203e435880e8f7f21ac3df469190f61a42414c87b1051208e43d88228ffb21ec3fe47d391121f4a415c89510551de643087788eb721843ad483f90e2215239fc8710e7d20f6441884a8e6f220c39b483b91022122348c86f0d21181e4238606907321043034835907e181a419c83d0c0d1f7e41d86068bd720e42f547dd906617aa3e7c8350bd50f463ef83d08e231f741e843478f9e0d1a003c711000d1c9639280068e2b1c540034209843a0822101c21d040503a611180e88417087410543038bde0c0a1d6c7090759025e1118096835b089c0d648f78b124c7207bc22b01ed079e11381e681eb08ac07a41e5844e07920f1c22703c507a611381e88433089410c4215844a085233fc70f0cfd19f6387867c8cf71c3c33d44d18e0e13420c2c229030905fe114817e830308a40c046fd8e121bf2109c2250425085e11282168df71c2437d46e98e161ba23edc26d07a21f6c3d5c87b0f5523be36f86da91db199c3f0c48d0cc111ee1e8860708f61f823ebc7d707a123ae1e887e30fc1238e25e841c91bf01dc07680a88763040410683b091ab000411b478980fa1e22165c2cb11aa47f4347927491ab1a2c34691e685971a1c344868523d10b1e16383d7059510f6035843c8f7b22543de48d1a53a1e4a0d9c0330365233e01692c0919b30ac29b8c088e3b1c7400348cb8ebe103245fc01f07f51d2e41b874a916300b403587b6910f14dc208487584c20922434c59f08c5217e38587090b3a1b5242ec01f07f920c6208929d0f5d1e463c88d428eff1adc3fa44578e1e1c2422b46c98e161c243bf86c916aa1b045a947ed8fda1fd235bc87110bd15e631a849881bf346c68a86ed01bd133e30b860f0b561c3c3858d3b1a2e15e435b84ce904301cc2c184508eff1c2c384877f16a120261258721800e1c843d247f3802e) (q (ReplayFast.packedGroup 6 0x1dc22080ed05ba02a209fc791161a188404e8617090204fc023870f0e1a2e2c14186a5195d0a0e310809d0c2e120438783ed07c60a7c1498ac68467007c1fc420786861fa441f86410d7e1a941c7822d16221a845bf85bb0aba1b8c35786b482a70c4c41a413f8c8e15e2092c09d256d03de586809d0f221c3c38587090c4218741f683e3053e03dc36a86d70af60d740928589027e0a4c14187b3258e054c24a92d108d6339209fcca1092a3272092c3e307da0a7c04e86210c1e12fc586870f0e16185c0928ad1172e18e42408b7c824b0f8c1f6829f013a188430784bf161a1e4430b813f07c60fb414f809d0c42183c25f8b0d0f221c3c30b8acf0c6a049207bc09d01ee14920a9c43711ce2ac43348abe81ef0f8c1f6829f161a1e44387870b01ee12541e08c9d0526054c027864715b1054e04e8b0d0f2208cc47340f787c60fb414f809d0c42183c25f8b0d0f22185c07b8aa511ee04fe31d8125890211ca07bc3e307da0a7c04e86210c1e12fc586870f0e1603dc5858ad1159e18d44a440f78d961d2498b40f580ea1932061c06d0185038617d81d701fa04ca064c83f0c810276582809d10be0cc204ec0e1013a1874307812501ea0324334809d040e03dc09f8649190619a46768c5d194a340403892a1003e00c4986413f90be032410383db07c60ddc38483ed009e18dc14f8abc81ef081c42f83db07c60ddc07a864501c21c2c38483ed09660b2407b82b515ce2b9435f876a8193054c070885f07c60f6c09f83770192114c1f7813f040d0fbe387870b07da0f8c5af8b470c760a7c55c40c990be0f6c1f1813f06ee011c387870b0c2e03241f780ff00aa079c5af8b5713aa1b040c58c8e8193217c1ed83e3027e0ddc02380f50c8a038438783ed09660b2407b82b50f1e2b8c0648afa87df140c04e861d0c1e153a0a9c09d0c1e0f6c1f7843902a61154070809d10be187430781250e1e1c2c53283e307b60ddc64786c31471054e1f780f50c8a054c09fc0e1013a187430781258b3e041409f81250a0510e604e860f07b610e422ac2190622085221cc047009e18dc38483ed07c60a7c50c43ef813a217c384860f07c60f6c0c3821506ee0fbc02a8a3e87df217c1ed83e3030e0ddc04e860f042a03d438783ef00aa28e21f7c3db07c6061c1bb860f042a1c2c3348d3906d21afc51e43a38e96031209fc13f02f908ce3348afe81ef30946178c2b0dda011c3348c2081eb03d4070823308b203dc0be83ed07c60a7c30b83e30156079c158c0ff00150a8e14f80ac81eb0384119857b01ee05f4246809d10be0f8c1ed82b1015e0ddc1d184b1120e0aa402a83ed07c60a8c31080af01ea185c0f4845507de321c21c8be288ab0fb41f182a318c62f7c21cc2950e510fbe035802926010e8e1f683e305460f6c1bb860f042a319464486e503de156450742b181ee05f4070809d10be187430783ed07c60f6c1bb82a3056212dc2588c0d183630946178bd70a9e0da44668295156908ce07b817d01c2027442f861d0c1e0f8c1ed8461001201fc2818377046612c42a742338c1e0f6c10a8c651912309c0f7843882fb02042cf846081ef038404e861d0c1e114c07b81050a06049409fc0e108a6041422a809d07de183c1ed8219074605f40dc412b92a2031207bc85f07b60f8c3f18377013a183c10a80e108aa114c23286210c3a185c1f683e90a9e140c07f832900aa06040f3848b12c60a7c05280f7145204fc0958233155a03b436488cd183528a663284b7181103de30e860f0a9e0f6c10a862107da0fa41f180af01ee017412b8a2918c629f462c8c57189a1094149879a94530f6c1f18377027e04ac0f78aad18f2323429b86c8827f28d4514813f12091f8e04e860f07b60854070845310be0f8c57584b318ca322461381ef06ea10e66a3870b0e12156451b8a3d0d8228fa070c85f07c60f6c3f1837501c21f8c103c85f00a9038604e860f07b61f8c10a80e10e1e1c24310861d0c2e0fb455d84c1059201fc069846308be122c076800b09f2107421c8233040e2cfa55dc0e110be0ac23dcc4f9083907ee149801f14e5027642f83ed07c60f6c081809d01c21f8c1bb81fb00aa23cc16484c10d761b92260c7b91599081e59b8647168507ee08186bb10be0f6c04e87e307c60ddc070870f0e16188430b83ed09160a8c22f807f05922aa402a8d3b15722aec31a8ab2813b040c09b885f09ce1c3c38586210c2e183c1f683e307b62c742a283730016020403f807b08aa116402a81fb042e03d426081e9013a154c5598abb134e2adc50785bf0bbe1b040c583b7040d2c76081850308b2002a58bc29f01492c5624b802d26121442589c523081d2c3e1f683e3053e2a92582cb051a56333a582c68716092c3669e868919b11bc635286f096170fb41f483e307b635041498cb0922b245441945538aa60a4c14a8be6960b1a3c66f4b039a3e11ac67d47318e6231f257fc6bf008d2bde385870915ed2bf612f824695ef1b5436b857b06ba4c5a57ac3f90fca1eb23cdc01f0f35252603a894908992bce0f780c495db1a041fc4aeb8e1e1c24258865c95d3097c5064add856e00ac1234adb80d61c8a3d8c7b1050d1e3e387870b0f1d2b5e96687b295a701d42264acd95be1c3c3848ae70c8e2b8a562c01f13692b065608d3895871c841244aa98e1e) (ReplayFast.packedGroup 6 0xe8e1d188628e631cc479b472b8e561d4c24d84a1238d1d4e8ed8497239d0f2e1e585ff042d1d2e86690cf0cd2432a3a4c4df26b6122a398c6691e711cae79d8f31092a3cca387c5f10da61bea386c65d0cca1c2e172837c8e13106420e83258bda0c92376c6690c811b9623683f88daf17e454741eb8baa07aa365c74510b11b263be880a8d5f037402546ad89c619fa354c2c304a9130e8e584272379122626b84c2890b122430a84848cf3109c1fc467786aa0572026c1690099197e2ce85028cb314ac3b043258ad20c92326c7e9100a1442323c3c302b617e410c463b80da1c92316c257083e017a312c373036d18863f887e50465136e26d865905ca19fa30ec4250c62103430bc7f91099183e271867a8b8f17e41094589829210443b387fa8af3159c2b5c5f507e1158632f8665120209422aec59d08c115662358ad28aa71e7c94e803312661ab412441a7803e069a292c3151585133e03b80ed11be029c260c39d03cd0b6631b82d8893315ac0c14333874a0ccc0e742d985b219d21b3c5f706cd121e06b80d50bf2056c1e1807d04290d9e1e286fa860b250c355830506ce1b8a239c29513fa21ec55044578b3a1184004850088ab171c2e68500873300a43a38971018a22240a44045808a0e620ecc04503b11126022899e887301144b0436d808a0db2192c04506490b5602282d487e30114312437b808a0fc21bcc37907a60dea217c17702490fbe296840887db4bec96743e9805a10321f1c57b07b7123423143c188ca0e56246845e809f013c530437783162762198c48d08190b764f08a5303122d12141c1050b4206e2103cab313520624509405180a226a20cfc97b142e063c507413f817202dc4a4412581da0162090c635136103de1b48288813f0a4c11b409d8a6e0c740d9404f96b606244f94045808a0492023c1e70159011603a87090e1e011432e848d0cbe0aa457b804712922b4c3c28b0a808f1c2438780450cba123432f82a915ee027404f80470e1e1c24022865f05521974246809d01be03dc027873081ef1c2438780450cba123432f82a901be011c643804f870e1c34385861d0c2e0fa41f1804e81bf160c1b487d8813f2c0c6a040478e121c3c022865d091a197c1548af7008d01460c58a12808f011c04e86210c2e121c06f809f00a1037e1f183ed054e1c2c2a98aca813f02743108617090e1afc24c409b90a22002028c70f0e12011432f82a90cba12346a08c07052a2522023c3ed07d20f8c1ed804708de0e54235804799e211b45ff404587c60fb414f8047008a0fa413e80530242107c12b809d0e1a1c2c30e861701be014404d855301ee0c4403e800b01fa027a028c70b0e120f8c1ed92f900a1037e68b8d3b195633cc02ac29308d61e6a028c60f013a0f6c1f18377008a011c1f483ed04fa0a7c090841f04ae188402888df09860b2402a84c11a2e067c61340518c2e183c2d583db07c60ddc1f6829f07d2154c02884cf01be04fc67d86770f3632c209fc6ed112619e206fc0df1a3d013e0a8809e808f0b7404e80471a2a345c310861719420a4c07b8481013a011c68a8d17008a0fb41f48d1104fa19a446f813f009e2fd207bc6210c1e0fb41ed84c305922aa2027c09d1a2a11dc6744047813a011438786210c2e0fb41f4848104fa09d416e80471a7632a46788075003e013c2a98bff10d611b4945849915461924563404f9a6234ec310860f07da0f6c46f804f09860b2422b4047808e32ac07b8cf2808f081c3348046840f329467680f7803e03da023c04507da0fa4310809d0c2e120416e827d0e1e183c1f183db008e04fc235846f19360e5414988df09860b24587872a81ef188404e8617090211ac386870b01ee1a8c17d87910932011412b870904721e643ca92c7107e081c3348647089215ec36586d51a71081e09f828b0c8103de02282570a0a03dc655801f05261dd495240f785ba14142358621013a185c24080f7027f01141f683e904fa027438786210c1e0f6c563855311be130c16484730b122bba07bc621013a185c240846b093219a43238ca5003e4a943f4880515a5013e310860f084a10b46828bd10832237c2614045961a0a0c02287910cd204942358cec808b1e44103804f05062c34334813f01ee1c34385804502422df45c8841317061aa469a4121813a0482022c207009e1e441418649027e0274386870b0c42183c0228b9b153a2c045ba84c3019a016c42188e0808b081c04e870b0c42185c022848116c901163c88b0d050619a4103804f0c9219ac09f80f707fe02742b080450faa21f404e870b0c42185c2408a9506861ae2022c70b0c42185c307842f09022df45788a950986033402288d88507188404e870b0e1e081c09f8b970e1a2ec40278b0d0c2e12045c688790d522ea4141928708d61d4c6764207961a1e4410386690f91081e10387090e161b542bd81250c42027430b8481027e2c34198846b10f21a246604331808e1c3c3868b8b1526112440087e50d4a34d467b8caf0c5a08ca103c0470c42027430b8481161a1e44387870d15821afc67d8b031966007c5c58a93040e18b41fc4283813a332a09fc791013a1c3c38586210c2e12041418499027e191c5c642838c42027430b84810f22049424d848d01ee2c3430e860f07da0fa41f183db08d611bc54483950832))))) (q (q (q (ReplayFast.packedGroup 6 0x273a021c22b044e22a426a82df0e0e187c10d862303ba1f7c303886d102a1d5c18f84a501d2189c1ff8035087e272a020c22b044e00dc0c588a911f208941e783b703ea07c41d983af023a26dc4e280431052275448284d50aa2010416e899a806f00dc31183eb021608a401b895f10522d642b28345026a089c4e9822b11a6089451b821b07c20fac16f84d502b2025c1c6829f156d0566114895f0456234c1128a3703ea07c41d983af0aa22b8458d803500821e14545409782b2135416f847b07a2071c0e580a10ede025c0f7816a82b30b7c0fc81f703e60f44050876f0e6504d601b862307d61c1c085c37d16ad00de11286cf026a062401b8565021500de1128135031208ac45c83830d9e013c11380371416010416d834102b204740c68a5d09aa20a452f8629036a03ac5128750836b089411383e107d6021404382a7033d063611582251172086c31183eb0cfe19540218a5501ae288426484f7074e2ee436041598d9e0d041158225031222e416d80410706086c31183eb0e020eac19688eb07a2071444e80a101d6180c26a86f314ba191433f4037844a04d40c486cf006e0d14085c82914bd00de09a8189044a00dc1d383a514420b7451540438c460fac32b867e806f04d40c4822b044a22e401b82df03f900de09a8189044a042c51386cf045622e410d8381070605640ab83d10142010c0da88eb104e22440c686950d3e296c2de80368217086c09a818907020e0c0ac81570d9e042c0e6816e806f04340b781d50a2a00dc01d89568d2b04d41c18189009e089438886e314c1010e02184d30d2705bc0e280ea8703089438381fd8d8629720e6c135044a0624367822b1172010c52480350c3e188c22041358d9e0f9c11582250436089c1f58229131a22bc1d481cd13e607f434a8693138604d44f4837f067a043c2af8bbb065a268436189ef05be05640ab896d02dd0cb602082db119a05ba0fec227044a26341d486cf0c460fac4f8837d13de07f41968381135e17961f083eb053d0cb6113822b115e135416f8565068a1c1410d88eb0fae0f4443f87130f7a028435c877d0c4e18a44ee832d044e08ac4578225131a187c31185e70bca07dc4f289ed01d2104c01a843e865b18441ec86fd0c8a089c4d0822b115e0b7c112898d07ce1a9c4e382dd137a1e4405b82b9026e08f419642dd87ce0fac94441fd844e08ac45783eb0c461b3c4f8834506fa27bc16f8705044a26341d4804f043604742f4835f11d6227437841cd844a089c4c683a90d9e0e1441489f10dbe0d142b281cd0db21c0c113822b115e184410d862307d60f641be89ef05be135447581fd265a191437e41fd91221b7c36c804f0dc2089c1f5862306fa27bc31389dd044a18d416e861f0c22188c30c83d90dfa1204245843700f612c423141cd8e06089c11588af044a263402786110436188c1f583d91a7e1bec08e85e903fa0df44f782df0cd207320fec2270e0608ac457821b113227bc16f81fc91330894113898d0bd2188c1f5867f0c8a1bcc51288989053187c1f38182809f18441ec86bd0df6013a29cc835105214e2488c22b044a22d416f8a38920b08941138a3b0316275a1bbc225044e0dda47cc225044e08a4478818b12091cce04b81c502d51c460c485c314c11b3e1128227045224440c488f88d87188c1f5837c809f0894113804f02391b06074872d0e21013e30c83e10d7a1ba402786c10e65013e11282270d9e1b0c02746c1844a089c360837786ee28f2560c7fb08192afe004859d0aba13ec2e6876b07e12af600e811107f92aee1f583e1044e08ac58b4ab5852208da491c06d12452ac6110821d0206312c64983150285295e10f821d14ad2ab610f822300ce023a554c57303092a9615a8650953b172c0f4415b82b617e410a4a9580d61c92549c0710e492a26019872494fb106c26c841c94cb4bdc1434a5382560a22520c46109ae118a51fc075148128a641e87928cf3004c33c4a19901611422bcc50b1195115626b84550a0615e42804a1785224b8c11d875b0f2d20660028818941f1a1c67a4819882220642784a058d1e31b24f0c68f198526c6115822900b1240648086870d1e33724cfc6871851258e115822501a5254611582250966034a4a1d313046d241e213825d0f352406480822b044a089c030806d120e01c403389511286029a4b0c6c70c8525461f383e107d60f64525859f17c1250e22980d2920f240460f859f00e2302a480c061044a240c11380751a1a0a0c4804211844a08a40818210920701d40388c7a920334743468cc691ef30143468bea91cf01d40338bf291c30f9c1f083eb07b2292c2858bec91b3007c57648cd82ae0562449c3910dc522261ac800690f70f841ec837290f3042c17c485f8a0a0bec09a40998c3e186404c405f84e2017c421c34d04a51f8e6e78def084a37721a4c34f0692094a152cecb03de3e62150c2a107be0a923ecc02d092e1eda3eac4a125c91f2616f84d5063d15461a2856502da240c074454d8aa2182c2a64791816e0ecc105478f88ce11a441a478586960b8c126827a8efb0d1435a4775a6760ef410b85430be6140a3b5c56f0ace106a2d6c5ad0b5617bc2a0841c8ecf11ac1e642bf80ee0afc06883c304a91ab603f84b308bd136e3568a050cfd0b9617284db0d5a10623a9c4b708bd) (ReplayFast.packedGroup 6 0x19023ebc85d102e13c23eac6690c9e1bac3ea404d8062006c215826700991f5623086d508ca24823e0c07121c11e4603890dc8f0b14bc01884108efb0abc522476f8a5e00c41b3476d8516036c054476995261fba399c8590c810d9e00f80090f6e104440c87f10af61f941b347118d0e45120cac195004624a2379c46108ca0ff43f387e90f0620fc379470f88c6118424684b708ca44d433486f38c9e25d431e46f181da4b5406986e9878e0852370ca010fd11a56334842512a61874426848d0bb21a5422f46cf8a161094361c01d07f61b0639a86988d4b3d143438f4c8d3f109496e87e510764b3c0c6869d8c7218c2349c48d0d251a66297890a8d2b11940c6469388c615ec27840a383ce028c2e5809683034d340c0857700b519fe2b385208cef029405485d503cd19d62a2841a8ccb097c12e8d68894f01ec1a283f1094e117a32dc46b1391195e25783448cab0a4c03892ac86a30d442b6933c8c6f089c11580a48c6b00c439146338476190c314c83f0f290dde01883768c07109c4ab434588fa0d12027c427009d130603d847d08be137405384c10151151e27c84631482151a2f0c43300b10ee61dc85e08c030f4c1ef83dd065209f412945f586e24d042f0c3bb04a9069629d876b09fd05ce0b8817302aa094c0d282548ad7118c520856a8bbf0c8433b82528bbb0b0412a83c50cc916de13882528b6b2c24511813d128916262f982128aff0d340c04565838602aa2a9c4dd0989151e2fa84c48a7b1604227452589621456231870908bd13de1578afc89530da494844a58b8a1734230447380e61c9221fc10301fe3b1a20ac42512650f3e03d84a908fa117a1c6c53d09fd0e2e2ce855d08aa118a1c0c5c507e10df62c0807325b50dde039884686cf1184232885c868b11fc1f843418b5200da199c2931ecd0cb61928462860b15b420a42e1907e1fa216ec46508c1088e0e1828b015508861c283048217088408540eb844603aa16dc015142d0b6603787d8854f01b45294279805e149213bc0310b11086e033847283b301e40ec41fd86fe0cca0fcc06713f907d6037891880830b7c02041f3802e2ad20f8c02d0fa907762e1889283ab09e41f28276839b0a5455041c78066091a0adc3c302b506d603f895083570efc387419f8aa618ca0cac013085a0fea0c8c35503010636212823283170fec11985b908f1010626a80e701ca01020c4c6b70f41056617082c4826b0b4c18f411f85361da208ec75701d1042e2b28345035503ae16f84d5023d025e03d8460809f009c2074043896e118a020c2df0ce900ee9868aa0806f089411381bb006e322c3448c6c806f010c3228041044e00dc01d8193045608940c788a30d86263c26a87070436013c04b87c910da04740ee4097806e00ec0c9818f0086010411382250d86263c0ca804f044e08ac11288a309aa0b7c383822911ca187c1f3818313220d1431489790216025c075811d8b6a16c44c9869b131103ae0278645044e08ac11288a309aa0b7c383822911ca086c41a883902ae1cb437a816f01d203ac33a801500521c6439f811d13261a7434d897f021e262208ec2d90c6a0252085c3e707d625b204bc22704560894451822911ca086c311861902da1db40ab872d106a03ac2d9808509162612027c227044a08a404b88e48087010411380370076064c1158225031e228c361898f09aa1c1c11488e5009e086c02189930b6a0e14371888f03ba025e2b288291321010e30c83e10dd2042c36e4041806e089c112861107b2177c08e86fd044e00dc01d818f03260894020838506fe264c34e897e808300ec01b8193031e089411385df023a17744c3865b12fa0e9c322822911ca176c4c5882913220d14300822b11461b0c4c784d505be1c1c0ca804f0c3e086c311932d07a2189c050876f1306104c21f8135006a0d9c68480eb02de09542048015197a2a243fd403b8456089431183eb007622d40218225007600dc47c8227130220a44828565008216dc10d8097023a177c0ee887d0d4a1df204bc61107b21bf431183eb06fa089401d8645008200dc47c8829120a159411389810b6e086c04b860703ba21b41a2822b116a0f9c1f58a3912220c7c3148a0312da16bc3ab8692812f00dc4148905044a089c01d804f07c218641f585db0afe177451a8a33012e28e40858159026a1ba469f83770c6e0a7c0cf4159844a104c2588a2f0c4e343a09ac61f0c22151c2a781030db61a6c28040978c460fac32a867e8083089401d862307d61c1c020404389aa01061be8a3880770f8430c803b00821b7437440418082089c01b818b0d86275401d804f0db234fc6a286691a6d01061158227006e062c45486c313aa1354112803b023a1c0402085e111f2013c10d83e10c321914379889b0dba1ba41bb85b503ba159448288970d56226c10d82270b6a1b8c0ee838b0abe270434c89ce8077089c01b818b0c460fac01d837d13a900ee02080370c3e0f9c021810b0076060c482403b8c8a08ac113818b115226dc05b84d505be1c1c0c885e111f2086c2b2809703ba1f7c30387c110da1c4c3ab82b9063e1e440748629027604e4506803b0e41042e30883d90df9010e01b861107b21bf41158227031622a42f088f90c8a196c4e680b9012e010c4148904808715940214097844e16d42d889d90d36)) (q (ReplayFast.packedGroup 6 0x141c284833702de16bc2058199033a03e61c180f8881714bc0f7806b1926325c01680090af615f42318607091a19c420580c50c3a08fc884440b805a102c3fa87f70a561d8c0628895029115d600484630aea19ac1c3902c8cd73dfc2d18f968aeb03ec0808fac82f7433c080905e82ef03344bc898912fa05dc347800908c61194092817b0aa31a1c8fa445384be4bba0bdc2330fd220fc343817b23f10e3e11987e9107e1f9c41e850b0a120e3c82d83ef81f63f6a1c7c66912a618bc31e864104ca1ad41c7887682f71a1c3ec91ee8297411407d8fc4824b002420f8427084a370c07692d5024a034c46983c70be6052c10a417792fa1194004848d08a605dc44d82330fce1fa494e8783107e1034013868f0d16371c6e18dc50faa372a0bbc97d091a11940bd82330fce1fa494e8783107e1a6420483ef0d1e1a2c27784eb23ea03b401a8453096a123423e867b00122aec1a291f912fe10bc0bb856f0aea25bc5cf88dd174219b4335855092ff416c3ea906282f712d4246841f024a26c41a2842f02f61a3c2128a070ede3f6a4bec4e708ca039c44d82330fde4bec34786871b9247d448691ee92433f7407d905c9137109c212868f1b85188601384270c4210323b6ca990cf11c2e21384251b5119ce08090308c2f05ec12b80568b531a3c89040e781da11f423f8009096e118c4b192d51136234c38582c3057a0d1441485a90cba10bc0bb86d10ade15d402b86a3069e09d2066c9790012117c24684b701ce03bc339898b0c2e040c07f855d0146036c066883b0eda10ac8de868d244520ee6dd868d1bb1185e6e792152432185c90b4673801244bc88c855d02371a3489c40ef8012117c25b848d0236262c339810301fe157405180db019a03bc44c883b084e1db241dc00908be123434a84251076103401980311b0122661288255069609f241dc425003e1fc496e883b1132248434f823905fe35f2490c25704be09443468db89133371c6e2895304ae097c1288dae8d2b370c3468dfa8ce7007c004845f096e123404b8673004e109c4be840d0fe20d6496e869504ce248234ac68d24d6168c44c46738012117c25b848d1be237cc3f18def0ce600cc4488db301f6028c06680ef04a20954190827c8ce7002420686950fea095c12f86b70ce636ca08dc00908be12dc246811b12fe03fc2ae80a3158a036c066898d004e109c20687f106b2012c12b8251131e264e34489918d1a45aa4c7d12104c244224c6cd9f0d1a36b24bfd1591b4e45548ab8027084e19a4206861d0fea095c13086b7222219ce33981ae8237002422f84b7091a03b405380a3023603fc07d805722b245548ab903904ae19a4018861c8edb0044013840d0fe20d6496e804b00921db412b826704a23f340b4904e92fb009c8f291e312fe4782409c0311b0519be53591e481cf039c266461784ce009c2158616899b1a3c0c5c6872385039e4bc800908be12dc2468097088602144c5898d003e1a3c343868b131e47cc6e291eb12fa009c1338893081a18743f884cd0cde0d643f2818b0096204c3ab80e6931f007c004845f091a025c6e48027084e10343f887fb131e47c42d18a932195263e133869e931b1a3c3458d9f2252009c21380130b4610348508a930ff5262e00480ed11be029c051811b03b6015c173829e93131a3c4c1c687224d25fe21582670c2f103430b89528edb002412e88fb0eda012a4bec4271b8922d601388b492f30cc44bbcf3112eb1a247ac496d80b2257e02b895d883e095c3cd462b8c8218ac967492180961db447e46298c521902198c1a9066203fc4824331924206a419889519e5e25163448f4c86631194198895112ba2514344800912be118c246889300623dac0818ef492bf16747b5495d9e6e1a247b94951803e11944a8818d0fde4bec488868d1dbe3de4492c2ff1249254679b868d1ee90cc60048f171d963c3c78c8103003a1a342128ee31e420fe4018859d0fce118c94e8330926724cc231494580123cd4081859d1dca118c0188933891a224a472c00901e2239408d80a6924306a400489050aba246648886890d1a3df2488cf3f0d0a3cf2482cf3511f31a247b541a98d0e1a3c79e40a3801206a405480a7073a028a475c68b0d1e3cfa472c0f109b201623b7c50b0edd234e00484530362034a0d4c009012e06a4053482988a6206239cc0ed0012025c41484ce8dc311ac37088fe8d3b3ff46f2907d24a2482c92982670856013439b87390f261f9c42688fd0d3a08ca466c6871bad05fe2b6817e91731bc4306860b086e22be07688ae916b109c20644bf801203b425f80d10bfa08541e983d7053e19da25fc0ed1152135c2408613097e10dc16182bd024a257402d48af824a06460c8805a915303b4004897711bd12fe3048615097d06060c08056913b01c44ab489b801217cc2f880d90e161972301c0710c05206600488189133007c44c8425081a1fc43fd92dd152643dc4868d94913343d46f78a93084e2b02064c0c90fd1225e1b4807114e5224e2128a990319224601380311b0d223e01880711112013243fd21d0d0a486a0c4c65103122bf243ec25f04ce36ca436d26b0d0a49a2414c5cb014d206607686f10be6034a40bc023255e243216ac2d502491bce33486f28efb00bc3be48158022006c6bb46f180121bc23ecc6690526) (q (ReplayFast.packedGroup 6 0x20fc3ff87ef25f6227434487d924dd2276936866b2011224654990f68fff47943ec91e28edb040407e83ff01f21a540778465031a1fbc97d876d00623e34335908a8edb0ffc07c869501de11940048893091a118c2d182ca8d2b26dc198462180360bfc11c44c1a1920cbe34490fa83f703e41ff80090d2a130407f8abb03f625e406682d5065e37447f491bd21b2487c008860385fe11fe149807106c62992197c00915760b542328103003e0cbc4098dc30c06432a197c00915760b5407f81030d121a34310859d065e425a16ac47f020600244148463096a0b52310c3ff015e0334232800908c612343108df885ab0d1428b84fb0ada0b523b4c02d00120ffc2a3810308c6118427d848d08ca14141fe896b0fce01ac87f929d0ffe40a2339c4270ed9130607c867286070c0c26288e509811a5607c81050ce74784092c68924d1039e07c83ff001219cc4bc80cd096e119423181250d2a1da4073810301fe167440c89b50236446440990a1084a227208dc8910dfe046a448c7ef0d1a42cc39d904281cf03e425b800908ca118c34a90a9225e039c03884251b4e009c00989568ed303e41ff867312f212dc0048463024a04142d189c68d2b45548988105020603fc855903b103201c401889b503631c2c4ab412580120ffc3398979096e118c09281b10d2a040c40c876910261f0486191bf10ff414c6dd883b80e2205e00888168f83002400f892525f62a4c3e04813804e204a3e0d0cd121a36323b4c3ff0ce625e40d884b70012118c34a810310320d5c2ce837909f203fc09280cd08ca1a343b48ff1107648a43e090710036205a3b4c01f084a06343f792fb0ed20d8c5498b3b080e2cda3b4d105121a366a34ac1b1024a0ffc3398979019a119407c80e70ed21a2486491bb0d2a3702436c02712ad1da690d8df521f61a5600f818d004e1da20d8c12500120ffc3398979096e118c06680f9020a03f408085a30362039c44880d905520b0c34a892510fd1cee0188a928d2b224439d930715fa41347e5804d1b65049600483ff0ce625e425b8463019a03e409286890d1a21b493481030b3a206484b80ff065f4404038901313de0cbc34a486d820a168c436412588ca47848de81050206007c09290cb20b601c401889568ce703e433989cd12fa447c88c810501fe109485089cf1f6525f607c86890d1a25fc89b897d138b03fc8ad497d81f210944e989d5005a00244be90b300da15744d7c46512ad25fe0168009020a03f47dc912f22ba007403684250b460b744ab467381f226bc0fd867301fe26dc4e2467381f226bc0fd8673136e3f4c86191bf00da0a4c00d86c10f321ecc11b8285050e248c12b8959855209449a146738d1226dc4e089b7005a256403586c10f321ecc3e3867305fe4ab411c825704be0d8c14982f914ea461a339c6731fd525667cf897f21b507ee016895901fe485487a91e124ca0d8c03681fa92b300b44f489ed23d6432c7ed91bd00d6006c14987230f321ecc9678285050e248c12b82a904a225624f6c68d13da3fa486c921f00360bfc03589f386c627c61498a6493db00b4004801f13da01ac360879913de25be2ae859d12dd27be809866b24f527b687e897f1f4d277614989dc935f00b4004810501fa27a44f689af237527b607e8105005a26dc7f3898d242d27a680291e1131a49924f2c2930036277617f92ac93b3447c4ebc68922b5275600e8fc093a73ee485489cf803a25f24e6d12113971a248b049c7a23e1a348ae49c5a376270e344921a9383006c7f749bd84ae036c02d49b7805a00244d7c01f0c7624924d0c2930f321ecc4cdc855259d263e3d98286931b006c4bfc2ff00da0a4c956497d805a0024035816f072b255c3fd8465072a10324b7c46508c625ac24685050f6e24ce29184fa924b10943fd87ef081a0f040c649138a2e13ea46ec4651265234e3d98922916312843db489b821e051243bc52b01891fde14989228f0b00b4250863b10ca2a923b7c6df122503e6343868f01f2470a360c02d15b519b68708363238919ae00d89248b530c54574457984aa0d2c128436785d622620bbc027152505be0168a9481f30ffc0bb800902de117c07c848d005a00742bc842506ce16a22d7d29d0f0903e61b380f90d1e0fbe7d980fb206103e61b3800902de117c24680970af60ffc0bb852f005a02143c287f50fee1a3c3bb876310363ecc2788387214201ac0f7866d04ee05140ce819900260cdc07c4367801205bc22f83ef07fe05dc246802d003e15e4212850b06ce14b434791ee87df19ac00f800902de117c24683ff02ee00b42d7806b0e2a4a7420684250d1e0fbc50345af8cd61b041c380fb0b5d1b06335868f1f0a04047ce4673852619c61b182868cd705bc004845f091a1dbc1ff817702de002422f848d003e19ac336c52f116119ae09b816f012e139c34786870d16181c1c390d08c0f041c2d18fe287c714bc1f145af8d1e407a2bec6c104650f8e004836707c61f5a0b7c16f0d1e10942bac68723dd05be23283ff02ee00b40b7801d00da255a205c673214105be347846507fe05dc016816f003e08cc4ab87e70d0e1a2c035929d0d321034246857482df11941ff8177005a021489091231f660e1c07d90a1206201ac0f7852f0d32255c3f887f50fee004c3f2852b0eee1d8c1fb81450292) (ReplayFast.packedGroup 6 0x7c4c580ff020a00c404b80090d2a10941ca868d111d1a5638787990d291c3e09b863500e21c3a4c5c031071e025c4c58e93139f005c03389cd852226f631a89b7a55a26663d9898f85ea0a1a4c5c031071e002400f847d00ce18d439287e38f3224943f1447d803e0e3c04b80091d6611f42128799072a3ad43358e4f01fa389a4bfd059020243224bec97d01fa03ec813497d9f1a04047d249799d06040c71a4943928638e407d8e269287040c07f8e18926746f400b83ff0012430c7e98065038a46fc38c800705321cfc96e823711fa025404782571b76119406d8932927b0e3c8dd493388be016c02b84d90aee10da2fec5fd04291d56246875491cb006c71048dd8b52097c448c79d25ba18823f1c01f000e1f9438c873f07fe499423b829912ae19e404987f3083e26f43f144118aba1674232846307fa123428289330821223e72c855d0b3a2374728487f803e001c3f287190e7e11dc14c89570cf2024c3f9841f137a35d241ecfd901fa432241dce47020a3a0a409c06514e1052e142884b02950e3e1c784cc8ff3097c0f94791802e00547da46938d0e3a6a303c25f07c7250c57e438f8d1e025c1c780fb07c638d4084905b140e0fbc490829908ee1e6c0c6825704be1fa40a5929b04a20aa40e643e38d1e0e3c07e8031012e1e447428e5d1c8e109400f8394871f1a4c00c806707c61a3c1c785070c0e10941fd87e90fde1cfc94d92fb15121fe4414840b2246071414a881290530064033829103e62a8412b82a904a242d48bb81c5102711dc04a47f9830e0404205905d208a07cc42581cc8c0f1a3c2ba45078d0e3f821c7c69307c61a3c28585071fb60fbc49084250c0e0a4423b802d00661e6c767814b04ae1a1c3458871071e3f7a349c0970d1e387c285801d1d0a10941fd87e7253a1fac40d86930a5a3a2a1f1c4e707c6025c3478e1f0d9e3a123e0c01d1c391e4600c80310f22109434c87f10ff61f9439286ff00ca11dc8664791803200c489090cb23d60a6403284770e321c8c2be873f0f32107c2138093046e26f46e1469380121a4c204478588ee01944b5476d80ca1c92303c01900123ecc7c2892502021c940328f9c87c71a3c303850b0d86109401891eb224211dc1f14607826e006434780091fb6109434c87f10d161f9437f84650c0e1182361c50b0d851da631a8363131d1cee39d8019002a3faa39dce97003a38aa387d0291ca2019c31a46959c5219ac75d467b88ee1bfa30ec0650e45185e03187228bf746ec07f81f08aa701c44ee4547884a0e5225ac02d267210321cac07100122a4c1ca447d884a1fe42ec83c1881a0f0437f42dd801206740cb857b05ba2af21abc48d087907c688c801b1fa5046e018902e81df007c4cc40e7803e00747d840cd85fe08ec96f82f88147109400e8956812f0ffc00480e701462aec0668105020603fc04b846501de44648519131226640cc89a8363006206c44bc82d5136a2a4c08d885910ca167438741b18062128415a81ef054d03be07380cd012e11f433d846501fe040c08280091576028c1ff80ef084a06c44bc82d5136a1bfc3f387e90fde1e0c41f81f106ae42b439d903c86af03fc4da83ff06ae040c08280090cd20cc41bc811b22522cfc1b490a08663167423181fb891a1f520f8d0af0e7640fa0d8c42501fe0cc40f884a10fe21fd43f286b70dfe00747de80f98cd22a92077c09708ca03fc081810500122aec89090ab20763eec0fd80710062007416a81b0819b002455d80e7014603e41ff912f223e45548ab9159084a19a425a90a906c6151c4bc80cd01f2447c854836300e219a4212846501de03ec7dc801d12ae1bfc01987e70fd2444441e929b12a6212c95040ef88ca109407c8009020e40e40188957002603ba2a3d0a9005a274c25082b5054e03ec0f79038896b109407c83ff001203f40808fb9207200740188785019a119437f87e7253a1034346848d22ba0d162d18462866303fc0828fbf139e42ba0fdc0ff1f76007408283310ed216740bbc68d22c503be6d380ed1052118c24684b50c3a185c1a240a381ce00240fd80ef020a040c07f80971576028c16a81770a8e17ec34a855310fe430a34ac01b20d6436c4478dd28bf73fac7c38f9f107635da2a3cfed21ba48948e087910036131617f89f282ef025c23280ff0206041400f818d0fd21fbc41f92fb0bf613140bb862104ce19ac6cc873b1b1105de3ec8fa902ee35f2262d2fb0a8e13122fdc8130f81151e17f86210476099c1498dfc898b3eac39d8f928147039c07780ff020604140fd8331005a26dc05184a1098a430c8298fd3056a006c21e44c581ce03bc08280ff012e0ffc198802d03f626dc05180090a8e11f4344868d098a16749148ff10aa719a434a40a39fda48948e0879113c9025e07f83ff0012025c22f80cd014616540578552898b118c27d84c50d3617ec36a922c86071a2491540ef83f6039c07c83ff001203bc8dd921724320a4c33486951fce0e1c07d90d720ce01c41b18817050e1a346e787ad243a21443208465012e117c4c585930b320c0a34ac29307fe006c33587850f2a033441f893c81df03e41ff801f0d2a03bc232818d0fd21fbc41f87ff0eda239407d897d112200c43ec908a912303e4232818d0fd220fc3f7801f0fb222424bed08d0e7643e2472c18d0fd2)))) (q (q (ReplayFast.packedGroup 6 0xe3c08280fd200905de1cd8103003e05dc17f80970d1e0ddc2f1869d00ea208c1b1889d14ca0a44212818702120ffc6308c5f1c7a119c01680271de2362425fc4bf11710e6e00f817705fe025c34783770bc61a7403a882306c62274532828b084a21fc1b18187021200246928d231d6a119c01680271ece37c407688df014a19dc2ea839b072e120426f8b0688cf01d40038a9312ae1f943fd868908d2119c1fd850d0a71227693281032121208e04b868f02ee0ddc2f188e48d3b420408192528bc7007c149866b0f321e5496e85d9258e4a6c33885e300ea11ac2ac8823000d178e2f18105020640922f1d0eb020241f229cc40d081e178c29c467180e219c21bbc17705fe007c018869d00ea18d400387250e3a4ab43cc87b30f8e1f943fd87790526188412b889d06c64a8417c82a9047e09448d384250dfe10341bb84450282067244ec177003e1a7403a86350f32188412b803105fe4ab4149828b0e4a1fec00387e506b21e9434a81090d1e26f421285a9009a1bfc2068465092e125444e81051ca6366446f8f04913b467c1998871113926f6018801f02ee0bfc34e8075255a0a4c3478819a4ca041487e469d806204dc0bb82ff0212007c04b869d1032061c03883631526041c31a871d0ff61fbc92b87c70ef2109417c840f07f6148c0a08505033a15ec27d48198d3a1a3c04b90ef020a494a34ec17705fe00c434a868f003e025c149866b0ed24ab43c9879900da4a7439b85d9127a00c409b8109003e025c212804d0dfe103c20683fb08ca148c24685050d3a041427d8e4d1dfe20646c9469d8d3a3aac7ae88a925a924f6876810524a105de347809702ee1e3c49e83630fc625f600f829308d6262a49ec93d01fe25f24c5c075050e1cbc3d985d90e46208e20183f88f1f1e3c07f80fb20f91e3e7fe81031f1505de4de8425006204dc347801f012e05dc4c589d31046061c07f878e82ef00c400f82930ed2273c03a81768ed301c43b449cf939e03fc07e90ea939f3ff40828fa2937b1a3c4e78031003e0a4c4f78075137927be347809713db3ffc07f925093cb279407f80fb207127967c081031f711f8e4f280ff0fc5279680381031f21274e80080ff24a5273e80780ff24c926667de80ff22ad262e4c5810501fe3ea24c5d00701fa43da4bcc68922c923964728105020640aa4a7d157020640f24a1d157020a42b23c7cd251a4643dc84580730f1d24f649e897d02063dfa49ec187020a25f2411d007188a310c08281031f523e4403980310f1f11cc1bb89570fde14cc293846907f61e3c411851292673edc07d9036905f00c43d38698905b4c24226470f81fe3eea31ec02d152a125c405851089a3202c5404493803e006473143c19f6e03fc8a4438f9f4e03fc87a4297803210944ab41cf8d1242c20bbc46b003e1c94003880b0fde216496e844d1502113c95282330d1e1a3424985b10b0e108c416882f1056208c37a88850a260bfc31092ad09a20a5c371863c812f05dc1c78105039e025c03380711c8505de0bb81cf2232025c0e7838f01fe05dc38783c10f831e4472f470f82ee0e3c08181cf006240ca1e0c38f02ee073c04b8e5f22661c8c3d98105052a0a1c1b190a282ef0e3c07f809702ee0f0400c801d1c3d0f060bb838f0206073c8188031078244820bbc38f01fe073c04b81770d0300643e04177871e03fc0818105039e025c0bb80311c623e0480e81c520761a0481e4411852a02520bbc38f0e4a1fbc3fd83c1039e0024208817688fb0a5414343c180121c941e0438f871e073c8ab912f22aa025c732847d2072019c07d81010d023ee40e290a88d03006414a868088fb025c1c781cf1cca44bc00c9155001200c41e080670e490f0621287fb0fde0f021cad05901f63f620e7c395071e025c23e8979002e019c14881cf020a040c07f901f1f0a071482d905320ba1a0623b867b0713253c04a41cf812e0e3c1ca847d12f20a4400b91bb12fe47848f1867b0d0210941488067002e11dc33d879b0fd20cec131873f253620fc5568095050e4ca43218389038a072c1b08221039d11f61ca809708fa1c3c082810301fe38dc8108f87002e019c1488363111f0bfc532470f88fa0e541c7809720ce3a4c07d8101002e019c1488fe705fe29941b190d688fb0e541c7801f08fa019c148887f020a040c07f870f04761e642ec8a6506c640ac33d90288e1f0a4400f82ff1f1e1c3c7c8487f8522019c00f887f04761e642ec8a6506c6223c33d88e5a116040487b488fa112040487a487f8522007c17f85470e1e401c3f1c0fb21151c3e033867b0bb226622a3d08901f6401223ec01f072a0e3c04b894305fe11f408281031c5e0d8c03889f11c7911f604b838f072a250c17f801f1c7211f408080051c9e27cc75a4395872a00c404b85471cfa1c3c08280ff12651c3e1ca893d0a8f0e540188009003e151c07f87e300ce0a4434a87250e1e24948f5470f803e1c6439f87230f321c943f7887f08ee1c3a3f1c01f072a00c41c78097001220ec54989251d09151e00f8031071e00242a380670e4a1c8c3f1470f957a02522a3c01f072a00c41c780971d66151c41d4695802e019c14892ac872b00c404b898b020a03fc1ca89cf0d2a392403888e50c691a563cc8e970cd638821cac031072a007c0338635003e0a4403389b6872b) (ReplayFast.packedGroup 6 0xdf4400880b005e008c14992dd0fca214439380f5046e08ec42e8643050a0b3c19d850904421ea413646a98d1e1aa443f80fd113a007c890489d8d1e226e00490cb23ae4484669807105261b848f6877d22ea1ad41968f3690ff1a3c7ed46a9809a472a243ca7f04a10d9e47184bd05861aa4438805306ce121a029c8e3097a0b0c3548871090e014c20c48698ef2067241ec2a9073120be0378a58905b0d8c948465788c6195c2304823836a0cb20adc00911c60b0c35484bd02b603623ebc363056a4a823b5c31525d11c3e14986708dc30024367c4b10a4a117c30c86231576122a35ac2930d311ab645482508d33007c014806d000e1c6496e929b133514f600484b10a4a1074308861f0a9514ce014863a88e70024252876b0a410cb635684b308320cb420e440b8c26186c24084ce880f46ec07f8fd287df0984123414180e6160496240a380e614f204bd11f020640c2026c04d01460504891404d8146013404b814102950d6682981032375052e82e810323c5025e02680a30a66007c0a5850b0282025c8ec905d02024334039858123d610941fd87e90fde1fac4028725103613c4203845082970504490404d814614cc205814b014600c434c83ef084a042400f813702820ffc8f18105219a01cc239800712ae1fec1ac846d081a0134743848d092e371445c8f388d3305047ee80ff23c5102e20580a30a6705048df440b8816052c00f842500ea20ba205c0a307df05048f5414b8146050404b91d88147052c0a08097223a028c205903107de01cc081911f0b021b8488c40a3812e052c0a0911d006214cc88f810501fe42847d980732242446423580a28a67025c0a58141223a14cc85080fd1f66448436791188a6701cc2c09121223211ac212844f257a1a62293d0570206475223dc073092e05bc50c42e9a0ae0404863426385d219f20a5c14104c6052c829810308eb062c8dd447184be2672200c97f020a040c80f414b880211ac0a0847100e60a4c0a58467031a1fa494d8805107e0a142ac8a810c820aa424688690cdd052e149807308d6007c0a0858106fa4b44019880110164b743f28727046e23fc0a5447188d605041498075088e06343f4929b100a20fc142855915021904154848d10d205ea233d1e10206416a1cac395020603fc7c24447a0b604048654401803e050404b9057020603ec08091d51fae431c8eb850b084a0fec3f487ef25360a4c0388285034e2a24154825704a245c2131c40104c600c40a0829300ea46f422385fb23761c8c08287990f66430c11b8285050e095c12f8958888f05040c5440184c6050404b91b884c7098c223846b003e00c40a0847100e611cc38e896b12ae202c3b18425089e11348f0840101fe3f6c4be84670326226a238c01f02821c2c212807512ad098e00f80310282025c6648cc50526475c21286b500e22a4c3918007255a255c3fd87b30d3e0cec23a8471081e0a1c13185330a4e0d841af847a8b5f125c46741898cd206222bec83d020a03fc7ce444788d6007c01881410a5e0df42be8425219603f47ed850b11fe27fc3eb87e7088e16ba385d1e1020a432a361d0c701fa3f5a0a9c15323a91ad604b814102a6475486380fd1fae1b3c8eb4153820a431a0a0c1530282178e344913682a705042f1868f02a6040c90b41538282054c2f1906a8a8f151c08180ff1f1d178e2f1801b05fe054c0a0868f0c5e11fc34ed0d702064082317c1050202419a2f1c15302821a3c2f180ff01f6419a2f1cf8702063f9a0a9c14102a618bc2f1921f11ba461a2f1c62f0d1e178c0a980310282006c17f9217020a436c039871d000e1f1496e862104ae094c187863d86c60be2317c68f02a6050490b80ff1fd5178e34785e300360bfc0a98141012e495c90b810511ba43bc8c0807106c618d43cc87c70472247417c45e382a6025c34789d2871f0e3c07f80fd21750e3e7e581051f35054e0a9838f00620bfc00d8467852601d4956438f82a6006c0a0809705261da4347920b020a43520a9c68902821a3c0a9817781fe486a0a9c6891fde05060a0815302ee0d0e347894e82830d0c212838f0d860074018815302ee455c4a1807106c62a4c31a871d0ff61fbc3e38779081e0fec291850509f615ec0ce819b0282044417c438f82a605dc34789988687054c0bb915e82a70e3c212834306c601c40a98177012e119c00e868f0a7211ac58a895707f2262c01387e9052a4a6c40292a10ab20aa424685e30206399478b92d51b4d178e7188ee325aa35fa29cd149020640da233c15302ee0f0634789e4871f054c0bb868f22aa040c81d434382a605dc34783432152040c80e4343820a040481c4153878200c41c7801d00e21a24549884f0fde1fec09b8109030e041c3b48467084a1bfc1fd840f08ea11c431c85050a1a148c29986310c5e13ec38283430af61ad452b815288cf0f041c7801d00e200c4549880b0ed20a540c38109026e05dc04b914b08d615644ab863d091a05dc73383ff0e1622e478c43c1871e0074347803102ee0f0403a846b12ae10948aa810521550f0604b839ba2920414853438f873601c40c3838f084a1a3c018813702ee025c1e0846b12ae20b458a848d0d12271400c83ff1d962b1445c8e1c87371a3c0bb839b020a03fc7cc439ba15203f47dc438f8d1e05dc387915486ef)) (q (ReplayFast.packedGroup 6 0x110c23589ef139201a445c85a911ba1e947648e1b0bb2243c28482328d6f013407f838f001222e42d488dd0f3a1e846188fa310a21adc292868d1f560cc47d748b98d1243fa1c7cfa111ba4392196c1fb019a014c87a90c921ee097c2d488b90f3907ee066802f003e014c0268105071e0cb423581fb0c9647220fdc053019a0e3c196846b01fa0414017801f009a07ec325c07513910e3e07e81051032401c46e91e2865b0414029804d0c960e3c19691c8927b0e8c79a438f8c9603f408280cd00a601340fd89d311ba0e3a325c105019a00bc00f8053009a002449e91c9199a054c385852504be479456e864b0f4924f6066801f071e097c0368278871f013402980cd020a03f449e81fb9fe6237491c40cd80a607ec1c780cd216a1a2486047d593f61072066c01f00a604148b9868d05fe46748cf91a50faa465423580750526033417b8a648fab014c0828cb9009a463400f8009074614942d18f2b2342118c014848d0faa192e036872283f7192c0fd89f28e97250413387990c4107ee32581fb00a601342358a0b0d6a283438590c51df201d4149815b0c561d2c503c7ad140d283607f846b003e1a243468075052621ac1878fad019a441a505c1fb08d6192c029804d21c643d44f78f0100ea0a4c0ad862b21f21eb43348a078c522482325c053020a192c8f18689020a014c9374a038f32220e2ec92c7109208ca325c10503f6014c235888313de192c3858f3506ce1ffc03a86df90b24bec365c7271241192e4f7846b01fa041400f80530d1a01d4149886b061e280c32580cd85260bfc33580cd0c661e641ae86df258e1b2a325c29300ea11ac8028ed70c560d9c3d68801201224841428795107e192a501c29300ea40347b6866b06ce1e643ca9273258e4a6c41f8a82910711ac07e8105003e014c02691c91fe61a3417f9241247201d41498a650c5618cc1ae88010dbe1b2e44192d083f707ec36589f3a19a239634491028d9707ec4f986cb11ca431a500c68521a11b2e0fd89f30d121ad436590f093f729f42578abe93e7013486289e98d12439a0fdc9e913e60414029893d13f60cb40fd89fda4a60e8c7b341fb8d1a1a24082866b0f261e543c1883f24aa041400483a30dc2307c7b68f690a2a168c0fd49fb820a014c35a91e30d12041493747d590ae218c3ea49e981fa0414029857d8afa1a24805493d81fa0414029893d07463d9401489e893e703f40828053009a00248e4922f1fe61a3492092392476168c2318461091a119435a82930cd63d4c3158795096e216c41f87d5247927be00f846b105d0cb60048ccd02a60cb479a49d381fa041446fcffd07463b5a454c5f901a51b2696886c90339133e20986f0873b002445488df099e03b430480a701a20e749ab8214938b0ab457e49bd801203b445482bf01a217f496a499d838604624ccc5a308c1253e2c986e680a7014c347855087b71a3c8f54053929e014c1ed850b003a1a3c51f802f13171a1c8bd497f8d0e42c24a7c3db00a623fc3f487ef25f64a6c34780750d0e449c490c293133524760338e4c87b71a3c1ed88eb8d0e4772469c0671d012076014806d0e4644743d986b50526248c8b846cb87463c2231cc81d0fde25ac1fd8465083e118420d857b25190fde32086cb01290f6e273813700a60424083850b003a1a3c00483f707461b8431c8f3b1e6e23ac2d183db0d8518e61fb86e10746139c09b80530212041c285801d0d1e002434588cf0c721234231845f083a10642d18ce1064918e6014863b00da21944b5887f0c722a92467c029224a24748bc829300da1dba1fbc4e7026e014c08481070a160074347804d0012446c8e588071e62233c24684b7239e1b0c1fb48cf809a002423185a307ed201e149804d00521ad4036916f0edf1c8c46946f388ee018c4b546c38b461bca31fc0c907f90fde34591d2814711ac2c080a31002201c3f2881b07ee27ec27843a38012208a029c68f00a6260a110c49b0799014e029846b04420e8c07e863f0d531a3c3d4463f81462004149862b8fca08cc42892dd0c5514266b8841f081622ba1d1c68f0a0d014e110868f09ce04dc004850901fa1aa402990a1223a14f48928071192a208c28a8f0f091a00a40f782b50745014e354850901fa0884347801f119e1b0c149807100a611c48b840538d1e205c6df8293003e1ad44358f3300a6476c334863f04ae094415482850f5a2144320846508ee22a4740463fa3b619a4149801f046e1a2c3ca91df253620fc143863f06ba1dba467c01f0d1e139c09b853d07c624844a7897d119e002465b832d1e4525f60358959852621fa4a7d179052601c423849218d1e002441186b51139247635a8f3a87c7007c867829311ca0f8c85a48e58012208c35a8ef8913b1a1c79e47a98d0e4342354c68f009a195e34391d08a1314243438fc0894f195c2cc8593094d11c601784708a13142434782210d521ea434390028f531b84472801f0f522272472c221119f00bc038825f003e001c45cd2dd05264b3a44ec009186e3f44149807110fe0cb4766487f80520ad452247a98012208c35a86871db91aa636186e11f66007c7ef82930d523f141f1c02f04be0abc1f146a99872002435a832d1d9d0e8e1d181ae8a130134136c6871ff5088634786a908d621fc07e9121003e432c03985810146) (q (ReplayFast.packedGroup 6 0x85415483cc859f0ad41ab8514851b45241d18f1684cb07bc1b182a683c302a402989d8833b1ffc4d0415385260a12066c85503e502ae2ac92bb254902a600f8137009a03340c3815301fe067405480ab23d63f748e68f3907464764038826503c200bc23889c9052211946e2839d1d0d078602691cd0746476403880ff030e078210ac0ed00124b5406884bb042907861d1801f22ee37140f0886b051a3a1c236888310c10a364de80ed08161194457857f12bd0786145829103c23a1a132c01f004610b40b48267073d078600481e08157033400f80ab00e20994017865b019a01c413280ab003e0e3c149847084cb0b3c05580a9033a054c07f801f05aa11ac44187990f66215c1498921051a08dc11d8287050a19049948cb51f8a099418083a70cd21efa0f0c9bd01da102c33b80a5115e0784219848085ab0b3c16a80ab015206740668187026e3ccc8b8815b0526205c8ed8dbf0cd20c343158a06861b119423b89bd1d010b3e055819d02a603fc066801f1fb60e3c038829308d6272444180230f321ecc42b823704760a1c142892126520cec18083a7059e32d43ed42d5815602a40ce8153019a007c004844307461b841c78c131e7601c4149873108e23c8c28a848d05aa248411b87af04ae1e0c24342d58e621e4c3ca8783253620fc198864f050e1b3479f40ab815206740a980ff019a061c00f8137009a3f548e58f3100e20a4c40b84711b7a45bc05591c7097e11ac73f862b25561eb439f8795124102ae0268cc301fe3f540c382d50bba39fc8e78477038a19a41fb40a9833a033400f802900d61c8c3d283e323d627140ce83e30b6a47640a980ff1fba0c3400f8029019a01ac38c852b0e7e1c8c3d9879903de061c0049177105e1a64414846505163a1c05580a90386036c134827f018116d61f1830d033a033400f800919ae1b8428a91f30a7b1234267c2b508790f8e186819d003e27bc40e830d003e033403580af033a1b844ac88ce871f06740668187003e226a186c19d003e013440391cc85ab03fc16a8738833b054c066819d00e20c5401780ff003e1c8c3d287c70b520e3c80782ff0c79067629e897d13a603340ce815307c614f4496801f13da01c417f818701fe04dc3a58689099e27ec4fe822907c208941f385f5061a0d8c2da49fd899e107425d8a7d117227ca4fdc41b086a37fa267c68901fe061c2a0853b1bfe0d8c53282911d7e133c45749f38d1a1a2494149ed8d1249e24e9c1530a7a03fc344901692fb1a248d8492d8d123dda29ec0cd02a606741f1801f0c0614f2487ca2912a522e61f8843909f7146c27d483d925a08ca29ec0ff00a622e429e883d00e203fc0fd8187026e205c1968d7b08ca11dc1ce8e248a7b27b4039846b110614f245cc0ff00120e8c76c832d0d1a11942ae8ede907b07ec76a481984ce18823ffc46b11051e1e344919a8dbf1a2479645658d123b721f1c0ff003e00a403581ef000e1c5496e83e30f0e0bfc31082570dbe1ffc8cb801f255a0a2c00483630d2a272413485651ced1ffe035801f0e461ecc03586e1235e0d8c3ebc2b505111e1e035801f00521c540f78fcf0dbe1e1c12b9001003e001c96e92cf051600241b181f3139209a4715856588ca15923c3c06b003e1c8c3d986e10fae405236fc25304a20c3c41e438f803e0e3a2f8c689200513163c38826833b054c07f80cd030e007c09b804d033a110c03985f1098a490c7fb82ff0e960d8c5328291009a3d5c6f084bf1d491316039801f009a11ac19684c51fe917c606686df02a5067607f801f009a067436f85f11fee01c43a5836300e2013407f8ff705fe061c0048d031eae48cc6f08a650d1a0a449258ea505aa15722f8c6df003e03fc0ce8187026e013403883630526205c4f8828705fe1eb47698d790c56119423b839d1c45177600482c3096e158423185dd01b217c410a46df81fe007c026802900d6001c38e92dd0f8a0f8c7fb82ff0c42095c1b182f9061e094c8c7453d8f661c3a0cec04d1fea0bfc038836313e2490a0a9c0cd003e014c09b804d02a647248f091e3033a45cc017825f0a7a1ab48ea453d809a47241d1853d1e6a479403586b78e422b720cec05323c601348e48187033a4754039846b13de3cd40ad86df0ffd067602991e3009a472400f8137074614f479a897d23c9054e066801f02a60c540ce825f00e209e20cec02f003e014c02692652472067492886ad80e6196a0cec04d00a648e4017801f07463d9403581ef0e3a1c541cc8763056e0524291841d0962499a0a9c0cd02a61ab40ce46b5897612b41f846ad83f6014c325c68924dd07ee235832c833b07ec029864b24a627f4014801f00d61c8c3d9871d0ef207bc029800906c60a240ce82b50af6118c258926c8c97061c029813707c6192c8ca8f5d0e1e01c414988170f5a3794315846508ee26f4755464b80a60e8c47c43e3803e01ac014838f8e324a6c38741fb80a601340fd918c865b1c3c149862b0f5907ee029804d2476007c0fd8f530e1e01c414988170f5a18ac6ee92dd08ca11dc11b8ea104ae1ab20fdc04d00a61ad491d415380a60492066c01f00a60134066802f03f60cb41c7870b219a43141f181530a1311ac32543e3809a431463680090a4a0f8a1c7c0ff00a60e3c40c88dd1f510e3e02680ff071e00bc00f81370d6e) (ReplayFast.packedGroup 6 0x3ec0818ff283f741d407f8f8881f3013402980a301f207ec17481010d1e4312174c04d00a6028c07c81fb04c71a3c82a41fb83f6040408190e283f7408c082907481f3013407c80a300a641540818657239103e607c8103014601340bdc68f02871a2491f40f98146014c0269079003a028c029804d0c0640d2051c14300a6028c1ca800901f24bac28340f98286014c05183950d0e4182051c0f90286028c0bd8101219905ee07c814300a6417207cc14300a6028c22380a30286014c20080f902021ea207cc0a30286014c07c82e90802142c0fd801f0012407c62885250d1605ec83183210d8503e603a814300a6028c20088ff0fde4bec34380f90202434207cc1fb0286014c149819d259e097c82240a380a6050c07c8103014601cc03583cd127a149a051c32d0146050c2ba40a3887e098c196850b01f2040c08481fb003e050c05183f7078211cc1a186e100421a1c05791f91b920a4c33482b505de21ac56a8af9064629321fbc32d01460fda131c263087f0cb40a1855084c70cb428580f9020604240fd801f0286028c1fb80af087e11cc1a186e100560b1c8bc866904c510fe8b88293020d0fde0a183cd87820e8c44e43c1828623aa196c0f90206050c8f0814301f2040c8f18143020633340fd801f00120f041d185251e6a479419891730a2a0cb442d886525ba1b2a1e0c10303f6007c0a191d50ffe1e64149819d046e097c8b9434383f6007c00487250c71098e14982b5154e098c57c433184be00ac35b410780561dba07cc14300a641740c38109020e139c0a1805308ce050c029800906620e8c772806b01f21ee423140f980a6050c273800918a2149433783a31dca07ec00f848d01f2218c42d88650e464b74393802b12424112198c4e7030e07ec00f814300a6415c039846b0d5a1ffc4a6879910ae15043ec866f0662411412f802b004a08dc7728d83053212f43788e34866306740fdc1fb0d0e050c893432d891a0e8c2588f3501f24792190c48d0a2907ee0a18053012d050e347814282171c14085414382861a240fd868900a60c84082908e86431a240a18053205907ee080810321f5050e19683210286014c34787e303f6151a196c32100a60f02190c321003a0bfc347847f065a040c325432d8642007417f868900a611fc84c432180a60d0c0a183210206275c051c50b01450c86029828d8d124102134c3210b6d050e347814300a61a2484c810324dd050e347814304d20e8c029828d00a6151c00486e113ca0cc4387832d056a19a43d784650f06117c246865082871a3c00e80530d12180c0a1915a873701c41b1802b261a4c52134c05304d2007c00e893284d3014c13480530d1e180c29c4331866203fc0818f928663002484692eb20110a3621f88df01f63bb2134c68f0f1d078e344908483c31a3c47c41cf8d1249520a1c103208102a60e790a080a7014c0a180a903c203fc0f14053828602a4029911f01fe3eca0a1c0a9009a0e7c0548053028601b40388075051a0e6c08283a31ded050e13480a912f209a40a18315005e007439187a50152014c28483cd07ee0e6c370833087ef1ecc1b18689262a4a448a883a30dc23c721e6c935051909a6054805304d201b40388075087a0e8c1cd426987ee050c017801d0e3a1d8c39187b30f4a1c943f780a900a6142488f81051562428488e8c9707461b841348f0f224a143c28682ad079a1244251883501ee252c348443d9e6a041477c43cd855a10f2152c0130799050e0a181e1015203fc10acfb303c71a247e041438152013410a91410152085402681e122360a94886801d020a42940a18f1306c601d422180ff026e11ac89f83cd1b4612fc2428e610542071414a89a915660e5c0f14215842a02a44bc821507ef02a4891421581520854186d1090d12445a10ac1e1054a01d400e846b129a1504417830d020a02a409b83f7071e02a41528075061a0074235894d03c204dc082882f0a820fdc4e581e1020a04dc05482a508d601d4186801d105e25342a083f7039e0854180c6891b5508560f08105026e02a4152846b00ea0c3400e882f129a15041fb815b00ea1a248b386690602085414a8e6a87ef01d42218f0f1b3e056c89282ef224219a410a84851cba0a8438b43cd885a008c4ab42a5854a02a40268009079a0fdc88d88231e1d0fde054804d073a02a40048823071d0f3605483e2854b078408280ff01520024014806d079a0a94648909f221e3ec4884852506c6007488a8723056a4a7a134c00912d60fec232841f08c213e420d414383de00a4036871d0ec61c8c3e387b306c60a2413482a904aa0c3c43c8142854b02a415283e3a23a0b763449150859f14141fd42a580da00a405483cd054a007438c87770e461f1c3d985330fde014c00483e3128607bc16e8c950a4a0b3a1f1c06d005202a41e682a5003a1c643bb87230f8e1ecc29987ef00121b8419881ef05ba3254167c2cf22490b761b182dd0512225417c4331803a0414054833121410a9601480af01fe04140048fb71f6630cc7cc82a50a4a14541b18fbf091a0ad415343cd815201341cfd11b073b1a248a2438f8d123c7a198c72510ca21640828009215642bc853868d066242ca1abc0750d910bbe33e860f05de09bc02d430d8026008c32d43018ce20b569928640842b03b437882bf091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304c1c9846d0522257a294c211006e089411383e107b20dc42d2898681ef4c3407b40bb935a022446240b98456089411380b90a5202ec5518087137102ee05b80bb149d281e282885c9397007439249bb93764c52455c01f0471084604c8211020226c44558cbe9363167c2d1834091570264108810111562fac11586230c321794663848308da26bc03e8c13192a0a441c9895f92be2f124d7c8ab198e2fac2bd8225044e06dc1ae80f5192922ae03c8aba842302641088ccd0d0e3372108c3e107b20dc404c8c6d042222ac2f28cc717d6089411386230c3232fc241846d040e230e1488c94915702642ce8ce101321a1466e42118132325404c8211198622ac5e28011004e240465f8427135e22ee11582270f4d22ae04c82111986040c4808225044e08a40af89b10a4613cc20f812f18724a9c00d8c13005a211a312c3e107b2167401b83710b4a18923e1c07d0c491e9e2f280ac8c5b187c31184368b4b0f841ec808106e10d061a08225044e0f841ec85a506e602040db43418c220d0204cc6890d1e026469441b384ae107c0d940998d121e9c3448cf502061a3434480990a0213fc2bd85231a9216742d08d19191616bc6568c29254e300c1b180f48133040c28f850511561a24115822504522f4c624815d003a0c3c0af8099195a00dc17f835d05f21f1c3e185d925ba0fec316823891571a244e581030f4e009c67a8013084e22ac28283fb0fce1fbc94e8725081e24044b248ab8a0213fc48088a78a46211a3d3c2111a0d048609089b2817308ac11287a70172229c04688b3017e22ea453c22b044a089c45380bf114502e61128227011602e4044897a8f4f22ac04487a6915708ac11388c3011a22aa4fec07d037127ee628868918cd26ee94a8934930f04040dc47a7844a089c4dd80b7130d0fa63d383e88b4f040c2d3487b933e307a2d2c6110c32169443d4625844a089c1f083d9020a0a0c31245a78c220f8430c83d90202169a053c22b044e002405349ef95ae0a124f6c021255e23f24f2c2ad0c0d274e30886190b5621ea2d3c3710b4d272e34786891a512716012885a937b2fac5ee8be106c618aa4ccc2ad038d21ee43d803683b3187c308822507c2188c1ec803703b20dc24c5c07525b22b4a4b6c371006d257e115822912d90f1e4a18255078e0dea4a6c4250ee1058e2b981628ae315ec1024183830612642b884fe9287094c17182548adb15b42b984fe8b9f0da41b290a08787159c2e783f0842701e403d85aa82c30f0c0b082128343068410b48db87ae0ca230bc02b0c2d15ae50881988a37146c28043b3869a15aa104c3b304111f6603380150e291e2e01587d8848f0abc12342d585aa0a122e8c12d026217440f4456b8ada236a252c4a50ad517f63c1878a8a9b15342a585690831034606885fd01a9045e0b4800f022d15ae2b3856a927b10ac54f4041892a0102499c5c50ace17b41f848ff80d211b422741d783ae06e247dc2ad056a468246fc6871ef5233e03187e291370a44083488180f6020472147d59482175424545af80de16ba34ec7d50cbd19ee00c867a81d71c1c07542638a2a098a317c62f0d391e4600c879090f302044cc434581020d122bbc35d03810c162bb830490eb0d740f681c090d303b403b88e3097a034c96a85f90dd1149603d85248d5f10b413386ae90c7097c2eb48618962107242dd2af11f5208e03f88228eff06bc3bf840c90ab00ac7744849863a24d241ac68f0cad1db600c876c849f0c3c12b824e905f006473040e380e2038a414c06f00c63a0240ed2d30e292026038807521e5201e27284408fff1a2432d47e38e424ba23ecc72112691efe0f782b714351ee618b92e88f1f00ac31d439983de0e623c3c02510e9169e2d380368f0b019c707476f80e601ac7ae474b8026220239cc29103e64bd433840f588da0a4407a437584860a221a0c3d90c320f841ba83408e63414434490448baf175c11b460f80d60cc2243c60f090e1002307c68f0c1d1c5e3c391708e0b0a4c31446cb8dfa1b52314c629046d1b261498241846e090414246c38e4e1c3a307c6870c1d121e34484868d6f1a2434791a28d5b1a3c4c54699855e0a4c038828481ef01c407b469186d24c5233ec72725f601c449044478fde202c2234487890e423a337c66f01fe04147d6466fa1f603f4805465b8cb603fc0818f948cb7423c07d900a8ca301ac01481ef0c07180c38e463980ea0672083c06d020d18ae035802903de21a438e461d80321872307d0d1020241822eec68f0d0e177486846038ec605222fac68f0d1644a22eec0fd1fc1174e34788ea8b6f00643c240a386d2028a2dac583089d15fe0e791d48a7303fc34490108a2b1a2434692848a1f1a248b345098d124252267c68d210d111e2358073088d0ba61748689097f1a34883404586920112251d1df0d0a47721dfc3bf0df912462e9848a890f040487d435386a61262239c80b25a1111e42483f8887f1a24346901a87ef449c1e6c68522510f0620988ae86873f8c3428fe0864700bc191432d86c607bc518432386c60c5494b4321a0c21a1483142efa2fa1a148bd42e9a1a209b634290d284c747e434291fa83f700bc18a880881f3126c26740a380e24a44017930c80a7013402980a301f207ec13180fb04d9098e0268053014603e413181fb83f6) (ReplayFast.packedGroup 6 0x3994223c68f1cb910e616f80e8819b1fbc97d87e92536018414880cc87e300ac4a581ef266d048e0af81650ae6048a1f5c20d02bd092e017824a87d300bc18a824b84964c7c0a440fb81f605c40af43e784de09c40db41c78e360a1a022d305038d00de01b8044878700dc1e143e1806e12921ecc03712650f1e01b83c6871700dc45c4381806e1ad21bdc037094d0db601b869c869b00dc1c54325806e149214ec0370e1108ae01b8324845300dc22a4227806e1122112c0370871084e01b836c842300dc1f841b7806e0dea0dac037083a17bc53e84ff034a0e020c2c02d153504fe00c894c808701fc0214139805a0fa2091c34d030902e632f859d0012118a05bc4970a21029e24a882080a303f4183403780a200dc2f286230c32122c03d8636813305a44aa875b0225014630c8623090200de1158227006e014404c812317d90266053805110f20f841ec862d006e32fc47880370132029c028887918e60d8c4224099806e0144053807f0aba283c67540518bca00dc45d8bed197e08ac112822707c20f64028809918e60dc41b184f5040d026601b8ce711762fb40288447197e08ac677846f118204fc3478c150f8633aa028c037052a33ba01bc037003e006445d8be4806f14a41f083eb006e021404c805103de0a742234051814e014431280a700a221e41084099806e029c02888790a520f9c1f083eb07b20264605807f036a14cc033855d18ee12343e88a468133029c028809900fe189443d4099806e019429480a700a2157422f848d0132307c0da8cff00621c943fd840d084a348204cc051013206d44cf40998a520264298852f1a0d0266028845f091a00dc03285290f9a278201bc0a700a202dc43c8be10a520f9c1f083eb07b201c401b8bd500fe06d4299855d17e212343e88a4a806f21e404c80b9006e169423040b98af626f205bc8c300a308ac1138051016e02e43d38be0817302e405b861f07ce08ac11383e10c320fac1ec85e5015a239c5f98bd9036e292c29088e117fa14a4112822908d627fc4b4813914a106de294822b044e02b4053822505062a1c03e850517aa00a40db40b9816e14a41158227045203f42f280ad11ce2fcc05c807d025e2f5428280290456089c05681b7947e2ff205cc22b044e02b407e83e7044a0f841f583d9036e0d7449f8bfd08d60a4c10940b7817202dc23684771a2502e604288e6816f014405385290456089405b85e50172111c09c87250e32202c94d847318f62b4c2468c850cfa035a239c225044e01f4141847300a61a3c4d781b888e7258c2468ad31a19111e22384f88173089c114868b11e902de23985e50a5200a438c929b000e1cf405c8d13052a0a140fc80b709f102e62f2852900521c944058ad325a212342bd80b9006e0aa41ae83408cfb0a54437447388e6307429485e50cfa1a2c6078139052213e2345c22b045224dc04388a08cfb1c9440592d10af6308c01b829506ba084a239c529044a089c114898511ea04e4003873d012a0a546114447845608941138447130a021c45b444784560894113808d0116228a028c44708e6179433e876d10160894113868b08da23fc2bd858100a208141488ca28d17089c1148d13193e16dc42f86948cfb1794113867d187e344c0e28477052a26a233ec76d1016061c1f083d911fe18b62bd896c88e7111c0c383e70456089c1f083eb07b211cc2f28903015a1c6494d8287127e0a4c5fe44738456089c1b185e5015a2faa223c5290456089c01780310bca02b4239862d0cfa2fa42238bf08cfb0d74112822708da081c1488295194d11ce11582270bca02b4294822917e6327c14884f9027211ca316c22b044e17940568529005e00143168be908da084c1488c908c5b08ac11385e5015a14a401180050c5a2efc5e1846d0522084a316c67d000a08ac112822900b2107c316844708da0fe43f4929b100a113424689db01ad111e11582270bca02b41f383e107d60f645fe8447127d19f62948029184614a4014802f1822303c0188c19183a111e33e84468c2301fc3a9453380fe258a239c473113d13e61158225044e284c4bd80891165084e294822504520a1c49b8a1304261eca239c227045223a4044893686e70ad41a0d30d0511084e09c8722814f029c1a0805319f21a2c67540a787c20f641b98037120215ec2948611044a089c30c80a709f206dc4c387c3042623dc4c08473197e331c609846d00524b6a239c529006e15ec3468cf91a3a30b4236853308e5260600c88f1802e326227cc9d309f223c411582270d1a048c60248f193a62fac461c07b157513e64e983e107b20dcc01b89010af614a44788cbf19c231b400c83690c56304c0da8cc300621c8c3d988c301c504f61b181b0814f029c47b80ff07c20f641b9803709f204142948225044e08a44788c3919c231b40e28369027923c634686891a9104f64788981027a27424b0c7b310ae258414349b185220a124d6c02d0e45261e1128227010226c40dc495f90162b4a493c3630501211604c8c73182a18ac62a45a780d22112294c09913f5120e0328926809722240254211940a31fa0ecc0330e42071a04cc099042214a42d3848303b22faa462c50b12d5120e29485a7042200dc1f083d909060dc4112822713f9120e30c86230a52021424185e5013208ac6638cbf192a)) (q (ReplayFast.packedGroup 6 0x8ac3478053138509960148264895b014c90b810521b5102e343922682b7056c11580530bc5101e148847087831a249084177802236120adc17702b61a2434780532436041486f43a381fa03fc86b417782b61a243478053074605dc4aa43a382b61a24029801b05fe11fc913435980a62514115c0530bf60d640ad8f2f005208ac8dd416b852605aa1c5c8cf12821e620adc0530316014c0ad916d06b246ec017822b820a08ac861415b80a6056c861810508e9056e02985fb06b2014c02691b7074646e488c84072376056c154838b1cfa17a43d98743255646fa1c5c10900a608ac0118dbb026e01348db83a32372061c07688a9091a12ec25680df238a102c1e0838a82b7014c11580231b7604dc0c3815b1cfa22e407682be82b7094412b8053030e01348db815b238226141d191b9223218b48df422b845617ee029818a8457014c88c822b237201c42fd87230f321ecc8df89850526054c11b84710552221c8b6422b809a014c8db8071001208ac36783a3091a470479782b503de03143a387af0b8246fa4aac0531fde1a240298687080d045e4aa875b022d261602989852441261e34791bc930b014c4c0c689237908ae20c8009083a118c115845e9153002420e88a9035d243e4c0890f1e49260615682b5231125b670882911e2d0c261848178919f099c0088238875308741d4403b80ce00ea357c0210d5d21fe01588ce8abf01b443f44b9804612e22a4c60d0a9105ae036816a87e301ac1f8410f8abe043a3bfc02d0efd20f6034883c8fa7004c3e94633803218ca339c02b13c918660138672885b10b430c478b80da1e2a2dac0730b69054e03a81528bd301a44d843b7821217a2105c3b7041500e62698038928f01b44a3491f804e247a0f5c0ff03d5188e00f862287d704041f5496980ea0a124b1c07508a1256e25e841892a704141f0494d82061db2345c56f0d151b2600086c8832b004c0ca493f80ea4c62172c2e504a112e600e816909710fbe01283ee8a4b01c41b18525254124de4968f389187230c14882931c2924ce213842501c9248e250849724b924763448e7a92370d8c1a045e9803600743e0421b88ee086a105c5e90415243e1578f4a89cb15a4272821092170abc793490380ea27ba022c0330089240600f81068c371a246b645498c3605c4219854891f71a2490348f7896e0d1247ac4971509228e12f8291114514ce1498e64874b14cc14882931c55074e1c881d286ff0e941bf41d383ba170c0e948f1855a0ad48d445f79ada1a246b043bf8bee0efa474c689239117262dd85c891cf09846e8825f1b6116ae2f6854f0c2616aa1f8c2b707e123862ce845a9187381c14a8f1a873301ac1cc48c180fe1b3a2fec519056a17f43d748bb803e40ba073c0e712b6442a45cc07701da034245bc42512a5228e01988a29157014c0054099855a248c0159320801f003c04c48a3848e4a5442f46e9862e09222e0c06d02a50dbe0b88058867b15742ce846508c6123454d41af81a61ba406a40ab81560a4c2358a3f080623620b5c2b5128e27dc0d7411f80220dba087c10f067a144c08f816a8b7f16fc2e085bb0b7a278a2e0c5bf13be170c5c045bf8b7216fc2e089ea84c336848988261221502ce75682931cc500e601c82d1016603a239ac6ff0e6a228a1ecc45b07b21072451c4251215228603f834c8ebf10943af84148de70064379447b8b0211ea44fc7d1081d22460b8815c8973222402444ab897212aa2e3c00300020c541b192a28ac3007c00983011b3d0f162e3850286af11ac1ab42c1858215841e282548eff12843bf47cb863a092a3aac7890eaa1f2a43dc87b003a00640098d4e90f721ec6bb800d1c4121ee00a800f1aad21b603a8071123917ce2f98a8e829b01fc0a647d3884e21b21bfc37f05e207f43e9836a8b931b8c2e4851286f701ec1bd46fd87921bf2437c07b069920f6236883c8faf0f4c1ef82c48cf311dc14a86428a3301b43eb438d80a64a9a0f5c519071907060e081b9072e07aa171c4770cf109ee17182c507aa09ea42fc2af1541144624d846d0a2121162ea812e904320842128a089043246c872443782e2015e02e805709ca10da319c477053218ca1dec1b9077a06fa406c66108aa1972384c5d90e111f462918a6707f51f362bd89f48f8711ac58a47a788ee0a6446c477b84be22aa1f0c59f07c2140a3b6c54503691d4e346868924591d3e842854524691c6e28f8a868e134b1c53c46b9952e04ba1f0c59f01020f8428041b5836a140a35ac59d0a010ea638183a914f50b261e983df05911a7624d806f00524c6222ac3c90df503963e480e508710cfe28f880c866f0cfc35c42178be6085a0b6c4551c860a54856413b82760cdc0b643bd877a0862345c5cd09be084221cc4d5087119f614982911d4918de47d8f2a8c5b005c14c846f0cd218a2312c267121e2432311c0130032354230fcdc90d0e370230ccdbb084a36f2261c4c3085b10ac21691b68bdf462c344916c8bcb0d8c1b291068b4b224412444ab8956084201dc291002e00ea2b9c6ab0e9d05860b082168a673ef414a8e1c83a7074c0e8453188ee3a02294c01f254914963d9877b033513e61488e7689eb3acc253c68f1d09129634791768903120474683631cb112061b483651c8d11ce3468ec088ab0a441498e528893) (q (ReplayFast.packedGroup 6 0x36743d38db4846b08d414883c9133d0a764d389a512f626cc4cb8335075108d66d080211e2105ce11a829d02e500361828017001a3682182ce5f0022355a11ac623053a255c00392dd060a13bc11a8e64860b11dc932919f0ff2455a14ec68f0d0e26e474541598576177c18581b6806f00dc0ac412f8d7604ba11cc06d00e23bda11ac87d047107a612e826083bf3cbc156916c825f077c097808b09620d1443083ad06a2211435c41df825e12c420c841d0a7e137c2204173a306373c897921704ba08d2097c4b1064a1064430856909be0eb435a81730422175409781710a9505ce304848a811712c40b983d307be0f740f4813102660c141cb83a103be022c20c829d09be1b6437b8210811712c418288c108b6166420c88610422138c21986610cba4cf41d982c50116094a0f4c3df07a612c44608505151a0dec20c83ad11c2116c1ec857b09c610cc33082a9058a07a41f7c4750d1e270a0f4c8610a461b3c03084b10832107c460856107f61fa43f787e525364bec0f4868f000e14840108da7124237c20f4c7eb10361fbc97d84f123c2370488f890d23c505ce0f484b1151a0dec43086cf00c2106420f83450ba2141446083ad11c2116c1ec859909c615242a68661055205cc1f7862307f61fa43f7929b094a14864618284894b188c3c784a5039a170472d44a5894a467a1f7c52107de374c8c38f4922663a5c015801110b514868dd91831e8a486c4d490d687df0fbc24cc3c905090fbe3d7879f0d1e0fbc8de43c9852a0a4c72f43ad8832137c2e6848a83d312c41a2813102660c141bd81e9153a175422d4235852624c411a424d85fe1a52072c7b30f5a1d0c428809301ca19020b2c29100ce4bec393899a82c7070c056414f8bb2281c280408d843e170c48a408b87920eb4161815b029e022c368824d02b6059424c86a281170f241d682c302b609342e2808b029e05740b2808d02e614820a7c14f0be5022e2d084f301160592046c56702c5022e2ff82d705862a3a043c087115a022c4ef4087810e023446b424b83de0ab412543efa2da0fbc6dd49b9a3ea470c3d39126846b0a4c11a47b185261ec24d8c029069d03ce02c805d01e609d247ac5230cbd0d3e0378722834300b403788f4825b00ac70340c782e20dbc02e82eb018e09d41ea834f034204b24d4c31706c626ea124c2f30491267e75f86891d0d20c61498453252a0a1a28cc02d094220c428c49558d123a123b5c081020a0d322d7c5230af616ba27ac2b70ed64cd42a944ef90c2151427a44e983d610da25cce3b1046384c03683db097239d44118e13005213a439189a11ccd13a600f8e668973208c709815b055a12e41ed88231c26041c1498e66897307fc72885c71d09087610e821f03311146392880b02b611444b387b68897109c54243db9202495c4418f6f07b6490c016849722be487c00f893f0af6220c7b783db248600b44809257092e01bc8af921f003e056c3db852309de140c93243db91063dbc225802907b5112e22591a7022e3aec4418f6f22be487c00f815b034643f425c82a904aa0c3c8f5868f24ca06d44a685230ca2424225cc90124ae045c75d815b243e220c7b7806f22be007c0d183f321f9112e08b8ebb1202495c4418f6f00de457c90f801f12aa01e487e82ad07e7246c8f541179202495c90f846d022e0fcc9214117a43e240492b846d23d6457c90f801f1202495c4418f6f00de1a3c08b43f39202495c4418f6f00de457c90f801f092e00b416c896b0e4a0fcc405926509d2112a1f9c02d00de056c16c8a6912d5045e932894d14b24242007c02308ca007c9568117001e0a2c1f981c30972036c05648839352469c480925722be487c00f815b254e3aec2368883248626bc2ec92c7133e0fe42018ad2935f1e643d981f3109617a2441c46d00ea250444182570f66094415485e8935326a40199243005e0f6a4d4c15b254e3aec4cf87b30f32240492b8069243e457c14892ff050e0bd48f5499f9202495c0ad92a71d7601a48af921f003e1c8a4a0c07508da280c0f9490182b62404033806d1d764a9c7b7490182b625048d389851d7624044798f6e9203457c1488901243d26160ad86ba9283056c4a086bb1d7525064cf8941212247ac4c68f6f005a490c4a68984928300a40188940933f457c148921f003e056c003871925ba4a6c0f9825704a20aa414091eb06c607fc87e485b8522216a4c6c07f12a92616347926492ab056c00543dba12225341ed926492833dbc411924291b71c64392880507771fbc53c437187760b241b848cf80fa03621f3c3e704a1225618a878a903b01b4156881c910f126c15a931690870a5416a4655856a14641cc87ae882311bc0e28015082118be344911a8c5b1a24850457980ea01b4799455380d600a4579435586aa210a256c2550af2236c44c4359856a099213ec68921e108ae1ea827c82b712ec07f89550456040c0ad835900a612b42a9802b06c626ec18a906b20660bfc00d8654895b12ec07f895504560414273815b06b2014c31784ad214600a44c64553897603fc029815b06b20414081822b12aa154c029862d0bc608aa316c4bb04560d8c0ad835900d603fc4aa810300a60bfc00d847f20d600a439187c70682225431e4553a08e42dc8c380292216039c2a945fb84be006c95786208977) (ReplayFast.packedGroup 6 0x3d5435a886f00563a8c1568901039a147c3d984831fe9152611e80371046499c7b8894d21260db40f7852324fa23c43e54543a52a0b320aec10302b914ce1028533067d14fe21384f08a67148c2bd92c28a430a4c4db451d85224bf20acc46b02b113f640588fe833b1aa40ce44f785160aa44b444f3831a1fa440284951502001444944f19196103428287f50a02201449c44ef892a13b63db896726311136201844c8983259c4b1419d833a1302179c0f10bc10676179827d033a42c486f90ff220611ac27690e7031a1764220c07513410fb62c7851c833b0bcc13e862d0882007c0ce84ef07da11ac34490cb203e431429b873489df0fb40818075003e0dfe38489a085e30bc46378c6b06fd13b686f86392205067603a8689033a4332270c01b0c6912c63468f0a894b01d41498452892301d422a4129852204a222fc45f1e151186880868d2195117e9538e5888b70a4c97d8727131e4bfa22ac72109ed114e12f82af25da1ebc3d6879f25ba235457e444f8066097c124441d8cd21c12124c72325621e94124441b8af6258a1a5c02f0066408a063c34b112220442fc80c687db1a2486643d987b2106a179c27d07da107487390b12182437c87f825f21a2440c235869f031a1e743f7845325f60bcc3bd441d87da1074220827d01521a2486590c5219a097c212805487db1aa41f690b12182437c87d90ff003e097c868894d205a237413c866f0893018400543ed87da110634490c287db18b420e801f04fa01d434490cb2192433412f805305260fb4096441d8d1242d21b7c07511b5013e296804e86970dbc49782eb069609d2205c427117d0f96282877087bf00ac3f143d986a6106213ec27d218d0f5e2a288e287934a4c24a87ec878b163c28d43bb842212ac2198418876b10943e143b3a1661a1485843ad80ce0a4400b8a648413118452084908323064402c40bf817e08221d4c545020613f21d0c317062a42121cbc0670522005c53943898d1a35ba1a9c53b07010d4618a8916867316241e243358a3e1ae2193c29305223a1a0afc16102bd0c961be880110164b7439386c8860b4abc3fc42fb88de0a5403a87f3002e1e640e38743258e02540c7844e85cf0b9c1b2836322090b9e8fb8369219902661488098859b01d414442c58866084214ec4e3042109ee32282af0c6d098603f82b51215092e0ad81b4848f26740df42359ece19a47b24207840e0d8c1b491d2840f43141b290e883d307a475a829122ad07a614a853281af07b406b404787be0b9c02341e5852602620d6c293038d06ae93792710cd249a20cbd295048d05ce18e824a82db13140e8415d842208942a1850282b3202c3f7844f09da4a92097ca81257a4a4a096c80b077504a600889c48243239c13081e904ce4612044c01908ee022205dc4770175032632591e2817703241fc4037817600dc16540bd852a19c205dc0bd0962048420c860d006e12c405d412182421b8428041218dc216542c682110a7613fa05ec4b1083221842a084f30d16116a05dc4e3101902c6336836906ca430a048c70d08aa1bec33083d709c1021e3438f76806f1b8401b84b1064a10643678861083e018405e8091010e02ec1d280b10f66176409083f904661e4470e412188ee0ed205dc0bb0a16107c1a28121052602c43d987ad0bb24b74119866b08ee3a0a090ce65215211dc14a81c5011502ee1db841f07f61fa494d80b1052a0a4c22440b18ad20a1c142835d05521984271894f0251021e04386e1006e024480b8687200d024619286e109621ad41d688e0810f0c944cf80bd054212c420c88610ad21b8401b83451182024423288e108b616642c9867f03ca08442728433010e02ec2858df121ee3d9c06e81c51149021e14880870a16455a048c325133e1b8401b873b017a1b3c03084b10832107c1a288c107f21fa43f7873f0eee04840b688c3052207144e580910162065c1b1912282430c9437080370e7612c420c841f017a0fe43f4873f133e1b3c0308345255242b446c82ff219902f62588419064a0a8443085690d9e01843708037068a1af44608121006a10cc38681290796164c28d86e708b60d7423285d5025a04bc39d899f2266436c7f58f4905224aa40e2873f12f626ac05e8718825f0f2414387b30f5a1d0c42886430c821a4c3c881f9012a0b7c26a81dd111a1cb40748723016202d450a412da42e3a4c86b8fe70f220a540e28a6d050d04862588419064a0a8443085690d9e01843708037068a230422087490c2a138c470845b03ca198432e81ab0da20aa436b812d242e3a4c86b8fe7052a0482096c87b0816233409690a31df63924010803a825b0a8409680211c163b444618121838a0484103412d800e1a1c96e9137121a4882094c211091617b422d408b80320e241fc408995ea073201bc4b1025e230422f841908b6164c2cc88610ad20844271865d0df2198404588e10a960d1436b86d102b20b141f2807b0fae06b4084832702ba04a42df84b11182117c20c845b0b26166443085690422138c32e86f90cc20b141f28327059a01ec3eb81ad086609ec36880370da60d1436b82a911c2152c1a984e5083e018417d86bd02e6000411a829d126208ec0968729060a022410381d3159504b60968e5a860b231c45988bd11920ce41d44235918600ac01082351aa6)))) (q (q (ReplayFast.packedGroup 6 0x82424585d5037e06e41ae81ed02563d4c7088f67006e019c4f88f69058e0bfc13d8aab03a6268a095c02b055a01b4095828083bf04042d1834510f208a425c41c1813203ac0ef8053038227a412d859d0195070678081c11df9096e00f889b1c9d077e09b809901d6100486490c50383167494c40eb930a0702061c10709420a4c157802b00da041c21d878f103a1c5419883df051e0ebc432825b0e8e2a9407580c283830704223803303be21e41a2848d0d1e119472e911900322a6c8904447888e07040ef834509661c42223c1c1088e07040ef83450b461a3c033848d01023c3c88c801905e3014c106c2ad00560d0443a843a83bf0704316897e8383077c03f82f1037a077c1788577068a123447b81c103fe04041068e991cfa38dc157854a841b005c019829100ce1c8c3db87b30a5e217c83641c18aee00cc178887908ca0d1424685a303be23dc03f801f00a62a6c0e0820d094e007c1488067006625ac39187b70a161ecc297885f1f2515de17881df068a12cc2e681df05e215dc07e88f28aef005c0ef82f1068a12cc2d188f710f201fc2bb92050522019c3be9065020208340e04577802e0bc443c846503be0d1425985a311ee01fc02981c1041a0a440338617005e15da30bd07708a641ea2bbc06712d61c64285929b10be3fe22b2d2fb1249077e0ef85648a970c54297878083bf1a3c0ef4535802e019c44d87230f321fe478141df802e077c01982f1068a020424680670f6e14b4297853520c10bc631686a884b3005c01980670e461ecc3d282910d7a0ab440e893505020964178869483bf1a3c0ef854b0aee3cbc8db8e7d20a601b401b801705221df48e04577868a123404085a3003e014c30b8037068a168c040848d0aee38d47048e8900da0f7c18e8e8a8aef019c14885771dca1df479d46179e6239fc148857780ce185c156843b0f6607b42bb82808a97077c316854b218519ce148855e8a9718b486280371c8e007c03382910a963c1c3be8ee08a97007c44d41df8d1e077a21dc06d00560ab421d41df83be0b5e00f80171cf9077e31681df01023be48628e47006e0a4430b90cf0f66217a0efc62d25d6077c029854b10f2168c0e082090b861b5436782d68a973be444d8e4683bf08f47978e7d03be152a1b9c06d06e518b6273862c8cdf1a043e0462d8d1e18b2336cf110032381a32ed137003239aa325d145006e459a31bc06500d6381a316c0990c15185629181ed01f5182e4c1911e8c130a4c90b45ff952624922fcc04d0d7502660ad86bb013117ce97590608b1b007c40a442f95fa17048f54197803e062a04cc19700fe10bc2f980991cfa3a4c2ce834d0086040c74c83231c6d02660cb842f0be60264038801f00fe00cc4b7858d1d0517ce2b2842f832e02642178065002e00cc39187b30be60a4442f8671237647042ce80428be7019401980170e461ecc3cc807f12de0a443fc867123c110be0cb80990066005c03286870e461e64217807f115510be3fc9220832f065c04c8033085e01c47a38e0b0ff2005c957442f832e01c421782ad002e15241488617237a1ecc49345c592aa3af22b2c68f0a9b1a1c745442f9cfa26a474d433d867a00241bd4197832e007c04c842f00e210d6019804d06f510be038801f120a12e415689a903b2097c934419f80662a2438a884f033d0dee32f86b50a4614143db896b091a11944704197813200cc0cb85ff04be17ca0cbc09900e2007c01987230f661e944cc82ad04be1a1c8f78ebd06c60a4414041218aca3b3a04cc5c5013215341bd84350002007c008842f024200dc6ea4121813217142a6837b086a007c0088001085e08f409081971ba510be01b823d030e10bc48785f91e9648ac4d491c08bf317e457e87a1253620b40c545f99302488221ac5c51046153404c86bb00a62544015881d04be261a217c4b30c161aec21a842e8a9b17144118609003e005c2fc854d1c1518262e2882300e200dc04c86090056230c46f84530bfd18262e2882300e21c8c3d28037047a18244878afd0bf1182603887230f661e942e28823006e18242f9825f07b61a647b84609855a170457e89008bff1a1c7b945f99d2a16647a345f3803e01c43918799118608da2f6c2930ce5178612f81e48bbf1a2475345d7831e02522e8c02f20c917363478e7e8b8b20d404c45c3a3963cc412f85928b7f0c548324599802e226a2c9c02b103916363448eb88973478474185491e6910be21786f08667097c40e43178a76244a130c31710fd065e0cb8698813302641308333247201c4229829324750cce411807109723d94199845289730abc4c2802b00761534759426182b622841a6886f00c209844a684b88b13097c13c44b9855e12e414892ed08a61ebc3cf854b1dde252c7b944b9933e0a4c22984b91d29152e015803a84c3056c1a6806110de228411e82610a963d54706829108a5152e2c4854b1d45162601580170a92246c8e544838526041a04cc483013200dc41185891ed200ac1568afd0f424a6c2e0926c8b13208c01b825f129a056c1b6886f0a4616247bd8ef31c2e00bc18e80170522175a2c4c5491d8605cc71f409989060264474923e8133097c0ad88a110de16247ac80991d4d16263448f310a9b15242a5c25f03ca267a2a4c017052219ca241c549248a48e42ce804302b6) (ReplayFast.packedGroup 6 0x17da090c545067d03ce022812112ee01140c3808702c2002c030823d067e147c1848523044e10cc079816703ca00bc1a8817283cb3b943448ef482933bac7af85891e6504860a48045010e01cc4bb8121129a05cc3448f7311ba3bd20b9cf3d1e6e3b9412f802f0e424aca0a4c04500fe0532061c2050b5e0cfa022c1e50022007c022807f1b9a004400f8dd11b7600ac15683630a862bf2022c06b010e061c02280c302e6079400f8149092e08bc3448497045241ba117c23d01f6031c17881ed083e243c25a4149810e0114061817303ca007c117868907da00ac83781ef03be0524197922a82930c540a49202845f061c0b089a9240d08a60f7831503b209da0f2c39b008905ce061804502e6006c00f802b055a0d8c16687af0f3e2bf47f441df893613d20b9c0c3008a01ac015808706f61a240ef806b00561c543cf81730b5217ec7ca4173a48e42540b985230369077e03586890056077c2fd894d1ff5077e4a69246829316a43d2876502920766291833e8187011403f80c3003e0c92061c1d9008a00ac043818700fe079406181df0452031e1f6823d03d64bac07d80c702ba0f2c26c84e30c1a2a3c331422980d60ab44d481fb21090796035802b0e2a1e7c1f68187050205840da85230a7615040b983bb0452420a0ecc04500fe076400d89a920050766035802b0e2a1e7c15689a915fa496a0d9c01f00363f92022c1e5010e01fc0d9801f2372125c156822f0af6140c29191bd04be01120d9c1e50366064e24b8192836701fc0f2806b055a076412f91d681f70ffc11e80fb25d622442748523018e0c3c0d943a3883e229a1bdc49709d907961bd801f237a097c0f291be865f0694197437b8b86021c035802b0e2a1e7c4a6833306ef416c42491ee82c3032c2a2817106ee165c0b043778a8a03ea197c1b50a820eea0c9c02b00d60ab421d834103264c62043c087065e2412043c377065e021c00f89a924350dde1978087003e46ea117c497055a08ba1a5c07f11d508be4818963045e200c3cf8998865f021c00f84cc864b26a490842f1818e4baa0efc33324b103ae27588be810f03ac043890481d701fc04380ea82830ab401587a50f6610ba075c76f00560ab448d81de810f01fc17880eb0d4a01cc043814108d60c92178c06b00561c8c3d987f700d600ac39187a5055a2bf41f9428f8d12496a140c02b066648c213dc6892469096e344924884530cc48eb87b924b5075e8ed868924c106266df86891bd50536799812b8d123d82075c68f1e65026639284fc80ff0264106809904b201fa054c08111020064851407f82b603ac04c834d010201fc05440eb825603ac03f8188825703ac095807f0c6e1a24026807f226e053404c412b81d601fc09581898cda26a432e412b81d601fc04c859d025618dc34487230f6620b43254173862a1942075c0990b3a01fc07582050cdd03ae03f863701d6446421a8098829b00cc1bd40eb80fe0264075866f01fe0534417912a825700ac0178f1301963b8a075c12b0132167403f80eb006e0534004809708c63c3c29e9124829b02642ce80cb00fe140c2918f0f206205cc893412b80fe446a04cc0eb00fe275c03f80eb223d01fe0758099025605340eb834510f2168c47b848d09661194114807f019e096c90c9201242e485415780330311096e00f825b0066224c933908924ca4a9c157831506ee4a3c989866a84b748e491e923b04be107203fc1d70b460d1443c8229025612cc47b80eb00fe096c74992191146485203fc1d70b460d1443c822908ca04ac259848d11ee053403f809901d6096c01988931d66002c126837684b73a8491c923d0522019c22941d78256075c12cc15b1141075e0a6809901d60cba0a6c12b01d605341a288790b4608a48dd85a3068a21e411484b3239200cc232848d112647820a6c12b00fe02640eb859d11421574231814d0206430c1a590c5091a119444990ca83af026407590c8825704ac0eb820d82b621ba0ebc0eb04b223e407580990256096403d802b04b60d142d1848d041a485c14982ad00da0a143d787ad0e8e4b74062866b03da3f9c1d181d6841b03ac04c812b04b6007c0298345091a168c03d806d0419096e19782599e6a46ec00f81df8906478a095c1df0b460d1443c822904b203ac0958f4484b303ac09581df0b460d1443c82290b323a4a0efc12b01323bec04c812b1c9200ac29a412b81d6007c09581df068a21e42d1848d08ca08a412c825b00662a6c7b2834510f2168c11482ad00da07ec44d8e3884b703ac09581df003e21e42d183450452096c7a9896d1c223bb401b80670efa3da212dc3450b461234040801f00da0bc212cc8790b460d1425c8229820a08a20efc12b003e026407581df0066096412d85351c09096e156806d03f6226c717425983be00cc00f825b04b210f4702806706f50966019801f00da096441d837a84b7393c12c8f0083bf007c0ef825b1dfa381477080370522019c3be8f0684b701b444d8e4b1c5e00dc18a83df1ca9077e77c8e470a92432a0e0c6891e1104ae00f80eb025600cc0e0834510f2168c0408101091a11941148a9b09723acc12692eb200907060958033003e026407581c102060d34030837a8383096c780412b803e026407586bd047a07041a288790b460204080848d09ae08a40ef81e90542)) (q (ReplayFast.packedGroup 6 0x370c1f5895d05e1023e148801700e20714003871909da00ec39e8777091a0aa4954808f088a036c06b8198864b01540c59059031601141f9818b00fe47548f0825f0066011400b87f905221e4c4318607253a0c3c1548755033a0bec8f141eb80660d2a02ac15b07ae011402a81eb129a416c12f90531282113a0f5c3d700aa011422a91cb002e1fe497d91b700ea04b48e6405583d60f5c0c5804523c247248f2825f12b6107c8f18055237507ae1eb804500fe0c940ce83cb0b42298c03a81eb094a114c1488455019641721e5c07f064a06740c58045019e4162192c3d7008a01cc1928437094a114c14884490796006c248802508aa113c2238dc488ab4a9c73f44478a8a13fc065858f088d1126224844fa54e38d2224c39b024239fa223c517088e057221bc32507ae01cc0c5804508a60a441f9432587ae011421b91cb20b6032c2bd842f064a46f221ed2a71d7910de0c591e087af062c022807f086e475482b91c707ae476a21bc437031601fc022843d033a09768ea905704ba471a223c3810866105a21ec527087a00142298291035110f621e801f237110f60388454886f01fc8eb418b82b6062a13fc25f0e461c7498c87990f4a1de4246823715fa0aa413f80d98f6a03621f5c171086e24bc30985690ade0fac35c418b8d1e062a217d2a71d09101e9538e8a832f4a9c743418b832e101c2ba818b00ea11c42178044880f062c022807f2372475c00f81a9077f019c203434b802e0c16033830481d703ac207418b8316005c00f824187be01120c5c18b0482142c022807f11d610f403a846d05220efa120c18b0696141c1208045087b4a9c2a64241808a01fc120819d00fa1a1c2f9424188da01a42c0829111fe0df4120880a841f03fc107443b80e20dea141c1c3062a28741414435852211b4341442fa54e0c9a094c0670251107603a8248841f1a247f741b980fa166c10781b881c3141407043f3a54e3a0a1efd2a71cf90f2e9538e1e877f25ac42e82410fdd0ebe03f85f087470c0c8e0439b80ee4baa1bdc0330e461f1c3d9891b049219c411f822d0c790dde36a83bf0db50d4617f8ffa84834bec393824086671c94405846d11fe29dc4b541c983921722192c29111fe4b2442f41a9a54e3a02022c32500fe01140ce8141020a24140d4832580fe01140ce814101fa0414192801b0afa006c2ee4325805601fc022819d02820404082832500da0ab439187a515fa422444a870a864b01fc022819d02821a3c015810100da0ab439187a515fa0dda17ec01f002e3a4a117c06f00c63a420e8c017003e382a0a0c1a3002e007c0a0807f008a0674344822e8347050403f8045033a0bf40958075034600cc0e8868f1e8a1c6c76885fb1e8d07460d1807f008a06740a082fd02561a240e88a63150e148c282875f1ee5074603a868f089e3d920d1c2fd034625140a041a380fe01140ce814105fa04ac19281d1005e25d40d1835106661a2438d8f6a866701d4148846d0d123b7417f833286a3384412e8e0283a30c9403f8045033a050417e812b06a204240d180750e4a1c8c003824910161fbc3cc873d04be0744709435180ea1a2476e85fb1ee50cce50192fe864b1a3c0a042fd82820a06156806d00560d0417b878a84ef001c39e872510b211bc14c864303a602520e8c29108da23fc97f809510ba08cc2d882fd03a2156c262851284bb1514531414180fe01140ce8141002e007c0d18e7c845f068c74d414180fe05047998f391e6e097c03a8293046e1e642ec92c703523cd453c8f2e828300ac1998140842f17b48ec414180fe01140ce91d70aea4784543850523d605042ec8529237907ae8e5854520b503ce47591d4808b056c02240c7913a3cd2043c68f1eb9011603f8087008a03cc063821700e607ac008825d1e8e10ac0cf8f4c842f11247af842b002209740cf8f6083d701cc0198173884e004439288470fde148c533840a8293125427840fb81f63cca063c045018e007c4a840c7818e03cc0198045010e01fc0a480730e461e940b9803300e6236c39187a51e72085c2d48f6e829311240a4417386a23b9a07dc07f0255031e0798045010e01fc0b9822f003e3d0c6b183ed03d605743068187047a03ec17880c70eea2a3c26c8f4b121e3cbc1b1849515bd08be043817301e601140c3827700e60fb40f5815d0c1a00cc11e87230f4a08bc0b882f10746057a13bc07f008a03cc0b980331ebe3ccc975825f00c209220b9c04502e6007c114c01b1da105ce022807f01e600cc0b9822912a108be6b68d610cca1ba2114c087008a03cc019807311b63dbc114825f045d0796534841482e73b547af8f33089217ea079c045010e01fc079802504ba00440f28173024209dc039872305021e9419283519e5e16a47a343259dca1ba477a428180e6004412e80250e46236c3d2821725663dda13bc01100e2052210bc0731dce236c778417383ca004412e8025006a061c091821700e61c8c3cc87a504ee1884008817284ef3b1c76785a91db1085e76a8eeb1ebe23747994123819615142cb84ff02be048c55483d5042d08be391879911b6188479c42299da2236c76d41e59ea23cc4039816180220974012824881e70114079801f1ac6006c00f8045010e061c0f28ed107da05841978ee71e960c8c79741e5803e3d02079c04501e6) (q (ReplayFast.packedGroup 6 0xa4c3cc87b3046e212c0a9408d87220232023c2eb008d02ee00c80ba85e3019420842cf80321aba14ec01f0d0102fe2f380be801b188c00641a582b60692055c01f01550a3e0368958850701c448d427fa2ea09de34491aa829709dc0a5917c84ef1a341774247871e3c3a122c05311b5090e3429060848308c479041b9837244a211fcf770d0a3de2118c6851e3d07ae8d68685235507960e382930522267a0f1d1350bfa44da0dcc68922d5069e346868924fd065e6c580211de9062e3468689213905c6346814b8d1246d2092c68d2359046608285910a35045e74686851d1504266e586851b9103f68e180d78d0a471204ecf230052411202ac0551ac200a46c140558042008c7724045888612141508e8707263ce2012c025000a275a012c025000a260a012d11f000b009400280550316011404e801f002e052a04ec125003614e2012c0050036007c0c58045004a0c440288fe6804b0274068807f033a001400d8017003e01540228025033e0fb407e92a701ae38da07ec01f002e006c0088025033e36141cd8d5681b7215c376409d83160154002807f013a0672068c005003e01540c589c2813b006c344865b004b0c542d487a10f464a6c3e28671046218f2002c025000a01fc1478054807f26fc31e402580aa01fc0128033013a067401f871b01a100fe03f8055004a00cc04e819d000a062c02280cf007d034602a818b000a049201fc03307fe01d400386890eb249a45318a87020a159c282901105fe04640e181b90a9d009601f802501fa0c1c0224025807e042400280550316011403f819d06c60274012802f0a8e034409283ed02420e6c6ef80d782e20cd2068c1090a8e4224953820520d238ec2bd80f4813b01d406887230f6619c41168248807f011404e80cf013a001402a818b008a01fc0ce8363024a040c01f8ff5032e032c2bd80f51fd100fe081836305fe11fc92180cb0a8a15ec2c78597007e14143b98689087902760028055013a00bc284409d80aa001403a809d008a01fc06b819d020a01f406b80750d7a036c0cb8277022d036e38e8763000e1d64543850514c6148c17f868902320a0c84a40d780ea0d8c39187b3050e034417f822d04f23e3a068c0750e461f1c48d863d047e092204ec00500aa062c0229089200a00bc00392dd0cd6220a002c045000a033c0228005034e0e6c06b805500fe0674436837a800b035c06d800501a2027402a807f1f1610ec38d819c834f001406881a681af036c00280d101ae027402a804500fe078c0d383ed03ca0094090839b047a3a7c6ed87f902e20c4417887990d72107c2ec82cf23fd0796022807f00aa0274068800501b6078c0d3839b04be079406585a110da09220f2c3051d3d069e1d7805481b7062c03f8005039e0152002c00501a2035c04e825f00aa011403f807501b61a240d381e5019615142d0819d06c6071c148833f254e38b20f2c02500663fec6f183ed073605c41888334834f4a9c1888e410e7206720c0c363033900160c0800501ae097c02a818b008a01fc34481a7060e06720d3c363038e0a449538eb88303015406dc25f0839034604e80db00aa097c31087970f8a1e5494d868905fe062c03f925503020014019874f14c603440ce418180fe01140c5805504be1a243108793210a49543cf929d0b4a17ec57e830f00e20aa40ce87550e9e298a06dc18100aa097c31087970f8a1e5494d87990eba0bfc06b804500fe01d42fd80db034e0674121807d0b422a1c17c850506ba091a0c0c055013a062c022807f0302067412f86210f2e1f143cc92c70d120bfc03a85fb034e0aa412182f906ba423c3c483b1091a106a0d3c79525361e4c3cf824505ee0b320c0c25f0c421e5c3e2879525360bfc03985fb01b701cc06840d7813a01540c587ff04be015403f82ff0c421e643ca879725361f1406b80db020a067403880d10e45036e02a818b00fe073a06bc05504be18843cb87c50f2a4a6c3cc82ff013a01fc03a872301a20674082848681a30d8c1ba863c813b0154017831510c6237412f82790316011403f83bf00ea01c4149819d139e494c953871b1c4901560ad8054811f03b40c083d507ba034427b867680ab011406b805501b6090202ac0db011e0154022842f04be109404e840681b701541df91bd034e023c14881e50ff2234406d41e5834e0154017807f23ae01a446d91ea834f062c8dd818b00aa478412f808f084a02748f3419fa54e38820cbd2a71c51052e9538e94811f011404780d7803e005c1ef408f808a015404780d700fe06a403a84710526065a06bc08f077e0152047c0550316011403f91e123ae023c7ed83ed254e3a140348291002e472c017803b0efa0aa48f6895b11c612f433081a50a820a72047c07f23ae472c02a802f008a006c03a87250e4621643d9842f052217a43be82a923da12f433091eb0cce11bc3204055831601fc02a8033011e119c2008527072a097c039801b000e4b7411b82930295023e047905b00aa01140f5844e811f011403f80d700aa0c9404781eb008a01fc0cf81eb0481067e212801f00e200cc0d484f1033e01dc4ab844504fd067e212801f04be067c74540db84be10940f281a6811f0c9402a8045085e011403f808f01af033c0ce408f852201fc8eb80450066023c7ed91bd010a0ffc11e846d120e) (ReplayFast.packedGroup 6 0x45ac09390b280bf017c344928480bf017c00f86890ce63b1202fd22d0162017c87040f9800603e2090c48d0bf903ee1b2837281f300f4078c4a30d1a02ce344926281071a347b140038006016e2ce815b06da1ad434d83768007056c01e80030196020c02d80b3229e44748a88e6304c2443a059c03d0196068c38b4083807a053400581b500c2000c01e84e707fe020c059874f0d120972059ca870a0a000c01e80290166398c89686f3229902ce06580290e4602cc90789a124b902ce15a80290196157c01d80b28197124c74880172259016e07d8f28808f40dc002904a8007056c07c820d0006151406582730b2e163c0af856d02ba011c19f8122808f09cc2a2812102ea10cc078841700b612240238274800700f4106800301f205040a2814723ae45c410b911c828f0b740a281a323320a3c8cb41459e52068c78a4141a06e068c82540f98006083401e8151028205340ce81b5129a148c01e83ff095a03e4328830f1286094c1158a90828308340a8819d129a06d4001803d07fe03e40a6800b00c206d42a0853b0a4605440f780290ca21c54187897104aa05141b886fd02ce0bcc113822507861b6207cc74f0d12415a001c76d007a083407c800306560504002914f223a40dc1d081510672067416387be8283443c00f9180800700f410680f9036a054429d8541033a0504001851f078a084421980f10321000e01e820d01f205440ce8141036a150429182270a0215ec00141418ac205dc1ab920f2422049e1b1805f86321952001c0f9086603c4179841900be016c0b3848d091209bc0dd800304aa0aa4164829f02c61492001c30f0652000c1e981c3054503e67a1801f1e29000e0019081210641fc0b590368007000c00081ef0ad6051a022c0f9208100f6022803d024e03bc093803d03e20112093c045007a1a2402cc059003e275202cc9c1226d00f60b4803d026203fc0228443034a099402c8121024e007c8939109224a40c424d83f10032015472e4127a23205048b64059808a069413280ff007a05a409883ed088606d44a685230a76150410884330832123426e805900b6017c0b3826f03be049c0dd819c84cb3c3c00f8f2e83770004132801f224a06ec8184265a0a647040ddc1ef056a051432c8552834b03fc01e816902620fb40228443034a06d44a6853b0a820844219841909ba135c02c805b00be059c13781df024e06740dd8219928a007c1c741bb8832123407f81b50a4606ec10c868920dd08661ac83028377007c1468419091a000c00081ef028a1d8429580c50552095419483b906c60cb41fa8a2e824f2a1c2d08213024e06ea0efc2190c8e0f4c1e341a581fe00f400581690262011409081a5060a00141c741a581fe011422181a502a206740ef801f0282243c8239189093609920efc1df03ce26a482041df8512077c4d491668513445424d8358834b110c38d80828183442c00b8e70807b05a402280030002110c15d800d06ae05440ce8301076206944a6836302ee07bc25682a905121ebc3a3839901820c6401e8dd682ef05dc48443b1860200142f14301803e004c18043af8b1a26d2114c3af04523c421d7c01f003a3b2a0b4c94d02d10dd63c883b7053a38821abc357003e004c6cf4357a23200446dd41a5925606920b4c16912310c16786801f1e4907460e8866c85770aec6af801f1ac50aee00880131e21079e45d904683b7470c00c8e8a836f36bc009916c82d301140b4818b2062007c82941a593f2442a0b4c04502d203f400f83f682d305a43a9413383b604ca0cbc0171d3505a60228443003e00640b48151033a07bc1b1868922d645942c1835682d31a34736413182b605a2056c68d213501161ba8045000a091c0228375000a25340568131032e001488c419780de0ab40fd4131851a40c2056c04506ea00140568979224504560968fee81f31a1482140ad80de00ac122409d88d60c1203cc1b705760f9a022c09d06ea011403c8f0f1e7218e47974079808a24b43448f1f0c723d32022c94d032e01140568079022a40c203cc06f005226c403c40ad80de2534221905d23e646fc01489c908da3a1c07c805582a20672022c19700de25340ad82c1049606941e28541077612ac10884ad0c02015420c82bb036e0d3c20f880709be0a7c1a4835500f2011482e4079848a054c88c404580aa1c743ad87250fde46fc8918dc5066601141fd8079015a141409881e6872b47d412291c2832f25340cb8689072a0e6e84c90410c7241ba1cac68900de00a44d88395048a0e6a1cac06f00521c9440589b10f321c5434484432502489c8b2869d0a2215ec75f8205202e188412b825304a2054418782a9073206720cbc06f129a056c12581a5078a15041dd84ab095a1064154841f0d120e5484c906f032e09121cac06f005226c4392880b0fde0e5453c839b82a644da1cac443244e0fec14183938a0a2a1c0ce437592320dd41c9894d00520c821c9c37500520dee4a6818a86eb0dd407e875306eb01bc122832f00de09144f9432fa3ee1a148fa432580a629e2182c64d07f102762f7809d05d71b7c791409d85d60c144a6809c860b01bc17cc24522ed0bae1758029129a1cc2175c06f048a25f20b4c3ed065d045631c905280f32a1c2d0810514c614142a08dc51d0e0e1c03c8fdd077a05a40e1811482a7))))) (q (q (q (ReplayFast.packedGroup 6 0x396a001c94d0005003e3448e6a8007003c06980a301ae034c0118037001e017c02d82ef005e00f48ee91c300060e541c681da807b003c011803701a6017c02d803d001e008c01b80d300be016c177831d005e000c34291f1238a47dc06f805311b6372c00c88691d19016e06c8005005e056c01b83c522324474891805b06ae236a06cc15b078a016c06c40d5862a00bc0fd871d05521d8c50e88ce81a703b4001802311c61504291895b097a003c0b8814d00fa046427280d501a60aa40f68144829b003c01180ed02e20cac001818b06f200dc18a86890d1a1d4c17481a71012498c94180df06c611ac7008b1910d2121207bc019066503b6011815b0006238c2a0853b006e256c25e800f06560f1402d84e50422138c33082a901ee06740d780ed00e201dc002800d03f60a32076c00f02b60f1402d87310d1203b20a2c3e9031503de5438697150e1684082800300fa238c2a0895b097a046438d869b0d42016c272817f0db6075406a835b057a084a06cd04522ea36bc8bb88172211008e00780d90046028e82290610d0a418c002903080470364011800f22f2098c00291248047035c011405f80ea01c413e40238046036402f80f7029a43448e191dd23fa12a405187b3003e007496381451fc10536157894b0f424a6c0a6803d055e252c3d0929b0f4a4b1c03a82cd029e09b401784a90e4600747f1414f800603fc10292a70af623fc240414d81624a4486140f7855e0014893800500be252c3d2879f260e446488e92c7000a00bc001807501ee000c0a690cd1f3a014c00e812c829b187438a801d071a387a0a2c00301ef03fc10292a70af623fc72e40df8f0e1d2c3d2402381b2003c8b690b500e20cac02f917101be36bc0db802305f1037e8b6917b22e2037c353814522123f1485a80f722ed05168b8916d000603fc28f92a722ee0c2424282a1221211ac149814183062b2206fd0b522da45c406f8fc522ee0074038800300a604b41c6874505e239ba07bc01d00e2000c2358053025a0a4c953874525e239ba06fd17122da000c07f92a7090a0a848bb8e6f08d60a5455740d981b2003c34490510316001482040d9801e036434491b30d1a4a14002916681b3003c001831101b21a240b88323097d036606c868901be03b66db90c1231646ac011807100260a944f381950e4a119440285050fde115c8cd83252361036634480d901bf0c8c00290b081b3462c02983c500b5003e001882300060d9c00780d923b6470400791f30c72449206cc00f00060d9c344926124564a0431c9166814b1c9c4b4400f81ae003a02dc0a50369003e02d800f05d1035e188800280b7003c001831100b502962a0853b00060b141ec405b8c8a016c0ce400f80be003c052905720a6417431c9030814b1a241cd908480bf208c001400f80be000c0a0800901fe01c406b8059001e449c8ee91c323fa160c1b480f51d1602946e4802313ce03dc98c87770552123406c40a5830e03b445482bf091a22e415480de801f03fc02c875313221a341b1807101fe00240c380032036051400782ff01da2994454828b029a02942e585ac829b03fc0018317115e0e0420984fa8283017c00180d70282449c8ee91c323fa160c1b480f5080d05060a08752801f498c700901b00460bfc00789c88283000c953814100b226440a3c68d028b0d8c0388ec520360a44447414180064a9c4c883630d1a498c762857101e9035e02f868901ae0f3425186850c7247da098c46d259623fa093ca6f05e1017e0ad805e824318e48fa405f800606d42a0853b00be061c1e2835307b2084420f84e5086606bc25683af00c201dc1548121024e04c40118dab1bd618e46ff41318e320a0c94d912723ba17a47454127a26e488491386251bad048600183c507b206d429d8541042210cc25682a9030e0d4c27281af00ee018402f83af0242049c01186891b8a36fc31c8d9e824f1a2438c873f25360a1419383a51cba448c178911c824312b415481210d12050488c405f830e000c07f83ed254e06d41ec853b0a820844219805f0669048601186891b7503e60c5832081671a34838405f86aa4cf201ec6850d12477a005d139003239b2001c03d000600dc00591dd0016000c01b803d223a02cc8b8800500bd02ce4a6803d000600dc00591b9223a415c01e80371e6600a40368037003e1c8c4d091d88017000c01b803d0256002c0018037007a0ffc344874f0495002e001800b007a00dc16e400b8006002c001868d007a02cc01480370d12466c908806d0e46268492f400b8d1a001401b800a816700dc00f80110366484c0988dcc80bf1a148ef400b807a02ca001c00304c6000c48c805f00060fdc02f800b01f2000c09082ef0d0a470c00f8145020a43443428126828b007c342812703fe4342093c60f23dd04868be91c50242418c08186bb1d1a15248f84121803e0adc09090d3020a05f4232859f23fa252c0a787a4824301ac19891f0801703e4001805f07ee098c0ad81ff0d76002c48c8061024e051409082430cea0c6c20f84590d0a0ea47458505019a22fa090d053016204848e14145929a418a093c029024e0ad40a0801f01ee0ba20a0c03b1cf9049e8e28e8d003e19ca02fc05f00060dea090c1210635017e0018919000603e4346815b00bd048e1b1837280bf07fc35d805f22d2) (ReplayFast.packedGroup 6 0x95c0ce82010d0a076c0a342019d1a0bec8fb41f183e21a148f791c303163a2a0f8d1f11d1a47140c5c46d09e5051e1b48327038d023e0c48443029207c4082819d00e6040c07f80091326000c344868d087e062c0d3924f00360bfc01884e10716051c95887b31c02095c04741f1932606240f8887104ae1a24346928300ea06a42f287b10ea507c64c981890292000c344868d0a2a493c24a81a70ea6109441e81f083eb116c09641f1a54e3b120f6c0ed228506a618881488313056c0f681f103ea06248ec91b90292000c8e3829323ae10940d491db10e2095c3cd92a70a6106a61498669017606a20e1c427004e070a0c4c1ed03e20524344925f0d12484400f8003246a0a4c100819d00be0d8c23f81af0ed2071c17f8027210a095c80184e903110806344871b150e400c28282ff0d0611dc9538eae83ff48343358fe483eb07b41f181f184b205220a3c689028d07b64c680f083c71a3491b41598e4626820a4c1591046078c0a49253007a478a0a4c14903c60564411857f007a18e48dd41498292078e0f6815903c600f42a841ed82b226240f1803d0d0e18e48e141e382b2208c2e9414982b2208c0a441cf803e078a0dbc2930c85056625d88f302b206dc0e791d5223e21c412b82c3237606ec8f141e38022373a0e7c163036e21c412b82c302b20fbc0e780c90377007c14981bb08d623b431441cf91e605640e741df82ca11b44af41d58062005c4e6409b8dda026c54041d197962f343ef41b782b205fc47981b723ca47248ea91e3237611ac27991e081bf005c06f41b782b205fc4798143039e01d434480c907de116c938846b09a1056634788f3036e23ac43882571306154403a86870526470c967801f25f605620dbc68f0cae1a3c0bf88f311d61a1c8fc8687036d06ee2ac92c7088106de1f791f508d613cc8f741b5803e00446e641b1804e159447e41a580ca06920c1c0310305066e2c185b508ca00241b4807101c6088c0cd41af80e24c3433841a588ee1f4a0d1c0270e4505260a4911e82f311dc033895680bb0d541a4827100ba05e42b78056830714dc3dd893b0c050606296804f123e487a0bec68d249d05d621284271bcd05a641083f881db1914076413da28a000c31740ed824203b4001839e81db04f4051882302d244bc78b915500a60ad403686bb1cca03b48ab41698146208c3478f0f2242446415a806d00a61aec72e80ed2245059e17282ed09b504f6090813c829300f48a4413da2361a3c89e41378af61c7a097c425113d0486026800180024494000850e8153148c16c400182fe000409b813d015205d40b4817d025e0ad403a84950886059c00c81211cba05440ce81ef0aa612d43a383f50305048622181490242140c0ce852302a207d42358e68825f110c818812f024206720b3c16902cd05f615a91190292140c291851907920d7437586dc82eb05a403a84ef0a6608a209bc17f000202a409b813d02fa01d42218247005a04bc0ce8175024214cc077412182920d8c090417582fe000403a802d09dd04be15a802d0d7a01d424a84e7030e298c2918519258604bc94983c9075611a40ba417d8d7a01d424a84e722323c4401682b50292140c2918519258604bc94983c907560d8c2d981758fea25cc43b4149888615ec2d08181110d04f6054813d005a246209ec17f00021254054813d00ea059c299801d01de3f0c1b281b4827b446489c8f1106ca078a091d2a7001903ee0138427029102a60ca8001254e01d40548e5d003211b454088010fca1bfc89040a9a54e02bc03a86890cba06442368a8110021f9437f9160808b009c276400187c600040ca817f01f623cc00c804510de0d3405481d11cba04f4718404591e607fc091804502ea173c0d883b282eb42cc09e912882473c84346826481f700040ca817f11e605a40ba823901f6048c32f852302ee211c2128f1882eb167c0ba806d12ca05da0bac081036d04860d1850281f7173c1b982308197109c3b840138a0606ec2804001832a03ec0008013003a04846d280cb1f6e09cc953819d1e2a05d41b1911c82eb0ad42508174824305fc479801903fe1aec0e88e5d1c860d8c73581af0a3223d400540fb81f6447416e80fb834a05fc09086bb02fa03ec091417d82fa197c2918177048d048e89490b31e4200b409141218d7602049758081069a167c09080fb8d0a449c78f802d01f504867368f211f86019c01684a1056a1f641a08747024106960d2817e8387298c54381bb8a460f920dcc99307ed06de1a68240836b3f0476581af894217f20d2c1a50d0a1a3489341a5914206e20d1c5230a3106562f19118832339ac9538f1e8307200c540417f931227620bec06d00ce381a0bbc02d116105d615386150a3105a601680311dc5059e03a84ee82c71a3c4eb415f80ce11f208dc033023505769538e60829f1234100414da21201fc1fb41458a0a115a08fc0110042047c4db40df81be054a090c8750189026600c809881db11dc06c40a381da028c47581198d1e03b6051800323aa000c0e740dfa58e169a06cc6691085035e00282ca807b1a3c01e40d380321b9201ec00301a600f416540d380060fba051c0a301a3000c16540a380060fbc01e868f0d0e449c068812122f500f600189d90006001401e805b8d6e45ca01ec0030c720322011c01f0032)) (q (ReplayFast.packedGroup 6 0x3c046ae859d1e0608147648efb103218140b44037800e0084066805f006e0d8c549871925361c3c6b5884f02560e5c1ed842b04ce24f402580410c610336003802101b2040c0668021020601c438c929b0e1e0122081c0710b3a08140a081490062009c6ad8d5902060bfc35a886f0a0a0b6c6a6414980e22a4c38c87ef25361c3c6b587d302ce102a0a0cf471da2358c13382ff0281036600381e0819b1a3406640498d1a3de2003c021005a001c0ce8a950d821ecc3e380490e1e03640a48497127e15ec102816500d635f417f815282cb1fec45a414981b21b043d9870f005a01ac087c0dd1bd1036636087b30e1e01ac906849701b101260108007033a012436087b30e1e00b454a87fb021e125c23d88b50291043e347925280931b043d9870f009211ec90b40498d1e482a003c0210092043c036802d07fe18ec00387ef25ba05940b4868d1b364414486910082d320840b488bf02cf11940a24165805a01b400392dd02ca1a3487041658b3a081486c8f9f1032363a087c049004200b4035810f01ba1b043d9870f005a1e6454a87fb243e206448f81d91fd5043e36087b30e1e00b454a87fb00d6374c3d9870f0f8e054c17f8d7d07b60cfc2128b1281bb01340b940498042012434790d700da00b40ac90f680930084016806b0e2a1cdc36087c70f662a543f787fb0886059434783630e1e0fbc213840b0fa622d442385b9093e123c2aa815305fe144c40f88251056203c23c80dd0d1a01242c2862b021d054e0a982a90505059601086c10f661a3c0a441538c7a093c95841498e1e37c20a3c68f039d050e3468e588283009c9584131927a24946e740d9a43e24f46e940cd805a009c6b74037804e186a010c037019a00840ed40b58d1a02d2066c68d006e008405ac689249d028e03a8784806f0344010c0370042446c03cc0030c15014e23b80cd10b900de01b80211e6246dc02991c70cae47348e4801f00da056c1bf4053804200dc8e691b7003e20d48e4815b069a1ad443785051cfe11dc06683fc806f008401b8003018d00de010806d000601e48f191e123760a4c31c805323aa00dc8f282b50cd20b5423b86bb1d0501e60108551014600dc0ad86bb0aea000c34383ef23f23a2c01ec47701b1008601e80210739017602e82c100f1008601e897502b600840a3803d0d1e02d40988151028504c60ce806d028623ec00f825b02331b0c09640b5828e00f413d4021807a1a3c01081311d41008601e868f028e0a4408c806d0542121401089af0e8623ec23681df012602d41a74021852201b48ff922f246648c4010847702b2059401487ef10b241cc1fc864104d2189c0a040d980da0ad406c4147807a25d40ad803d073a00f40a3886f02f5051e08c806d0cfa05ec2ce86b50a3e1a6c36d835d0d120d445324119803e005c747403d82b6000c08c81470d1e00f47ae41478232000c01b868f1e2e3da47a282351ece0a4c35d8e1102ca11dc39941198232000c0b1868f006e01b400186bb05fa052490c92671d6e0a449368147134211dc87c81650bb208cc08a885910810526001868f0d760bf401b816703d20a840a389470f5a4b7411d823704ae09441b8868905ea06ac55c41478d7600dc2d183450102051c10484af07721b2a0a3c5a310f202043ea81be8043018c00b8ddb2462008444482ce8263000c2ef412386d20e5a07dc08f1d6103d600f80171d39023e03381d4808b40641268ec0806b1c8c290400182b60002008c689249900060a48003002200048e68149000600440008455031246dc88d801700ea023a000c149254e00440c4844300ea0004161887104ae06a40ce803505ae0794022899f052226bc3a192c7237e11b42eb88fe808b06ec17d8e7c806b01d472e91212232448c00c846b025a109414a87270262022c0c7815e8003052402292a70022062422180010622067416b803523e64a9c16b80351d0e4a9c16b8035237e11b427991ea806b290c03a80351d124704047c165025900d61498075006a08f424a8a810e5e2524400836106be0aac96e8851046e08ec3769329067633443ed4045802206240a48003008a0b0c43882570246023c07a889905da198424680fb254e267a07dc1f30f264a740ef80df1b7503d64388257058601d40dd8153034636ea047cd9f1132446489182ed08d61f8430c4045831201d400881490002048c047804481bf009c261840c811f05240918189254e01d4521808f1d12355407d8e7c811f01d40478dc70fa64702047c49501bd01168f98dc501f646fa008c08f0312110c0a4800300221a248a292a71d4e481c02282f506c60e4c21a404580061a241d680f505fe15ec1028ffa802305240c48443015e1a24008887104ae4a9c03a81a9033a0114039811586c60792022c68900ea06441b1865d226e4594096872702bd00460c48001002201d40c4844302920c440ce92a70d120114039c01f032d01163448363254e011412b807325023afc93c818b244d01ce953800305261c3c23f87690e4e0bfc096807307d641ba039c115202d00460008689088605240d4819d024601cc008807305261c3c0d78727004e04b46eb4011a50200446ff4045838e06b41488ebe802312540088044811f056c04781490006051c0edd1d30d0a47420a3c08f07ee062403a8443254e07c413188710352) (q (ReplayFast.packedGroup 6 0x1a24010409f80ea234a04ec68d0d123b12046c07500ce3a42043c01902f1020e07f807a80d71764963806a80f701a407b406b803211b43e688fe80c71e944ca40618032019c391405f806600bc42a405d81c63be2025c0670095007600e88c480b31c0c046400b81ea002a011c0230181015e03f819c80ab01b40514053824207b2026c10111e50006000800680970a544b04025804a091a022c1cd264a19e2012c045000e26248888025138d01160038003073e06e4186807f07c60114344913722ca0ed48b040458096446201dd039000640d2013ca93006d0086001924e800f008400380271e1e011401d911d009744841da91228077008400380271e1e00b401d804507ee167402685030d6a21bc29185051cba04fc8904045800e009c88c403b800e009c88f80071306009e0138007071d009e00389930042001c0908027009a0ffc3448045009600ec00e805301860852029c01d0ac2124c7db805d0a3e0c2c099403b809a014c0ce8a63015200ea029c02d00d62a54041803711b6452a025c0070bc501160108007009a21bc35a806d0a0a44dc32e802d067a020c3798e66807700b48a5863b006f1fbc3fd812e804f058c003c007004e09940138219000d009e003801b003e008401b82d71fa6009c158807b018646e201bc007004200dc013803b0d12030c02c403b803e0f0201bc0070036007c0138037008a1aec07f803a808b1a3407a403b8d1a3fc201bc01b003e00dc10786ba806f007c00d859d002e021a013c007003e0fba003c007004e2462003c027000e3cbc01b802100763ccc0ad8f3900ea0dfa01dcf2f009a1ad41a686bb0a0a38240298f38800f00840038027006e012c02a815b008a0544051803a808b009c0108007006e012c02a815b008a067202ac15b069a018432f86b50ace1aec3b588c3038221ac0ad86bb07fe04543b4868904ae3bd40aa80568097009c4a240458d1224dc7b0805f023100ee344893703ea3d8201bc027018e0784013c037004e0084016803b008a012c8ec849708a100ee016804b00da26b43cc85f91d0e07cc12b8251055200ea025c06d052626b43cc87b3046e212c2e0404580d60154414403780421a240258037008a018a041c7250fde056c1ed84250fa2211a031d25f0342109493c4045806e012c01380210d1a01b43449283005a1c943f789ad0f8e1a242ce876b220608140a982ff008900de02580370041012e34492270042009c041804b135a1ecc04e804b00c502760a8870f0339021e1028e208107008402686bb00da018e4d687990f66027c12b825105521262025c06b00aa08ba022c04d201e1aec212818d0d1a0fec23281450089009e0138021009646ec8f1803780da00da025c3ef00da1a1c8fa8037805a0562013c02100da00b434780350191003607191de801312840b5400780120d5c0048007004e05440064027828e00260108009004e358400380371e5e070c48c40378012009c79a802700122272013c021005a0024003802700de125c0318105010600dc29f91be806f00840038009004e018c04180370095020e6dd8dc508d602dc40087e50a521414543810880c7125c037802d0c3e018c22591be80c700dc23a40278012001c03189531b7e476401391d680c7002407980090042001c165834510f21234232804b030a370c03687d2809736ec8df91bd004f01b414989ec8013012c00480070042078448c8a870e36141403a8063004e020c494840a81073b444ee8f4880c7358c6ac8d6b05fe02aa025c04b000e002401080631aca3d0c0e1808280c70414040834d0b3e140428185050a460e24013868d01963d3a025c009000e0084043868f1ace3d140408f671eca0a4c0d84009800e008402580090096001c0108953020a0274036802d0d1a018a04ec06d135a1e64016863b0fde254c543871b0a0a07fc0ba88be80c7484c0b98dec809700840038063013a1a3c24b802d030e262c025893e813b008400380630d7a1a3c0c3802d092e262c49f85b30c761fec03682d90342176c2ab84cb0b0e20ac0e888b50c12047a031c021000e1a3c016806d0c7626b43cc82cb0fde018c90592531bca0b8c149866b08163aac95680e11ff9018e42c80810b460d1443c848d08ca04c49328293036e23bc539404f80c605da025c5b30d1a0b640d08df71a5e34b42ed84290996287a004c49700de00b408284ec800f001c1ab800880830b8c17086788013001c0048ef900da00840168d8d21861ea406e90c88013001c01080091ac2010479980711e5e1f4c2358f388083001c0048021018e358401380710e4a1fbc5168f2f117e1f4c282846508ae2442004c0070042010400486c10f3205bc405802d00e2012c02791bf084e0684087404f921a46f401b91d6809736fc6dd84970ab23712004c0410042001c004804b065e1b043d987990526243407191f0809705bc3fd802d00e20ffc26180df108e123429180b880131b043d9816f0ff600b40048dcb01c60a4c6e240099b760ffc6e1842d0bfe103c00488f48083008400380410d821e640b787fb009624341f791e1009e47ba025d1f50302478a020c02d02de1fbc3fd8dc11b76370c1ff842d01d500de24b84270139001e00382bb000e008401b81470b1a030c0da4037828e00342c680ff0d75001e01083ff000e00dc0ce868f0962) (ReplayFast.packedGroup 6 0x18e10681708053003401480031ce6000c8868003002e0a441cb81af06ca42e43b591928053000c0068443005600a2023c001008e1cc2028c01f01e5011e3468689001a01fc84e402b8e2e09640a5401592fa45da006c00d002a000c015813d0056000c02380050e3600048b780771f91011e01580030002008406f402b800600040158063008e007c00d80eb00a20014346806980160e1c7f84063806200cc014801d208a03748238e3305fe01a43cc851c808f00ac000804700a201d4391879900c6001438d91870cd63f1a031c03500bf1a34914403580ea00d2028c05d22d9011e03a8725021e00dc8f591a70d1203c2015c001023600ac02380eb2216043c88940478236011c012807500a200740648725021e00dc734846d0132262c2bd848d01a6148c06a903a808f009403e80752066014400e837500c644da015c05d2211005600180010e2e0174097800d00021c5c02e80150d1a011c015871b070e03ec8a94047a25a0014909402b80ba1a340158005036603cc0478f63003a3ac2015c033004a454c06485a122961094009401580021c5c023805c801b000c0ce800d004a001c014801500560174175871700be007c8b6402b8006001c01480250152001403d801f00561a3407b402b803e0014156802b016502a61b18003000e00a41758717092e017c07381e7040a07bc09b405f9526030a00ac003001a001c0ce801501bd00a6014805f05d500fe00180de802b001c00180a9002a16fc8bf4015800e00940018015007e017c18a80d720f102a61b18007004a000c0548015015a00fe01f8716815b000c3468126815345fc4dd8f40801b0004006403b80e2007c01d403f80e2007c001916f231e00ee3618102804f0174002803301ae00fc056400d81520674001800d003e009c02e80050d1200ec019807b807e03e201dc17d00b9009e0ce80a9001a000c071801f0e62009c13f400d861a000c273800d00760b74070807b003a39aa054c195033a17bc001805d01520d8c3448397021241bc01fc05d035e01c418a803e82130014001801b0212147c08f411784be109434f88b70fe2213420a85d90a46045c45f412fa27600140f1412d80fe0082095c0031e61049e00280f31eb5048e00e80d1003603ca08fc0fd0b5603fa08cc01d004501be016806f0489045e28280fe822b056c183402782b6009a087c15b06dd01ae0ad806a8193056c064401582b60052061c15b0185004e0ad8012806f056c01b410982b6067a082c15b08bd040e0ad812c8203056c35a40ff82b613fa07ec15b0a01034e0ad850280f7056c03d406988da01a400c85d9258e1c8c22680d281ef02947a740f58032086a015c5c700b900a6015802881e70a0402e4053804a010c02940f18d1a03c201fc03f045a09e201fc071007d03c6002927e81df000c0ed4047808e133a075c023070e039a065c46f0195038e8c8868922dd0386344805c81bf01748b740778036463c346866b23264bec06f87170ed601da06fd18f00ea1a3c8c68105025a45fa06ec07d037a3e0a013c031004d029e05392c901c5036614984f881af0a4c0d7800c81a302dc48c409980d2026205bc007016d032e14a809a818f19a414a8477003218fa05bc2eb014b0014012409fa25600149044015803e005204bc02d0c7501e6346805c805300b4014904880ef1a3c8c6406180d20a6405b405d80ba0014068800c80bb01e40064015804a00640ae400d801a005400281da802b446c006c01501ae01740638015001a018403b809700da01c477c4097818e0054006805d00c201dc00f800500661c8c3d98097052624641739314812f041c48c4077803e001401981050b3e140428185050a462464036896b0f6e11940a7406180ee067402e8579001a031c00a801f000a00cc3918a890e321ecc4058777012e0a4c030809f23be1a44799409f8336064c79f4097820e038c79f407782a20032030d1d901863ce202ec00d003b056c953400d802a00141658015018e007402e810500190176019801f00ee0a440028061020e1ecc02e8f3e801b005406383e1001901de7048327020d007600a8077000a00cc04b8105069600748f84097802a031c479800c803b00cc0918a00801b0014019809f01ae003407f8097003a03dc078409781ae003407f809f003e00140198077052203dc8ef8897062209f2041c16d0a2501de0028116801b003406b401d9d02382415680c3064e0292006c09f003e00140198077003a067439187b301060a44065800c8107007c04f80330e461ecc0028e8d064e038a03bc0050685007608280050066045c002807b01e1005611e814d018e005488e801d0c16009403b82b0803b01d40128077006603bc4c1911f0106007404b408386de448a00ec063224d005611e814d018e397400c8033223a11b400a801d21420df4041911e803b007438d860a803b00942fa8311223d00560638e5d223a11b403380331f66007488f807b020a00540ce40cd80da01c478540cb852211b406040c9a54e0a72063d119000a03f200ac09f2236397401980148123010c25b8611079e1654048406380660c7431a8063030500ee019802f007500567d9911d2246005409340c3892e1fec40584c1106d030600a881281731a3475440b788de026a055c6c702bd02a601985d08147005431a40218d1a)))) (q (q (ReplayFast.packedGroup 6 0xac12c80cf0076067200dc01b00020464033815f0e4e00ac34481032315006e00e800d06c6033c00080031c8a42dc01390b880330004001918f1cee461c01190be802300048b680011cde009c01f4009a3221a2401f4007800e000c0048011236e472c00191cf239a19a400e812b00da0ad4077820d238e1cac3b34011800e0024008812b000647348db8e7f239e00f48e540118012001c00191cd236e39fc8e791cb052a11dc06386ed0a0a215c42c80fd00d61c9c8e3815f04b2167c1034009800e000c05a80070d12002400182590022491c9039249246a00742358ea7052a01ac06d4009800e002405b80110d120ad40368003248e481c924803d0cd23a9c106923508d60882008c00700060042004c021000f00640038008803300bc00c801d0062006c01b91bf237a39f48e2829504b246e4521809a806f006400e8031003600bc3a9868904b2489c9108e9b01964842018c01900621a348df4031803a00bc00c898d022a1a3473e91b921860a54053401b80ce023412c8e9c801304840178019003646148c380090062007473880610055006e00c805d00361a340029229244617847a7402f874600660008019130a00bc0908293003e00e401b8041024a00cc00d8107006a3d7a020c00504ed00e601b805d000245d200cc0370032171201bc037005e0064000803900ba39ba01cc0391cf2006c09080511c2d00e601c891c806f261401b4039822e048201bc01d01a2109401787c303ae0ad43bf4031800e0baa017c121003e0004017801504be001402e801b0b260122017d1eb234e006c0798f6e803300040178019004e45da017c01900b900a685f805722090066013802300321a34014842511ca009c0068019010a00bc3b580cf016e01544918138805f009c4f94029a4ee43f493d8a630a4600340278f6f019e43f2013c477004600640338295004e00a4045809508461084212873f0e861e543d98857039a057c33c8641070a16ec169802f063e219c35586c70dc500be2dd87b3039a057c1d3838509ce012c37185c9110a4cc41b5866b01d900a6013850500ce11dc011801909ce087c2de80290082011433c885310ae216441f87830e86176439381f90cf60fe40af82d1084610841c183a7005e044408680a30c6626b43918a8901d2100c202874d0ea2028439687130f7a4cc418987ab04060ae413580fd0af600c432787010d9a0f4441c836b0dde0bdc359834680631c1c32487cf107100a62de829500ce11dc00c802903a60774286888d0fa61cb401883f90176021c3f4802d0e7e10e40fc403183ba223437a872d110a20ac389806708ee1f4c14a80190842109402c803701ea07e439f87430e7a1c643d98857100200b40188403080a057c32085a7074e04d42c582030c921f7201bc29500ce00dc3d987ad135a214421c8640806f0a5403381cd05a200e40748723128e215c3e4864080530a5423b8019006e07e4014864110b21c9c05540378e861ecc055402987221c0c2de821f00ce11dc00c82df09aa00a417183f908461b1c0af87af0f664a6c3938783005e028c38c89ad0806101407489330e9a1cb436286bf0e2620e432985eb0566080a017c5bd010500a63f4929b0155009e14a806708ee00641fe863f0fd21fbc39f929b107e07e404a815f0cf20b7c26a86c703ba223439680970fa603a2011c01900ca009c017829508ee069401483fd0c7e1fa43f7873f107e07e404a867905be13540ee816f00462232014c029005e069423b8295004e019400c84e70a0a03f407f857b0a4600dc044808b07f202ec16987e70fd24a7439f883f081e10240fc8679005a1324074857303b900de0d28477052a019400c84230842109401b885910e619e432093290b76010c3a087430eb61de43d981cd02be0b4c1b0835f0b921b8c0e280c1110a222c3558199043a00b401887130626055c10580470d620cdc0858112808f07f409d81128087019497981c9012900de14a80650e8a1c9c0fc92f3012a073416881cb0a2605bc08e8826805f000401480e1002900a60008019005200cc02e81af052a0a448b24029829600a438b802b020202dc28291b1005a16da014c065003246c48bd81030e4e02f2013c0650032139c1b48027052a11dc0af87af0f661eb43a387430bb221445568093012a4bcc33d82e307f20ff4994864109a616f421182df0a26209c412829b0eae1bd44198439063e12740fb802d056a0312013c6bd0d1a0cba011c72d01d1006e1888121003a006c344807100ce395a00dc689000a00cc039824904be069a006c001001a008c096800d0046011c017807f0052010c346801b062a009c91180b1106248a2013c00d0046011c017807f0052010c00d8003003e1c9401b802708c1010e3468025024244e4308809108ca458c14b8e6c8037167c0218081030e01fc017831502c21a3407e80d30a0a148c00d872503f609e43db8917108e180c3f7825f091a131c2b180bf08ba1e3423287fd10ba10c200dc01f003601a2014c023001a00a403f806700a60272021c02500860482029c06d0b3e01fc001838700a61a3400e81231dbd00a6011800d00fe00a40338071003a050a014c023001a01fc34680cc80470034023802900c6110c011802b0049008e06c814b0ed6008c0478e448047008c3b4406380c60032014c00d0052) (ReplayFast.packedGroup 3 0x35c0678104800f001c00780190022001402e8003004e02d2003c019001e004402e8129002e019c1498005001a02bc00386450006006c308804d08ca02c414381c704be039200dc017000a0174346809f242600cc01a400f80220174346801100ba0074007801100ba006400d80270bc5006e008805d001a0064001912b228e01fc067913b033a01ac3d980bc8033004400c805d001a000c8a0801d1cd244cc01180cf2159006600c801100ba001400e84728033004402e800d000a000400180792452492c01180cf00510046000801122ee0074008800d019e0062008c01d00220074000801b1ce2396c00680010296)) (q (ReplayFast.packedGroup 2 0xc00085ee8007002c000800705d6007c001802d00121094009800d00de1c5c2ce814a801b000400a40098006002c00f8001000e0bac8d3802700de39d438b820d03d5000e00180010011002e012800780220074001805d001e001400380b9000e00640078011000a0174006801d015e000c01980790016) (q (ReplayFast.packedGroup 1 0x1ab402d80038006002400580790526001c052800d01c2041c00f922c801b001c0684009800e000c052823f000e000c052800b00ba03cc00f805e8007) (ReplayFast.packedGroup 0 0xc1658001000a0022000c001000d0026001817e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34193 : (runProg 6 (evenMask 217) (s34193,get4 s34193 0) p34193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h85 h89 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s34193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R Z7267 u118 118),(R u1 Z3 1)⟩,⟨Z744,Z5196,(R Z7734 u98 98),Z744⟩,⟨Z1770,Z6088,Z1770,Z1770⟩,⟨(R u48 Z2457 48),(R Z6883 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7372 u118 118),(R u65 Z238 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5358,(R (R Z7844 u118 118) u123 123),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6324,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2891 u116 116),(R Z6984 u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4924,(R Z7478 u116 116),(R u65 Z443 65)⟩,⟨Z1324,Z5584,Z1324,Z1324⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6580 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7075,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z614,Z5062,(R Z7589 u98 98),Z614⟩,⟨(R u32 Z1521 32),Z5800,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,Z6766,Z2313,Z2313⟩,⟨Z3452,(R Z7174 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7297 u98 98),(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5230,(R (R (R Z7757 u98 98) u116 116) u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,(R Z6148 u116 116),Z1819,Z1819⟩,⟨(R u112 Z2484 112),(R Z6907 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z289,Z4742,(R (R Z7400 u82 82) u89 89),Z289⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5417,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1996,(R Z6372 u82 82),Z1996,Z1996⟩,⟨(R u122 (R u114 Z2992 114) 122),Z7002,(R u122 (R u114 Z2992 114) 122),(R u122 (R u114 Z2992 114) 122)⟩⟩,⟨⟨Z491,Z4941,(R (R (R Z7516 u82 82) u89 89) u116 116),Z491⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨(R Z2184 u98 98),(R Z6630 u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3325,(R Z7094 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z646,Z5083,Z7614,Z646⟩,⟨(R u96 Z1561 96),Z5844,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,(R (R Z6796 u82 82) u98 98),Z2340,Z2340⟩,⟨Z3501,Z7193,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R (R Z7318 u82 82) u123 123),Z158⟩,⟨Z942,Z5268,Z7781,Z942⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6212 u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6930 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z321,Z4804,(R Z7421 u123 123),Z321⟩,⟨Z1192,Z5472,Z1192,Z1192⟩,⟨Z2025,(R (R Z6496 u89 89) u98 98),Z2025,Z2025⟩,⟨Z3108,(R Z7030 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z531,Z4976,(R (R Z7534 u82 82) u118 118),Z531⟩,⟨(R u32 Z1430 32),Z5714,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R Z6688 u118 118),Z2226,Z2226⟩,⟨Z3376,(R Z7128 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z670,Z5116,(R (R Z7693 u89 89) u98 98),Z670⟩,⟨(R u96 Z1603 96),Z5956,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z6832 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3542,(R (R Z7213 u82 82) u123 123),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R (R Z7351 u89 89) u123 123),Z194⟩,⟨Z999,Z5305,(R Z7813 u123 123),Z999⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6275 u118 118),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6950 u82 82),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z357,Z4901,(R Z7452 u98 98),Z357⟩,⟨(R u96 Z1229 96),Z5537,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6530 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3180 u58 58),Z7053,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R Z562 u67 67),Z5009,(R (R (R Z7555 u82 82) u116 116) u123 123),(R Z562 u67 67)⟩,⟨(R u21 Z1480 21),Z5749,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),(R Z6737 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,(R Z7150 u123 123),Z3425,Z3425⟩⟩,⟨⟨Z717,Z5160,(R (R Z7712 u89 89) u116 116),Z717⟩,⟨(R u96 Z1650 96),Z6042,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R Z6851 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,(R (R Z7246 u89 89) u123 123),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,Z7274,(R u65 Z28 65)⟩,⟨Z748,Z5201,(R Z7740 u98 98),Z748⟩,⟨(R (R Z1786 u33 33) u51 51),Z6108,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6890 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z262,Z3875,(R Z7377 u116 116),Z262⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5367,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6336,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6988 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z459,Z4928,(R (R Z7490 u82 82) u89 89),Z459⟩,⟨(R u122 Z1349 122),Z5602,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2141,Z6598,Z2141,Z2141⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7080 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z621,Z5066,(R Z7593 u98 98),Z621⟩,⟨(R u32 Z1531 32),Z5810,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z6774 u118 118),Z2319,Z2319⟩,⟨Z3460,Z7179,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7301 u116 116),(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5247,(R (R Z7762 u98 98) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1827,(R Z6162 u123 123),Z1827,Z1827⟩,⟨Z2646,(R Z6911 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R Z296 u66 66),Z4757,(R Z7404 u82 82),(R Z296 u66 66)⟩,⟨Z1148,Z5427,Z1148,Z1148⟩,⟨Z2006,(R (R Z6384 u82 82) u118 118),Z2006,Z2006⟩,⟨Z3005,Z7008,Z3005,Z3005⟩⟩,⟨⟨Z501,Z4946,(R (R Z7521 u82 82) u89 89),Z501⟩,⟨(R (R Z1409 u89 89) u123 123),Z5686,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2200,(R Z6646 u123 123),Z2200,Z2200⟩,⟨Z3331,Z7099,Z3331,Z3331⟩⟩,⟨⟨Z651,Z5093,(R Z7619 u116 116),Z651⟩,⟨(R u32 Z1575 32),Z5858,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R Z6800 u82 82) u116 116),Z2344,Z2344⟩,⟨Z3509,(R Z7197 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z163,Z3793,Z7323,Z163⟩,⟨(R (R Z960 u17 17) u51 51),Z5272,(R (R Z7789 u118 118) u123 123),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6226 u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2796,(R Z6936 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4811,(R Z7437 u89 89),Z329⟩,⟨(R Z1198 u85 85),Z5478,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6503 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,Z7038,Z3115,Z3115⟩⟩,⟨⟨(R Z538 u9 9),Z4985,(R Z7539 u82 82),(R Z538 u9 9)⟩,⟨(R u96 Z1440 96),Z5724,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z6710 u123 123),Z2237,Z2237⟩,⟨Z3385,(R (R Z7132 u98 98) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z679,Z5137,(R Z7698 u89 89),Z679⟩,⟨(R u96 Z1607 96),Z5996,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3564,Z7218,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3829,(R (R Z7356 u98 98) u116 116),(R u1 Z201 1)⟩,⟨Z1008,Z5312,(R (R Z7821 u116 116) u123 123),Z1008⟩,⟨Z1929,(R Z6288 u123 123),Z1929,Z1929⟩,⟨Z2841,(R (R Z6954 u82 82) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z378,Z4906,Z7460,Z378⟩,⟨(R u96 Z1242 96),Z5543,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6540 u98 98),Z2084,Z2084⟩,⟨(R Z3208 u118 118),Z7059,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z567,Z5022,(R Z7563 u82 82),Z567⟩,⟨(R u21 Z1486 21),Z5764,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),(R Z6742 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,Z7154,Z3433,Z3433⟩⟩,⟨⟨Z721,Z5173,(R Z7717 u89 89),Z721⟩,⟨(R u96 Z1654 96),Z6050,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z6858 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3635,(R (R Z7251 u98 98) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3677,(R (R Z7281 u116 116) u123 123),(R u1 Z38 1)⟩,⟨Z771,Z5212,(R (R Z7746 u98 98) u123 123),Z771⟩,⟨(R (R Z1791 u33 33) u51 51),Z6118,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6894,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z269,Z3879,(R (R Z7383 u116 116) u118 118),Z269⟩,⟨(R u21 Z1101 21),Z5381,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1987,(R Z6350 u82 82),Z1987,Z1987⟩,⟨(R (R u57 Z2916 57) u58 58),(R Z6993 u98 98),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩,⟨⟨Z478,Z4932,(R Z7494 u82 82),Z478⟩,⟨Z1363,Z5621,Z1363,Z1363⟩,⟨Z2158,(R Z6608 u116 116),Z2158,Z2158⟩,⟨Z3317,(R (R Z7085 u82 82) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z633,Z5070,(R Z7603 u123 123),Z633⟩,⟨(R u32 Z1535 32),Z5814,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6784,Z2328,Z2328⟩,⟨Z3488,(R Z7183 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R (R Z7309 u82 82) u89 89),(R u1 Z103 1)⟩,⟨Z900,Z5259,(R Z7770 u116 116),Z900⟩,⟨Z1844,Z6174,Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6918 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z305,Z4767,(R (R Z7409 u82 82) u123 123),Z305⟩,⟨(R u21 Z1162 21),Z5453,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2015,(R Z6398 u82 82),Z2015,Z2015⟩,⟨(R Z3024 u51 51),Z7015,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R Z509 u66 66),Z4950,(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z509 u66 66)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨Z2205,(R (R Z6656 u116 116) u118 118),Z2205,Z2205⟩,⟨Z3339,(R Z7119 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z657,Z5098,(R (R Z7625 u118 118) u123 123),Z657⟩,⟨(R u32 Z1579 32),Z5869,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R Z6808 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3521,(R Z7202 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z185,Z3810,(R Z7330 u123 123),Z185⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5278,(R Z7797 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6250 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6940 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z4848,(R (R Z7442 u89 89) u123 123),(R Z347 u67 67)⟩,⟨(R u32 Z1209 32),Z5486,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R (R Z6509 u89 89) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3134,(R Z7043 u98 98),Z3134,Z3134⟩⟩,⟨⟨Z544,Z4991,(R (R Z7544 u82 82) u123 123),Z544⟩,⟨(R u96 Z1451 96),Z5738,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u123 123),(R Z6717 u82 82),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3394,Z7137,Z3394,Z3394⟩⟩,⟨⟨Z694,Z5142,(R (R Z7703 u89 89) u123 123),Z694⟩,⟨(R u32 Z1642 32),(R Z6012 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R (R Z6842 u98 98) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3854,(R Z7361 u98 98),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1023,Z5342,(R Z7828 u123 123),Z1023⟩,⟨Z1936,(R Z6308 u89 89),Z1936,Z1936⟩,⟨Z2852,(R Z6961 u98 98),Z2852,Z2852⟩⟩,⟨⟨Z392,Z4910,(R Z7466 u123 123),Z392⟩,⟨Z1255,Z5557,Z1255,Z1255⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6552 u98 98) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3234,(R Z7063 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z593,Z5044,(R Z7580 u89 89),Z593⟩,⟨(R (R Z1513 u85 85) u89 89),Z5784,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6749,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3439,(R Z7159 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z736,Z5184,(R (R Z7722 u89 89) u116 116),Z736⟩,⟨(R u96 Z1658 96),Z6066,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R Z6864 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3642,(R Z7256 u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7286 u118 118),(R u1 Z42 1)⟩,⟨Z775,Z5221,(R Z7750 u98 98),Z775⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6134,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),Z6901,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z277,Z3883,(R (R Z7390 u118 118) u123 123),Z277⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨Z1991,(R (R Z6362 u82 82) u98 98),Z1991,Z1991⟩,⟨(R u122 Z2988 122),(R Z6997 u98 98),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z484 u9 9),Z4936,(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z484 u9 9)⟩,⟨Z1376,Z5654,Z1376,Z1376⟩,⟨Z2166,(R Z6622 u123 123),Z2166,Z2166⟩,⟨Z3321,(R (R Z7089 u82 82) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z640 u9 9),Z5074,Z7608,(R Z640 u9 9)⟩,⟨(R u96 Z1556 96),Z5834,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,(R Z6788 u118 118),Z2335,Z2335⟩,⟨Z3495,(R Z7188 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z148,Z3757,(R Z7313 u82 82),Z148⟩,⟨(R (R Z907 u17 17) u50 50),Z5264,(R Z7776 u116 116),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1866 u98 98),(R Z6190 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2750,Z6925,Z2750,Z2750⟩⟩,⟨⟨Z309,Z4779,Z7414,Z309⟩,⟨Z1173,Z5460,Z1173,Z1173⟩,⟨Z2020,Z6422,Z2020,Z2020⟩,⟨(R Z3078 u58 58),(R Z7020 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z517,Z4958,(R (R Z7530 u82 82) u98 98),Z517⟩,⟨(R u32 Z1420 32),Z5710,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R Z6672 u116 116),Z2212,Z2212⟩,⟨Z3357,(R (R Z7123 u89 89) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z666,Z5106,(R (R Z7689 u89 89) u98 98),Z666⟩,⟨(R u96 Z1599 96),Z5883,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6817,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3531,(R Z7208 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3817,(R Z7346 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z990,Z5291,(R Z7804 u116 116),Z990⟩,⟨Z1912,Z6260,Z1912,Z1912⟩,⟨Z2823,Z6945,Z2823,Z2823⟩⟩,⟨⟨(R Z352 u67 67),Z4874,(R (R Z7447 u98 98) u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1216 32),Z5504,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3154 u121 121),(R Z7047 u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z551,Z5000,(R Z7548 u82 82),Z551⟩,⟨(R u96 Z1458 96),Z5744,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6731,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3412,(R Z7143 u123 123),Z3412,Z3412⟩⟩,⟨⟨Z706,Z5146,(R (R Z7707 u89 89) u118 118),Z706⟩,⟨(R u96 Z1646 96),Z6034,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,(R Z6847 u98 98),Z2401,Z2401⟩,⟨Z3615,(R Z7241 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R Z7365 u118 118),(R u65 Z225 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5347,(R (R (R Z7835 u116 116) u118 118) u123 123),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1948,Z6316,Z1948,Z1948⟩,⟨Z2866,Z6967,Z2866,Z2866⟩⟩,⟨⟨Z405,Z4916,Z7470,Z405⟩,⟨(R (R Z1275 u9 9) u17 17),Z5568,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2122,(R Z6566 u98 98),Z2122,Z2122⟩,⟨Z3252,(R Z7071 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z605,Z5057,(R Z7584 u89 89),Z605⟩,⟨(R (R Z1517 u85 85) u89 89),Z5788,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6755,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3446,(R Z7166 u118 118),Z3446,Z3446⟩⟩,⟨⟨Z740,Z5192,(R (R Z7728 u89 89) u123 123),Z740⟩,⟨(R (R Z1735 u33 33) u50 50),Z6076,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6872 u116 116) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3649,Z7261,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7270 u123 123),(R u1 Z4 1)⟩,⟨Z745,Z5197,(R (R Z7735 u98 98) u116 116),Z745⟩,⟨Z1772,(R Z6094 u123 123),Z1772,Z1772⟩,⟨(R u48 Z2458 48),Z6885,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z244 u85 85),Z3868,Z7373,(R Z244 u85 85)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5362,(R (R Z7848 u118 118) u123 123),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1972 u98 98),(R Z6328 u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6985 u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4925,(R (R Z7481 u118 118) u123 123),(R u65 Z447 65)⟩,⟨Z1328,Z5586,Z1328,Z1328⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6582 u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7076 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z616,Z5063,(R Z7590 u98 98),Z616⟩,⟨(R u32 Z1522 32),Z5805,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z6768 u89 89),Z2315,Z2315⟩,⟨Z3454,Z7175,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7298,(R u1 Z90 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5236,(R (R Z7758 u98 98) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,(R Z6150 u118 118),Z1820,Z1820⟩,⟨(R u112 Z2485 112),Z6908,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z293,Z4751,(R (R Z7401 u82 82) u98 98),Z293⟩,⟨(R (R Z1145 u85 85) u118 118),Z5422,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1997,(R Z6374 u82 82),Z1997,Z1997⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7003 u116 116),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z492,Z4942,(R (R (R Z7517 u82 82) u89 89) u118 118),Z492⟩,⟨Z1403,Z5667,Z1403,Z1403⟩,⟨Z2189,(R Z6633 u118 118),Z2189,Z2189⟩,⟨Z3326,(R Z7096 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z647,Z5088,(R Z7616 u123 123),Z647⟩,⟨Z1572,Z5849,Z1572,Z1572⟩,⟨Z2341,(R Z6797 u82 82),Z2341,Z2341⟩,⟨Z3503,Z7194,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7319 u82 82),Z159⟩,⟨Z953,Z5269,(R (R Z7782 u116 116) u118 118),Z953⟩,⟨Z1871,(R Z6213 u118 118),Z1871,Z1871⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6932 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z323,Z4805,(R (R Z7434 u89 89) u98 98),Z323⟩,⟨Z1193,Z5473,Z1193,Z1193⟩,⟨Z2027,(R Z6498 u89 89),Z2027,Z2027⟩,⟨Z3109,(R Z7032 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R Z533 u9 9),Z4978,(R Z7535 u82 82),(R Z533 u9 9)⟩,⟨(R u32 Z1431 32),Z5716,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,(R Z6696 u123 123),Z2228,Z2228⟩,⟨Z3378,(R Z7129 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z671,Z5122,(R (R (R Z7695 u89 89) u98 98) u123 123),Z671⟩,⟨(R u96 Z1604 96),(R Z5974 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3553,(R Z7214 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,(R Z7352 u89 89),(R u1 Z195 1)⟩,⟨Z1002,Z5306,(R Z7817 u123 123),Z1002⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6276 u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2838 u115 115),(R Z6951 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z359,Z4903,Z7454,Z359⟩,⟨(R u96 Z1232 96),Z5538,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R Z6532 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3181 u58 58),(R Z7054 u82 82),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z563 u67 67),Z5010,(R (R Z7556 u82 82) u116 116),(R Z563 u67 67)⟩,⟨(R u21 Z1483 21),Z5752,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),(R Z6738 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3427,Z7151,Z3427,Z3427⟩⟩,⟨⟨Z718,Z5163,(R (R Z7713 u89 89) u118 118),Z718⟩,⟨(R u96 Z1651 96),Z6044,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),(R Z6854 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,(R Z7247 u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3670,(R Z7276 u123 123),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z749,Z5203,(R Z7741 u98 98),Z749⟩,⟨(R Z1787 u33 33),Z6110,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2473 112),(R Z6891 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z263,Z3876,(R Z7378 u118 118),Z263⟩,⟨Z1095,Z5368,Z1095,Z1095⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6342 u123 123),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z6990 u89 89) u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z471,Z4929,(R (R Z7491 u82 82) u98 98),Z471⟩,⟨(R u122 Z1352 122),Z5610,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7081,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z622,Z5067,(R (R Z7595 u98 98) u123 123),Z622⟩,⟨(R u32 Z1532 32),Z5811,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2320,(R Z6777 u123 123),Z2320,Z2320⟩,⟨Z3462,Z7180,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7302 u118 118),(R u1 Z100 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5253,(R (R Z7764 u98 98) u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,(R Z6164 u123 123),Z1828,Z1828⟩,⟨Z2647,(R Z6912 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R Z298 u66 66),Z4760,(R (R Z7405 u82 82) u116 116),(R Z298 u66 66)⟩,⟨(R u21 Z1152 21),Z5429,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2009,(R Z6388 u82 82),Z2009,Z2009⟩,⟨Z3006,Z7009,Z3006,Z3006⟩⟩,⟨⟨Z504,Z4947,(R (R Z7522 u82 82) u98 98),Z504⟩,⟨(R (R Z1410 u89 89) u123 123),Z5692,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2202,(R Z6648 u123 123),Z2202,Z2202⟩,⟨Z3333,Z7100,Z3333,Z3333⟩⟩,⟨⟨Z652,Z5094,(R (R Z7621 u116 116) u123 123),Z652⟩,⟨(R u32 Z1576 32),Z5859,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z6804 u82 82) u123 123),Z2345,Z2345⟩,⟨Z3510,Z7198,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z7324,Z164⟩,⟨(R (R Z962 u17 17) u51 51),Z5274,(R Z7790 u118 118),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1893 u33 33),(R Z6237 u82 82),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2797,Z6937,Z2797,Z2797⟩⟩,⟨⟨Z330,Z4812,(R (R Z7438 u89 89) u116 116),Z330⟩,⟨(R Z1200 u85 85),Z5479,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2041 48),(R Z6504 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3117 57),(R Z7039 u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z539,Z4986,(R (R Z7540 u82 82) u116 116),Z539⟩,⟨(R u96 Z1444 96),Z5727,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2238 u123 123),(R Z6712 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3388,(R Z7133 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z680,Z5138,(R (R Z7699 u89 89) u116 116),Z680⟩,⟨(R u96 Z1608 96),Z6001,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6838 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3830,(R (R Z7357 u98 98) u118 118),(R u1 Z205 1)⟩,⟨Z1012,Z5327,(R Z7822 u116 116),Z1012⟩,⟨Z1930,(R Z6305 u89 89),Z1930,Z1930⟩,⟨Z2843,(R (R Z6957 u82 82) u123 123),Z2843,Z2843⟩⟩,⟨⟨Z379,Z4907,Z7461,Z379⟩,⟨(R u96 Z1244 96),Z5547,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u57 Z2086 57),(R Z6542 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7060,Z3211,Z3211⟩⟩,⟨⟨Z588,Z5031,(R (R Z7566 u82 82) u123 123),Z588⟩,⟨Z1489,Z5767,Z1489,Z1489⟩,⟨(R u112 Z2274 112),(R Z6743 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,(R Z7156 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z723,Z5176,(R (R (R Z7718 u89 89) u116 116) u118 118),Z723⟩,⟨(R u96 Z1655 96),(R Z6058 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2427,(R Z6861 u123 123),Z2427,Z2427⟩,⟨Z3637,(R (R Z7252 u98 98) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3679,(R Z7282 u116 116),(R u1 Z39 1)⟩,⟨Z772,Z5213,(R Z7747 u98 98),Z772⟩,⟨Z1796,(R Z6126 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6895 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z270,Z3880,(R Z7384 u116 116),Z270⟩,⟨(R u21 Z1102 21),Z5386,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1988,(R (R Z6357 u82 82) u89 89),Z1988,Z1988⟩,⟨(R u122 Z2984 122),(R Z6994 u98 98),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z480 u9 9),Z4933,(R (R Z7496 u82 82) u118 118),(R Z480 u9 9)⟩,⟨Z1372,Z5649,Z1372,Z1372⟩,⟨(R Z2159 u58 58),(R Z6610 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3318,(R Z7086 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z634,Z5071,Z7604,Z634⟩,⟨(R u96 Z1546 96),Z5815,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6785,Z2329,Z2329⟩,⟨Z3489,Z7184,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3750,(R (R Z7310 u82 82) u98 98),(R u1 Z104 1)⟩,⟨(R Z904 u17 17),Z5260,(R Z7771 u118 118),(R Z904 u17 17)⟩,⟨Z1851,(R Z6178 u82 82),Z1851,Z1851⟩,⟨(R (R Z2652 u50 50) u51 51),Z6919,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z306,Z4769,(R Z7410 u82 82),Z306⟩,⟨(R u21 Z1163 21),Z5455,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2016,(R Z6400 u82 82),Z2016,Z2016⟩,⟨(R Z3073 u58 58),(R Z7016 u116 116),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R Z510 u66 66),Z4951,(R (R (R Z7526 u82 82) u98 98) u118 118),(R Z510 u66 66)⟩,⟨(R u32 Z1414 32),Z5706,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2207,(R Z6660 u116 116),Z2207,Z2207⟩,⟨Z3341,(R Z7120 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z658,Z5100,(R Z7628 u123 123),Z658⟩,⟨(R u32 Z1580 32),Z5870,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6811,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3524,(R (R Z7204 u82 82) u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z186,Z3811,(R (R Z7343 u89 89) u98 98),Z186⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5280,(R Z7798 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R Z6252 u89 89),Z1899,Z1899⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6941 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z348 u67 67),Z4854,(R Z7443 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1210 32),Z5487,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R (R Z6510 u89 89) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3147,Z7044,Z3147,Z3147⟩⟩,⟨⟨Z545,Z4994,(R Z7545 u82 82),Z545⟩,⟨(R u96 Z1452 96),Z5741,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,⟨Z3395,Z7138,Z3395,Z3395⟩⟩,⟨⟨Z695,Z5143,(R Z7704 u89 89),Z695⟩,⟨(R u96 Z1643 96),(R Z6022 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R (R Z6843 u98 98) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3591,(R (R Z7238 u89 89) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3857,Z7362,(R u1 Z212 1)⟩,⟨(R Z1036 u82 82),Z5344,Z7829,(R Z1036 u82 82)⟩,⟨Z1937,(R Z6310 u98 98),Z1937,Z1937⟩,⟨Z2853,Z6962,Z2853,Z2853⟩⟩,⟨⟨Z398,Z4911,Z7467,Z398⟩,⟨(R u57 Z1258 57),Z5561,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2110,(R Z6556 u98 98),Z2110,Z2110⟩,⟨Z3235,Z7064,Z3235,Z3235⟩⟩,⟨⟨Z594,Z5053,(R Z7581 u89 89),Z594⟩,⟨(R (R Z1514 u85 85) u89 89),Z5785,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6750 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3441,(R (R Z7161 u116 116) u123 123),Z3441,Z3441⟩⟩,⟨⟨Z737,Z5185,(R (R Z7723 u89 89) u118 118),Z737⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6865,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3703,(R Z7292 u123 123),(R u1 Z43 1)⟩,⟨Z777,Z5223,(R (R Z7752 u98 98) u123 123),Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6136,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),Z6902,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z281,Z3885,(R Z7391 u118 118),Z281⟩,⟨Z1121,Z5414,Z1121,Z1121⟩,⟨Z1993,(R (R Z6364 u82 82) u98 98),Z1993,Z1993⟩,⟨(R u122 (R u114 Z2989 114) 122),(R (R Z6999 u98 98) u123 123),(R u122 (R u114 Z2989 114) 122),(R u122 (R u114 Z2989 114) 122)⟩⟩,⟨⟨Z486,Z4938,(R (R Z7513 u82 82) u89 89),Z486⟩,⟨Z1379,Z5658,Z1379,Z1379⟩,⟨(R u122 Z2168 122),(R Z6624 u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3322,(R (R Z7090 u82 82) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z643 u9 9),Z5077,(R Z7610 u123 123),(R Z643 u9 9)⟩,⟨(R u96 Z1557 96),Z5835,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,Z6792,Z2337,Z2337⟩,⟨Z3496,Z7189,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3758,(R (R Z7314 u82 82) u116 116),Z152⟩,⟨(R (R Z908 u17 17) u50 50),Z5265,(R Z7777 u118 118),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6194 u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2754,(R Z6926 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z310,Z4799,Z7416,Z310⟩,⟨Z1181,Z5462,Z1181,Z1181⟩,⟨Z2021,(R Z6432 u118 118),Z2021,Z2021⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7022 u116 116) u118 118),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z518,Z4967,(R Z7531 u82 82),Z518⟩,⟨(R u32 Z1424 32),Z5711,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z6676 u118 118),Z2217,Z2217⟩,⟨Z3359,(R Z7124 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z667,Z5107,(R (R Z7690 u89 89) u98 98),Z667⟩,⟨(R u96 Z1600 96),Z5887,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z6829 u89 89) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3533,(R (R Z7209 u82 82) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3818,(R (R Z7347 u89 89) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z991,Z5293,(R (R Z7806 u116 116) u123 123),Z991⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6270 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2833,(R Z6946 u82 82),Z2833,Z2833⟩⟩,⟨⟨Z353,Z4875,(R (R Z7448 u98 98) u118 118),Z353⟩,⟨(R u32 Z1218 32),Z5505,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6520 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7048 u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z557,Z5001,(R (R Z7550 u82 82) u123 123),Z557⟩,⟨Z1463,Z5745,Z1463,Z1463⟩,⟨(R u48 Z2253 48),Z6732,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3417,Z7144,Z3417,Z3417⟩⟩,⟨⟨Z714,Z5147,(R Z7708 u89 89),Z714⟩,⟨(R u96 Z1647 96),Z6036,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6848,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R (R Z7242 u89 89) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,Z7366,(R u65 Z227 65)⟩,⟨(R Z1040 u116 116),Z5353,(R (R Z7836 u116 116) u118 118),(R Z1040 u116 116)⟩,⟨Z1950,Z6318,Z1950,Z1950⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6969 u123 123),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4921,(R Z7472 u123 123),(R u65 Z434 65)⟩,⟨Z1307,Z5577,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6568 u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3260 u123 123),(R Z7072 u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z606,Z5058,(R (R Z7586 u89 89) u123 123),Z606⟩,⟨(R (R Z1518 u85 85) u89 89),Z5792,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨Z3447,(R Z7168 u123 123),Z3447,Z3447⟩⟩,⟨⟨Z741,Z5193,(R Z7729 u89 89),Z741⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6080 u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6873 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3651,(R Z7263 u123 123),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R Z7272 u116 116),(R u1 Z8 1)⟩,⟨Z746,Z5198,(R Z7737 u98 98),Z746⟩,⟨Z1774,Z6098,Z1774,Z1774⟩,⟨(R u48 Z2463 48),Z6886,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z247,Z3873,(R Z7375 u123 123),Z247⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5363,(R Z7851 u123 123),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6330 u118 118),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z6986 u89 89) u116 116),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4926,(R Z7482 u118 118),(R u65 Z450 65)⟩,⟨(R Z1330 u58 58),Z5597,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2136,(R Z6584 u118 118),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7077 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z617,Z5064,(R (R Z7591 u98 98) u116 116),Z617⟩,⟨(R u32 Z1523 32),Z5807,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,(R Z6769 u98 98),Z2316,Z2316⟩,⟨Z3456,(R Z7177 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,Z7299,(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5237,(R (R Z7759 u98 98) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,(R Z6152 u118 118),Z1821,Z1821⟩,⟨(R u112 Z2487 112),Z6909,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z294 u66 66),Z4753,(R Z7402 u82 82),(R Z294 u66 66)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5423,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2002,(R (R Z6380 u82 82) u116 116),Z2002,Z2002⟩,⟨(R u57 Z3000 57),(R Z7004 u118 118),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z497,Z4944,(R (R Z7518 u82 82) u89 89),Z497⟩,⟨(R Z1407 u89 89),Z5671,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2193,(R Z6635 u118 118),Z2193,Z2193⟩,⟨Z3327,(R Z7097 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z648,Z5090,Z7617,Z648⟩,⟨(R u32 Z1573 32),Z5855,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z6798 u82 82),Z2342,Z2342⟩,⟨Z3505,Z7195,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7321 u89 89),Z160⟩,⟨(R (R Z958 u17 17) u51 51),Z5270,(R Z7783 u116 116),(R (R Z958 u17 17) u51 51)⟩,⟨Z1873,(R Z6215 u118 118),Z1873,Z1873⟩,⟨Z2787,Z6933,Z2787,Z2787⟩⟩,⟨⟨Z326,Z4806,(R Z7435 u89 89),Z326⟩,⟨(R Z1195 u85 85),Z5476,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,(R Z6501 u89 89),Z2028,Z2028⟩,⟨(R u57 Z3111 57),(R Z7036 u123 123),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z534 u9 9),Z4980,(R (R Z7537 u82 82) u123 123),(R Z534 u9 9)⟩,⟨(R u32 Z1432 32),Z5720,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨Z3380,(R Z7130 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z676,Z5127,(R (R Z7696 u89 89) u98 98),Z676⟩,⟨(R u96 Z1605 96),(R Z5986 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3559,(R Z7216 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3825,(R Z7353 u98 98),(R u1 Z199 1)⟩,⟨Z1004,Z5308,(R (R Z7818 u116 116) u118 118),Z1004⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6952 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z360,Z4904,(R Z7455 u116 116),Z360⟩,⟨(R u96 Z1236 96),Z5540,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6536 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3184 u58 58),(R Z7057 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z564 u67 67),Z5011,(R (R (R Z7559 u82 82) u118 118) u123 123),(R Z564 u67 67)⟩,⟨(R u21 Z1484 21),Z5759,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),Z6740,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3428,(R Z7152 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z719,Z5167,(R Z7714 u89 89),Z719⟩,⟨(R u96 Z1652 96),(R Z6046 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z6856,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3632,(R Z7249 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3672,Z7277,(R u1 Z36 1)⟩,⟨Z761,Z5205,(R (R Z7743 u98 98) u118 118),Z761⟩,⟨(R (R Z1788 u33 33) u51 51),Z6112,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6892,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z267,Z3877,Z7379,Z267⟩,⟨(R u21 Z1099 21),Z5375,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1977,(R Z6344 u123 123),Z1977,Z1977⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6991 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z472,Z4930,(R Z7492 u82 82),Z472⟩,⟨(R (R Z1354 u82 82) u89 89),Z5611,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7082 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z626,Z5068,Z7598,Z626⟩,⟨(R u32 Z1533 32),Z5812,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R Z6782 u89 89),Z2326,Z2326⟩,⟨Z3463,Z7181,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R Z7305 u123 123),(R u1 Z101 1)⟩,⟨Z894,Z5257,(R (R Z7768 u98 98) u123 123),Z894⟩,⟨Z1834,Z6166,Z1834,Z1834⟩,⟨Z2648,(R Z6915 u123 123),Z2648,Z2648⟩⟩,⟨⟨(R Z299 u66 66),Z4761,(R (R Z7406 u82 82) u118 118),(R Z299 u66 66)⟩,⟨(R u21 Z1160 21),Z5430,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2010,(R (R Z6394 u82 82) u123 123),Z2010,Z2010⟩,⟨Z3009,(R Z7011 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z506 u66 66),Z4948,(R (R Z7523 u82 82) u98 98),(R Z506 u66 66)⟩,⟨(R Z1411 u123 123),Z5697,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2203,Z6649,Z2203,Z2203⟩,⟨Z3335,(R Z7105 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z653,Z5095,(R Z7622 u116 116),Z653⟩,⟨(R u32 Z1577 32),Z5862,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z6805 u82 82),Z2346,Z2346⟩,⟨Z3517,(R Z7200 u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3799,Z7325,Z165⟩,⟨Z967,Z5275,(R Z7792 u123 123),Z967⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6240 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2807,Z6938,Z2807,Z2807⟩⟩,⟨⟨Z336,Z4817,(R (R Z7439 u89 89) u118 118),Z336⟩,⟨Z1201,Z5480,Z1201,Z1201⟩,⟨(R u48 Z2044 48),(R Z6506 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3118 57),Z7040,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z541,Z4988,(R (R Z7541 u82 82) u118 118),Z541⟩,⟨(R u96 Z1445 96),Z5728,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2239 u123 123),Z6713,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3392,(R (R Z7135 u98 98) u123 123),Z3392,Z3392⟩⟩,⟨⟨Z692,Z5140,(R (R Z7700 u89 89) u118 118),Z692⟩,⟨(R u32 Z1628 32),Z6003,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z6840 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3572,(R Z7221 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3831,(R Z7358 u98 98),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1014,Z5328,(R Z7823 u118 118),Z1014⟩,⟨Z1931,(R Z6306 u89 89),Z1931,Z1931⟩,⟨Z2844,(R Z6958 u82 82),Z2844,Z2844⟩⟩,⟨⟨Z380,Z4908,(R Z7462 u116 116),Z380⟩,⟨(R u96 Z1245 96),Z5550,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u57 Z2089 57),(R (R Z6548 u98 98) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3222,Z7061,Z3222,Z3222⟩⟩,⟨⟨Z590,Z5035,(R (R Z7578 u89 89) u98 98),Z590⟩,⟨Z1502,Z5771,Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R Z6746 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3436,Z7157,Z3436,Z3436⟩⟩,⟨⟨Z724,Z5178,(R (R Z7719 u89 89) u116 116),Z724⟩,⟨(R u96 Z1656 96),(R Z6062 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z6862,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3639,(R Z7253 u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3680,(R Z7283 u118 118),(R u1 Z40 1)⟩,⟨Z773,Z5214,(R (R Z7748 u98 98) u116 116),Z773⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6130 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R Z6896 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z272,Z3881,(R (R Z7386 u116 116) u123 123),Z272⟩,⟨(R u21 Z1105 21),Z5388,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1989,(R (R Z6358 u82 82) u89 89),Z1989,Z1989⟩,⟨(R u122 Z2985 122),(R (R Z6995 u98 98) u116 116),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z481 u9 9),Z4934,(R Z7497 u82 82),(R Z481 u9 9)⟩,⟨Z1374,Z5652,Z1374,Z1374⟩,⟨(R Z2162 u58 58),(R Z6612 u118 118),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3319,(R Z7087 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z638,Z5072,Z7605,Z638⟩,⟨(R u96 Z1547 96),Z5816,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3491,(R Z7186 u123 123),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3755,(R Z7311 u82 82),Z141⟩,⟨(R (R Z905 u17 17) u50 50),Z5262,(R Z7774 u123 123),(R (R Z905 u17 17) u50 50)⟩,⟨Z1853,(R Z6180 u82 82),Z1853,Z1853⟩,⟨Z2748,(R Z6921 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z307,Z4773,(R Z7412 u89 89),Z307⟩,⟨(R u21 Z1164 21),Z5458,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2018,(R Z6405 u89 89),Z2018,Z2018⟩,⟨(R Z3075 u58 58),(R Z7017 u118 118),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z511 u66 66),Z4952,(R (R Z7527 u82 82) u98 98),(R Z511 u66 66)⟩,⟨(R u32 Z1418 32),Z5707,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,(R (R Z6668 u116 116) u123 123),Z2208,Z2208⟩,⟨Z3351,(R Z7121 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z659,Z5101,(R Z7632 u123 123),Z659⟩,⟨(R u32 Z1581 32),Z5871,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R Z6813 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3525,(R (R Z7205 u82 82) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z187,Z3813,(R Z7344 u89 89),Z187⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5287,(R Z7801 u123 123),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1901,(R Z6254 u98 98),Z1901,Z1901⟩,⟨Z2821,Z6942,Z2821,Z2821⟩⟩,⟨⟨(R Z349 u67 67),Z4868,(R Z7445 u98 98),(R Z349 u67 67)⟩,⟨(R u32 Z1212 32),Z5490,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7045,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z548,Z4996,(R (R Z7546 u82 82) u116 116),Z548⟩,⟨(R u96 Z1456 96),Z5742,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6720 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3397,(R Z7139 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z697,Z5144,(R Z7705 u89 89),Z697⟩,⟨(R u96 Z1644 96),Z6030,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),(R Z6844 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3613,(R Z7239 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3858,Z7363,(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5345,(R Z7832 u123 123),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1941,(R Z6312 u98 98),Z1941,Z1941⟩,⟨Z2864,(R Z6965 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z403,Z4912,(R Z7468 u116 116),Z403⟩,⟨(R u57 Z1261 57),Z5564,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2113,(R (R Z6562 u98 98) u123 123),Z2113,Z2113⟩,⟨Z3236,(R Z7066 u123 123),Z3236,Z3236⟩⟩,⟨⟨Z599,Z5055,(R (R Z7582 u89 89) u116 116),Z599⟩,⟨(R Z1515 u89 89),Z5786,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6753 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3443,(R Z7162 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z738,Z5186,(R (R (R Z7725 u89 89) u118 118) u123 123),Z738⟩,⟨Z1725,Z6072,Z1725,Z1725⟩,⟨(R u112 Z2432 112),(R Z6867 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3645,(R Z7259 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3706,(R Z7293 u82 82),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5225,(R Z7753 u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6138,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z6903 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z282,Z3886,(R Z7397 u123 123),Z282⟩,⟨(R (R Z1142 u82 82) u85 85),Z5415,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1994,(R Z6368 u82 82),Z1994,Z1994⟩,⟨(R u122 (R u114 Z2990 114) 122),(R Z7000 u98 98),(R u122 (R u114 Z2990 114) 122),(R u122 (R u114 Z2990 114) 122)⟩⟩,⟨⟨Z488,Z4939,(R (R Z7514 u82 82) u89 89),Z488⟩,⟨Z1380,Z5662,Z1380,Z1380⟩,⟨Z2169,Z6626,Z2169,Z2169⟩,⟨Z3323,(R Z7091 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z644 u9 9),Z5078,(R Z7612 u116 116),(R Z644 u9 9)⟩,⟨(R u96 Z1559 96),Z5837,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R Z6793 u82 82),Z2338,Z2338⟩,⟨Z3498,(R Z7191 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z153,Z3759,(R (R Z7315 u82 82) u118 118),Z153⟩,⟨Z936,Z5266,Z7778,Z936⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6196 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6927 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z318,Z4801,(R Z7417 u116 116),Z318⟩,⟨Z1184,Z5463,Z1184,Z1184⟩,⟨Z2022,Z6446,Z2022,Z2022⟩,⟨Z3105,(R (R Z7025 u116 116) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z519,Z4968,(R Z7532 u82 82),Z519⟩,⟨(R u32 Z1425 32),Z5712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R (R Z6684 u118 118) u123 123),Z2219,Z2219⟩,⟨Z3372,(R (R Z7126 u89 89) u123 123),Z3372,Z3372⟩⟩,⟨⟨Z668,Z5110,(R (R (R Z7691 u89 89) u98 98) u116 116),Z668⟩,⟨(R u96 Z1601 96),(R Z5934 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6830 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3536,(R (R Z7210 u82 82) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3820,(R (R Z7348 u89 89) u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨Z992,Z5303,(R Z7808 u118 118),Z992⟩,⟨(R Z1919 u97 97),(R Z6272 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6948 u82 82) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z354,Z4884,(R Z7449 u98 98),Z354⟩,⟨(R u32 Z1219 32),Z5508,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6526 u89 89) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7051 u123 123),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z5004,(R Z7551 u82 82),(R Z559 u67 67)⟩,⟨Z1466,Z5746,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6733,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3418,Z7145,Z3418,Z3418⟩⟩,⟨⟨Z715,Z5152,(R (R Z7710 u89 89) u123 123),Z715⟩,⟨(R u96 Z1648 96),Z6038,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6849,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3617,(R (R Z7243 u89 89) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3863,Z7370,(R u65 Z231 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5356,(R (R Z7838 u116 116) u123 123),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1954,Z6320,Z1954,Z1954⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z6982 u89 89) u98 98),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4922,(R (R Z7474 u116 116) u118 118),(R u65 Z437 65)⟩,⟨Z1312,Z5582,Z1312,Z1312⟩,⟨(R Z2131 u97 97),Z6572,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3262 u123 123),Z7073,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z612,Z5059,(R Z7587 u89 89),Z612⟩,⟨Z1519,Z5794,Z1519,Z1519⟩,⟨Z2308,(R Z6759 u118 118),Z2308,Z2308⟩,⟨Z3449,(R Z7172 u123 123),Z3449,Z3449⟩⟩,⟨⟨Z742,Z5194,(R (R Z7732 u89 89) u123 123),Z742⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6082 u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6874 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3654,Z7265,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3666,(R Z7273 u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z747,Z5199,(R (R Z7739 u98 98) u123 123),Z747⟩,⟨Z1783,Z6100,Z1783,Z1783⟩,⟨(R u48 Z2471 48),(R Z6887 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z261,Z3874,Z7376,Z261⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5366,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6332 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z6987 u89 89) u118 118),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z455 u89 89),Z4927,(R Z7488 u123 123),(R Z455 u89 89)⟩,⟨(R Z1333 u58 58),Z5598,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2138,(R Z6594 u123 123),Z2138,Z2138⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7078,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z618,Z5065,(R (R Z7592 u98 98) u118 118),Z618⟩,⟨(R u32 Z1530 32),Z5809,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,Z6772,Z2318,Z2318⟩,⟨Z3458,(R Z7178 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,Z7300,(R u1 Z92 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5242,(R (R (R Z7761 u98 98) u118 118) u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,Z6156,Z1822,Z1822⟩,⟨Z2645,Z6910,Z2645,Z2645⟩⟩,⟨⟨(R Z295 u66 66),Z4754,(R Z7403 u82 82),(R Z295 u66 66)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5424,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2004,(R (R Z6382 u82 82) u118 118),Z2004,Z2004⟩,⟨(R u57 Z3003 57),(R Z7007 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z498,Z4945,(R (R (R Z7520 u82 82) u89 89) u123 123),Z498⟩,⟨(R (R Z1408 u89 89) u123 123),Z5679,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2198,(R Z6636 u118 118),Z2198,Z2198⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩,⟨⟨Z650,Z5091,(R (R Z7618 u116 116) u118 118),Z650⟩,⟨(R u32 Z1574 32),Z5856,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z6799 u82 82),Z2343,Z2343⟩,⟨Z3506,(R Z7196 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R Z7322 u98 98),Z161⟩,⟨(R (R Z959 u17 17) u51 51),Z5271,(R (R Z7785 u116 116) u123 123),(R (R Z959 u17 17) u51 51)⟩,⟨Z1886,(R Z6216 u118 118),Z1886,Z1886⟩,⟨Z2795,(R Z6935 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z328,Z4810,(R Z7436 u89 89),Z328⟩,⟨(R Z1197 u85 85),Z5477,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6502 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3112 57),Z7037,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4981,(R Z7538 u82 82),(R Z536 u9 9)⟩,⟨Z1437,Z5721,Z1437,Z1437⟩,⟨(R Z2236 u123 123),Z6700,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3384,(R (R Z7131 u98 98) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z678,Z5133,(R Z7697 u89 89),Z678⟩,⟨(R u96 Z1606 96),(R Z5992 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z6835 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3560,(R Z7217 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3827,(R Z7355 u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1005,Z5309,(R Z7819 u116 116),Z1005⟩,⟨Z1925,(R Z6286 u123 123),Z1925,Z1925⟩,⟨Z2840,(R (R Z6953 u82 82) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z377,Z4905,(R Z7459 u123 123),Z377⟩,⟨(R u96 Z1238 96),Z5541,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6538 u98 98),Z2083,Z2083⟩,⟨(R u122 Z3190 122),(R Z7058 u98 98),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z565,Z5018,(R (R Z7562 u82 82) u123 123),Z565⟩,⟨Z1485,Z5760,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6741,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3430,(R Z7153 u118 118),Z3430,Z3430⟩⟩,⟨⟨Z720,Z5171,(R (R Z7716 u89 89) u123 123),Z720⟩,⟨(R u96 Z1653 96),(R Z6048 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z6857 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3633,(R Z7250 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3675,(R (R Z7278 u116 116) u118 118),(R u1 Z37 1)⟩,⟨Z765,Z5211,(R Z7744 u98 98),Z765⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6114 u82 82),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6893,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z268,Z3878,(R Z7381 u123 123),Z268⟩,⟨(R u21 Z1100 21),Z5379,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1984,Z6348,Z1984,Z1984⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z6992 u98 98),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z475,Z4931,(R Z7493 u82 82),Z475⟩,⟨Z1360,Z5612,Z1360,Z1360⟩,⟨Z2154,(R Z6606 u116 116),Z2154,Z2154⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7084 u82 82) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z5069,(R Z7600 u118 118),Z628⟩,⟨(R u32 Z1534 32),Z5813,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R Z6783 u98 98),Z2327,Z2327⟩,⟨Z3467,(R Z7182 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R Z7307 u82 82),(R u1 Z102 1)⟩,⟨Z895,Z5258,Z7769,Z895⟩,⟨Z1843,Z6168,Z1843,Z1843⟩,⟨(R (R Z2649 u50 50) u51 51),Z6917,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z300,Z4763,(R Z7407 u82 82),Z300⟩,⟨(R u21 Z1161 21),Z5445,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2014,(R (R Z6396 u82 82) u123 123),Z2014,Z2014⟩,⟨Z3018,(R Z7014 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z507 u66 66),Z4949,(R (R Z7524 u82 82) u98 98),(R Z507 u66 66)⟩,⟨(R (R Z1412 u89 89) u123 123),Z5701,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2204,Z6651,Z2204,Z2204⟩,⟨Z3337,(R (R Z7118 u89 89) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z656,Z5097,(R Z7623 u118 118),Z656⟩,⟨(R u32 Z1578 32),Z5865,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R Z6807 u89 89),Z2348,Z2348⟩,⟨Z3519,Z7201,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3800,(R Z7326 u116 116),Z184⟩,⟨(R (R Z983 u67 67) u81 81),Z5277,(R Z7796 u123 123),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6244,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6939,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z340,Z4825,(R Z7440 u89 89),Z340⟩,⟨(R u32 Z1206 32),Z5484,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),(R Z6508 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7042 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z542,Z4990,(R Z7542 u82 82),Z542⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u123 123),Z6714,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3393,(R Z7136 u98 98),Z3393,Z3393⟩⟩,⟨⟨Z693,Z5141,(R Z7701 u89 89),Z693⟩,⟨(R u32 Z1629 32),(R Z6008 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z6841 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3583,(R Z7222 u118 118),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3837,(R (R Z7360 u98 98) u123 123),(R u1 Z207 1)⟩,⟨Z1021,Z5337,(R (R Z7825 u118 118) u123 123),Z1021⟩,⟨Z1934,(R Z6307 u89 89),Z1934,Z1934⟩,⟨Z2847,(R Z6960 u89 89),Z2847,Z2847⟩⟩,⟨⟨Z382,Z4909,(R Z7463 u118 118),Z382⟩,⟨(R u96 Z1247 96),Z5555,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 Z2095 57),(R (R Z6550 u98 98) u118 118),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3228,(R Z7062 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z591,Z5037,(R Z7579 u89 89),Z591⟩,⟨Z1508,Z5773,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z6747,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3437,(R (R Z7158 u116 116) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z735,Z5183,(R (R (R Z7721 u89 89) u116 116) u123 123),Z735⟩,⟨(R u96 Z1657 96),(R Z6064 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),(R Z6863 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3641,(R (R Z7255 u98 98) u123 123),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3697,(R (R Z7285 u118 118) u123 123),(R u1 Z41 1)⟩,⟨Z774,Z5217,(R (R Z7749 u98 98) u118 118),Z774⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6132 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),Z6897,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z276,Z3882,(R Z7387 u116 116),Z276⟩,⟨Z1113,Z5389,Z1113,Z1113⟩,⟨Z1990,(R (R Z6359 u82 82) u89 89),Z1990,Z1990⟩,⟨(R u122 (R u114 Z2986 114) 122),(R (R Z6996 u98 98) u118 118),(R u122 (R u114 Z2986 114) 122),(R u122 (R u114 Z2986 114) 122)⟩⟩,⟨⟨(R Z483 u9 9),Z4935,(R (R Z7499 u82 82) u123 123),(R Z483 u9 9)⟩,⟨Z1375,Z5653,Z1375,Z1375⟩,⟨(R u122 Z2165 122),Z6616,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3320,(R Z7088 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z639 u9 9),Z5073,(R Z7607 u118 118),(R Z639 u9 9)⟩,⟨(R u96 Z1548 96),Z5833,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R Z6787 u116 116),Z2333,Z2333⟩,⟨Z3493,Z7187,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3756,(R Z7312 u82 82),Z146⟩,⟨(R (R Z906 u17 17) u50 50),Z5263,Z7775,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6182,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2749,(R Z6922 u98 98),Z2749,Z2749⟩⟩,⟨⟨Z308,Z4775,(R Z7413 u98 98),Z308⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨Z2019,(R Z6406 u89 89),Z2019,Z2019⟩,⟨Z3077,Z7018,Z3077,Z3077⟩⟩,⟨⟨Z512,Z4957,(R (R (R Z7529 u82 82) u98 98) u123 123),Z512⟩,⟨(R u32 Z1419 32),Z5709,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,(R Z6670 u116 116),Z2209,Z2209⟩,⟨Z3352,(R (R Z7122 u89 89) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z665,Z5104,(R (R Z7688 u89 89) u98 98),Z665⟩,⟨(R u32 Z1582 32),Z5872,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6816 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3530,(R Z7207 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3816,(R Z7345 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z989,Z5288,(R (R Z7803 u116 116) u118 118),Z989⟩,⟨Z1906,(R Z6256 u98 98),Z1906,Z1906⟩,⟨Z2822,(R Z6944 u123 123),Z2822,Z2822⟩⟩,⟨⟨(R Z351 u67 67),Z4869,(R Z7446 u98 98),(R Z351 u67 67)⟩,⟨(R u32 Z1215 32),Z5502,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7046,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z550,Z4999,(R (R Z7547 u82 82) u118 118),Z550⟩,⟨(R u96 Z1457 96),Z5743,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z6721 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3399,(R Z7140 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z702,Z5145,(R (R Z7706 u89 89) u116 116),Z702⟩,⟨(R u96 Z1645 96),Z6032,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),(R (R Z6846 u98 98) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3614,(R Z7240 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R Z7364 u116 116),(R u65 Z221 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5346,(R (R Z7833 u116 116) u118 118),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1943,Z6314,Z1943,Z1943⟩,⟨Z2865,(R Z6966 u118 118),Z2865,Z2865⟩⟩,⟨⟨Z404,Z4913,(R Z7469 u118 118),Z404⟩,⟨(R u57 Z1267 57),Z5565,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2116,(R (R Z6564 u98 98) u123 123),Z2116,Z2116⟩,⟨Z3251,(R Z7068 u82 82),Z3251,Z3251⟩⟩,⟨⟨Z600,Z5056,(R (R Z7583 u89 89) u118 118),Z600⟩,⟨(R Z1516 u85 85),Z5787,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6754 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3445,(R (R Z7165 u118 118) u123 123),Z3445,Z3445⟩⟩,⟨⟨Z739,Z5189,(R (R Z7726 u89 89) u118 118),Z739⟩,⟨(R (R Z1733 u33 33) u50 50),Z6074,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6868,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3647,(R Z7260 u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7296 u89 89),(R u1 Z45 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5227,(R (R (R Z7754 u98 98) u116 116) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R Z6906 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z283,Z4736,(R Z7398 u82 82),Z283⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5416,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1995,(R Z6370 u82 82),Z1995,Z1995⟩,⟨(R u122 Z2991 122),Z7001,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z489,Z4940,(R (R Z7515 u82 82) u89 89),Z489⟩,⟨Z1385,Z5665,Z1385,Z1385⟩,⟨(R u122 Z2172 122),Z6628,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3324,(R (R Z7093 u82 82) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z645,Z5080,(R Z7613 u118 118),Z645⟩,⟨(R u96 Z1560 96),Z5843,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R (R Z6795 u82 82) u89 89),Z2339,Z2339⟩,⟨Z3500,(R Z7192 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z154,Z3760,(R Z7316 u82 82),Z154⟩,⟨Z941,Z5267,(R Z7780 u123 123),Z941⟩,⟨(R Z1869 u116 116),Z6202,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6928,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4802,(R Z7418 u118 118),Z320⟩,⟨Z1191,Z5469,Z1191,Z1191⟩,⟨Z2024,(R (R Z6494 u89 89) u98 98),Z2024,Z2024⟩,⟨(R u57 Z3106 57),(R (R Z7029 u118 118) u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z522,Z4974,(R (R Z7533 u82 82) u116 116),Z522⟩,⟨(R u32 Z1426 32),Z5713,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,(R Z6686 u118 118),Z2224,Z2224⟩,⟨Z3375,(R Z7127 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z669,Z5114,(R (R (R Z7692 u89 89) u98 98) u118 118),Z669⟩,⟨(R u96 Z1602 96),Z5954,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6831 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3540,(R Z7211 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3821,(R Z7349 u89 89),(R Z192 u67 67)⟩,⟨Z993,Z5304,(R (R Z7810 u118 118) u123 123),Z993⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6273 u118 118),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6949 u82 82) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z356,Z4900,(R (R Z7451 u98 98) u123 123),Z356⟩,⟨(R u32 Z1221 32),Z5534,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6528 u89 89) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3158,Z7052,Z3158,Z3158⟩⟩,⟨⟨(R Z560 u67 67),Z5007,(R (R (R Z7552 u82 82) u116 116) u118 118),(R Z560 u67 67)⟩,⟨(R u21 Z1474 21),Z5748,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2255 48),(R Z6734 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3424,(R Z7146 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z716,Z5158,(R Z7711 u89 89),Z716⟩,⟨(R u96 Z1649 96),Z6040,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z6850 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,(R Z7244 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3864,(R Z7371 u116 116),(R u65 Z233 65)⟩,⟨(R u21 Z1044 21),Z5357,(R (R Z7842 u116 116) u123 123),(R u21 Z1044 21)⟩,⟨Z1959,Z6322,Z1959,Z1959⟩,⟨(R Z2890 u118 118),(R Z6983 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4923,(R (R Z7477 u116 116) u123 123),(R u65 Z441 65)⟩,⟨Z1315,Z5583,Z1315,Z1315⟩,⟨(R (R Z2133 u97 97) u121 121),Z6574,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3264,Z7074,Z3264,Z3264⟩⟩,⟨⟨Z613,Z5060,(R Z7588 u98 98),Z613⟩,⟨(R u32 Z1520 32),Z5798,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,(R Z6765 u82 82),Z2310,Z2310⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩,⟨⟨Z743,Z5195,(R Z7733 u98 98),Z743⟩,⟨Z1765,(R Z6084 u118 118),Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R (R Z6876 u118 118) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3658,(R Z7266 u116 116),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34193 ok34193)
