import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s45375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309943) (lf 57349) (lf 57349)) (node (lf 29139809902597) (lf 9297978751853001097240) (lf 29139809902597) (lf 29139809902597)) (node (lf 14295867593) (lf 6125012663782550487052) (lf 14295867593) (lf 14295867593)) (node (lf 8121131061) (lf 9076897047244492931098) (lf 8121131061) (lf 8121131061))) (node (node (lf 1138699) (lf 963859940924637212) (lf 1138699) (lf 1138699)) (node (lf 11879686309) (lf 9371756729744811786280) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556239) (lf 747675606019391502) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372081034554964132026) (lf 9002902911963730853926) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7600770206283894702214) (lf 837769597188259894) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363464596172608782372) (lf 630578716099051528) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 51133398278219) (lf 9076707889463073259534) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457297) (lf 1108019656671526962) (lf 3457297) (lf 3457297))) (node (node (lf 12349284488) (lf 6862891440528599253016) (lf 12349284488) (lf 12349284488)) (node (lf 138001528610971) (lf 8781397851398063046664) (lf 138001528610971) (lf 138001528610971)) (node (lf 15503777959) (lf 1098989367538040854) (lf 15503777959) (lf 15503777959)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 1324087980348211239) (lf 7822347312344609701912) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 9002749775282748817420) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135041812513849524) (lf 1071946878649974820) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13624369291) (lf 1116982328389730334) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 9150548923247225389096) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465225) (lf 7748326143371455447054) (lf 5436465225) (lf 5436465225)) (node (lf 14093889002893577470014) (lf 9224471006431507546150) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 792713258540826760) (lf 981886984287633466) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34638307680279) (lf 6124958618387998687240) (lf 34638307680279) (lf 34638307680279)) (node (lf 16846119067) (lf 891797393312530454) (lf 16846119067) (lf 16846119067)) (node (lf 3375389) (lf 9224471024023693590598) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769747) (lf 7895918115857467949080) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107757) (lf 1098953083654127624) (lf 8389107757) (lf 8389107757)) (node (lf 1925323) (lf 7305649328194964455450) (lf 1925323) (lf 1925323)) (lf 3539273))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 7895963154052764991516) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1071933684510441484) (lf 13490512009) (lf 13490512009)) (node (lf 9150697582724241866934) (lf 7748542328248197529636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112710479093899) (lf 1144006675268616232) (lf 112710479093899) (lf 112710479093899)) (node (lf 1450033) (lf 738667313360044044) (lf 1450033) (lf 1450033)) (node (lf 1089988771796639890) (lf 747675606824828942) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1056889) (lf 1071967769371164714) (lf 1056889) (lf 1056889))) (node (node (lf 14295441555) (lf 1144027565989544014) (lf 14295441555) (lf 14295441555)) (node (lf 3825655861) (lf 909801896485765128) (lf 3825655861) (lf 3825655861)) (node (lf 1794263) (lf 91262283989014) (lf 1794263) (lf 1794263)) (node (lf 3309863) (lf 9224471030620763357266) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 8043537104443686584344) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 9076743914961557405704) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574767) (lf 84665751126042) (lf 69826572574767) (lf 69826572574767)) (lf 3391829))) (node (node (node (lf 79791760605869319544422404) (lf 819744752580083736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524425) (lf 7896017198347805163550) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398212746) (lf 9224263826554996965388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727731871803) (lf 909818389160345638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 43432789794827) (lf 981880387217866798) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686381) (lf 891802890870751265) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 891790796242960398) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 1071965570347876402) (lf 3514795) (lf 3514795))) (node (node (lf 30238650327059) (lf 1135039058432458864) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416524441) (lf 9224065665972369047560) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 137447141097494) (lf 1892515) (lf 1892515)) (lf 3506479)) (node (node (lf 10551816850933027127310) (lf 8043564126041450856472) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 17114325167) (lf 8781289767206029213708) (lf 17114325167) (lf 17114325167)) (node (lf 1974385) (lf 7748524308352129875994) (lf 1974385) (lf 1974385)) (lf 3211631)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 3557138469) (lf 7896044216647034552344) (lf 3557138469) (lf 3557138469)) (node (lf 1736904) (lf 7453178237092054122508) (lf 1736904) (lf 1736904)) (node (lf 68727329169461) (lf 747687701452734500) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033271307) (lf 756694358199435294) (lf 5033271307) (lf 5033271307)) (node (lf 11611185293) (lf 8043600163634562908200) (lf 11611185293) (lf 11611185293)) (node (lf 13893198023) (lf 909805195020648462) (lf 13893198023) (lf 13893198023)) (node (lf 14020102025499227619420) (lf 8781559997477323096102) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7600842271574514024582) (lf 954863187500105782) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443187381) (lf 630578717441228808) (lf 16443187381) (lf 16443187381)) (node (lf 67626072694859) (lf 9076743918260092289038) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 74770146476040) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15503794345) (lf 1098993765584617494) (lf 15503794345) (lf 15503794345)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 9371873814539030609944) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177416278150) (lf 747674507313201164) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69827109511223) (lf 891802890870865956) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24740152582149) (lf 810740302842593320) (lf 24740152582149) (lf 24740152582149)) (node (lf 91277957943849737030778894) (lf 7896134300734210031662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965261) (lf 9224065669270903930894) (lf 7583965261) (lf 7583965261)) (node (lf 17114816759) (lf 115454224252970) (lf 17114816759) (lf 17114816759))) (node (node (lf 96766755176584) (lf 1144016570873266234) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638307581975) (lf 7453124191697502322696) (lf 34638307581975) (lf 34638307581975)) (node (lf 138003407790235) (lf 1107970178647539734) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490077) (lf 9076743951245441122378) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 9297870665461944008728) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 7748524298456525225992) (lf 12685107357) (lf 12685107357)) (node (lf 16980467917) (lf 9002749782979330211866) (lf 16980467917) (lf 16980467917)) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 900809545336029200) (lf 13745036271621) (lf 13745036271621)) (node (lf 10920724719606218129416) (lf 6420223629252828135454) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50032947060747) (lf 891789696731332620) (lf 50032947060747) (lf 50032947060747)) (node (lf 13872528070710259515480) (lf 9224281854147646013476) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 112711552966797) (lf 837764099630121004) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 78073983025166) (lf 3288703017) (lf 3288703017)) (node (lf 1531274456747122770) (lf 8781397854696597929998) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3219847) (lf 1071972167417741354) (lf 3219847) (lf 3219847))) (node (node (lf 12147990681) (lf 1117009266760155220) (lf 12147990681) (lf 12147990681)) (node (lf 3825639465) (lf 1107960283042856968) (lf 3825639465) (lf 3825639465)) (node (lf 1761487) (lf 945847186716147734) (lf 1761487) (lf 1761487)) (node (lf 3506473) (lf 9224480056511715786868) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663781805736280076) (lf 9371702677753190219800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 9224443968341068857352) (lf 8523341879) (lf 8523341879)) (node (lf 13503584177088541343790) (lf 1071941381091835930) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 963859940656201752) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342104577880981547) (lf 6641611585233067819048) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1495245659191222284) (lf 9076707888363561631756) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1702428837122097210) (lf 1107976775717437478) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 81605370651179753903570950) (lf 1144009973803499566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 32439284441139) (lf 3355787297) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 1098956382189010958) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 945866977925742642) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 1144052854756982908) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 7305649318299359805448) (lf 1531963) (lf 1531963)) (node (lf 133056612319394) (lf 130849266090006) (lf 133056612319394) (lf 133056612319394)) (lf 3277107)) (node (node (lf 12819095695) (lf 7379508360984463310872) (lf 12819095695) (lf 12819095695)) (node (lf 516145) (lf 738667307118805004) (lf 516145) (lf 516145)) (node (lf 1974511) (lf 7748542322750639390746) (lf 1974511) (lf 1974511)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 9371783742546483036184) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990151) (lf 9224065668171392303116) (lf 47834057990151) (lf 47834057990151)) (node (lf 134706483601589) (lf 8781397866791225835556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2885902347) (lf 819744752982736926) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 7822257249148155150376) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197967) (lf 1107963581577740302) (lf 13893197967) (lf 13893197967)) (node (lf 14020102025498824769596) (lf 8781596026274342125606) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 44531361898505) (lf 1116992774085738550) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520925860) (lf 7748263089678137262088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12765561280206010400794) (lf 9224443971639603740686) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3424537) (lf 8781596043866528170054) (lf 3424537) (lf 3424537))) (node (node (lf 50029859659787) (lf 6420178589958019465240) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124085) (lf 1071931485487185928) (lf 4094124085) (lf 4094124085)) (node (lf 16711753897) (lf 1108016358136594454) (lf 16711753897) (lf 16711753897)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 127004935774343) (lf 9371909843336049639448) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 8781397853597086302220) (lf 44535120453641) (lf 44535120453641)) (node (lf 1684412239320891446) (lf 1107975676205875236) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 42334217805837) (lf 918826693899681832) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 8855401025763917086774) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 7305649321597894688782) (lf 1728595) (lf 1728595)) (node (lf 17114816703) (lf 137447141163050) (lf 17114816703) (lf 17114816703))) (node (node (lf 5570224147) (lf 1135017068199903304) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 9076437670186895654920) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 90163309215766) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 9224444004624952574026) (lf 3473695) (lf 3473695))) (node (node (lf 120409073885339) (lf 6641584554839210524696) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 9224263824355973709832) (lf 16980091061) (lf 16980091061)) (node (lf 16980222125) (lf 747682203894595610) (lf 16980222125) (lf 16980222125)) (lf 3490125))) (node (node (node (lf 40134925950981) (lf 981874338628845584) (lf 40134925950981) (lf 40134925950981)) (node (lf 11342766245) (lf 7379454321087469649950) (lf 11342766245) (lf 11342766245)) (node (lf 1486230763086635018) (lf 1098955282677383180) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 13872528070710125068344) (lf 9224317882944665042980) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 918828892453707914) (lf 981879287706239020) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703081) (lf 1098956383061966862) (lf 7583703081) (lf 7583703081)) (node (lf 16443416787) (lf 78068681359374) (lf 16443416787) (lf 16443416787)) (node (lf 3285391) (lf 1099009158747635754) (lf 3285391) (lf 3285391))) (node (node (lf 98966516727954) (lf 1080981569252753494) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639513) (lf 693629112224530440) (lf 8120639513) (lf 8120639513)) (node (lf 1695903) (lf 1125991174495322134) (lf 1695903) (lf 1695903)) (lf 3260715)) (node (node (lf 103914386186381) (lf 7895981166252251250712) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 5682236762817187397644) (lf 12819325111) (lf 12819325111)) (node (lf 132507191861423) (lf 891797393312727066) (lf 132507191861423) (lf 132507191861423)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 734173611149213724) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 9150368779262130241576) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 9076743917160580661260) (lf 1679501) (lf 1679501)) (node (lf 140204713140411) (lf 945847186716246054) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 96216999387275) (lf 927840490224205876) (lf 96216999387275) (lf 96216999387275)) (node (lf 1378133375302656018) (lf 115454224187425) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5973401673) (lf 7748524301755060109326) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 1126010965704917042) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 7600842263873569800208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 67624193450027) (lf 9002749773083725561864) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023655) (lf 909835981346619414) (lf 2023655) (lf 2023655)) (lf 3424565)) (node (node (lf 270361) (lf 9150395792063801491480) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 891789696731103244) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443662547) (lf 9224281848650087874586) (lf 16443662547) (lf 16443662547)) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3342715) (lf 1335443) (lf 1335443)) (node (lf 98967590576290) (lf 8855337958876459368472) (lf 98967590576290) (lf 98967590576290)) (node (lf 1468220762355195910) (lf 7305649320498383061004) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104664330421) (lf 90163309264932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10403029131) (lf 954852741804097566) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 7822347321140702724136) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 693632410759413774) (lf 131405532684431) (lf 131405532684431)) (node (lf 139105000128700) (lf 9003083055948826001446) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 82209907429036952849072136) (lf 918836589504331834) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 9224002615577585745928) (lf 31339772698647) (lf 31339772698647)) (node (lf 16846119123) (lf 738675003700232214) (lf 16846119123) (lf 16846119123)) (node (lf 3244315) (lf 9003083073541012045894) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 7379409281792660979736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 891787497708077064) (lf 4094074925) (lf 4094074925)) (node (lf 136354878521512) (lf 1126035154961088534) (lf 136354878521512) (lf 136354878521512)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101460473106039095304) (lf 76969169731596) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136905775308983) (lf 8781541981979301953572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 81000834017453136196747268) (lf 981877088682983464) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731410598) (lf 8855419057754612645974) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1522263958689046546) (lf 9002749776382260445198) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 17114718399) (lf 1098987168514752554) (lf 17114718399) (lf 17114718399))) (node (node (lf 1269907) (lf 963883580894396494) (lf 1269907) (lf 1269907)) (node (lf 135252682408119) (lf 747672307484508168) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241820701) (lf 1071946878649925654) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 9003083080138081812562) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263826) (lf 7527028270378879615000) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9298010295745849426076) (lf 9076707886164538376200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138554170245292) (lf 8781397861293667696666) (lf 138554170245292) (lf 138554170245292)) (lf 3227987))) (node (node (node (lf 40134926082057) (lf 734173610880778264) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653541) (lf 7895963155152276619294) (lf 11879653541) (lf 11879653541)) (node (lf 1053962173398221003) (lf 7748524300655548481548) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905708437688) (lf 9076897052742051069988) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 25840603766799) (lf 837765199141748782) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 135247849332758) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 1071934784022069262) (lf 48934106587159) (lf 48934106587159)) (node (lf 3350935) (lf 1126034055449444394) (lf 3350935) (lf 3350935))) (node (node (lf 116560313417880) (lf 1080983768276009050) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622839) (lf 7748326140072920563720) (lf 16711622839) (lf 16711622839)) (node (lf 761889) (lf 115454224187414) (lf 761889) (lf 761889)) (lf 3391789)) (node (node (lf 17044242358287) (lf 7379481339386699038744) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 639588116256112652) (lf 12819292335) (lf 12819292335)) (node (lf 8855513644349823500462) (lf 1098962979258777626) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))) (node (node (node (lf 900803498022609030) (lf 837759151358033948) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 7822230227550390878248) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139599) (lf 9224443970540092112908) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204578857179) (lf 1125991174495420454) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 113810124972175) (lf 1080962877555081268) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 135247849472033) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901717) (lf 9224263827654508593166) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 1126015363751493682) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028833030774806) (lf 6198808653873847435288) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67623924883483) (lf 747672308289945608) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040911047) (lf 1107994367903711254) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1098955282677153804) (lf 1548473) (lf 1548473)) (node (lf 1126035163149394130) (lf 9224317877447106904090) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3342711) (lf 90117) (lf 90117)) (node (lf 3557105701) (lf 9371765728147973521432) (lf 3557105701) (lf 3557105701)) (node (lf 14228750536) (lf 693631311247785996) (lf 14228750536) (lf 14228750536)) (node (lf 66528305913909) (lf 9224470999834437779482) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1006739467) (lf 981874339434151964) (lf 1006739467) (lf 1006739467)) (node (lf 11879686285) (lf 7600878305864728363048) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 78068144324622) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298289549712696230074) (lf 9076689888258703278118) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7600842263877932630150) (lf 900819991971561526) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 5682227753418909384712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278171) (lf 9224281842053018107918) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490065) (lf 1126034055449444402) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 7379400274593406222360) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 9002758780282980319240) (lf 104466222637210) (lf 104466222637210)) (node (lf 16175128777) (lf 1107996566926999574) (lf 16175128777) (lf 16175128777)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 1324083581899038726) (lf 7896134288639582126104) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 118211393151111) (lf 9076536751577721241612) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135043461982617780) (lf 1098968476816850980) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 909811796654784651) (lf 1134996726899245086) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 61026049777679) (lf 9372062974519473537064) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 8781343811501069385742) (lf 7583965263) (lf 7583965263)) (node (lf 14093889002893577404478) (lf 9224480013630762303526) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 79724123619464) (lf 1080966176089964602) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 639585916695986184) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 909811792090447894) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 9224480031222948347974) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769739) (lf 8043492068447412797464) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107741) (lf 1107960283043086344) (lf 8389107741) (lf 8389107741)) (node (lf 16846282987) (lf 7453223280784909303834) (lf 16846282987) (lf 16846282987)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 810737552788455440) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 9150341751067296202780) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646729) (lf 1098955282677317644) (lf 1646729) (lf 1646729)) (node (lf 9372063017957162926262) (lf 8781559996377811468324) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 76968632786956) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970819895442) (lf 7305658328797149446158) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1056881) (lf 1098989367538040874) (lf 1056881) (lf 1056881))) (node (node (lf 12147990675) (lf 963886879429279828) (lf 12147990675) (lf 12147990675)) (node (lf 3825655849) (lf 945830694041600008) (lf 3825655849) (lf 3825655849)) (node (lf 1794255) (lf 91262820859926) (lf 1794255) (lf 1794255)) (node (lf 3326247) (lf 9224480037820018114642) (lf 3326247) (lf 3326247))) (node (node (lf 10478020867438799962124) (lf 8855193843688383250456) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341883) (lf 9224317867551502254088) (lf 8523341883) (lf 8523341883)) (node (lf 62129856700463) (lf 891797393312661530) (lf 62129856700463) (lf 62129856700463)) (lf 3424597))) (node (node (node (lf 79791760605869320014209030) (lf 837759151089598488) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6789194545579406164104) (lf 8043618172535514284062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 7748542315054057996300) (lf 1679437) (lf 1679437)) (node (lf 69827243499579) (lf 945847186716180518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 43433863536651) (lf 1080959579020197934) (lf 43433863536651) (lf 43433863536651)) (node (lf 11879653521) (lf 891802894830452772) (lf 11879653521) (lf 11879653521)) (node (lf 12618104419557713788950) (lf 909805195020877838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3547567) (lf 1098987168514752562) (lf 3547567) (lf 3547567))) (node (node (lf 47830836371475) (lf 1144046257687216240) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622825) (lf 6125057697579801018376) (lf 16711622825) (lf 16711622825)) (node (lf 1990891) (lf 108856349179926) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 10551816850933027094542) (lf 9150368770466037219352) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 17114325151) (lf 9002650696090946486284) (lf 17114325151) (lf 17114325151)) (node (lf 1657395039200723024) (lf 9002902905366661087258) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3244399)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 3020201989) (lf 8043618169236979400728) (lf 3020201989) (lf 3020201989)) (node (lf 1736908) (lf 7748326142271943819276) (lf 1736908) (lf 1736908)) (node (lf 7852433461) (lf 7305658340891777351716) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812062219) (lf 774708756708950046) (lf 1812062219) (lf 1812062219)) (node (lf 12684992653) (lf 9150404808059149271080) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717255) (lf 945833992576483342) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025499227619388) (lf 9002920926362240368678) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1187857) (lf 963870386754863158) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 630578717978099720) (lf 12685058213) (lf 12685058213)) (node (lf 50033349713947) (lf 9224317870850037137422) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 9002920943954426413126) (lf 3326231) (lf 3326231))) (node (node (lf 32437673615379) (lf 9371648634557661675544) (lf 32437673615379) (lf 32437673615379)) (node (lf 137451571470490) (lf 891787497708011528) (lf 137451571470490) (lf 137451571470490)) (node (lf 16712081609) (lf 1108000964973576214) (lf 16712081609) (lf 16712081609)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 7896161310237346398232) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789254) (lf 7305658327697637818380) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528440148023) (lf 909817289648783396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 24740957921293) (lf 819747502097350696) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 7896026217641687826484) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 6125057700878335901710) (lf 7583965257) (lf 7583965257)) (node (lf 140204578889919) (lf 130849266090026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1204243) (lf 927851485340483656) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 7748272096877392019464) (lf 65425170161687) (lf 65425170161687)) (node (lf 1126020317460381850) (lf 1125984577425457174) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359007) (lf 9224317903835385970762) (lf 3359007) (lf 3359007))) (node (node (lf 120407060603027) (lf 9371657641756916432920) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 8781541966586139164680) (lf 16980091067) (lf 16980091067)) (node (lf 16980517069) (lf 9076536759274302636058) (lf 16980517069) (lf 16980517069)) (lf 3342667))) (node (node (node (lf 22541129293829) (lf 918823943845543952) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318121824421) (lf 6641584558137745408030) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081278475) (lf 909804095509250060) (lf 50033081278475) (lf 50033081278475)) (node (lf 13872528070710259515448) (lf 8781596025174830497828) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 774704907479523466) (lf 918828892922937388) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288702993) (lf 945833992576573454) (lf 3288702993) (lf 3288702993)) (node (lf 1531287651155116117) (lf 9002758783581515202574) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 3227907) (lf 1098993765584617514) (lf 3227907) (lf 3227907))) (node (node (lf 14295474329) (lf 1135023665269669972) (lf 14295474329) (lf 14295474329)) (node (lf 3825639449) (lf 1125974681820774408) (lf 3825639449) (lf 3825639449)) (node (lf 2089175) (lf 1071947978161569814) (lf 2089175) (lf 2089175)) (lf 3522857)) (node (node (lf 10478164998020239958028) (lf 6420241640352802766872) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 9076897037348888281096) (lf 4228243487) (lf 4228243487)) (node (lf 1648386740299874350) (lf 1098962979258712090) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3359067))) (node (node (node (lf 110510650499207) (lf 981874339165716504) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342097980676988938) (lf 6715398561528040243240) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1679563) (lf 9224281840953506480140) (lf 1679563) (lf 1679563)) (node (lf 1702429936633724986) (lf 1125991174495354918) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 81605370723237347941498886) (lf 819754099167117364) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32439284424723) (lf 108856349114401) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650887) (lf 1107963581577969678) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 1071967769371164722) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 5829855753602429288464) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064487979) (lf 7453223270889304653832) (lf 33539064487979) (lf 33539064487979)) (node (lf 958501) (lf 134148203626518) (lf 958501) (lf 958501)) (lf 3309875)) (node (node (lf 104464276209806) (lf 7600869289869380583448) (lf 104464276209806) (lf 104464276209806)) (node (lf 499769) (lf 747674506507763724) (lf 499769) (lf 499769)) (node (lf 1974449) (lf 8781559990880253329434) (lf 1974449) (lf 1974449)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3244411) (lf 1335431) (lf 1335431)) (node (lf 810742502202319010) (lf 7600959361861928157208) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468220762757857351) (lf 6125057699778824273932) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104933028053) (lf 9002758795676143108132) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5033385995) (lf 837759151492251678) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349391) (lf 7896044225443127574568) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717199) (lf 1125977980355657742) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599029) (lf 9002956955159259398182) (lf 16980599029) (lf 16980599029))) (node (node (lf 82208726765350394861289480) (lf 1135007172595253302) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 8781280757807751200776) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374874) (lf 9076897040647423164430) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3473689) (lf 9002956972751445442630) (lf 3473689) (lf 3473689))) (node (node (lf 50031738740763) (lf 6641539518842936737816) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 1098953083654062088) (lf 4094124077) (lf 4094124077)) (node (lf 136355549855944) (lf 1126030756914511894) (lf 136355549855944) (lf 136355549855944)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 9372062965723380514840) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 9002758782482003574796) (lf 48933166964745) (lf 48933166964745)) (node (lf 1684415537855774774) (lf 1125990074983792676) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 80999653353768227677749252) (lf 927833893154439208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 9298122883533751631926) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 7453223274187839537166) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114783983) (lf 909835981346619434) (lf 17114783983) (lf 17114783983))) (node (node (lf 3422773267) (lf 1144024267454660680) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322663) (lf 9224011622776840503304) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 891802890870751254) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 9076897073632771997770) (lf 3490079) (lf 3490079))) (node (node (lf 120409073901723) (lf 6715371531134182948888) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 7748542312855034740744) (lf 12684992669) (lf 12684992669)) (node (lf 138554573144268) (lf 7305658335394219212826) (lf 138554573144268) (lf 138554573144268)) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 1080953530431176720) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653543) (lf 7527028273677414498334) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360156401674) (lf 1107962482066341900) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16712130805) (lf 9003083054849314373668) (lf 16712130805) (lf 16712130805))) (node (node (lf 918828892453732493) (lf 1144008874291871788) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703057) (lf 90162369667094) (lf 7583703057) (lf 7583703057)) (node (lf 2007253) (lf 891790796242894862) (lf 2007253) (lf 2007253)) (node (lf 3293443) (lf 1108016358136594474) (lf 3293443) (lf 3293443))) (node (node (lf 116558702772370) (lf 1117010366271782998) (lf 116558702772370) (lf 116558702772370)) (node (lf 12416639157) (lf 693629112761401352) (lf 12416639157) (lf 12416639157)) (node (lf 2089119) (lf 3355787286) (lf 2089119) (lf 2089119)) (lf 3309867)) (node (node (lf 12684861581) (lf 6641611576436974796824) (lf 12684861581) (lf 12684861581)) (node (lf 12819325103) (lf 6051171644292049518604) (lf 12819325103) (lf 12819325103)) (node (lf 140203773255855) (lf 909811792090644506) (lf 140203773255855) (lf 140203773255855)) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 774708756574732316) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 6715425583125804515368) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9224317869750525509644) (lf 1695823) (lf 1695823)) (node (lf 139105067229403) (lf 1071947978161668134) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 113809185431691) (lf 954862087988478004) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378133375436873746) (lf 130849266024481) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8120901719) (lf 8781541969884674048014) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 1071972167417741362) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 7896026197850478526480) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 9076536749378697986056) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892551) (lf 945864778902454294) (lf 1892551) (lf 1892551)) (lf 3408183)) (node (node (lf 270353) (lf 6863008534118911098904) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 909804095509020684) (lf 1564861) (lf 1564861)) (node (lf 16846348531) (lf 8781596019677272358938) (lf 16846348531) (lf 16846348531)) (lf 3457393)))) (node (node (node (node (lf 89070240874630) (lf 3375485) (lf 89070240874630) (lf 89070240874630)) (node (lf 1368103) (lf 9150485864056349065240) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849094) (lf 7453223273088327909388) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1135043461982863572) (lf 891802890870800420) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13624254603) (lf 963859941058854942) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 9150512894450206359592) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714383) (lf 693632411296284686) (lf 16040714383) (lf 16040714383)) (node (lf 2089087) (lf 9076870032243798425638) (lf 2089087) (lf 2089087))) (node (node (lf 82209907429036952849055752) (lf 927843788759089210) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508519) (lf 639585915353808904) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569883) (lf 747682203089190934) (lf 14698569883) (lf 14698569883)) (node (lf 3277083) (lf 9076870049835984470086) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 7526983234382605828120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 909801896485994504) (lf 4094074909) (lf 4094074909)) (node (lf 136355549610152) (lf 6125057707475405668378) (lf 136355549610152) (lf 136355549610152)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 734173610343907344) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 6715371533333206204444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477229061658451976) (lf 891789696731267084) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9372063017957968363734) (lf 9002902910864219226148) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 95117487743115) (lf 1080956280485314600) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 9372026973210245202010) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1522266157712302098) (lf 9076536752677232869390) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1148555360443678910) (lf 1107994367903711274) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1728659) (lf 981897979403911246) (lf 1728659) (lf 1728659)) (node (lf 135252279746726) (lf 74769609441288) (lf 135252279746726) (lf 135252279746726)) (node (lf 8389369933) (lf 1098968476816801814) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 9076870056433054236754) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 7600815246673852039192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 9224281838754483224584) (lf 1564735) (lf 1564735)) (node (lf 138554572898476) (lf 9002758790178584969242) (lf 138554572898476) (lf 138554572898476)) (lf 3277139))) (node (node (node (lf 79790579942186610048679940) (lf 756694357796782104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524453) (lf 8043537107742221467678) (lf 12416524453) (lf 12416524453)) (node (lf 981897982156300426) (lf 8781541968785162420236) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056315) (lf 9224480012531250675748) (lf 2056315) (lf 2056315))) (node (node (lf 43432789811215) (lf 900815593925050414) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 135248588226582) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 1098956382188945422) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 1126035154961088554) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 1117012565295038554) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 8781343808202534502408) (lf 12416622761) (lf 12416622761)) (node (lf 12987084339227268874272) (lf 130849266024470) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3457325)) (node (node (lf 34636696838159) (lf 7600842268271616311320) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 7305550241306580729868) (lf 12819292319) (lf 12819292319)) (node (lf 9372026984762365821102) (lf 1107970178647736346) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 918823944650850332) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 90671650296583557193433100) (lf 7896017203845363302440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 9224470992137856385036) (lf 44535523106831) (lf 44535523106831)) (node (lf 140204578660539) (lf 7453376409769309945894) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 113811198713999) (lf 1116991674574110772) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 1071965570347876385) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973286937) (lf 7748542316153569624078) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 1099009158747635762) (lf 3293455) (lf 3293455))) (node (node (lf 84628054252200188107210760) (lf 6420169582758764707864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 7305658325498614562824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 1126008766681628694) (lf 16040911015) (lf 16040911015)) (lf 3473723)) (node (node (lf 29140078370853) (lf 7896026202248525037592) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 1107962482066112524) (lf 1548465) (lf 1548465)) (node (lf 2007157) (lf 9003083049351756234778) (lf 2007157) (lf 2007157)) (lf 3211639))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 2751766533) (lf 7379535382582227583000) (lf 2751766533) (lf 2751766533)) (node (lf 14228750536) (lf 693631311784656908) (lf 14228750536) (lf 14228750536)) (node (lf 8389566549) (lf 9224480007033692536858) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812045835) (lf 1080953531236483100) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 7822239234749645635624) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551566) (lf 78068681195534) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9372076526007534436538) (lf 9224263840848648126502) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7600842271574581174410) (lf 918834390481076278) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11363716799950966136868) (lf 6051162634893771505672) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626206978123) (lf 8781596013080202592270) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162391) (lf 1126035154961088562) (lf 3162391) (lf 3162391))) (node (node (lf 32437673631771) (lf 7600761203478323494936) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705696443) (lf 9076545756577952743432) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711999689) (lf 1126010965704917014) (lf 16711999689) (lf 16711999689)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 1324087979945549830) (lf 8043708241229526974488) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1035945575865450695) (lf 9224110704167666089996) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2023543) (lf 1107975676205809700) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1144003926154002462) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7600896323561772761134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465169) (lf 9002704740385986658318) (lf 5436465169) (lf 5436465169)) (node (lf 14093889002893308969022) (lf 108856349179946) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 96766755192972) (lf 1116994973108994106) (lf 96766755192972) (lf 96766755192972)) (node (lf 65424633258023) (lf 639585917232857096) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 945840589646282774) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 8781596046065551425610) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 8855148807692109463576) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107381) (lf 1125974681821003784) (lf 12685107381) (lf 12685107381)) (node (lf 16040943819) (lf 7748371185964799000602) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 891803995215036551) (lf 819744752043212816) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 22542605918217) (lf 9371702679952213475356) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1107962482066276364) (lf 1663051) (lf 1663051)) (node (lf 9372058511608756486326) (lf 9002920925262728740900) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 112710479126669) (lf 810742501865848876) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719401) (lf 738668412871671822) (lf 3288719401) (lf 3288719401)) (node (lf 1089990970954113170) (lf 7453232281387094294542) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3162371) (lf 1107996566926999594) (lf 3162371) (lf 3162371))) (node (node (lf 14295474323) (lf 981901277938794580) (lf 14295474323) (lf 14295474323)) (node (lf 3825655833) (lf 1071931485487022088) (lf 3825655833) (lf 3825655833)) (node (lf 2089179) (lf 891803990382395414) (lf 2089179) (lf 2089179)) (node (lf 3424553) (lf 9076897093423981297774) (lf 3424553) (lf 3424553))) (node (node (lf 10478164982626875817996) (lf 9150341748868272947224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228309039) (lf 9003083039456151584776) (lf 4228309039) (lf 4228309039)) (node (lf 69826438094895) (lf 909811792090578970) (lf 69826438094895) (lf 69826438094895)) (lf 3473749))) (node (node (node (lf 79791760605869320014209028) (lf 900809545872900120) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 32438747504683) (lf 8043744273325080887326) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495245659191222346) (lf 8781559983183671934988) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1702429936701104218) (lf 1071947978161602598) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 43433863667727) (lf 1116988376039227438) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 91262283989025) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 945833992576712718) (lf 14430134471) (lf 14430134471)) (node (lf 3383707) (lf 1107994367903711282) (lf 3383707) (lf 3383707))) (node (node (lf 30238650327047) (lf 1135043456478969976) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622809) (lf 738665108498317320) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 111055640870934) (lf 1925283) (lf 1925283)) (lf 3195187)) (node (node (lf 10671579279) (lf 9371729699350954491928) (lf 10671579279) (lf 10671579279)) (node (lf 9371806279240076607646) (lf 9076437672385918910476) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13577380161132323012656) (lf 9076689881661633511450) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3260783)))) (node (node (node (node (lf 1161938600137375748) (lf 3506553) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3557072901) (lf 9150422813661565763608) (lf 3557072901) (lf 3557072901)) (node (lf 1630279) (lf 9002704739286475030540) (lf 1630279) (lf 1630279)) (node (lf 139104933028083) (lf 7453232293481722200100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885804043) (lf 783715955963707422) (lf 2885804043) (lf 2885804043)) (node (lf 846773498580074636) (lf 9371765736944066543656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 1071934784021905422) (lf 113813078204559) (lf 113813078204559)) (node (lf 114852675792889672658288700) (lf 9076707902657212792870) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9346855575561) (lf 981884785264377910) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 7305541231908302716936) (lf 16443220149) (lf 16443220149)) (node (lf 67626072694811) (lf 9003083042754686468110) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375385) (lf 9076707920249398837318) (lf 3375385) (lf 3375385))) (node (node (lf 50029859659795) (lf 6198817661073102192664) (lf 50029859659795) (lf 50029859659795)) (node (lf 137451705688218) (lf 909801896485928968) (lf 137451705688218) (lf 137451705688218)) (node (lf 16712081577) (lf 1126015363751493654) (lf 16712081577) (lf 16712081577)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 127005338443943) (lf 8043744270026546003992) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442438) (lf 7453232280287582666764) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826975031351) (lf 945846087204618276) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143965709) (lf 837761900606865448) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221927) (lf 8043618184630142189620) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 738668407033200654) (lf 5436416017) (lf 5436416017)) (node (lf 17114816751) (lf 134148203626538) (lf 17114816751) (lf 17114816751))) (node (node (lf 1812127763) (lf 963880282359513160) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 8781289765007005958152) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 747687700647411734) (lf 6241869909) (lf 6241869909)) (node (lf 3408159) (lf 9003083075740035301450) (lf 3408159) (lf 3408159))) (node (node (lf 102814874558603) (lf 6346436649659320827928) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058221) (lf 9002902895471056437256) (lf 12685058221) (lf 12685058221)) (node (lf 16980517037) (lf 9224110711864247484442) (lf 16980517037) (lf 16980517037)) (lf 3391821))) (node (node (node (lf 40133315338245) (lf 927831143100301328) (lf 40133315338245) (lf 40133315338245)) (node (lf 101716168335525) (lf 6715371534432717832222) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486237360290627659) (lf 945832893065084940) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 113643749955258445950812216) (lf 9002956954059747770404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 918820095555379338) (lf 927836092177694764) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7583703085) (lf 945833995731091470) (lf 7583703085) (lf 7583703085)) (node (lf 16443416787) (lf 9076545759876487626766) (lf 16443416787) (lf 16443416787)) (node (lf 3252619) (lf 1108000964973576234) (lf 3252619) (lf 3252619))) (node (node (lf 14295670937) (lf 1144030864524427348) (lf 14295670937) (lf 14295670937)) (node (lf 8120639541) (lf 6051225685288554807304) (lf 8120639541) (lf 8120639541)) (node (lf 1761439) (lf 1098969576328445974) (lf 1761439) (lf 1761439)) (lf 3195179)) (node (node (lf 10537361549) (lf 7379472332187444281368) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 9224470989938833129480) (lf 8523341871) (lf 8523341871)) (node (lf 140203907735787) (lf 1107970178647670810) (lf 140203907735787) (lf 140203907735787)) (lf 3391835))) (node (node (node (lf 92919001325703) (lf 1080953530968047640) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577746755594) (lf 7600842277067709333544) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13758980237) (lf 8781596011980690964492) (lf 13758980237) (lf 13758980237)) (node (lf 140204713140467) (lf 891803990382493734) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 81605370723245044590043142) (lf 837768497676632116) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1378133375436881971) (lf 108860308766762) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135254360342726) (lf 1125977980355887118) (lf 135254360342726) (lf 135254360342726)) (node (lf 3260681) (lf 1098989367538040882) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 6420151563962208682000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 7748371176069194350600) (lf 34638576115755) (lf 34638576115755)) (node (lf 23891705892) (lf 135247849472022) (lf 23891705892) (lf 23891705892)) (lf 3326259)) (node (node (lf 270367) (lf 7896017195049270280216) (lf 270367) (lf 270367)) (node (lf 1056829) (lf 76968632696844) (lf 1056829) (lf 1056829)) (node (lf 16577896691) (lf 9002920919765170602010) (lf 16577896691) (lf 16577896691)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3277179) (lf 1204363) (lf 1204363)) (node (lf 94569275629730) (lf 7896107267041817853976) (lf 94569275629730) (lf 94569275629730)) (node (lf 12027664488512367419398) (lf 738667307521572876) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104933028021) (lf 9076545771971115532324) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033517067) (lf 900809546275553310) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 8043618178033072422952) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714439) (lf 6051225688587089690638) (lf 16040714439) (lf 16040714439)) (node (lf 16980598973) (lf 9076743931454231822374) (lf 16980598973) (lf 16980598973))) (node (node (lf 82209907356971112272592904) (lf 1144014371850010678) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 9002641686692668473352) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191309338) (lf 9224470993237368012814) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3490073) (lf 9076743949046417866822) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 6715326495137909162008) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124061) (lf 1107960283043020808) (lf 4094124061) (lf 4094124061)) (node (lf 136355549855912) (lf 1108019656671526934) (lf 136355549855912) (lf 136355549855912)) (lf 3260743))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 6198817663272125448220) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061658452038) (lf 9076545758776975998988) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 140204444672243) (lf 7453376408669798318116) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 81000833945388945089052676) (lf 954855490918711336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 8043744288718243676218) (lf 131404458745999) (lf 131404458745999)) (node (lf 1522266157846528083) (lf 7748371179367729233934) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310388927) (lf 945864778902454314) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5570256915) (lf 963882481382768716) (lf 5570256915) (lf 5570256915)) (node (lf 104465954168998) (lf 693629111150755848) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241820749) (lf 909817289648668694) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 9224471026222716846154) (lf 3522847) (lf 3522847))) (node (node (lf 6862900449933387776138) (lf 6862945483724127797272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091053) (lf 8781559980984648679432) (lf 16980091053) (lf 16980091053)) (node (lf 138554573144236) (lf 7453232287984164061210) (lf 138554573144236) (lf 138554573144236)) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 1134996725959720976) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524455) (lf 7600815249972386922526) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360290619402) (lf 1125976880844259340) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16712130745) (lf 9076870031144286797860) (lf 16712130745) (lf 16712130745))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 2818842646) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 909805195020812302) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 1126030756914511914) (lf 3318163) (lf 3318163))) (node (node (lf 116560313385106) (lf 1135024764781297750) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416639145) (lf 7305604282303086018568) (lf 12416639145) (lf 12416639145)) (node (lf 1144034166482518174) (lf 108856349114390) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3326251)) (node (node (lf 103364630364300) (lf 6715398552731947221016) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325087) (lf 6124958620587021942796) (lf 12819325087) (lf 12819325087)) (node (lf 9372026984762366017742) (lf 945840589646479386) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 783715955829489692) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 7379508369780556333096) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 9003083041655174840332) (lf 44535523139655) (lf 44535523139655)) (node (lf 139105067229371) (lf 1098969576328544294) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 87420906365063) (lf 963869287243235380) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 134149076582442) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 9002902898769591320590) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 1098993765584617522) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301641) (lf 8043618164838932889616) (lf 31337759301641) (lf 31337759301641)) (node (lf 67623924949035) (lf 9224110701968642834440) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892519) (lf 1071965570347876374) (lf 1892519) (lf 1892519)) (lf 3506487)) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 1564857) (lf 945832893064855564) (lf 1564857) (lf 1564857)) (node (lf 16577880275) (lf 9002956948562189631514) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 9298059816646293913624) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 7748371178268217606156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135043461982863540) (lf 909817289648717860) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403045515) (lf 981874339568369694) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 7896161319033439420456) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071970524325265550) (lf 7305604285601620901902) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 69827243729007) (lf 9224443984833743274022) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 79724190736521) (lf 954865386523361338) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 5682236760618164142088) (lf 65424767508503) (lf 65424767508503)) (node (lf 16846119115) (lf 84665214124054) (lf 16846119115) (lf 16846119115)) (node (lf 3293467) (lf 9224444002425929318470) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957988797898440714) (lf 7600770210677578252312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107765) (lf 945830694041829384) (lf 8389107765) (lf 8389107765)) (node (lf 1958123) (lf 738675004102967322) (lf 1958123) (lf 1958123)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 756694357259911184) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7379454319987958022172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646791) (lf 909804095509184524) (lf 1646791) (lf 1646791)) (node (lf 9372063017957968363702) (lf 9076689887159191650340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112709673787531) (lf 1116985077504344104) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731410574) (lf 74769609531400) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846519826) (lf 9224110705267177717774) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1056895) (lf 1126008766681628714) (lf 1056895) (lf 1056895))) (node (node (lf 14161240211) (lf 1080977171206242382) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399910) (lf 74770146312200) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241755165) (lf 1107975676205760534) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 9224444009022999085138) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 7822176175558769311768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 8781596009781667708936) (lf 4228341815) (lf 4228341815)) (node (lf 1957999) (lf 9076545766473557393434) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 79791760533807327459983364) (lf 783715955561054232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342749833) (lf 9150341752166807830558) (lf 11342749833) (lf 11342749833)) (node (lf 1053955576194228362) (lf 9002902897670079692812) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69827377979483) (lf 91262820892710) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 43433863553039) (lf 927837191689322542) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 738675009941438490) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1107963581577904142) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 909835981346619442) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 1135026963804553306) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 9002704737087451774984) (lf 12416622745) (lf 12416622745)) (node (lf 1925351) (lf 134148203560982) (lf 1925351) (lf 1925351)) (lf 3506477)) (node (node (lf 86440483642843358226989070) (lf 7822203197156533583896) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325175) (lf 7453124193896525578252) (lf 17114325175) (lf 17114325175)) (node (lf 9372026984762097385646) (lf 1125984577425653786) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 927831143905607708) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11068316686594672459788) (lf 8043591156435308150824) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197556295) (lf 693632409685639182) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372081034555501134042) (lf 7748524314949199642662) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 113811198828687) (lf 1135006073083625524) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299827) (lf 1126008767151816774) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901657) (lf 8781559984283183562766) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 1108016358136594482) (lf 3375377) (lf 3375377))) (node (node (lf 10330573028833030774792) (lf 6641530511643681980440) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 94905178124558541550600218) (lf 7453232278088559411208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 945866977925742614) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 24741763391493) (lf 8043600154838469885976) (lf 24741763391493) (lf 24741763391493)) (node (lf 1515697) (lf 1125976880844029964) (lf 1515697) (lf 1515697)) (node (lf 68727597867093) (lf 9076870025646728658970) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 29140078338053) (lf 7600896311467144855576) (lf 29140078338053) (lf 29140078338053)) (node (lf 1671368) (lf 7305604284502109274124) (lf 1671368) (lf 1671368)) (node (lf 8389566517) (lf 747687700915863588) (lf 8389566517) (lf 8389566517))) (node (node (lf 2885787659) (lf 1144003926019784732) (lf 2885787659) (lf 2885787659)) (node (lf 12684992677) (lf 7896026211044618059816) (lf 12684992677) (lf 12684992677)) (node (lf 12322920481182758518798) (lf 891790796242731022) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2072701) (lf 7748542329347709157414) (lf 2072701) (lf 2072701))) (node (node (lf 7600842271574581174406) (lf 927841589735833654) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622757) (lf 6124949611188743929864) (lf 12416622757) (lf 12416622757)) (node (lf 51133398212635) (lf 9002956941965119864846) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 7748542346939895201862) (lf 3211543) (lf 3211543))) (node (node (lf 50029859676187) (lf 7895909108658213191704) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 9224119709167897591816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711999657) (lf 1071972167417741334) (lf 16711999657) (lf 16711999657)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 1324087980348203014) (lf 9150512885654113337368) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 963883583378350214) (lf 747674506776330252) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69827109511255) (lf 1125990074983727140) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 24740152582155) (lf 783718705078321192) (lf 24740152582155) (lf 24740152582155)) (node (lf 91277957943850287122137102) (lf 8043618181331607306286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 9076491716680959082510) (lf 5436448841) (lf 5436448841)) (node (lf 140204578889967) (lf 111055640870954) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 96766755192968) (lf 1135009371618508858) (lf 96766755192968) (lf 96766755192968)) (node (lf 65424633258007) (lf 7305550239107557474312) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 1098962979258581014) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473693) (lf 9002956974950468698186) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 9150296712871999160344) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 7453376393276635529224) (lf 12685107373) (lf 12685107373)) (node (lf 16846250187) (lf 8781388854094412939290) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 1122313) (lf 837759150552727568) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 6346436652957855711262) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 50033081294923) (lf 1125976880844193804) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 9076707901557701165092) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 819749701120606252) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 78068144414734) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 7748380186566983991310) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1126010965704917034) (lf 3195139) (lf 3195139))) (node (node (lf 14295670931) (lf 1080980469741125716) (lf 14295670931) (lf 14295670931)) (node (lf 8120639543) (lf 1098953083653898248) (lf 8120639543) (lf 8120639543)) (node (lf 1794207) (lf 909818389160312854) (lf 1794207) (lf 1794207)) (node (lf 3457321) (lf 9224471046013926146158) (lf 3457321) (lf 3457321))) (node (node (lf 10478164998020239958042) (lf 9297915701458217795608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309023) (lf 9076870015751124008968) (lf 4228309023) (lf 4228309023)) (node (lf 1648379043718479918) (lf 945840589646413850) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 927831143637172248) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520702001000833034) (lf 7600833269868454576168) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249052440094493458444) (lf 9002920912068589207564) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1702429936701104186) (lf 1098969576328478758) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 81604190059559036492267526) (lf 1135002774548742190) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 1071947978161569825) (lf 16174686353) (lf 16174686353)) (node (lf 16577650899) (lf 1071934784022134798) (lf 16577650899) (lf 16577650899)) (node (lf 3178761) (lf 1126008766681628722) (lf 3178761) (lf 3178761))) (node (node (lf 47830836371463) (lf 1144050655733727352) (lf 47830836371463) (lf 47830836371463)) (node (lf 9150418326558640242840) (lf 738665109035188232) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1990819) (lf 115454224252950) (lf 1990819) (lf 1990819)) (lf 3227955)) (node (node (lf 12819095707) (lf 6715425574329711493144) (lf 12819095707) (lf 12819095707)) (node (lf 516157) (lf 9224011624975863758860) (lf 516157) (lf 516157)) (node (lf 1657395039200477232) (lf 9224263834251578359834) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 10773132750418941878276) (lf 9297996766251510611992) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 47834058006599) (lf 9076491715581447454732) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905641320629) (lf 7748380198661611896868) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5033287691) (lf 810737553727979550) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 7600896320263237877800) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1098956382188781582) (lf 16040714443) (lf 16040714443)) (node (lf 14020102025499227422780) (lf 9224281855247157641254) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 26939175854089) (lf 1080963977066709046) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154597) (lf 7453115184498247565320) (lf 16443154597) (lf 16443154597)) (node (lf 67626072629275) (lf 9076870019049658892302) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 9224281872839343685702) (lf 3408153) (lf 3408153))) (node (node (lf 32437673615371) (lf 6346391613663047041048) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548349) (lf 945830694041763848) (lf 1548349) (lf 1548349)) (node (lf 16174882985) (lf 1099009158747635734) (lf 16174882985) (lf 16174882985)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 9150548914451132366872) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 7748380185467472363532) (lf 1646665) (lf 1646665)) (node (lf 1684415537923154006) (lf 1071946878650040356) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 42334217707533) (lf 900812295390167080) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221903) (lf 7896044233139708969014) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 738668407570071566) (lf 7583965201) (lf 7583965201)) (node (lf 140204578824383) (lf 135247849472042) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3422740499) (lf 981894680869027912) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 9002650693891923230728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869901) (lf 90162772344854) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 9076870052035007725642) (lf 3440927) (lf 3440927))) (node (node (lf 120407060603019) (lf 6420223625954293252120) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058205) (lf 9076689871766028861448) (lf 12685058205) (lf 12685058205)) (node (lf 16174915757) (lf 747682203357724698) (lf 16174915757) (lf 16174915757)) (lf 3457357))) (node (node (node (lf 40133852209157) (lf 963859940119330832) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 6862945487022662680606) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175256455500821782538) (lf 1071933684510507020) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13872528070710259286072) (lf 9076743930354720194596) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 918828891648401546) (lf 963864889196724268) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670225) (lf 1071934784021995534) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 9224119712466432475150) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 1126015363751493674) (lf 3260675) (lf 3260675))) (node (node (lf 14295670941) (lf 981902377450422358) (lf 14295670941) (lf 14295670941)) (node (lf 3825541145) (lf 6125012661583527231496) (lf 3825541145) (lf 3825541145)) (node (lf 2089167) (lf 1107976775717404694) (lf 2089167) (lf 2089167)) (lf 3244331)) (node (node (lf 12684861595) (lf 7600833261072361553944) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9224479997138087886856) (lf 8523341855) (lf 8523341855)) (node (lf 140203907735727) (lf 1125984577425588250) (lf 140203907735727) (lf 140203907735727)) (lf 3539291))) (node (node (node (lf 110511187370119) (lf 1144003925751349272) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577880973322) (lf 7895990182247599030312) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13758980237) (lf 9002956940865608237068) (lf 13758980237) (lf 13758980237)) (node (lf 140204713140443) (lf 909818389160411174) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 81605370723245044522893318) (lf 900818892459933748) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378131176279400466) (lf 111055640805409) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5973401685) (lf 7453376396575170412558) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1107996566926999602) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 7600743184681767469072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 8781388844198808289288) (lf 34638576050203) (lf 34638576050203)) (node (lf 1958119) (lf 137447141163030) (lf 1958119) (lf 1958119)) (lf 3391797)) (node (node (lf 270365) (lf 8043591147639215128600) (lf 270365) (lf 270365)) (node (lf 401441) (lf 76969169567756) (lf 401441) (lf 401441)) (node (lf 16846332147) (lf 9076707896060143026202) (lf 16846332147) (lf 16846332147)) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3309947) (lf 1335435) (lf 1335435)) (node (lf 98967322140834) (lf 8043681219631762702360) (lf 98967322140834) (lf 98967322140834)) (node (lf 1468216364308684806) (lf 738667308058443788) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 136905641074869) (lf 9224119724561060380708) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9597722763) (lf 927831144039825438) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743847) (lf 9150485872852442087464) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893165199) (lf 6125012664882062114830) (lf 13893165199) (lf 13893165199)) (node (lf 16980549821) (lf 9224317884044176670758) (lf 16980549821) (lf 16980549821))) (node (node (lf 82209907429036952849072140) (lf 900822190994817082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 9076428662987640897544) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569931) (lf 9224480000436622770190) (lf 14698569931) (lf 14698569931)) (node (lf 3195163) (lf 9224317901636362715206) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707979) (lf 6862900447727854010392) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 1125974681820938248) (lf 8389107771) (lf 8389107771)) (node (lf 131956832010408) (lf 1126034055449444374) (lf 131956832010408) (lf 131956832010408)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 734170311808974864) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 6420223628153316507676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101460473106039095304) (lf 9224119711366920847372) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140204444672183) (lf 7748524313849688014884) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 81000834017446539126980612) (lf 963862690173468712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12470404365078758055954) (lf 8781388847497343172622) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 17114783935) (lf 1071965570347876394) (lf 17114783935) (lf 17114783935))) (node (node (lf 5570453523) (lf 1144026466477916236) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974287311014) (lf 738665108095549448) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369941) (lf 945846087204503574) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 9224480033421971603530) (lf 3309861) (lf 3309861))) (node (node (lf 8043492070650799079562) (lf 7379454317788934766616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091037) (lf 9002920909869565952008) (lf 16980091037) (lf 16980091037)) (node (lf 131957100478636) (lf 7748380193164053757978) (lf 131957100478636) (lf 131957100478636)) (lf 3195219))) (node (node (node (lf 40134926016521) (lf 1144003925214478352) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 7822176178857304195102) (lf 11342766217) (lf 11342766217)) (node (lf 129207314800843) (lf 7453376395475658784780) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712114361) (lf 9224443983734231646244) (lf 16712114361) (lf 16712114361))) (node (node (lf 17043571204103) (lf 819750800632234030) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702697) (lf 115457378631702) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 945833992576647182) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326211) (lf 1108019656671526954) (lf 3326211) (lf 3326211))) (node (node (lf 116560313417874) (lf 1144031964036055126) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416639129) (lf 7453178234893030866952) (lf 12416639129) (lf 12416639129)) (node (lf 1056861) (lf 111055640805398) (lf 1056861) (lf 1056861)) (lf 3375405)) (node (node (lf 1302559) (lf 6862972505321892069400) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 639588115719241740) (lf 17114325179) (lf 17114325179)) (node (lf 9372026984762366017710) (lf 1071941381091901466) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3440993))) (node (node (node (lf 756688309946753158) (lf 819744752848519196) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538124898341) (lf 7600869298665473605672) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806795) (lf 9076870017950147264524) (lf 61028331806795) (lf 61028331806795)) (node (lf 139105067032763) (lf 1107976775717503014) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 96217938927759) (lf 981883685752750132) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 135247849406497) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 9076689875064563744782) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 1108000964973576242) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 67623924949019) (lf 747672307753074696) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577847527) (lf 1098987168514752534) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 1564849) (lf 1071933684510277644) (lf 1564849) (lf 1564849)) (node (lf 16846315731) (lf 9076743924857162055706) (lf 16846315731) (lf 16846315731)) (lf 3506545)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012546469894) (lf 9371846792941266337816) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113812943986823) (lf 8781388846397831544844) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117027414004367540) (lf 945846087204552740) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 13624270987) (lf 1080953531370700830) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 8043744278822639026216) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 7453178238191565750286) (lf 5436465229) (lf 5436465229)) (node (lf 115457138711704186634747966) (lf 9076897053841562697766) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97316511015049) (lf 963872585778118714) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 6051171642093026263048) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698504347) (lf 84665750994966) (lf 14698504347) (lf 14698504347)) (node (lf 3326235) (lf 9076897071433748742214) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 7822131139562495524888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 1071931485487251464) (lf 4094009373) (lf 4094009373)) (node (lf 2056427) (lf 738675004639838234) (lf 2056427) (lf 2056427)) (lf 3490121))) (node (node (node (lf 11208351879) (lf 774708755769425936) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 7600815248872875294748) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 945832893065019404) (lf 13490512009) (lf 13490512009)) (node (lf 9372063017957968232630) (lf 9224263839749136498724) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 95118293049483) (lf 1134999476013858856) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 693631317086257164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 981902380739747986) (lf 747675606287958030) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1056893) (lf 945866977925742634) (lf 1056893) (lf 1056893))) (node (node (lf 12147957907) (lf 1135020366734786638) (lf 12147957907) (lf 12147957907)) (node (lf 1515577) (lf 891787497707847688) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1125990074983677974) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 9076897078030818508882) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 7895963151853741735960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 9002956938666584981512) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574799) (lf 9224119719063502241818) (lf 69826572574799) (lf 69826572574799)) (lf 3342675))) (node (node (node (lf 79791760605864921497911300) (lf 810737553325326360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879653513) (lf 6715425577628246376478) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173263995018) (lf 9076689873965052117004) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69827377979451) (lf 891803990382428198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 25840603750411) (lf 963865988708352046) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879686289) (lf 84665214181402) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 1125977980355821582) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 945864778902454322) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 1144034163059310682) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 9076491713382424199176) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 135247849406486) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 10551816850933027127318) (lf 7895990173451506008088) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819226783) (lf 7748272099076415275020) (lf 12819226783) (lf 12819226783)) (node (lf 9372022478413690945710) (lf 7453376403172240179226) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3457381))) (node (node (node (lf 900812294652559497) (lf 954852741669879836) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390243469) (lf 9150395800859894513704) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 738668406630432782) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372081034555501134010) (lf 8781541983078813581350) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6420178585566483398790) (lf 1144013272338382900) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 5239505895649074839560) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 9002920913168100835342) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 1126030756914511922) (lf 3440913) (lf 3440913))) (node (node (lf 12416393353) (lf 6715317487938654404632) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 7748380183268449107976) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781927) (lf 1071967769371164694) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 3020234789) (lf 9150404799263056248856) (lf 3020234789) (lf 3020234789)) (node (lf 104466222612656) (lf 6051225687487578062860) (lf 104466222612656) (lf 104466222612656)) (node (lf 68727597867061) (lf 9224443978236673507354) (lf 68727597867061) (lf 68727597867061)) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p45375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7400f861120820fd40f58fe720aa26344cc835b20f1415600c801107fa0fe41ae836106ae293483d82131826305c83a823a9fcf070482a83fd07f207041ae836111122944525839b02ae41ec52384011fce294a83dc217051941d6193857f1845410630881c103b20134024804b021e04440f9801d003e011c8199041030226344cc907b131e41d482bc39f028e415c4cf507ba0c607640c0899920f3264c1cd81c102b241b6200899b0a7a072c835c7270dbe1ebc2345041808e007c00e81f30096012402683190c2240cc82083f303b206044c6899920d641b283bc59f0b7141b60e0815102a64144128906ca0e70e7c200899b1fcf14f47f3506da0e630da835c049008e40cc0ec804b030226340e0906b02a6134c82d506b808e06040e08150a08307040ec80d520da06044c68999208241ac83ad071184a0564839c4010b1e419a838c019043141060c089992096264c1cd9041076a26a435f853f03961ca437088250d1a17fc837c591134d41b60e08181131a0544835d069074a0c2c8358996a0d3060c821906907fe092c835cc1506e6305a834cc2706e630a2833c59f0b6d41961d683fea0c70b741d682110519184683186109fc70e6c7f150638216070400a9006a0c320243b8504f8be615a2819c18301aa413c0f5461183b2060c024804b021e07cc06a801d003e184419f83f507f207ac1c1903f072a41344c6835b06aa264c7f189948c2340cc0e081d9009a0124025810b01aa011c83081810c22413e8238189209d41860e0818303d60604308c98d1332054c0a8861120bf416c82ec40101a5416e1089059875a0c4282bc5391fcd40ce0e081d903060124025810f03e6035400e801f20660fd41fc81eb070640fc8269055931a414e1ad8150a09b0e5419f835d06c20d5c5258a4d1fc70ba41de8fe3060140ce81981c103b20134024810b01aa011c82980d320aa0704826505587e606040a9905102a1414e0c0815302a20eb4828c4d30621412e1d6904185ba0ffa81dc1eb20860e9c820503383820134024804b008e0a2481d81c10216034c0e081d901aa40cc0c4904d2096413e1ef85470aa206044f080dd144941360c181eb209706040a98401133140ce816830b03b2060c06a9043208e40cc816830b03ea06044cb899907161624824c59f0ad1411e1ea83df0aa20604822ca0701ba275a821c38303d641060c08996a07f293c1b08996a07b1ca41f886e10f1140ee0fa830702a20d8410b50398302271a81bc6af0bad40d62ba8568a06706044c6503187a20e0a817c1f5060e093410b502d83020542815c181132140a625e8fb99f721c1a813c361030140963f387508da3067c38d86d10ea209ba811c4511efe09b27f7c10b200d1c26022801a86330764024804b003a0c647f78709187140867dc873aa03f1e943dc501d8fa2205a80dc0ef201e1e4a384c00500021c2280ccf570f45405e7dd84bca02b0e8c7fe501381de404639e900f8ffa1be226cc4d90ab540362bb8568a0171e4436487a308a140264158776a00f11c40664ff582763fd2802c6530c81400e2b786a70c89400637c86cd0e7a088a7ffc6bd0d493ff635f853f07e2072c7fdc7831ff3207c3914ff78d8617943c3c3f10fe61fd43c34fef86320764024804b000a00047f7870986461c227f7c1c1003e042c7f74ff5899e130a7f9c0050006067c38d86d10f4e11527f8c7b910271ff44094fef9fde11c40694fef851238627f6c43d08491c260b587090da21cfc11247b38fda20ac3d94fe99efe3e0a18cc31900960a647f44feb8e9a09aa7f4c0030002155c1354319821e07cc00e801f073e0c647f3c1cb0eb31c9c36f875b04f9155e7c2874c86530c3c10c431983b2012402582991fc20c64194839f003e00740f9810f0aae0fc43c186db0eb209f27f2cc4f18a615dc3204fe38ede1dc436d86dd0f061c941f8855703953f860028001043e05ac7efc73f1fbb1f9c3844fdb8a1a3ef27e3cfc7082d1e5e3e887969fb311547ebcf7f04dd3f56046829904dd3f4e3cc826f0db31b643aa4fd18ea61b5600686d38daa1b4a7b3c4551efe3d9a7b8cf71082d3f3e36c87429f9b1d0c20d8fcb8db21e6237bc8110ded3e6e7cd82269f93105c1118fc78f2e1f443a04fc5898e102a7e1c4bd1f833eec20d4fbf8ade15a27dec4db08363d447ddc7911f7320443db47a58ffa1e927dbc32505e53ed621e842a9f6711b42054fb1864a136c7d14faf85e23e8425d4fad8fa21ef27d5c7e70f753ea621e85929f4f00dc1124fa5853609aa7d1c4bd05e63e863de87d10ed53e7e01782a3044d3e7640887649f371cec364876505e53e663b2881100661cec1124f979eae1d927c8c13b1f213e5617a82f09f270bfc17846f1901e1bc27c8c4cf02ad3e3e3f387689f1b114c7c5c00d0f4a3e263fe86ca9f0f047401c809702053e167ab82229f0702542294f4f812a3d3a7bcc0971ef13e067be84549eff1d4c7bec7d10f513dee04984549ef3010400d4f7788fa3dd622a8f7388363dc67b187a29edf0dcc1794f6d84e209aa7b5c0970072006a7b4c09700353d9e048826e9ecb1d4c1374f6390221e427b0c7fd0e9d3d7e01b8f5a9ebb0a6c7a98f5b844e3d663a68f5790221cea7aac47d08353d4e048829b04dd3d4609a84bc9e9f11f422a4f4d806e089a7a5c1f7056d) (q (ReplayFast.packedGroup 6 0x1d761cd8a7d14fe29ec29984f3038a1c5e2ad8723103e1f520cdc1f303361c5c1cd81c30e461c9436d86dd0f061dc41f8830106422a341e68a6a8e2f28fc06e8a36833729a406e8a7681a740f40e140c183e60444087804b0092076406980c101aa060c1fa81eb033626341b189a7003e0d6c4c98355132a1b04233903f07f20e0a233c3bd0c210fb642c83fd07ea03540a2801b0656264406e899d04aa41f2195c22b056d066e1fc833f0306007c1ae836106ae0d9451a8a4d149629740a58a570c0613e40cc8399148e08c4529853507d5066636083050ede1b6c3c1880507e20cac32640c1833626a41f981d90092011c00f801d0222043c06981811fc625dc0a7899f08ce263c060899b07da1d72060c1d90092011c0f98111021e012c026818301a606047f18977131a26a41f9819b029e267c0a1899910b203540ea80c100360fb4844899d20fa08bc115819906d242120ccc005000600044cb819907ae1c5c4d586c90d7a1c1c8435089877626640f980dd20560f641f089951356163c2c889a5134e16fc1a38ff687db011c0f981110092076406981811fc625dc0cd89a907e6119c4c7814f133e0014001800107da0e4c4cb819907a61c5c81586c901ba1c1c4ce908782da1f662a187579346132629684c888cf053c0c1840b046303240ea419b808e007c0f9810f0096012402681d901a606047f189991352264c841902b01ba26744c6819b131e163c3ab89a4833726a41f981d90092011c0c180d303023f8c4bb81d503b201247f18047003e07cc088810f01a60604118899f1352420c81580dd133a25dc0028003000203244cd853508ce1f641b4854f13560f9435e831302d61c1c3648717033613242a489a0899313bc259855b09921f543e0c81f0f811f661dd8005000600044cb819907a20f5c38b899513561b241a086bd0e0e0fc40b6878909de1b843ec855aa1070f4c841899688cf14d44d483bb1fc6011c00e81f3022201240ec80d303020014001800107da0e444cb819907a20f5c1e98717132a26ac81586c901ba1c1c0b684ef0c5a156c3e987d50dca1b6c41487ad0d42119c2878ff2846326a41f981d90092011c00f81f3021e012c026818301a606047f189771332263442c80d5028a075405f801b04620da4841902b01ba267483e822f210b153c1f2508387760f641f089951356420635e86108463011c00f804b009201340ec80d303023f8c4cc89a9131a035400280030002265c0cc83d107ae0f4c38b8995135640ac36480dd0e0e26740b6841f20fa135431682310b220944267864320ff38f426e8e4ea0870e843d849a983b20124023801f003a0444087804b009a060c06981811fc625dc4d483af1332263442c80d50286053c4cf904b131e0ffc16b902b01ba2674821875d133641fc0ea475d8a6a1d7283fc0c10036094c83ec41f0089410e0238049009626344bb83af2096263c0c18393208541e6064840a935307640248047003e0074088810f0096013406981811fc6264c4cc898d10b225dc83c838f07660edc0e9898f13521ec44cd8401133e08643048c210b22188a3d8c53b0ebb09f4234875d0fb61ec283cc1f3021e01240ec80d3008e012c0c08fe3132626341ff82dd05ca0b5c4c789a5205603744ce87578d860e6400e801f000a000c00085430a9e15244d189ab13420f342e0907502d61c1c364871703320994331827b0d4641a43ab5075868218b4838c3f11ffe41b63c09069905620a2823c8110e0d3f8e023801f03e6043c0258049009a060c069818101aa07ac1ed83df07c6411c1dd83f30a9a15443e181d5130a293c35e861112f6415c7f189af01ba26ea82bc9d901ba284a7f1c049003e3f8c2c485910c86413471883731c494136314862d145d40ce728850b1c913f8e0a78143008e2b0638480c1081518461c8834105d20fc43088300949f279406e8a28930b275406e89f68e1307d4128843d0e1125ee4e980dd13d51f0e4bd80dd130918463b7881f0f050fae360838789961f0436d83198faa156a069c1d903060124025810f03e6035400e801f0c22196c069833f07ea0fe40f58319131a0d6c1aa8993132a3f8c1c3903e86330fe41fa8361209a0e1c52740d38c220c640ec804d0092012c087811103e6035402390330302263406989990cb6007400f87c307e641e482b8ac120da16444cf89a707d617ec1885057a0f2196c0e08211131e415c83a47c3803a007c02387c320d20e94185899706ee305a3e1c1c1003a007c0238005000605440ac813b098e1f0c60b8c1d06ee143481dc4bb0e33067c3dc87fd0e311f0e0c1907120760de41bb8c3881a7011c024903303b2013400e810b03e604440258611030226644c680d3038241e42c78591134a269c361907d002a051c4cf83eb019617ec82d43eb89f214e426587c10f861b6c36e88050e4a19441f581caa0fb196c0e0907582a641b61f984d320da1a641d189a887130d347fe40d3808e0124819804d1332012c0e0810b003e41d40698389074a265c1bc83771c310e2632d81c1030641f40a98fb302760e2283ec1c10306100426780cd01360e261c4852b132e06244d140d3933226340e0821101a6032c00a840102a541d6024804d1332042c82ac15102b2410600a8fe788020332308c31903b2060c02680490096043c08881f301aa) (ReplayFast.packedGroup 6 0x74060810b07c6005400c81a105ba08bc024810f022207cc09d81590802033455f8c0518160ffc2c883a7180608b42a1854f0a920e2419c83350afe18ec2b185f308be304460483750a12282a116c0c1003a042c1f18015045e056400f801903420b7420080cd180604ec60584c704e20044024810f01aa001400184d9051e0adc135822d0e9e1b343dc84b909aa13742168c0689b305641ff838f03e61f0c4bd81c31ff61f0c1cd81f30216134c20080cd157e301460683ff05f20e9c1f88c0306da41121f1c22f033603040268049021e07cc00e801f09b20eec1f983e3133203644ec83e107a60f643bb86428e0f0c8c7f080db13ed0f8e50282f509b208bc06080490096042c00e815307c627c42678591180a302c2a7854902d61b2631f8a0d181d05ae002800106260bbc3b286c90e0e1cec0b7816b09be0364607821f066630024f8ca1f02a50f8e1178153140a13641fb819b0182012408780d5003a007c0238a4517fe08441f183e10e1227c412882bb0b12163c2d285d493e3035405143e383e61f0c4f8907301b20f8a522c1530216287e269905e940b08bc0a849cd82d227da3acc3bb03e61f0c4bd839b03861c8c36d878307e20d343ac44d9845e066c060804d0092043c0f980d5003a13644cc898301b2076c06d89d91426054418ec31d2096273218ec2d7073e070c39087230dca1b6c4148783056e0af411485bd0ba627d450f86bd1ffe0c741f844d9845e066c0608049003a007c0a8810b02a613644eacbff06160ffc60282d70496300419a83230fab265406c89d489b3412c82e43e381b6276a117c0470301068e131857504790686065821917fd066e06080490096043c08881f301aa007400f819b045e0cfc1fa81eb0a8e15342a8855307c606940d081a309b227244e089bf136a1af41e186630faa0d641a989c51362189c1c889ef8d42271e83683f08fab272435e89bf099226f44d98467029e26c226cc3fd07ea03541ad835506c625fc26c8f4b06570cac00d44d983e625ec4c2846720890f8e2a9854d0a8e0fe40f983e312f227244e089bf0d7a14cc26481c5137a1c8439186e50db61f2c3ea855b09b213cc28989c50cb6197452289c687c703541fa81eb0272414a117c19b0092012c11783df140a15444f7822f07c60f7c1ed83d507e6066c060804d0092043c0f980d5003e011c4c29057149e411435e846712f615340f38591209a18fc0ea8143029e290e5608daa942f07d40fb826293df08bc1ef819b0092012c4f78a05935e03742a889ba93df08bc0cd80c1009a0124087801d0aa20f8c1ef83db07aa0eec4f747779306287c50289f50d7a0e540e187210e461b9436d87770f060fc41a3831714360dec32d865f143a185434c4a0d89be0c9c4fd49ef83e6261482b8a4f208a1f0c35e839503861c8c36d878307e20d1c3acc591144e03744f146439486287a20fc41f003509ee09c8150845f066c02680490096043c08881f301aa007400f81eb0a8e15342a8855304f606840d181a50eb208bc4e489c1137e1af4264814f137908be1d783ff05ae415c11782d7149e26142c8904d039a27bc31fc63f0abe190a4f7cc5318460c8c1258c348eb307cc3ac885b136227244dd89b500361af406e8467135e26cc11983348eb31d640f989ef05ae25ec8228467130a08be19a81f7045e006a4f7c1cf07fd09ee2a9854d0a8e066c0608049009604440f9801d13de09ec4bc89c9138226fc35e8533099207144de87210e461b9436d87cb0faa156c26c84f30a26271432d86630cba185c4da89c7074a1a6213dc55303360134024827b0eb31af44bf8591143d09ee4f785530aa215342a3819b01820134024810f03e6007400f827b0eb2415c5208a0c8eb3007c00e810f00920134060819b13de09ec08580d503d6412c50885510a9a151c0f98a1705ae1f0c4f8839f0eb2070a50bc01d003e0ffc50b8015014228ce0a9830b183610f42678c19183a137423f8a22942f04e40de4a118132032a506ca151306285c50f8a0513ea18b429983c30cc6071435090690e4109ee2a985510a9a07cc1d283ff05ba0b5c82b8a4f0f8616444f8839f03861c8439187270dca1b6c36f88290f061d6c13d8a0d130a0ce419a83850afe283e2f9863a941b0f248268fff07e20a7c1a389e293e3272c06e89ce93df03540f5813914a525fe35e86c1146525f61ba82f287130e3c4be83b513de119c50189ff12fe28041e1838893df260450689f31422283c1a683c91ff925f64f7897d13da27c429981c309e61c5a3eec6e30fb9294e0cd8150948b184c34c4a438d7a28ea520c229066928ee4fa89e908ce28120cdc1d70096043c08881f301aa007c0238181067e0fd41fe835d06c20d5c1b281eb0a8e15342a8855302721a940cd81a502960f9c51c846715122a1c2648a8494732a4c54a84c915210f9e53e8a79099229ea0cdc04b0d4a030408780d5003a007c0cd89a907ce06f24d4c00f002e1d7615b82bd0af608ea352c6bd0d822a8a1f3c36901820124025810f022207cc06a801d003e066c1f386a5038629145208a3914760f2483a85bd05791a9600f800500021c8c39286db0dba1e0c3b883f10d4a0c04190816b05e63e7438346a595020f2453943e787ce1d745228a411476290c31484f3057a16f4352882f1337193c403c6dd100d))) (q (ReplayFast.packedGroup 6 0x277c0a789dd0a86278426486c10b22278a0a1c1f301aa0f8c0b5899505ae0ebc1ff83bb07c20f4c4d58997028616444d38629029e267c27c86c90a82268a364c6bd0a5a198c26cc55b09b21a820a1c3af05ae0ffc1f089ab0d7a05ac4ca89a10c5a164431f814f133e13244d181430d9206bc3ac46c9875e290c0ea44d9a0d21f4a1f1c1f3034215244d08591134e1b042a189a30992053c4cf41bb808e007c08780490336034c0c081f30376076c06d84d907c5190e511816b1399136616b864309b216442a4816b0d9227ec51786c108ce28241d486db87a60ffa364c16913fe1b241ff83e107a6280c4f9862707ce150c4fe46c9869a1b041c783b707e228043c185ff0db61dbc18244d985ae05ac4fb86c90b22289c360846709b2281a364c3e107a628a48408a068c8727ac2a489ed02d205ac4f343e381b206844e980d903b607cc2c889e30a92277c0b487d509e60d3436085430a9e27844f2862707ce275c1f182dd13960e64308c3f113361e121f3c34d0d820f9a0ddc047003e0074088810f0092066c0698181018207cc4c981bb05ae420c520899520de034c0cd8049021e07cc00f86c108ce265c26cc3a907fd06ee0f980d5034206ec815427d905220ac40d41bb932616444d38549134206ec1a686c10a86153c4d189ab0c4e0f3413e83e3132e0f9e1c8866313dd0f8e1d4839587a20ffa13ec3cd069a1b0416e82e5131e26941cc85c120e106ee4c98591134e1b044ca8467132e26840dd87d9133d06ee4d38995134218ac42c854f0c7e05141d481bb038707340d68709184506ee0ea8dab0e1202fc10c416b87b22902069c19b01820134024804b021e07cc00e816b067e034c0dd89b714a228f41ae836503b629d41ca8a9683770cfc1ad836106c627a44cc898307c6286a069c16b067e066c06080490096043c08881f3003a007c0dd81c3131a25e40ed80db13760c04069839b13620d4c13e43018d821b0c4e2858b1385070e1fe83f5067e07cc08580d506ba0d5c1b284d90386076c06d830107ce04e44d48543036d0f9e2c483e7042e2ffa1f3c58907fa0fd419083e7019a003c3ae458987fa0fd47a543e78802085c2a1815715ba04ec2a785491b4a18fc51c83e71b56184426f8a8686430fe41fa8382860329dc54d8395147d070e51a8a4b14ba29341cd86c103861c8c39286db0dba1e0c3b883f106420c0226cc1f309b203640ed8a69146e0e5453844d9946a292c52e8a4d14920e6c36083c501a50f8e0ed839587361b04069431d81ba036c4c841bb82d60d841aa835b07fa0fd40cd80c10092042c06a801d003e09ec0a881590022005400c8401019a2ffc602873b049a0ada0b5c04d0092012c023816b037606044db41bb82d6066c06080490096043c08881f30216007400f80470302263406c81db01b626bc0dd89ba838b17bc2b441bb830225e44c681bb063a04e40a98401137214f483581c4863b216c5ff8abf042e08542a1830b05aa27041ff8c050a660f841e983d9038a27244da89b30e42198c19386e510521a820ddc181063a06ec09c80991fce054a18ec3d904fb26cc0b48549137d06ee0c0897920aa06ec4da839503861c9c36f875b030225e482a81bb136a0e54117827d135908be16a906483770e941c1416b833603040268049021e07cc06a801d045e05ac0dd899901b2076c06d89d91426260c13d831d07e60f841e983d90eed08b63c8841883770f8c116816b045e066c024801d008e06ec0078099014213641e981b90a8608bc0b5813902a6066c1f18047003a012411681bb001e026405084d907a606e41ec9063021e007c0f985410b1225dc839898e8b13036c4fb8169144513660d084d90a8606e226cc3f7142e03541e883d70faa068c2c4858f0b22094421e849d0a9216f42eb863f0ac613641938323186913663648fe4837704e40a980d509b206d20d0c1a10e0d06e60dd801503710f8e116816b045e066c024810b003a007c023813902a60f8c3a78643037206d4050854305ae0ffc2a08a328c870b5c321475985ae285c384801b0456098a3a7c13903421c1c3a7854303711d3e09c8153074a190c12c90508d930cb46144643874a0ffa26cc3a509a61c2418843e381323f9a116c16b045e09ea0d0c0dd01b640aa0b5c22f033603040268049021e07cc085801d003e0f8c0b5899901b2076c4ec81a1028e10220d0c019002a06841c489e9045a260a1c4c3e107a60f64321422d8736070c39186db0f0629044fa8341202a0fc450e86c30b5a28620b5c38905ea08b41f18019002a0044117819b01820124025810b003a04ec26c9007180a302c0b5873b07c2302c2c885490d911cee39d87d489b30f8c09d838905ea08b400c8015002208bc06080490096007400f8fef17fe3014605816b0e9e0a3c26c474f930a1cee19183271802303c2bf823c8e0f267406c89da8d9b1e0c1f84389845a0eec1f1822f01820124025810f03e6007409d815907122afc6028c0b09a630342c886cd0a86153c2a486c907a205ac17c82fd07e21e043c186e50db620a439181c3130e262c4c4898109be198c35046cd818200741c4822f180a2afc00f8bff045a0124025810f0eb20a3c1ec84d98e0e09446004389845e05641f1810b208108b61f18015045e066c06080490216007400f822d2096032c4ea422d803e) (q (ReplayFast.packedGroup 6 0x26724dac69d13671ff43f185ca936309e413649af812a3d9a4d6c4dd006a269a4d5c66b1fe212f23dec7d10f7a12f23aac7550cd61dfc40c49a984e209b24d3c41b0f2300343c888110d8d08b6408822c934b0c947cd49a38d3a172a4d0c56100351f8640887e0933f11cc22a499d9f9a089a4cdc4d508352666408842f0f22105a4cbc095204526567f4826c8df303bc0068f890df1264616f8124931f171c228898d9efa1fa24c5c32506ea089c4c4cf5904d101b60368180930f0b9c09345e58d86179230cc6190d3126161d1868e8ab315640ae898103be1d3e395870c8e6b16742ef47018ab61c040f1443789ee10da289c1df0a261d3c39a49838b62102a4c0c4f502ba05e24bfc6bf0a6e1824348497b8be204ec26884c292f3026c22d497782220892414c46d0136033240ec13d0eed203e3fb87038fb61c0a406c2d3095e045a3fdc4d30fe7110c20447ed8bda1d662b88568865707bc1d1853f06561d621c4c1ef07111f6621f84068e531f6c39447d58bda15a23e3c43f00f9051e0a3801a8f8715cc2b446e38dc61cd23c3c7870bcd1eee21f807a8f6315cc21e84288f3b0de41364785887a1022340c59f0d011e0e2d0846b08bd072e0f781ca8e8f1fd43a347778132006a388c8090e211dc62ce85d48097012c1f8476f8ade165208dc1f102fa046c37fc71110121bfa370c6e10f8d1c5e0f781870e2e07223aec80d0e2b1f6c38a475b813e00fc00d47598746072a3abc13b09811c0639587d28dbf1b7c380474f8dc61f3a3a5c7ed0e5720ac39547438ade175a39dc6330eca1ce640887fa8e4b093c10b43e789723e84177430387ce0c0a391c037044a04dc387c73f1f1e0bba384c5610b2502ee05d801a8dcf1424180421783ea085a372c61d0dbb053c30d46c989a6102a321c5ff073a0c0c328876f103e20122eec443080d176e391881f0e1d132636f87f288cf1fd43ce44238dc61d2a210c0a100350fb616984af0bcd0fae40f881c87cf1dc4404882087c717742ae85da871314fc1d181c706571ca437088250d210c86047845086030dd4115c1371f45084e04e81be83b70e140df41c3897a06ee00687bb0fce1b3a0d6c5770ba9068e2bc842c83433d843dc419b8272006a0ccc05f0e72050e40786e682231d0c7e58418821f04f4069c09d0035030628484ba817f285c0d1404d85ba0844131404b900e1e12024c04d0092012c087811103e6035400e801f008e03040cd80d30286068405f898d136e03640ed80db135e26ec42d85430a9e15244e089c9137e05a44d9835906a627144d8862707ce26d410981a907f240c205fc1a103e603541ad835506c602fc2c481bb03b6036c0cc89f51426286c0b486c1142a28ec1c48321035306b40d4801a83330d8c1aa835b067e070c180832b0a921b244fd89ed145e13e43018199073227441fe83f907ea08aa195c36306aa0d6c1fe83f907ea0cfc4f589f7144e288427c860303320e6411589ce860305a44fb89ff0d82150c1f141c38b120d8c1aa835b0656070c2a489fb13da28bc2a786c10c7e28c42338629060228220e1c58906c60d541ad89eb13ee289c51186c108ce281c0a28321035a070c00d432b8b120d8c1aa835b09aa05a44fb89e713fe150c4fe854f0c7e280c31383e713e60c060a28321039a06b4611841f0036093402241bb81aa0d8c1aa835b07fa0fe41fa833f03e6264c4ca89a70d82119c81f81bb133e13e430181990732263c115c2b7049a41e414641c3884208aa0ddc0d50b120ff41fa8145064206b419540bf86aa068418e87d50e0e02fc06c81690a92277a05fc1a1063a1c1c1aa87d506c60d6c0f989991326269c3608467207e02fc4cf85490a861d5c4d040bf863a1c1c1aa87d506c603542a4854f134226ac31f862d028a070c42c835b07f207546d58219017e0fb20d0c1f301aa0d841ab836503420c0406d836506ae0d841ae814b0376150c211854914f62a8454e83eb153d108e0b48a8914e62a1454583eb8a5a13e430183ea837716241fe83f9067e2a6c53b8a8315321b0427c860308ce066454783990376299a180c58906ca0d5c1b0835d07fa0fe419f8a4b149a29743608467029640fc52b84f90c0606641cc8a4703770c840e6907a834306840f9814b0376036453581690a9229ba0ddc54314ba295c52d85490d82132452c41a18342036406d8a6c8343292406e8a548287034c0cd80c1009a0124025810f022207cc00e801f008e050c0c0898d136e036406d89af13760684180814f0375084e119907c834326dc18081a1037726f42a18549138213244df41a1936e216c2a489bf02d226cc1ec81a107fe0b5410981bb039a133c60e843d09ba30620ddc4cf1b4a137421e8da0834326dc1c783b3076e26b481c87b1080226e20a1c0d303360134024810f03e6007c02381810286266406c89d9037606821c4c423045708ac02241bb829e10220d0c2d707120ffc1d483b7143a1afc0b58a3a8287011c00f81110092066c0698181018206ec0a180db03b607cc32181a08d9327e40b48a2a8c870b5c1d783ff07c20f4c1ec85910c8615245148a0713ee289c314814f144213e436485411449190e1d782d707fe0f841e983d90b2225fc3218543029e0f8c4fd8a2f146228245158a2d09f2413436443e382d227e426489fc834303640f981a10a92) (ReplayFast.packedGroup 6 0x247ad508193ba0bba19cc251206208ec10b835307b20ce283ec21520f7085c13882f51f6129761b98a5c84430a6c110504b826e412a366c3eb0d9941e67e8826ca0eb133c20550738b22187a838c29919cd41be1ea8382a0db168c7df506b89aa4196293813d1539417e0fa8568a0bb0c9c09782f2a0b70cb4642505784e2290a82ac30f042d414e09782eea0a315e421450378b460ac481b432983ea0ca2826c23f2089412e19282ee844304dc19282210e7a1cfc7b08f8f04d627441775045842e085417a827105de1da4135504185ea085a81fc7ff0e7d40c62ba9030930300c44c0503d8066089253fc13114fd3e7651187f508c61edc2038f631f3929fe26f832d14fd40e626d8a50a063094411c49c7938e1a8a815c7a508a528be1388a2ea04b131c25d5023827236ca509c137012a28043a9876b1425407609c8db8a02b04e46dd501384ba11042cb50078266284a7fec463081529ee53d87aa9ff708f418982f29fdf10bc2044fe986e628127f3c0430082331a7f2c47d0e0d2a660158a989fc73e3c3674fe1825a1b5a7e5c6831f8b151433f4fb586b219624c0c47f13013ec61368fa38ed20bc27cec42f14a10cf6485833b867a0fd419d49819302105a7c4c13306e63eda7bac4ff1ee7118c7c14f6d832603ba7b3c43d080d3d2e1928b3c95bb13fc26a8a9c9583165c2c98abf86c61962551c2610cb12a862178406953f13342054a9d8bee131254dc25504712a660128cb0880710bc2014a9788aa2a5680f84ba952700ac20c4a918b460712547c575055a2a361298238944b142c5124a8b8df61d4a544c6590b292a1e09b8a82950b06ec25c4a838262358a540c04314e529fe019817094fb0cb4019822694f71b641354a79887e102253bc29f04d529d626a8a738ae63ed2538c02b167129be23e841294db007c5104a6ba08e05c2534c463147d299e0988d4294bb0c945024a5b839a06d252cc73307e1295e23981d70211295614c802f044d294e7ad826a94a300dc20c4a4f89a610223f7c3eb0fdd293617f82ee949712e4524c42f098e1022523cf6104d5291614c826a94033eb47be850b026a2802521c23f04292906018847f1ee6114251fc407081610bc26384191f7627a251ec16f1fba1b3a51dc0250da928e636a8a378ed60bba51ac355067128ce1bf838107fd28c61858218945f0da41364805900a0fac34640b7821a02da516c035083128ae26d84df1a6528a6189823c944f142c214842b08e61354512c455203e1fd2511c50b0fea407c7c14a21804e1b5237ac6f50ea5287e1598238943b0a3c1354a1b812a142c3fa83730f7208ac7b0831304de0a3c11e4a1988e610a250ac025021a007436586f3016d202609b80951011284e1b98a0d85e209b44e8c2f504e208623edc3690fb526164ee841893031144415c42f103f118c203422d845a1b1a3f3c0310fcd204604c8139039a06f2404c50b06e6115417987fd8eda1eaa317c69b0c5d1fd62858f508fcf11fc20d47df80e6049a3edc633097a1a6c27f86848faf0f2483a451383da144a321c6bf0c851c5e299871682d70d540b54707806a274218ec31d0e0d1f4e0f7901480db0d840364437894e10da3e8c1f113011f3635f89848f3f02640cd478d86b6412a328c6c10ca1193e360864e8c971b0432546498d8219220e4c1ef0391071e0f781c68d431af435046a38d7a1a8a34fc6bd0d3d044e0f98112822b07cc08a464d8d821932345c6bf0d15045e0f981168bc71b0c2f145e78d86179a0bec1f102f905e60f8817882f707c40bd468d8d7e1a32348c6bf0d211a2635f86888d1f1afc34747638f1a1d8a3bfc7db0f3d1cce3ed87328daf1dfc36b476d8efe1db238fc77f0e3d1c2e3bf870a8e3b1f4438e46f58fa21bd2377c7d10ddd15b63fa856c8f6b1fd43da47af8fea1eba3afc7f50ebd1f2640487c88f3720243cd47cb903e1f323d6c81f0f591de640f87788f1320ac3e5471b8fce1c6a379c7fd0de51ba640886e88adb1f7c2b6455b8fae156a362c7d30ab50fc63c483f0801b1b1400646d78dae0032363c6c70019077e0f681de83c307b40f041dd83da077208cc1f30231078e0f681e292ff0e744bf480d83e620321f6c6c307d901361ad804c94130d6c82d423983ee08e211dc1f7047508f60fb823c846f07dc11b421583ea085210cc1f5043108c61d982308e8b20243a247dd85e61da4136478b87e2156c3ee878a8f031e041f84a0787e21e343c54a0585e609bc3b4d0250ed1280e2bc8499008210b2500cf8313ff12ec4fec4631f8927e608e810093ef131c4fac4ff097527ce08e80fe93d7136c28489eb000e00244f8c45513df407c25e49eb89b614244f5800b1f8527ae26d85091ee90afe09b8fb085770aec1fb82be92ef00dc4bb49e9826e12e24f2c46b08b9278e2fb856893c300c47ba47a98cd640743d446cf8d9e00324efc10d01d527767b1876493b708fc11149d98a1a12ea4ebc50d0979275618984d51339274e80982268df71f4437d49d189c2106a4e7c50d1ea11b2e365800c939b106c31887950fff1f9c3ff48158fce20524e5c299011a3db24e4c41b138b3d8c3a649c388fe26724e0c41b0b8e1f8c3c949bf806e3f1c7a649b393661e4a3f1c7fd0fc526f67c584549377024c4dcc50f08a926de11386d3801a1b4c3a0499d806e)))) (q (q (ReplayFast.packedGroup 6 0x2902903c56f240d47e616391f8a23f11ac8ce4995812a265205bc01d016d40362d1900c86970d2c88f43898d7e0e22327c4fd0c9d47262b891c8a38f15c48e351898a7e46228bbc03122ed06b62d181aca2f313f48bc445b8136116a888c59d22210e362b8838ca227167488950038be6400a892c5f32249482e01b8222a06f15ec81b50138ae6404a3e6c53f0f9945362c0914ca2ff15cc8bf50c18b024302904c46b0fb1481e2f485948eff133420447498ad6092421d877f0e91481624182a31339480e1fb83fd066948062708418a3ff0b5415b4675875619d434c51fd851208528fdc2c70bc947e62e185e484530b5c1ec8229056d193e1a8864ea3ef0e4c1658a068f0f17cc82446918a7e1a42257c2d3095e1e1a8fac5ed23b147ce2988688a3e3167482f51ef8b5e101a8f6c4cf08111fbe3f785e4a3d7110c50b51e98126142c8d851e7864a24028f2c4dd1449478e26d8a3ea3c315fc2b4466d8b3e17a47df87430cda16ca8efc5f30eb147762f485d48e8716742f48742a3b715dc3ea51d98aee42e28ebc493233d475626485e6a3a716747df51d18d3a18ca3c4c5a1013611bc22f47218f121c828e7c12f0da9473629886610a29472e12e8214a393194c2c951c78ca616524f7c9ef08a542fe26d90bea38b120414f8a7a8c230d4427e8610900b201432851c387e21c540bc47c989ba3d42271c55b0f92138a52cc15b068a29640f151c1853629728dfc46d22ae42824dcc09306ee143c4dc869d0f51402e8d680370f32105a537c47d0812102c2178463201629ba522c08d148946f6096816ca3770a7c2e351b9804211a28dbc07d024d46d616f8128a367022c09986d6a36304dc0e151af81221b5a8d6c0370dad46ae015841a944b024c51251a9876a431e16a828c93af431c137471993ae143438c51a78b3e17bc3498682a16710fc85951a5804a12044de51a38f5611528d0c7670f720bc425d82f5098e055a22dc46d08b5467e2d284609fe312ec7f88668a33b455c84c519b8ae610f42cb519984a2165a8cbcaa1082d465626f90cc835b1a9c0d6519389be08aa4d2c00b000e26928c8c4dd064608aa8c7c6530c39463600985770bea15a28c5c3cf03c146261d1868ca30f194c2cc51859fc60bca8c1c357047546061ad83530475041e1448218820b04140078106a2ff110401e8428a2fb264403b517b806211fc4d346ff85a612bc2f2411986a213f40bd86ff023145e61a8864ca2ef00bc0128b7a93b304d44ec517588da101a142c28705020ffa13fc27f050a0ffa30cc3b10c3145ce04f848d08b90f8e216854b07c5287e01f857b143d188e4c18622a2e315fc827516f8b4a124c22e516d89ba12e28b5d165024545a61289165042a09fc09351678aea08ea8b2c24f007615d48188217217a458e11d83d906a608ba8b0c793082d456e8ad915fa2be12042418edca2bf3bac23f8ee0a2bb17fc6b5515b99ce338423e8ce2a2b309441af8216a2af150c22f4a978a122a5a38fc71f0f5544ae021912aa2ab093c8a85153807e15ec159823ca2a308541d68216a29f094410a514d808610b28a5c5090979452634d8684a28f14244f851458a861524262514389b628928a0c523153944fe12b909ea27b120422a513b827206fa89cc5510aa6177a89bc2dd074e0ffa89ac50f0cd544ce04686d6a26316d4897c3b10d3144b6015803716f944ae2c08428a253003c11e512782e2106c385c70b0f3144962bb86a70c75448e191812f0da608927dac5d501f6175a31cc6391f6944862d1856f0389447e27a8178a23b07d400d509988d6426288dc2e7025144660e98150a22f15842ca500d8be6403288ac471080d444e2f4856f22220f842ea51118ade17a42ec510f81a2033416f8126a21b055c0a9910b86ba0602884c5e90b6d0e3612a833104750e2e1c583f30719104e26d8412a20f18b42e55105885e1052881c031082d440627f847308c143fe1518f9a84d3415c13450fd8eda0bc287dc14f036943e623685dca1ef123423044d9879e136287ac3cf0d451e2e1e7878aa1e741a435150f1827a149c0db50ef904a43b639481c69ff70a3c7fd50eb851e2812874c35109fa193c2f284c91015439e19180331f3543964098668a1c70de413750e189c20cb44bb50df825e0c8c17750dd86ea281286dc50f06f226ba86cc0430475435e04c90d5839a0342869c08d01d543460e6813902ad433e0eb828f0211433634e89aaa19700e408750c98076006a863ca8b01dd431621790c388fe00c47b88320a183010c2154a278126289a85fc32513391eee01e87ba9faf02547eb90aaa17b093c10a4fd9812a3f627d7c1371f5d29ee04a8a7aa1771db47c95041847e410285cc59d0ad129ee53d8450a16f076407747558eaa09ba85ac2a3005e088a859c03d085542c601e801aa15f23a42df88e28c870d34321480f87da203c4064f819f021d4a856c4632157025422840b7810602da50ac083142942a604387dca14f132441850a5849e427a851c5a12143026c237845ca13f00ec11c509d810e09aa84dc08706ea1f7284cc5a108b9425e0ea83af02a942561d481d4a127027c00d50918bee149c09e84c2a11f1e4420b508d885e165a52ec13314b9422e1ab8336a1130424080908785b204a2842c02900662cfa514c28f1451420e23e84509eb7) (q (ReplayFast.packedGroup 6 0xf9e19384df07cd4dfe14f90e2a6fb0594934537b8bc2171a1f1c5e907c54de600c93778b3e07129bac2710b6d4dce017808b26e31b4c7cf536f8d2618829b6c3251f3d4dae0179132a3a314248e892c5097916ee2c785baa6d3163c10a433980220ce29b3c08717b94d96093825923f94d8e049808b19f54d862b58bbea6bf0c8c3ee535d83b2067a7a0c56b1e812a562858a9524654d6e7d689d8a30b00cc19191849ff70dcc7fd535985e605940cf52d78afa4b5a9abc29f04dd4ae6019832325714d5604a837523094d4e2e2866aa5730dd495c53518a120dd47ec534f812a11529a6c02f06ea0234974534b804a2e1a9a4c509234b023c8d253478a163a3a9a2d13104311e1e00c8786a68704745a44a478536291a9a0c7410449438e04890e2a67f35041938e68a67b0c9c97849e38b46278a99dc323064e3a520b3c167033d4ce609c8c9aa66f04e46fa5327811600b40ec93270d9d4cd676a85ef1da14cce76385ef1d854c3e987842ca4e3023493853318a1a0ddc964c08b005a076496486cea65f04e46e7532d8a9e18ea995c1391b7d4ca609c8dd6a64f3f740b853258ffe47428c0c75323014c8e09c8db0a6430224600531f89be298482e531d812a023c65f531b811e02245ea53199c2a17b470953179ffe078c98ac6e310694c4e048930985361b543a087532611413e2d3904ea623194c30f530f891a484a986c9d925eb1ee497a87bea6170a6c984c26b20ae088a983c1391b394c1609c8daca60704e46d353018ca618ea8c0c76b200d455628784528f8f097410b813f0f8d3fee7fd826ea14b4554852824f217a08ec10b82d507b246041ff52ff86ea36fa8b1d03104a2085c8b18214a5fb0cb411252fba30208ba97cc3dd06694bde0ec8ff287c7126415983e2a5eb3d843b69006a5e7168c76052f19a520c8c6de52eb8d0e4baa977c37306ee389a976c5a713c54bae17a86209ebb00cc1b983231eb9276e4ed8214936f00cc19189b6a4e300bc93849af86e6142c50d84d5085a11cc4048a29135d4ba67e88fd4a5cf00bc8d952e5864628e28fbc34323ed1c7e04a871ea5c707641b989d6a5c3024c0488ea6a5bf13ac24b842ca5bb120478852db8272370238fcf830e3e067a941d28305e528761388a1ca5b3142c3df87ab0fea135421684731ef54b5e275849508594b56294845e8b931a6c2e452d3810a2f72968c087181149c636a9270931f12044c752cf82723742966c11d01991c9e3af8726a59704e46e152c98e36067a963c1391b414b167d68800a5870dcc7a952c187b20ada95fc1d92075498e008812b24c54af61918f9ea5770ddc75e52b985363e6a95bc02d22654ad619391d0a29b1234909914ca467024c91951a3812611fc93391a2a56704e468f52b18276359a4f0c47f13c14abe09d8d48a55b04e468e52ab8272346a52bc28f14ad4aa6239810894d729ac17952a789ba1fd2952c13b027236da3b4c37324ca1da47c949f983ae27e2951ce41027a368a950c37504dd49960489264a53f1d740bd529182764a42939c09124e54a7620887f4a537201c3275299806a1e445164f719ee2114294bc7ab21054a5609d8e40a527021c0488c04a4f7076493d5291827234924cdc47313354a3e09c8dd4a51b28b47dd916ca4e7473c1b99272a5170b8c0925289824a01da943c0830da94a16387822481d31bdc0745283833e1c743b5501b8062406c20b52818626454a93fc4e1064e449a93ec0351a5949ee2708170a4f314a423052778906372293ac03700562dfa92dc02b24b549ce3a9826ca4e31d4c52249c1853e120c4e0526f89b63f02936c03101161b52935cfa1097929ae5358764a4d30ddc38c52678062499a7e0cfc10971499e04586d6a4cb0dcc1365263847608e4930c31321d5497e1928976a02f137480b8a2c86031374180525d89b6106292dc035167949663db822b208e063c0b8473b864e1cea928c03524a1495e28580932419495601580351685494e26e803508353e1e1598f86a4a313747e0916ca49f00d40dd916c896f142c7f087bf096d28b626e8a2ca49b136c20d524b812a024c64c5249839a054a3e3c0110f8d491e18883af02a549160e0819ca4870fec1d783ad2483049c065523f826248f626e80351f85473e01a91ce95570e94188478b83da1e2a530cfa1097128d611e8a350471297e2a4846093db00ec11d49e79556297c0ae89e69327264c530815b13d948ee6428c8306e631f24c9c16902be264a91cc2d9024d48de145828307fd48d628583731f5d48ce2858452a2db04c48b6523184ae01f2917c29b19ad414e17f832720a5437e17f90de9fc3024c7f0522d85fe412a915c5450ba948a62a084c2a203106c88084bc9f1b142c0498f8ca44f1eac2295225812a09b2911c27121ad488604883731fc63e4a90fc3130c894876179866b06261a6c322521b89ba48661bb850d0455485e17f921586ee14347d752138a821182908c2db056d483e0e0827101a148360dd84ba9303023c4c050078122401a3c5c6bd0f1529660f88a58a34304dc8d047d78d7a1f5a257c1f3095d18460f88610a2f7023c8bd49d7811a275a891c0332245449e01a912689b307b426c4a5d812229728fbc1f323ed470604891c0a2d7026c8df51438126450a1f1c57907c51c6609a8718a2d345a48b54a41811e) (ReplayFast.packedGroup 6 0x1b52a26c29b0445276e01189daa8971a4c2cf8fc59f8a469aa24c3730ea61dac932944784120bc2a22cf8901223f8a3f2c9a30d3a1f92a21c137003a49c2a20c3f10e66077aa1fc4d1284e17c42a084c0a50b086410a82f5047e4a1292fc1d502a1279e26d925e9327264c4f3543d855a094c11b535d811604b49ae543b994233ec2878d0aa06740cc6d68da50a12368a819d0330a1e14347205439a0fe34f2a1bce9d1b72143c7445347a68e3a5c6db850f1d0d4d1e9a3850d0a1236d29a3d3471b7d1f9633588150fc950d669c8e5509c238e2a19c7e113451dee264877aa05340a40b8543181fe1544081542f872250b61a487808ec71d8c41a542b85ce0492a14c5f1002248a691484c0a84f17c4261542585de1d947b19200a8430f64a0ac2db07fd4cfe2f493118b6e16cc1da8698a1fb17c426684c0889b43f4226854103ee00642b384c11cc65054988933ea81f0f541c2444d889a102c87ec4d3282911360fb8567003243f42628e63089a4cfa341c613081119961ed8336889b50542b0856721fa4c0434181f70ace006487e84c51cc6118c00980170aca158434d93df1cc21aa473586650a12205c7be844d08e610b472f847d0d663992332c5090cc94f7e2a784608d0707dc72e85670032005c2b2868727be0da4a0786831cd60ddc32f8daf2842257a9efc68703ee159c00c90fd098a398c00b856527be1a0c4908e6b0a1a19746d789292843154c0df53df8d0e07dc2b38565284239ac33e83d727bd508e1a983590c394f7e2b381f7003243f42628e63282a158499f94230c3a4f7c32054238ca6505299fc1f71a823974734833b267e508aa10c1f70ace006487e84c51cc6397400b85610cb60e2ca1081b707520e141eb83d10c8a39a499f8d412847137c48554218cb607dc72e8567003243f42628e63026e50542b083d5070a0fe41d28621098e154c6a083350c8a4c7c734541f871650761c283d5036d43f687e8a4f282943f620081f7002e15942a484611cc2152c26a94151cba159c00c84c31cc604dca0e86210cfa0bd47358509097a257c4ae87bf0cbe43f2a0ec1f71cba04dc00b85650a921184730854d09aa118c00c8687283a39ac28484bd28361ee46d78813037e0da4334541d8d265052a0dc7f5203e48caa0cc019002e505e0e681b6a82b07dc0fa8e070ad6399aa09c54114bd50462a58684a81f0da42b381f70aca1a1c33086831cd550361af859895831584560540b836a151c0de540985320a7c74850c983ee4322a03c08326e1501614c82a31d55277e80789dea8070dd45b05401839a49029ffc08318291d3e3a781e0a7fb02846ce503b826a40ea910c133244129661e38a58a7c304cc9f04a95826a2a524f0c08f13c1270601889c0a49f04dc927476982661da2257c6c3095d136635e84d8a3c307dc8f050a580764292918c03b24610cae35f832aa5e7169c97952df80824b7a925c08f249547e625191f8a23f168488f52d581424b5293cc0a124f14fee2b990b2a7f3047401c807aa7ef010484949a18082027c4d053f586ba0c429f9c0ef09fe0da40eb81bea7e313fc0df53ef853202344db53e782de4f9c17753118ace158498853ed8b4e45c60fb9170a7d70a6450250e78532439a9f4c3a707054f0e349867ca6fb027c01f82b3092644e408449a193424c3a0d1c48b03454966286921926fa46c27ccc25123f929ae1918f98832f11cc22c4191806a137409b8323278649640cb819114d54f0e191803509ba04dc36791b1278646129f3c2f502e605528a6c5a122994cc609b9330a7cb15d40fb85a7038927b62ba825713d94f8e147847322214f860498fe8a7bf0d4c19a52e580664b929eec1f520914f6e2a48644a7b3097410b530f813e1234020930ea7af00f488e52bf86ee143409b808b257d1d6e0fb875aa623194c98886410c760d4c97c514d813e45329bdd37b270941de3499076a7ab0c9452a53d38bd2164a9e8c0930a16136c4f053cf8ad63ab29e6c02f190d4f2e34985b4a79311f48a153c78aea4de29e2c4731f814ece3ca87991f1e3f3c82593b31f6d3eee01b84b91f7610629c2c0371ec63d5c20b9385241519e623086790ba94dbe2f7936ea5ab169c96a52798b4e49e29dfc59f277d406e0ec82a320354f0e7ee819302e14ea601a93a8a4b300d426e92591ea14f0677790a318a54efe00c91dea77b136c53084b90f6e1efc7ab876d2766412a9ddc631085e191c2cc53b986460bbc9d982f2a2cf09448b353b78c1a16d29dac037053609a29d9c2f505d2085c11f8fa694c3136c5308fb684d3262417a82f10eca1d9c7ab8f6104d2088a4c4c217043208fc138898904454ec60448c3aa47b142423e923ca75f04e460053ad885e28b29d5c1391bc54ea604981bb254d4e9e2d291daa19b136c866518f8bda463a393c7270395458e2ba9162a74b1a6c3aa53a38bda194c30d52eb9f1e205497582f0867315d419c52eba5d619a28f0c5ed23c1464e19391928f3b02443ce53a18a163b1a9cfc50d0a163c3a9cec50d1e1d4e6e3a090b4a7331a4c2d95397811e020c6255395812202546f8539385120ca29c8c23f230d4e3e2cf85a11de14e362858f7aa71713540e14fb99f7212e29c4c69d0ea94e1e14790e2a70b08fc8464f99820e47f417a823f1f320bba9c1c355066d4e0604883732309))) (q (q (ReplayFast.packedGroup 6 0x242aa63c6ad0d0a28cc16d85d4a95b3b6c2b380190aca1584a568299053633ac68785df0d5a152c2a28d17098a32441ba8d090a124642a56c567003215942b088dd08fe11f468785df0d5a152c2a28d17098a23842848d089db707dc226954f298e3aecab094ad19ba11fc76d8ed305760a8c46e54adaab652b42218b94a95b5584226954f298e3aec01b8eaf2aba3b3409b955b085e07d4712801f295a37349d48d5ea95b07d4712801f089a09147578013002e0794aab8101021652b2ab0c44d2a9e531c75d80371d5e557476681372ab610bc00c801708e6150c2a884170f261e543d28f8f271a37340df83692aae0bcaaa7ceaf2aba3b3422681f70a825584285954eaac315342a08eaf2aba3b3409b844d0032005c6e681bf06d2558466e808f2ac646146af556383ea389401094191889558600c80170a9a15046e681bf0a961524757844d002607dc06a810102120b641e982b90b7a0cec6af8323112224548c583cf2abf4c547ff555d8ace5432aadc1f51c4a293caaa55598646241aaaac56b1dad554e485840f12053b6e2b285612aa624ec76d95550bbd3b6e2b380190d5a152c76d84c50a123b32aaac28f2aa63abc226955509aa2674aabc3231abd55562b38019098a24e476684dd1abd554e0fb85410a8e24e444b833b1abe05a44835551a70a1e8aaa7c33b1abe0c8c486471f8a160dcc38f554d885e07dc6af8d6d1a9e025421e8d79006e55346c584ed026e553c205846321863dc464884732a864d0e0fb8d4f006e357c0fa8d3d0026005c0848101051e5514aa3934317f5553e0fa8d3d09a6552aaa6c1f51a7a5524266954b8ad63652aa4c567003248a2272c5670032004c2b084e529fe10b2aa3c245003e52aaaa2c27900423f4484e554383ae357c04a8d6d03ea34f42b380190a8e07942628d291b16142c09a8373033e1c74a24554180aa014c47785911151252e4b2894b0c0623f2a9fc0190026005c490818728c954f616e8a16aa770064009801703ca06dc08481b50a420f4ca9cc3ab070954de49485c511b154d60fa94732a6707d471992ef1b5954c62878379124154b60fa82dd2a5954be0fa952d874e0a321b7c36d06dd507e00c8017283d0dbe1b783711bb954ae0fb82d5057154a61d3838307ee0a32a93d2c111c14ba601792e8aa4b04dc1785523803a4a1a9d0d3a11d9d54866e285091b8d547e00c8017074a507a21bc40f086d5476a8d8c5506e63042a8dc37906ea3012a7cd4f91b8d54666f68df50a12380aa8bc075142d02b605580ad119554562b08596aa270e148305511848a22b2a37c49f28dd543e27a8318aa1b04ec2679228aa1706dc1d48384aa1302540438c2caa0b00cca825507806604bc1919505844e3f7c0b8550386f21d52525c4db02561d943b58f631f5a292a9e2cfb32142131c9e25501862625f2a7fc543098953f62669228a9f717dc82440bb807a07d48e5825d0f8e02ec3dd54f99bf20dd46ea54f7805e0a644eb530f8b4e4c3aa7ac137011e11fc8a350c58816102423190c4a9e73f3490554f1891e1182a77c7b11fda003c90954ed88d6003c00980112132107c203448d891a4262a75c50913dd40860988a7d204212e2867ca7f219e29f2918c1412461475e04f91d6a36b031c8da459b842a085c20384090b5e165c2cd85710c2e0d7c32c53758fc63d84241829f237609ac2f09374a9d3027c88f45bb8c3216eaa73c09d03ca4222a72c08f08fe1e4601887912205538e26d8a40a9c3146c26254df88e6494aa6ec59f22e1536e36b87990829536626a8fed8ae63fb2a6bc04114e5535636a876b20b9534e36b87ab08aa03947b254d186ea3d92a67c47f0641533623e89baa997142422954c9908a087442054c7802629caa62cf572415530e263928c81a704e406954c184f22852a5fc0b1033952f626e89a6a977143c96454b989ba070a8b7c09f22dd52de26f81c29ecb1b547b249df93be1b2aa5ac2790ed116e62d085b8880712ec20b84c70805292e525925ca96709e413554b180621b52a57c01d2245523ea47805ea95b0664112478b87321e2a088cf4d006e0442a55c0370da6482aa54c4812719529e13c8996a94b04344b8548ba9163f52a51c29914b952862358406a93f07dc81a5001a00203aa7f1cf93003e3f8aa4ec47d1ee12a4e26d8a92a937167c3ea54999fc60bc2a4bc42f12ed52562218078a92717cc9ee51f18af647c2a48c2510aea08daa47c6e90d8d47662fa91d8a91b2914a45cf5914a952260db8382a90f110c88a4f819f0209aa964c12d2591521614c920aa5cb04bc97254838006000452950938072424aa40d47f047a0f7c1ff547f84760b5c11e547d8b3e3f2aa3dc251042d51e61718128a8ef15d411e5475998a332423e8cc2a8e70de4a38c3751b3d09f632f86a104fa1a329ced4711bbe4e747835471a8e23c5c2878de0a8e3142c2848de6a8df111c29783190f96145221cc40f087151b62f4856f0b2d51ae04d801aa8d307dc19a506190c6006a0d7c2df051906ae0d781ab00350c1641090610609519e445801aa8cb224c00d546387520e0aa30c0c503a9517e0fd9032a68300bc9a09287805e4a1aa2ec4c70fe5516e26f84b8a8b316048525457a2da2924516545589a6055aa29c42f149d51461e581e0872b0d4c1ca4fa386e63e8c932544f826a) (ReplayFast.packedGroup 6 0x13ec2a5854d02fa2304444957d0e1a0f240ad91b70e5603540f153db86be0d8c454865706b20d949ed55819b0234d417f8d64aaff0bfc5e2557d907a004c03b88b310b622ac00b88890202056cabdc0db163555e642d81f52ab61ed659b8b3d05fe2d1a02ac35f06c622a41b2885b06b222ac32b85670032004c0fb81f50ac24f6c32a8055085a22dcaad95750c5a23042a284c529c21b1619285059ac6136c6b340558cae19541b1836506b20d7c45493db1166216c45581f70aca15841fe83f50a9a152c2a08889118222e40ad83c700aa22bc2c588bb0baa16fc6c88d69090b0c946a540558d7a2224459804703e2004c0fb80170ac210bc27d80550942165c41e898701aa04240f182b90e621cac39985bd0f6a1b1441990f50a0a12129edc5670ac2153c9ed885b115607d42a785510a922304aac88b72aef18b4abacd6d1a7a0bfc6ca557380aa22baab8c32706462e12ab7c05710c955b61bb8373172d21260298059109155ae5a58b41167654c459a55698a9619f2ab3c1851a3d559645381fb1185558e207939caac322ac02c8902aab722ac0af88b6aab35564485815b113555660ae815f1121550e07d8588a8bf07d445593f928be2432a70cd451a9e136c6a454ad90b6087442e53f9918e030c43b534386da4d0a9c1c1f727054d0e1b98375262b077c98a86a0a3bb1b0c1688780a1d7180c1a6864c93af3b6c04a8567003207d487585430a9213144eb8d6d23ba125c24d954d1a7a35e46c58d91006e04dc14d9342a3bb477401b90eb0a8615244eb8d6d0ace00642628edb012a07d4648954d1a7a362c14c81372687551488a8bfaa3bb43ac2a489d700261584aa6842b1af13f4e0fb833a93af43ac2a485510a9e150c2398edb03ee00cc19d91dd1fa64d0caad8ceb1dca558424a83690576275c46f816911ad4d0e14c829b19ee12546874fd3a3ba07dc19d8567003243ac2a48543098a15442a78edb1fa60c8caad890b053213746844fd3a3ba159c00c90eb0a92150c26285510a9e11cc76d809519d6558477b829906d23f4c92951dd8ace006487585490a8613142a8854f08e63b6c04a849b23ba4d0cab08ef71dfa0da4929829b1fa54d0e8ee90eb093607dc19d8567003215242a184c50aa2153c76d83232ab6242c14d84dd1e754776875849b092e15442a785431db63b9478d829b2ab543ae2b38019002607dc2b091f723ba10b49fc93430a8e154c0f284c5067652b4191890b120e24348758de50a163c52875c323025e3b6c04a85650ac2137423e8df71e760dcc87585dea95b47dc9a191dd2a854d0e9fc85610026477421691f71db602542b38019295a35e49a18133026e34a4a708d8aa95b07dc009801723ee042419d828f02020b649fc80d51db6025400c812f0646224450283c106d20dcc1ba81e10e6620cc35089150a8a0f840df82b90d5a38129fcc5610026477421691f71db6025400b81f51c623b94a5693f906d2558c080810905b235b4aac9565026204b477b851b1bb5559601b95452a8e314c08e8ba2aab300640fb8017037e5584aac83e10d5a0ae2ab1c5670aca151c2a981e50d0a5562a56c013002e15942b0828f0536042489c8efca7f3158400991dd085a3b9401b81f51c6247dc76d809504de1d347ab920b1e9a08fc1228ba31ada3b6c04a826f0e9a3d8c0fa8e310ace0064009801727f23bdc262851b0a32151c1c5891f02d251929fcc131145a551421793f918a547768fb801303ee005c2b285610a8215342a5810102120b6414794ad2ab64774ab0c5670032005c2b28685037e5562aadc1f706763b6c04a85670032005c2b2812f064624344488915140a0da433181930d0a06fc70254ad8026005c8fb854d0212040416c854b0a82159c0fb85650ac252b434291dd87a6477415c54ad8a9a1504aa794ad1b31553e00c801707160f4ca8554ad8a9a150476d8019002e06fcaad51f79db6159c00c81f7002e15942b094ad0a8215342a591f7051e0aec2ea82db25820adc1e98685037e553c6cc955baa6234a2aa7c5670aca1a1400c8017037e553caaccedb1e0a54c46ed554f8ace15943428edb0646243448a890127c2198c70251f7a95a152c8fb8edb002607dc2b285610bbe556467b8ceb1a1e10a414d954eaab315842b294ad0a96177c8fb8edb002607dc14c88dd09023c6c77e84292a9f553419d94c78646235aa56d1f71db6159c00c80130aca15842168cf7053252b446e84811e36177c35685451e46131447085091e2952b676d91f70ac2004c2168cf7053200bc77281f51c7a025400c81f7002e159415d833b1af204bc191954518be52b42a285470baa224416d81d9056e37941e98a5aa95b3b9476d80950ace00642b284c5121a3c542848a051e460da43568684a3ef52b48fb81f70576159c00c80170aca158426a85410a9a152c2ea82db056e0f4c34281bf298e11fc4f088971282246c33181931c09531e76d8d172a62329a8fbc1f7295a0aec2de85890ace00642b285612a9e11fc49c91f7098a24ecaac85090a1613746cc94c71a51556677b81f7067655646c551f788fe0a3c01b8edb012a07dc27f85450a8e3f6422a8941112e0f043d187ab0d7a3ffc19d86f71eae1b6441a890701d6482c8fb8a44aa9f07d465d954f1a12552426695578ad6344aaa7cceb03ee0cec648832309ba)) (q (ReplayFast.packedGroup 6 0x331ca048e628ff30a8c14d8cde8db70e9436d47f7826e3e3c7d5881505e212ec30486688fe304dc09a8dd28f6b010c2c0823921b2085c10a874787b24bea3a2c137026a376239dc5e90ee11ca62a0845a8e2f003c8ce47138b4a46fa32ac47d05363f622f2c09514a5108e266942886c704d40e143598e764172123c483054640020e5c66b04de1a6c147873480af142409b8375152e12ec3dc8f6110264d4c137405586c60d7c1ac83650032159c32b805500ae150c2a8854f0a9213140e5842310c255842c582468847159c2b086450846556442c816910d1108e0fa84230bca014c42f886f2aee21a22f2c1f510ae213cabb88428847011c0fa83fd2a86049c24b8423048a087469e88e90c5a237a211c1f703ea53846968d431a9a092617f88f4848f011c2b385610c8a07dc2b281f507fa218448a890b121e556402988452a86049c7da88d7092e1704a7082451a71072e32b835900ae153c2b385610a9219141b2855100260d8c1af94ad03ee07d40e5855b0e1a264c59c41cb83ea218447595590f6905f6424956f106d046e2b285610d66175202bc05700aa0064009836306be0d641b2833f07fa195408d82470396162c03e81290ab62184475890309f605440be81c10e264fe43a381fb059209220e5c2470caa015c32b84230396156e2ad8f4b1691072e1fe811b06ca0d641af865700aa015c32a8423024e04a419f83f910c223ac483890f039603dc38b442388862b020e5c1f511d6243c46b82d123f21fdc3fc8729084609240fd88c7051a031c05293f9120a0e6c29e81ca848f015c02a8657002607dc0fa836306be0d641b2833f07fa0fd444a88eb120e1c3403e858b121e0b4425182470e8a1fc42f291f90b7a0ae446b48958caa015c009836306ca2254a56c44300f9517e46e893d0b822502477c0e528e922560fb886516f1046e32a80570cae004c0fb81f506c60d7c1ac836500ee046c5bc870d11d62196ab88b3882370d94009836300ee195402b85670032005c2b2856106b20fe41fa811b02023fdc2a6855303ca151c2c5842d0706118426286852ad6156c48389031216558c486455b83ee55c41968ba2823701541ac858929920d6402a858910ca0d941b183bd002601dc02b865703ea0d7c19f83f907fa12942ad858b023623ac46b80dd165e2c7c17f8b2482370b3c0fa9579043a236c27d817d02361c4c0528747051a5594124455b90ca15942b085d90ab6238c10e890e90cb241c10e88dc8ab707d443288eb11ae170c2ad486583ea55e410e855b0b7e23a42a585532ab255ec44643bda95a218202bc05506c60d641b283bd112a2184433883700ae21942c5886d1fee1624a5688ee9fef004c0fb80170aca15841fe83f50206040415c85530ba923be0fb85650ac216242ec93db0b8603746644895877a23bc02a865703ee15942b0835906ca014c4248845109a19542c58853112a152c2a6957d0baa215c41d85890b7e056c9ed821d1a95225602988450ace006400981f7002e07d42b0842d109e057caba862d10ae15142a984c5020253842c4821d27b51f4e275842c877b0ff4023812711de015400c801303ee005c2b2856106c60d641b2833f07f20fd444a85e10fa6218443384a328be042442c82b903da16f42ea83bd0d5a544a1dec2d1077a0e447fb545f8aa655023e9c3fd008e049c44a85e12afa0154168812911de195c2b3801903ee005c2b281f506c60d6419f83f907ea07c438b855303ca151c07b838308c2131434286992b061f4ca2f893b129e23844af85c30fad517e9a3824520651f4e052891511ae244ca2f83cd0fa51c5e2f0957d00aa0b4436180d5014a195c2b38019002607dc00b85650ac20d8c1ac833f07f20ff41fa8109057216f42ea86ad0a8a1a641c28461098a06fcac19585120e242c448890d28be128c27a8716ab0b07c436180190026005c52c889728ca128c1de8ff6ab070e441ce8926912b0ff40238127002607dc00b836306b20d941fc83f5112a218443695832a82561408455418ace00640fb80170aca15340f2854701ee0e0c23084c510d652b43429346912b19541fe8047024e23bc02a865706c60d6402c95410b165584ac3815f02b624b42a68894ab0f158400984290ace00640fb80172b0e042446d854d0a8e087449684c529c1561e0fb83fd07ea56162f482b8ab07004c0fb801707fa0fd42a981092aff173c15c55418ace006400981f703ea1584487957d085a25440af95750c5a258c2a284c529c209141928d3091df011c02a835f06b20d941fe885f2a82016442188ef024e55fc2c588f8aaff23c442f88eb03ee15942b083fd07ea178416884a32afa23d40af957f11aa176410e85c31a9555fe06a81f7057203dc2de888f0bca0f1c3a581e2aafb004c0fb80170aca15841fe83f50a9615342ea82b9021155e642188f1002607dc00b88d50206087406e8b20a7b7217402988408e1b2de45c182ff16c5156e5b7957f173d01561b193db1166195432b805506ca216c0f8835f11520d6445580170aca07d419f83fd2af2162c45d86c3094655f445b955b09ea55d40bd862d0e1a1c44460872b0ab615142a9846111722224ac08507078e077aabec8bb1166216c45581f70aca07d42b0854b0a9a23042ea88890b7e056c6b48d4b064a55d2abcc85b1156004c03e88af2af2) (ReplayFast.packedGroup 6 0xb442f341ef910a2544429894703de129418c46898462052451981a50582179c4368951113e0d3c3e845e78946179a2c3d1f30d121a444a295cf10fd0cae349859f0b660d7c2f785fb0b0e1e342b49063014a031c06486b10cfe574c8ea832b10ea20e443e880f1109475649f896110aa239c407c0dd101d22fe2a1854f24790fbe1f788b58a8256a21f7c5ef0d26186c2cf85fb0cb6293c2c28569116622dc45f88b51176128c18c868907de47544114487881e121aaeacfcb066f0f4419b55d387a608baae8c1f102ba1c027d1c1331f45573e0d88230863313bc18c55cd83ae1354aac816910c1572e4438875262e21f2344c5370d110c6635f8537063225be1f5868892db167c34985b50bde186c2c5840892d7137c196890a863b0c744b7896b01ca25b2ae4cc7d1a3a4f5469455c789c23c4476f8de11d6a3d7473e55c583ee3a548fb8f28a7b335e46c1847f19211d7616684ab0bcd193e32784fd0eba05e203fc4430fe64f6412e807ea34b04d428591a49edb12047b6913ca96f04c4a5b5433a6ae0a7ca19874cab8717d4262407f829a01faae0cf610f3956fe1878156a0a3010482855bd8072025c08e9430ab7700dcad84557853229140178556ab73010c2c08238ab6f0974221859aab6b00ac00e86d4ab67073450855b1a89a3d6484e5375864a08922e3c483216a0a8c39e87e30b8d4586241803101021684a50846b085e4dd48b04fc389b63f0a51dc01f147556b631695ac8c2b0ec430a531787964c5a4e3c6bd138d56be14d82a3190556b61e48ffea1e71af41e190f3285d18561af8615062156ae1e786a0ab53152c91e55a78b4e11628cbc463232d509e2b58b92817b45d405e8fb2a6fb00bc59152fb8a86151c08442e58ca615748e4859905ca098a91ec5ef0b3e4f0a900c48324a14306098923ca04304f4a86958d0ace10827dcc4cd284d2bde2b7873a95e700d49004aef839a0542572c5a526f92b7e26f90208fa715f43e94ad587ea0fe41c24ac7903e48ca561c7951f561e4c3d292fb09792af60318aeb00ca2bc43abc4cf0f091c16021958e8de717dca864425829621da031c063084a1fca031c06515e2018c56186ed899e1bae238840a80c72af4031800b000a00ac0f881ef03e61bb4217805d0dd61bcc05a8463084a102a376c409084b01942678af080c7019457884cf00c5050e28d884880c72b5401581f103e607b4204842f084a2b0c7d98aef0dda05b43828fdd02861e540318a51082a3d5411f8ae508fe2bcc50f8ac68ddb019457884d509c22bdc2fa8756884b019457881f103e607b400e805d0dda1ba47ee86c702da021404484d515be2bbc09e8525097d01960f88ad5084a04c40f6806515d600d40b690470f6e3f743ca945695d30bfc51c442580ca2bac26e8ad481db026c3894065887a2b549808abd01da430426a806481db4c0455e8ad501da2bdc26f806580ca1022076cae50f0a15f49808abd15aa019426a842b084a01042398ac715d20c8c076849515e501962638027026207c40f6806494ff04c426f8fb914fd4e4601e90b30a9210a2032cfb902d9018e032800100c542062b89390939b136c25c40ed805e07cc0f682a31f3e40440764603826e136c4e6841b1f82180c8404fe9800a000c1918fe8ab4b157c11d8217047208d410a5243a4860c4236dc6db07be06d2ad1c30b07fd56861b28154ab3f0014001959d86ea3ec283dd14f04a241eaacdc259042941b62fb906cab3314342878ebea5a3025404892d084af1e5c7be898080f7095c03d47298e5210b289ec08f2279428e16a90a3051903a60418025021a03a436350f7813e43daacbc0a901d556563bc837aaa1f0d140af8178838f061c0e3513787a644da2edc1f12a1d0e561d2839486970e6c1a585db038d0c16304830512fd544e2a2854b097d4f9e09886c6a6034fec2a4917e89d310f42b984e90bea10ac212801129fd48c60978fdd1f1e4f9a81ac1f52069427e2b8930081e3131c2318a94817b169c200851d08bd01ee2ba909f0076110c3f985dd246201ec86480f1017a544a50cc7b90f7e1e9436b845500462862ac9c3f307f60adaab1c5772ac54d5e0469356ab2311fc881558f94e615243d849dd8e0e277482e558d8022003c267958c8e33022c0ec84dd0e31563626184bf0ac6504aac5ca770906271488155898f12150c851558785ae098c1fa82b6a13b0a6c84e4747842e01f40a68408846b08cc11a8746a1b3160486c558588d645ba923d24702a955f61fd83fd062155ee2679090a12f425c0a955798de202daabbc54f085955c609a8085003a1b3a95ac70709c21e543ff92b4aadf003cab5c5a529e126b609889aca7bb4f7414655638d4e168c2eb554380d6049aaa0c07303014c5e07285c5262d1d8e7ff8763054d1ece1b08262890f128c2e191f90f66121aa8dc3c703c5544e16c81249823300ca8d8c10a35316cc8d485b6a99315ac77154ad864a28e2a38c3d1226d51861d583fea85351c46ce53539f5a12d297dc00b08a5467685580951f151a461d18690a1d70edca304f4b869a1942560c3c103c1294e31386a09327184c32c484387f2210a27cc4f921d50d961b2818080df01bc0c0490586ca196244ac62d0d411b0e36183c30b7e197c4e3417b82ba05ea424c5f509ce1312421c3fb07620ed410c8262906f))))) (q (q (q (ReplayFast.packedGroup 6 0xe441e786bd03da0dcc8c580d5069a0cfc1b08589140e0a4c411434d829a23ac00c801703ea264c0a58911036a13cc1a68dab05fe19321a4d3431abd058e1b482d302f207b4089801903ee005c32d833b122a242c35e83cf2b5620cc41a87330762058cae6814d11d60d248c5868b0d9a3b6c6e68ec50a521c560a581b68d9b02349f5468b81aa07dc0fa844d1c2a36f417b82fb0702281c1608293056e235a1a4c2d3022607dc19d8179121657340a688eb03ea076427c83491042385227cc0190ac23b6c66e8ec522824c3c76684dd1d750d260bc81d9022607dc19d890b02c624541e781ed0cb602447ae8a05051e0a441a443f185ee0bec4e3434983ee0cec17991850eca3d5c81e8013002e07d41a48201138e32ec1c7839b073203fc46393f9035d0ec60fb833b122a56ac4198733079e353c6af868903c6060c06a82990762235a169c17903da044c0fb81f5078e1e844ab81691a9e2b6c6af8d3d062a13e442a818310ae234c139868b04ee55d43c083f111fe1cac38a82d30532078a345cd5f03ea34f41398adb0cb617ec349896907421b3434548579abe07dc6a78013002e07d41d393e907ea0fdc1e9828d11d2087414c88c1192227cc50b485592ae34a40ef872d0e5e0fac40388550bf621b4309885712cd21b62b385650cb619f44b481b12312221a42ac1f52a9634f227ccd5f0032005c49482e906e613e447f47a18ace07dc2b281f50cb656ac417880710aa353c6af8d3d0f420c549a1867f123e15ac6ca8613124a215e279864c90ab07dc0fa815b02d20c8c4348e15029a23d4410c2ff09a63a7a3d0d5ab10661ccc4178711078e07dc0fa8d4f1abe1a240f183150306035414c82d3076223542699574876307dc1e9959307050b4e1d2814d07060f4c46f87d110b905e608981f70cb6226c452833b11220f2444a882f0e2205e442c84f52a1d05e608988a502f2226416988211136196c0fb833b11220f2444a88350c5a1af40fa814d111e215419187a11c2a3a0c17f8853247a0ec242ac1f7067622441a081f515b2353c69e82fb140e357c148827304822234445888906c244da3d0c89b03ee0cec448862d03ea0c8c26e8e150f420bfc26883b09043226c0fb833b112218b400c8d6d10423b9426e87a10a33146454e482183ee39dc0098561085a275c2448eee85a7226c32d88a5022607dc19d88910792225441a862d02f2226435e85670032004c00b856503ea19fca3288212ab221640a6888f07220d041748af91cee3abc7188a07058209cc120888b111216b43d98071113e0b4c41d4853802615842a1842c9043006400b801328ca07dc19d88911ada357c1748373111e13e687d8d2882f3229444d81130ace00640fb84c7098213e40bc889d09660cec3d0c89b03ee22443168ef70e073a541918d8a89f3229444d81130ace159432d867f114613e402a833711220f243168895105a20bc1f587110e0617ec30484f7111d1c0e19b8891114613bc2638567076218848c488710292543c42c433783ee0cda27cc8a3098e226c2b3861b114217f431383b19e0207dc74f833b1b2a0c8c44841798032226c27788a50226004c0fb80170cb619dca3283c30e0622843138a53105e201c38884f9111e0ec442c833b2ab20d440bc43b1876207d41ae869306211c0e452889b022607dc381862d06762242381c1f50c2a223c00c8017002619dca328567098e130444d8113094222441748d6d1dee556426e88591dca12ae9fd83648943044c7e9448787e651a2089c561141e01542b38645101e044c2b385650a861a1221cc5b111a5044e2b08a0f00aa159c32285650226203c3424437848a3322089c561002610b40fa8a0f104218542b386450c4a00640fb80170aca196c33b885307760fcc1fb83d90bbe04240899465114a225c447888d0d42171441884c9086e222416290f315f6018c567829915cd10de2c691f9113d044e2b285610bbe01540898a17008e16442c685e7086e56ac417883110661e6c264873308722374495893d095647ea21cc48711be236c27884a10871121e43691f9124510de4ab894111d224cc4b180e5090d044e0f685650ac2177c0fa861510aa255c494894111fe2304474839106920b14072887f285e281c1f8872b0f421c0c56081e3030606140ae888710de07541b2814b014a011c4a6811310ae01cc8758933086e24da43fc1f504062b1242ac1ed03ee07d435e95ab106641a43998855104603942e2886d196e332467388ed115a0bec12082f70f01208e46a88a710460b4416488e30b5a230a436c0e50b8a2b0466c837319cd215648d88f111662374162942e90a7158450780550ace51a4322482391b250bc45348218ac2283c02a85670c8a159433f880f87a251a23c6c1b128c51a261e793148bcf517c2c2d0af0b8a170c4b144f783ea2aaa1f7c4f709e2250a1afd53f0312061444e4319802e15948ab849c83df0c642f786930c36162c0f7432b87c20f4c33f431992da47bc0f7c5ef0d26167c30d81ef0ad2161452741ef8d26167c2d985ef0c364e8c45f936f12da0cac1f783ad06be17ec00b81f7002622d47e595d322220c6408195d503de24fc4b088551226239c06e8587843a170c664431983ea031c0d741ef8cb6161c41184c903de21341f6893c83df196c2c3882309922084388868903de) (q (ReplayFast.packedGroup 6 0x15432981f503ee34b46a684f70491058e1e380190ace19ec262867112aa0da40fb81f5064a34b46a4813702c635340bcc2ff1f2623d43b584f71f5a01544f485fd12a5058e0fb80190ace19ec2628d49129e19c44aa853106d2004c00b85650ac2196c2fd816305ea0e74310868d098e206c4f4957727be1cac3db8d451a8e078c7b187e682c754943b58fad13d2044e26381ee814f159c00c81f70aca07d40898163014e05e44ab833b12160c94193862912a6015419588f50c2a19fc33e836909ee13fc30b84c11a9204dc9359524865707dc19d890b064e07d41928d2d0ace0bd417f8d4d0d2611220bcc11303ee0cec05381630656113419281790226159c00c856506060b5402a83f10cb2264c33e8853094243f41cd44a189b6137c6aa43f18ace006426089090736136c26f84b31aaa214c486439b9ab21384ae684ab1d690cae053816302f2044c0fb833b06060b5419582070d2607dc19d830305aa0e6c1f882f5040e159c224c4d30c410fc631683cf06d20c0c16a80550ace00640fb856503ea196c47582ed09ee185430b87670bf619f448984c112123d8442983f1105a1cb435185bd26ae14840f184df2b8d0fc629b896e873707dc19d830305aa01542b380190aca07d448a8325064e0e6c47f84f70c2a185c33e84c110a653821cdc1f503ee34b400c801305fe353487e8a7329c10cae0b1811303ee0cec18182d50aca159c33f8693040f015432c40a782c6044c053832b040d0cf647f862711f50cae26d84e1003207dc19d8d6706060b5402a90fd0cb1081e053816302f2044c2b381f70aca0cec103830305aa015442993c30cb10c0e313862b12290b564b3862d1221081e0fb833b0032358c10384df2b9a245476f8627122250fc48240a782c6044c05389570ace00640fb856503ea0cec4858629040e254c42980550cfa264c9fd861503020552103c1f71ac60cb473640a782f2058c08980a712ae07dc32d833b121618a44a980550cb2081c43481ef05a717ec30986170296255447a888106820e741819188840f255c3148953003245042b381f70aca07d40ad8d311a86354c6b3803703de131c30986170cfe19f447a836909fe14a425a8d1f0f721efc0488135235e3d84103826c82c3023c0468ea6815307dc82d8cc0814f0b4c053895702c605e4089865b11be02a41e781f719a2330414d90f510661ccc0f1832d067902a60bc80a711be103407289390e861272053c16302f2044c06a80a7015200244ab83cf03ee196c19d890b0c5205844a98d6503c601543998659106648f435184ff1eed029e06a817912ae0f3c0b181130ace07dc2b281f50cb64b848c5872d0e621ccc3bc86df10661a8c2de839b0676242c3148953014e0ae41e9832b123e18541bd839111e9029e16c82d505b6213c4678951014e20321cdc17912ae0f3c32d80d523161ccc41986a30e5a1f2c2b38013002e159408488df0b8225442a1867d129e16ac49a852f08921452054c0a9002607dc00b82d3021211cc4d38037006a350a169c17912ae0f3c35e816303da044c2b381f70aca196c19d890b0c52254c02a86590bf61a4c0f7923d0cfe255419586170f1a23d4440834107361a4440d882720d2281c35182c10b7a0ae2054c95702f2159c00c81f70aca07d400082d31272106c24d85430f2619f434284c5129e1e941d580a911be0fc44a885ad0d26233c25085011c120a6c70c4501840e07f447a88b709530d6c27b44a183ea082c71743f183ea196c2e08e2f1d563bac77990f52156140441684a90f5a46e2054c0d503ee03ec1e9884f070654ac15c8183119e0b6c8c580a912a21cc436f880c85a7044c0b18957002607dc00b84730212040416c833b121618a44a980550cb2159c0fb85650ac21a4c39d832b0571058e089816305a50ec628e846085a707dc73b801713ae447c777416382f2044c0b184a107e20da400c8567098207dc32d833b07622454484890b025e56ac419873305a6462c32684dd096624344298ebb0d9a3a0a326c1f71d9a1b3474a42d38cb607dc19d89152b5620b41f5890b076204bc48483690032159c26085650ac20b4c04881d90c9a3a546848f5d140a3cec344c28f0936177a326c09106d2196c25982f3121a1dac33b871d12261f340ce43f189420da400c856702c613040bc811303ee1c0c3268169064611341f881d9199a102c2318a231d1a1474248855487e305e432d811302c612841b480190c9a05a44ab95ab10661ccc0fa81f70646385422681650ace130438183c703da4bc48c583f1004230d4290941887e3023409b86cf1eca3e3c14f829307e25492326c1f70032159c26087030cb6193442a92f10d1214a44ab894d0966257a42acd5f012207dc6a781f51a7a04dc00c856510aa21b46bc89a125d23242436c091026e00dc42bd44f289121560108fb317f5208e0fb88219a9e1e864eb8d828d1705a4191891f06e61132326cd832a9a1022250c5650ace19fc08981f5069a1284723869309f315ac79944a18226275c089816303ee07d470a856b03de3a7a1a6c017223d0d2619d890085a707dc19d8d5f1216076427c416382f2044c2b385650cb60b4c0b1867f094224544858901079e56ac416882f106620d48348779100e1ccc1a495cd029a23ac1c8834d09f207641be434d92020d24ae6814d11d6) (ReplayFast.packedGroup 6 0x15149ef80190ace13143548561068e10ac02582490f42275cae284dd1e19092600c8567014e1514262854f002615841a3842b0492012c2828891073a241a282c325065a14121cec017014e153c00986b10d5a0e4408485650a8a4f7c00c8567098a15841a3842b0492012c8ad83251206235c1ce840f01ca25ac67843478026092402580a703ee005c2b28561068e55dc2a786a90a8a1ac435693df072204243088891120e235c0729475073a185c4b584e119e1185e4eb8d008c2307dc28c8169112e456c1918327267614a626e8e828a3307dca7086c509410e762a7839c8a2b35ac1928d94894355346c143f19b160c946b3439d920e224400980170d621ab41c888d702120394ad78c8c8723004c0fb801705720aec16c8100868f006428c431bab9a556442c4249814e07dc354833a83bb22340ae885c82c707740fb8163198107760fb8299053e39ca0bcc1790899061e0fb80d5053e0aec46f404b814e1aa40254179a80a33420b1c29b19cd012e0c3804b123e029c00c81f7002e07d432d833b121605e44a981630cde09240ee82e911ea0b4c1b9832b036a0ebc188814f03dd0b4e22683251abd077632d804b02f2254c05381630cde092448f8955072e1afc42981f70676242c44d83c103da15940fa8d6d1aa634c46a18d63063607740c1818511020d1c169872b0f0209cc12088cf116e08c42c685b2868f07dc06a829911be0f842a782b705b224e406d884e85a707dc19d890b2a36226a0eec4ff0782196c68f837b0a521df46b2873313c20772124c91f12aa0e5c0fb833b1216226c2b3815b10d224142fd824905a6250c310853702921a344408825030a43b2124c89b03ee0cec485815b10d2247c00c801706460c9c174868b1b7a23d40a481b482c707dc19d890b123e226c00c8017129e06fc0b18391068d05e60fb833b1216061c025891f1136029c00c8017049205e4337894f037e058c1c8c193267905e632381f70676242c48f856712aa0e4447a861d05d217fc0bc439192aa226c0fb833b1216056c4348647123e159c00c8017029a0e444a1861b036a22042fe8185267a3762124c647030e012c48f889b014e006400b83470cde0e741248391036a559c440424992aa191c2b3824911e90e760fb833b1216247c44d8019002e0ba447a8391036a22040c2832a8723159c0fa83af0dba0c421a3c1f70676242c48f889b0032005c4a781bf02c6064c195cd1b064a34a20c3c89b0096247c1e081ed014e15841fa83fd067e01544a9818710d20cac47a835306b6556445b8391068e0e4c1cb88cf12aa16b42ca439183ee0b1416888df2afe25421a3c4fd0d82470a195c18710d201544a986c107fa0fd444d804b123e0f0405381f707220cac19d83550c4a1a9c45b82b911be0b14308432b85ea061c434805512a6012c48f80a70ace158448595590c820ba40b1866f12aa092630e915c830f01544a9804b123e029c2b381f70ac20d5c1ae890b0c8223d417481630cde255430e85ff1ad605e673a832d1e01058e48f889b003207dc00b894f037e064c6ed8d1f065a36c2025c0a70ce225540b1804b04925564434818700aa0d740bc418782c6029c338895500960924aac88690bf613dc47a85ff12a61aa4482404b87e2058c44d80a707ae19ec4a781870ce22554298865b0096254c02a9469121655641e38869068e23d41ce834106550d1e00c8017074a0524a44404b87e2058c44d80a707ae19ec4a781870ce22554298865b0096242caac83c7068e21a4250832b073a0e8c47a814911010cae35f81ed03ee1a3440d88270e56281c0f082c101aa0a4c19544a18d7e07b40fb835d06c223d445b839d0d1a206c413872b140e078416282c901aa237c8ff88ce809719c44aa86bf07ae07b40fb833b24060cd41aa86250d4e0e5415c833f06ae22dc47a88df10d20e741e582c5009645e21f8c1631136029c1eb867b129e061c33889550a6207dc32d83f10942254c280890b24060cd41ca833f06ae23d4434839d09fa2012280c44d0ace15841898323065a190475744a1889a159c00c801700aa51a44859559064621a46e08ead036e11260a4814b0c410fc62268163014e19c44aa824912160c8c19686a91d5d09260fb833b240618dc1ca817992a617fc47a41639136029c1eb867b129e061c33889550032159c2628369002e07d40b18d591aa634bc68e8137036e09242fd81788493159c0fb8d5d0492242c19d86370dc909266ae8d53089a159c2b08313064a40146af41639136029c1eb867b129e061c33889550492058c48585fb07e1061e0c1818707060ea444043f1878e14c432d81df12de1cb20b1c0a711360924485816303ea34c41cdc56b1ad5092633d894f0ce2255429883d703da159c0fb865b0676480c19a86370d4e0e5415c833f12a623d430e88df0bfe0e741e584491a99058e1e383130cf6253c33889550a620f5c0f681f50cb6058c124831507360fc447a9575073a1a9c30384498d7e07dc3468d8f104e0a6c50388df05820ae21f8c4f700aa0d744a9864f10d10e6e4aa853106d217ec1cd88f5074a0e0c0c1851303be5494396876707d61f2c7b0868d0a2a0e84912439b8bf6255435f81ed0ace07dc17a839d0c3a1a3402a881b104e1cac50381e305820a4406a832b87fe564c46f42498ace07dc2b08d4f0c82))) (q (ReplayFast.packedGroup 6 0x1a9441d80ad05ba012c0fb81f50cb60d9c1e282df0882222c16184c9111208741a1844d15ce384413b89c708b9132616e86a51116036c025865b05c628cc19f805506c20d6c4508859086e1b040f883990f0241a4264845d8a962292220c3670d4a20ec06d80ad002e004c08482dd01ca2334220845d1466015488b8261024d11761b380db03ee07d4171957d116610dc10e81fb1c2111060fb8561130e0b9c519805504c216644598073043a219c0ad8d4a85bf0b7c44940ad815a033a16fc0e51235033e02585670aca1504a0840ad88ba0b7c22086a505ba012c26a854b05c2179c1d580ad0b16101a056c38307ea179c00b85e10cca004c08485670ac218f405681d5019e261c00b8013021245fc37f85610d0a16b403895410b3116b622681f70b5a0d9c4e0888d10ba056c6a245ad802e004c08481f728ea16b2342c32506461e822d6c0170026042446e889710ce056c29440ad802e004c08480d12856036c056869088bb0b7c025854b05c216ac2f34441802e15941d842df85be1a941708017002604242d680db07560e0c1fb9115024910de46a88f101ca223a16fc2df07560b8216fc38307ea0fdc1eb84f7086e100400b86a50026042416e856703ee15942b0845d05be075406781270b6e162c220863d0dfe1df441f85ad83ea1f2a21bc0170d4a004c08482dd0032055c0aa81d508e21f7c06742df802e004c08480d1024a036c0568be085bb1a9402585670032004c00b856503ea0b7434f82df018e030c21b85490a82152c1708685036e16b41da83830d8a0fd41e990590212049c0398150907f20ec41ec325064e352a41dc891120e039446b443785ba1a7c21b80c3003207d42b0883b0b2e164c03882e10c2a054237fd15b02c6237221bc561086e20f4a9e86ff07ea01549e9864c907b15842cb883b8b5a0b8221bc69f086e1a9402588398026005c2a48108886f15844c384368dff158437f953c8f9b07dc591829b16411a7e352804b002607dc00b82e10b5a1a7c33f87cd23fe152488948318ad63ae2413c56b1e1520362b58e8a8f9b15942b085d90a9e175a3b4ccad053632aa0bcccdb0536332a0b1c16302f11c2604a8f808d3f012c2a4869e8dbb00dca79469f8d4a07dc00b801302020aec06d82e10b5a1a7c2f38ce703ea32dc66c82dd04e21a4c2d88d0d019a1da40e68ca28d3f152c025467f89360402264d0f50d3e2284314889085bb0b742d882e0886f19fc38442e18096159c2b285412ad10b762b3856505ba16b4170952f1f950b760fa86a50096159c00c80170aca158432d85b30d8a46a41da86dd27ba0fdc16e85490a82152c34285e7070606dc26484370296102a06dc0db112e213406c88dc886f15842b285d9002601dc88b8639063b004c00b80ff03ee07d41ce831d086e32da18ec0db063a225c0ad89068f9734342b58cb6886f10dc59644c98bce222441e88c1117643d426488308dff01542c946dd83ea0ed40d746a58a9a012a348c1f717aa2f641928be48cff015436e46498032054208cc8b30d4a04621a8c64906a24a7a332c90711ae171448a462797f60c8c62945198646189a1b3c2a3053e1132057c1f70cc9012e057804b0ace00640fb80170aca07d42b085510a8e154c3e684610cfa0f541d58383034a0ffc0f283350c8a0d9c16a86ff0cb10d9e0fb85650ac20d9c2ea82bb0bce1df21b3c01705ce16b406583670b5602b21b3c1f7186a47dc63440af8096159c00981f7002e15942b083f507fa015405783570c820d9c83285190aa2154c0f2842d24f219fc34882d5056e1284ae291390efa179c2d685ab02fe490409380ad18be2f9462284dd030d1df60fb8e9b23ee3cba28cc0af06c21df20bec17d107a55cc42d40af815e0d9e02583f920de1f32057c80d015e419402a83fd07ea012c2b3801303ee005c2b2856106ce0d4c32087cb029e15442a981e50802426421682d5056e146489c8827290e443a413c3fd07ea07dc15b83f9002607d41468125251202b458b8c77188a30d414d93da8f97006402581530aa61a421b3c0af00aa012c3e58366904b16ac88b480d80aa2014057c04b06b602bc2a9804a8a33216c45588b72ab61462402c5610b311f362b385650a8e154c34247cb8ace07dc2b085530f1b18ec19d477d8ac21de602a85988e07141405346ff8c2a184c0ab467f87f20fd42b385650cfe19f40d983828dcb07d49fa40af8d2209ea056c0af015a232a36ed53d0b2d1b162b293988d23159c2b281a7034a1a1233dc2792b750c0e0fb83db21150b5618182d512a50c0e18189570c52242a0f9c3db2705046645e883d10b622c445c84fd03e5014e0298118815b02bc0568872815f02bc055867a815f20e4057887a83e707cca37467b909602b605680b1107d19beabe902c8c9f07dc0fa82e300e2098a326c1f705b60ae2264c4c90dfd189e77284dd1ded14fe8c4853f21dd184646b8169111914a60fb8c8319020a6c64640db81b6223406e883a81b7039406d8840873b07dc0fa8d4b1a7209145a24347915605a4444424983ee357c6a782991921029ea7085291d06137474a404b802615841a3842b0032012c053856703ee005c2b2854f0d52151435886ad098a4f7c1c88109049253841ce852989be138473e439d83ee14a4ae24249802e029c2a780130d621ab41c881090aca) (q (ReplayFast.packedGroup 6 0x10bc20d84831eaa007400f804700a20dfc24184730022005405f810902020b6488a8128817f004405f917517aa458c5e940bf9966458c6624051803a007c217804708e610340088019002a1024203814700a204240809087018e45d410c8e2a80a3456c8ba8bd8809300743db8f63005613747ab90470022005405f804905c20e0c528841b085e01440278473044646f414781d703b204242048407098e118c5ec8713152a338a1c1c4dd0f721e943db8f63002a30a43898e6f083210bc56342e185c2012405f801d00061edc26e8fad02560e7c1bf838d06ee46041c18719197d0e0e93481d71f5a4604008812b002a0e0c08484730926451c730438da5ea00641c6900d1cd10e0e00c82b507060e3480692f51cd10e3697a8e6a87071efc3b68fad06ee4604a928c2705ea086410b825b04fd0b8602480bf003e000c26e87b91ec21edc00c812b05c20e7c1bf8e15201a385c1bb926903ae1c646558383051e438c7034383802204ac00a810908e6124c8a38e0c86ff411c7b1802b14a20c8c1c142e1803e3d5c8238f630056004400a8e0914a2106c028804f08e6088c8de828f01ca075c0848cae809302fc00f87b71ec600ac26e90470dee004409580150af60d0c1708049047a0c4c0b78171009e075c0ec8415255232ba024c01f00060a3c1598049195d0b861a1857b017e000c3df876d0f723d843db801102563fec2bd801f00061bdc01582e1051e0acc656804983b2012407342e18256137400f90471ec600ac0088015047a0c4c0b78171009e075c0ec841508e6042465640bf82721edc26e801f05c215ec00187bf0eda1ee47b080470022006409583431b3e0e7c5478dab201a0e34982930706ea25f4931826f06260a3c05f43438022458a170c7b709ba0d0c09c82e086873d5c8238f6300560044095801514a2106c028804f08e60894111816d06460a3c0eb80e502124ce2170c01d003e000c26e87b910263d843db84b1003204ac00a93af26460e7c3898dbd1b5e36d4806932b268e0dd48a3866929d609bc13684750586410a16ec01f0f6e1efc3b68f57002204ac16e93292606458c9dc901c85bb1edc01584dd003a0d0c16e82e08687004401584dd003e00741bf91631c5e0d0c51f846308da288c721439fa08e3d8c0158419064e0e0e027816e86ff458c60f43438022458c71042e19ce630c451f846308da506c74442dd9eae411c7b1802b00220054528841b00a2013c2398225044646f4191828f03ae07640848ce6859b09dc50342c983ee0b22160c7f308860b02164c3d324210b063098598815715242a585de809702ac45a804a854b04cc1b98f6482f307b40f88858823304644a585fd11f502ae055804b0ac215242a5873a823318244a540cf8a92152c2ea40ad918e07ec47540ab85c202b41fe81f707ea0ae41fc804b05ba1a940098017015604642a48109019e049486a8382824323c42e288d4823307dc15c86a50096006400980170a92042409280c50a82522406740ab815a02ac1aa804b0c7220943528013015a0ff40fb83f50572005c07f80ab06aa0d5c03b83f90096152c31c865b0a92036c2a080cf0706060c08c812102f24f6a090c1f5163e045e2b58b2e815b02ac0fb9203015602b41ff83d1019d02b624380ab8096152435280ab07220f4c06740ab85ba1a94009801703ea0424056818302420a9416488c3111a237446b884103da0f1c25282cb03c21cc439586df022e02ac43a82cd058223541cc83410f022b4456482ff15890b3646b888d10ba0b9c0ad827919050b2609086a5002e004c084817885830ebc37242a5854a033a0bcc17905bd0a9600b86a500260424056812103060dfc164833f00aa0b3415286e505ce0b040bcc56b02f10b0600b86a50026042417382dd1186223446b82c111ca2174360815b14b209dc64142e783ee07d46558caf05be531c63f42cd8592015400b86a50026042409081f5059a32e416f860111c90b361648055024202b400b86a50026042416e82cd1186223446b82c111ca55941cc86c106c2296442e42cd82c60bfc0bc42a5802e1a94009810905ba2354478888f11d6231447d82df03da0f1c16186c128a21cc4395875f0f020e8413b88fd054a19c42e288fe859304840568183002e1a94009810905ba07dc27b8a3305c60b9c16482cd02f20b7c17f88f911e223ac2c388a885bf07dc0fa8769196d05e60fb81791a190b36461888d11ae235445388e303da0f1c1a0839923ba1cac0f042c983ea32bc0b1956511a904860569279002e1a94009810905ba012c06d883b0242058c37f888d11ba0f1c2a582e1019e1f4c1d582c105920b3427b8a33086e0b9c1a0858506850b3600b86a5002604240b1804b01b6152c474888d078e23741fe833f00aa04941a188e5014a120431493c082431a9441d80db015a005c0098109003207d4166836905d206d421b957d075e1b9418881cd06b64a2409042cd8d4a20ec06d80ad002e004c08482dd05be223446c83c706fe0f1416082c906860cfc1a084f7086d0b264618399073e12a421b42c185ba230c16082c9059a28cc45388e304c2261a1e2c8d905c21a9406d80170026042433b86710bce5064a15439f9186036c00b8013021207d41cf839910ea10dcabe86e5024e073494443438d4a22340f6804b0cb6271c2a588e885bf) (ReplayFast.packedGroup 6 0xe8e267813b097d07261d185310312473439081c895930ddc1b98ebc958f34140868bbc958b49140ab49b7865a26da555c04b0ae607120cbc4ff032d2a762d09412951f012c2b994fa825304a4a3c911b07fa2a2220ec5a108d6150422c841d29412a2e2a0854908b1274e2f890b8935713340f7451386f204d44d54393805e023c14c85e514aa522c4e983930e820f047be86d5269e42ac29781df0a261cb409b959493e304dc4f842e18aa60b8253fc5f52a1905660ac821894fb13744f04a77826a02447b249ab8a1a26aa535c50d026a0de44e789ab0f721a6c7b093870bbd29862a28af694b70dd409790e694b30cb453e903f0c65294e04680911929122eacd83fe8347122c2b98af70bd2122c2d280cf0a8a068c007919e941f0a6c7af909c8497092c12683fe939310f424c42478106043412349c78f261ee4a2b49c1842a085c13882f52b3d26de0ec82992a0926be26d87e69323022c5ea498f811e1b52426c325131d1c2e579832d0e1621324c7c3730d9925e6098914692df00c424189c926ad25b623f89ea92d70c941ba948a92cf14bc2894963899e43124b0c2a3257a4044466417189ba05c24a6c04b2019251e7e78222927b0f4ca3048a7914e006a038c36100e20602063c0c7132124de04e8108926b44444998473215924ce2ce91088e53026452d40e3811a0a647c286c681c3120414f8fd881bf00b406f950502e2449c7ee80e30d9d037e06f87990836039407086d31e99037e7e791ad01be3d3222bc46d08ae12244bc4457802245ac2ae84570e5124ae015803716c524460ec8a7e920728a44be48fb902e19a247cc091010e301a475c46d22dd234e54590d2919b022c01690b69163007c0108b0a914722c401988a2916322c46408029163522c6017802d1161232e2a68551085923161b09182917f22d477c850f1dd122d6285850d1de1226614f88989163009459c48a3805a009c59048a1804e3f8244fc13b266d226601692e2912b07ac1ef823c912711cc05f488b86d24522443c095254105660aa8159027208c2442c307030121fe527890490f7012c2bc8a9090e7023c151898e90df54746088c3906ee311a0b7c03302de3f7c113486793d23e8433b4763827202640e681b70aa23fb21f3c13707cd0f361e687628db70fdc36d4057812a015a361c0872a890e5e1cb86c290b300bc800427d872e09f242ac0352849213601a927a909704cca22483f825e26da412c02f280d1f7e09693808f9716044d746ff893a1bfa195d33d065502f604d80bc860b0e8c18240e9803a03a238fc1370e3d1e1e0489502848f00dc1234769826246523afc59d267d0f162af83c48e7715ec5724731825a4c9a389c13125311b9609890168dbf04d47c646c5826a495a0bbc1770431046626381188a7f0e8c29f41878b7a061a360c43f272114ce0499154838f14cc0e346a5811a562a34fc089296505ee27a817a8d2315d48cc43e3807e0f8a342c131263d19e609792b88cef04dc1774671879e078a32bc13915dd149629290208ca300cc97e46398bda427a304c08d14ed16ee1e48894891b027c24645ad812a09aa2c3c56f27a516162ba943c89930d54a38449989324142254c575227d121e2be92de80cb0194578406380c62baa22ec12f2771001e0039358888304dc9de43c58b4a19e21d7c13325050e860978a6a873f04dc530438d825e46121c1c6410a9618f21bfc09513790b7688a8471051247f4083858f20ce05da0ccc57504aa195c2ca418f853211fc9059019215505de10a840b0b76101a0b6c02b0332482a065c0112b1d01263db8f6329be05d43db9047025600ac26e818f019605b40eb816f02721efc02486d705ba0c9c0bb418f827200ac3df812b00921b5c7d580872ae202240ba8dc48197032c0bac015223d032e065817502ed01467b1802b00a229420bbc13900561efc09580490dae1edc26e86e90022005416e817706260c8c0c791af1fc2499c61e8e6119aa15d411d8101047e042c02f842f2229063e3db8f63031e30240e9c471147d063e04a924b071a02fc6d741778f7e1db43db8f57208e3d8c008812b002a05c4179818f02ee0254925838d021202fc1478f4d1b5d05de3df876d025637bc6e2857112fa1e1c6f8417582ea05dc09c802b0f7e04ac02486d70f6e3d8c26e876d0e72411c8d582dd064e417417781710c62063c1e080e103c21cbc40386010ca1032e09c802b0f7e04ac02486d70f6e3d8c26e904703ae05c40658419064e10bc0e982dda5c24b6c04a8dd283a704e40e991752525074e8ba8c38819700ac09584dd0f6e411c0eb8171062604e42a987bf00921b5c7b18011002a0b741bf857528ee08eca3f83df04aa07ac1ff915301ee15342a3838303a60e347f08c3d002a032a1c6cdc51eaa37220e9c139002a4b44065c1d3246e032a1c1c4610ac619141c1809108b6303a1c1c45b18890dfe09584dd0f6e411c0eb8171062604e43df86d706fe36f48d78e6886ff04e42a9857105c2158c1bf83831cc2024c6d74383812202546da437f802a151c23042e18a9a191216ec02b025613743db904703ae05c409c87bf00921b5c7b18a51064610bc88a929318710b660088015211102fe008801505660422028cf57208e05bc02c903c80931edc823812b005613747b1804905ba28b4027816d03ae)))) (q (q (ReplayFast.packedGroup 6 0xe2c00c8013002e23dc4909465128a256c4ae850f0a1a35f452d8cfa92bb25742858d0b03b236324aecd0303b236124adc04b071614ac490894511a204544ad8df91a5632a409b90e692b7256c6508a5b1a49256e28487f11a46439c64f4945809624bca908dce925f566402593a091ef012c295811511ba23dc1bb8ec71d9e358466f850b03b2227247bc8dd11a2012c295811503ee53e46e78d1d1b8a326428483231276227448680e52406549a46ec8d1022a012c2b0837306ea54d4a7c8df11a5632a409b832305324fbc00f8b610d821c8426e89c291a3012c2958115071607dc9a3844d12420dcc97f488380960e2c2b285610bbe220cad788dd11b21c84241923a91070454025838b0d7e364c6ad837505322362428c115009607dc74e844d1b7239fc7488d4b06ea1c62421d55906460c6c4fd46bf809607dc6798d111a0a323466c8cc906ea4642330d553120d058e009801725f5045608a8543002e058c2b289e48873159c0fa856112be18ec32f895d0b621854468820911ed045608a804b071610e4490866106f2058c42888831086253c35f8ea909ba354a330c04b071610e44908ff102c6159400b845f022a37044a088d10b62257432f93df12bd10e6025838b022a058c44188430d7e159400b845f08c207d449784390cc20a3c2a789290cba249c2d888c9128a367c13c8471180925160fb81f50a1a438c7168e710e9a3d5c0ff920a8cc310e40b186bf125e159400b8461022a012c1c581f711b219842868e7105360a64779849319c9198621c804b0716214448f81630d7e220c421903d1ba910e60b186bf125e159400b845f022a3fc4331866112824f7c21c89689283012c13c878910dd24be08a8dc10a1a3aa2441c565002e122423048518aca005c52f81629087058c35f811500960e2c6e887211dbe143449046bf8ace006400b856514be13121dac8e911c2198c46c4163876a150c35f8843022a012c1c58567003207dc2a484c5203a24843908497092a058c15d88e08d7f210c76e84e50d7d210e1da8567003245141da8473022a012c1c5852b0d7e210c80e803710a254c47bd8ea90f461e9c09a8f631f5612ec524841690a3012c29581150d7e4074421803710a20ed423985670ac237546e089eb269e376c3d1856b1ec6376420d865309aa4cb235fc04b0a560e2c6e986bf117e2482421c11500960e2c0fb8db12a62113235fc1151ba60de475346439236250432f893e876b012c2b383b5200240421dacfdd022a012c1c580130ac25574295901d10a2248449d8843129e10b4390847f08ea103c1da892e8c3307dc053833b13ae141448643b5809614ac4a7838b124204541da88f70c32257432f895f0aa622741e08643128a05340a7886b110605741af8d1e8c871afc27785372ba2442c43546198096006430c912f08160c2423884f38302425a1dac04b0a562144279895d076a134c20590170b622342279c04b0a56403445c859112b613cc321500d809614ac10188509087045480e893b00960e2c4909021208623dc81f83b5809607dc34c83b510864032821c04b07162484897903f92ba197c2a5895ea043012c1c58921022a15942b084d30816152c4af865f12ba16c446884710b5621bc067895904f216fc75550178ace0bd40fd861f0b2222e2806c8d103f622e27f8c04b03ea54d470c4fdd822a012c1c581f70ac23fc480690112aba4074490893b0d821c847ee92e12a623aa472e8135006e4e2c80b4fdda022012c1c58115203a24842b086c10e4237548108fdca07b137468f502180961584360872103ee36c401b8dc1012a13540e1901f8262347a80ec5090a1e375280bc04b0ac2253c8598721081e110c4975011822a012c1c585671ba63a9c1bc89212a1a22fa806c04b0ace4002802c56b1bb13fc602585671fe24006a86852a9fe304542b38013002e1584a8686c110a200847f88dd51ba637446028509127611f423f8dd71936047433f854d1fbb3f7468f4ff1822a012c1c58013002e22fc490893b06f21c844378ea71d5211f423f8eab19a2047433f854d1aa63f7626e894e90a30454025838b03ea367c70c95311c551bf6009949486df15942b085df0dfd0456025838b0ace004c00b81f50ac23ac47198ddd01223f74010801f18aa2e94a8686c11dce3fc477888bf0a5624841b79001127611f423f84751dfe33b408e88510cfe045437e90690d46154c4af5001809615843608ee70ace543477c847308aa3fee3d18f6324a635ba7f8c0170aca46fa7efc0290d893f767ee840b009607d471984d30ad63c0a7eec04b1bba07dc73c856708c63f7477380371fe21e94a86846b1fbd3fc60258eb10122159c36581352a1a3be27efc04b1d623bc445f8f829fbb004cac749d38af607dc4e94f8d853e3d927c2c08f08fe536a7c0c03709be004400a8f63208e3d5c20d8473219d3d7e09b86070c163fc274dc509087a101c3c28e8988c6131c229901f0181314e26a8473228d3046018924c95f709e42ab4af9812a09ba22cc5a5091e1162578c37705e12bbe2d0931095d72bac151829f1cc12bae662829b19a92b9e2de8837054648ba572c04b20d92b662af85630bb12b46a048d04884f00f42134ac7958e31b2567cd051a161a7468447218e423a9495d8dc28e431c8456483791dcd1c866e883751bcd) (q (ReplayFast.packedGroup 6 0x23642a4854d07220f6448083f50a9624a400c8017002651941e785411242159452f80e501aa04540fb8993286e20cc19187330ce108a614780e50a9a20e20eecec505363cba0e4c567003253f2072c0e50a920b340e480e503ee154424782bb06ce27ec2c481dd05be08a464c436783ee0394166848f057612240c285510392012c1c5843911b214a41b388510532356a16fc11500960dcc16f47f9822a012ca7c837306ee3b3a21cc0190026005c21c90608dc7556418d88688b1307dc15d81c913f627941b381dc876b00dc7e68fa6859b03942a482cd11a2012c07283b50a9e072408a838b0ace15842a889c3108619144fd91e70f410ed616688d101ca1524025838b01ca07241da85890a86159c00c94ff11ba2514435894f02ba154444e45898032004c00b90610a92154421cc91f02ba51921dac0e50a86012c1c589fb11b2248473f8299191231f42878c9285bf16242614229889a0394239811500960ddc4f289fb12c2337a0e4c1c90aa203920e4c2df01ca08a421c81c91932012c6e7844d0716005c2b2854327be123c6e482a3076910e611480e503ee123c15d41c984520b7c0728115009610e43fc84c30b1222340c2811506da012ca9a84c3088a005c2b294f9026e150c22f894111c2230c2d8823111ce21d48e681c90f9e008437193ef03bd1fe6025838b03ee236414c8367091e36e221cc2df01ca0454025838b03ee32a464b837511b20a6c2478ca284530b7c072804b0716150c21c89210452327c6548509030a50ea114c7f90452012c1c5843911b2039414c818511a11fe6025838b01ca150c21c8921030a251221cc22905be130c07285430096061421c8721092a27943fc8c99128a0a8c47047f981ca061446e443981ca06142a7854903d60c4c3fc842f08711fe6261803701ca11cc08a804b137e105c2c487931b8a25143d2924b08a910e62618037022a012c072818529f204dc2a785490a8611cc0fa84070812131c7e0925109b60d7c2c48dc51b3a373c4a284391db516261ba829919510d7e08a88e1111a23a49a1894484530b7c0728473009607dc2b0828f0576153c2e8835f092a1c842618549030a07ac1898229211a26fa261c115009607dc97f844c86bf039416f818512b50b7e08a82df06e60394025838b03ee15242a18551030a247c490835f10f2130c24782bb11b21394259814b123913960fb8ae715a1130e025838b022a0dcc0728543124206142a785490266159c2b088d1098654c42868cfb109a1b3490f8f28898703940c28019002e012c1c5811506e6004c2a894650a86257449042df822a0394025838b059a0b7c2a1892f12420ddc66f8551113a07644fd42df822a03942a182df06ee012c66f80e503ee154424782bb13ca0d9c806888c85bf03941668543089a012c1c581f71242123c15d88d905be14343fc8ed485bf07dc5738ec8859b03940c2c56700324512072c04b110603941a684c305be0b3429585472a92225c0c2814b10f90b7e261834d1106012c16f84e50a56251449d44e583ea367408a954909ca053447844e585fe13446e542df81ca012c16f8721069a04540fb8375195237c46df8299009654d412b87410ea6482c0ff85ac8987039402582df0e420d3408a84c309ca0dd4654847f1be1139664c847f1b89130e025837306ee3b1c23f8cde85bf0d34009856109ca10b42a688f6859b24ec1a680e5022a0dcc0c9894512d2225a0f5c11500960e2c2b381f70ac219144fd81eb12160cac345889a83d7045402584dd09c253e41b98ecc838f00640098017119e231c0b4946681cb012c1c5891b038e005c2b2846103d6236416680130ac210b427f81150032145c2a285470bbe54dca3280e50d7d0b3600b8a9c83d7159400b81c708c215142a0804b0716247c00c8017002615940e384610a8e51940f681f503ee564c85188c9057616f408a85670ac224a480086bd079e240432281690c5a56b41698d4f1a7a20d413983150599071e025838b1236159c00c8013002e15840f59465038e15044298545123e24a416f9001120219140b4862d27b10b7e0e3804b0a8a15042958019002e0e2c00981eb28ca246c2b2856111b2177ca9b80e505be15ac87e8d0c838f232c2a5888300960e2c4908019002e004c0f594650ace07dc4948ff1079e0aecac98589200216f44808993105a3fe447b84c312f605340a5869911da21e4ac181c69327012c1c58921022a159c00c81f70d463ffc32e8625064a18a44939347124a264c26148cb803207ac2b384c511ed07ae025838b123604542b380130ac225a446888cb0a9a07ac48f83db12020b84191850527b14036226804b1b9e1fe40c988e093cb045402589e506e60dd46ff500183ee15942b082bb2b261624a1085d49fe3012c1c5891b0aca158446c85df2a6e03946518cfd1a2254c466c4883aaba220a7eecc831aaa11fc6ab4e7f8096355c68e850f1ac1270e0fb89c293f7045402589fb06e60ddc6b049fb822a012c68e83751a55279608a804b1b920ddc76a41dd83ba237a4e1d203258125a62b380190a8e15342624883869a012c00985650ac214ac46888f7119615342a981eb07b60f7c2ef896911ba2514435890d129e057c441496991a2012c295838b0032004c00b892120c2247c48088d9128a057c14c852891ef2344025852b022a) (ReplayFast.packedGroup 6 0x14c08a804b2ada500c5a8416589aa29420b1c279141d02be45d88c10b7e22ca032c0e50026005c0f580af00ca061407281630922251447040af80ca014c0c287f901ca045402580af0a92153c24b888d11be23a439084dd09b64d0a032c0e50936014c03280f713ca170414d818501ca058c2a78491128a257a032c1f3030a07cc03288e301ca05940f141f381ca004c00b81eb815e04220f1c163092225144ac416581ee019402980e50aca158414d89e509361762090c12111fd03de0298115089a0dcc261406580ca0394029804b0ace004c00b8561015e042441c854f092e061499687211fa607aa057c0e502c6014c08a85670032005c2b28561227215342a9855113ca13144fd836701ed019602980e5022a159c00c80170aca015405789e500ca15340b181e90aa61544262946913f603de332846106462342032c053015e27942c680e501aa045402585670032004c00b810908e6162c2a788390922125ca7f816311a21c843fc803703d604dc1898409098e49447e084db06be0efc14d829500ca25144af889d117212ec35e86710f7e1cac3b6942f0ced02be0728013002e08a42b285612271014e10380530d6603dc02985670ac219142a6804b071624a405788d901ee159c02985610c8a24041e48625040e16f407280d5022a006400980170aca519433f80fb1ffe139c41992130e662344191951a81ef014c31282070b7a0394025838b0032004c0fb801702ca0fa407b892503c6152c49480af11b23ffc15a882f066a0d5c94d906081ef014c025838b0c6e03dc49441e380a6159c2b086470c76153c02982070ac2159c323863b0d6a0594072804b0716004c0fb801706ce0cd408483550b9e22b4168892282cb012c1c581651252154c025838b00a6059449482070d6a51a400c801700960e2c009946500a605944948637124a152c48f8625040e16f407280d5067e0d5c830843903c60f2c46c85d30b9e246c49184a321d1078e0f1872f0e221f420b2c0530c4a081c2de80e5022a012c1c585670032004c0fb80170ac21a6c35e80af11b20ad407b89250c761534a3281ed079e3ffc4179069100e0cd419f835706a61e0483088ed05fa45e207bc20701ca012c1c580af11b20ad416640af8d36081c07285650ac21a22029c2070aca15840b2913902ca081c072811500960e2c2b3801903ee014c19d89010a9a151c191891f14061314053405380960e2c0b280e501fa246c07b8847094a035400c8013002e0b1418180af03e6418402a88ad124a0b3c02942c580960e2c0b280e501fa2404025838b02ca154c494820701ca159c00c81f7002e15342a3891f140613148cf862d0f42029a0b2c207022a012c1c585670032004c0fb80170ac251940b28929058a174c2a585452aee247c7e984c5233e24040538169064a1e82162c0170026081c0728229893604220b2c04b071607dc0b283490032005c025838b002651941e782070b7a039406a8115064e18b43148671123e24943998055106620e433f80fb0a82467c4c941658032005c025838b002651941e782070b7a039406a811503ee07d47ff88330e6619c40f0812f067624040ad832302ca1a2c431844d1c2a024441c867f051e01c47b288ad03fa08047d14207893e0b14114804b0716081c48f80e5022a159c00c81f705be24042c489290c5a0b4c2a384c512420cac6cc850d1b150b4e025838b040e247c16282df1202039424f8589125218b40098561085a246c1148115003207dc00b81f528ca0cac69e82d31b3235e498b8133012210447b2820b041a567a2c4c04b0026005c2a986bb07c2042224fc2c5040e03942b38013002e158416f86450aa61adc1c8810885bf03941b382de858b081c2b38561058a127c297c54f0c89127e025838b058a24041148207123e03942a789290c5a12440c287a111a111960fb81f51c2a395414d8e24858b081c1b382070ace15841628fd3265a0b3602a9468858b012c1c582070032005c00994650452039406a81f707760fcc1fa83dd07b2078c46c872b0e6620cc19d89290d7a07b4025856703ea1584312932d1ffe1704491858d0c7222b41888699058a23b4ac1942c8453012c1c58207123e039408a85670032004c0fb801703ea1584114832312020cec90182cd06ce10e416f835708e6150ca7f932d28d224841b283f307b240cc4a2849711b203fc9ce829b023a137414681d518da3c9446488790162529a1b3c1f70676159c2b0855307b618ec02a833485bf004c00b82df02110b36025838b022a08a4191890101ca005c2b282cd08c2151c0b182df87b20e42166c49101c908a6025838b040e247c0728229003215944d0856703ee005c2b0849108c2145c2a3854502c6029c1c883d90c8908a6025838b040e247c07285670032004c00b88d129fe13142a3816328ca0e440b483d91201081e072811500960e2c00c8013002e15942b0822911b215242a0854d14be51941c8810107ea0f6448082cd02b60c8c43188d100e25504424859912f6081a166c04b071615044908565002e297c0fb82cd1a3635442878d46859b012c1c5854b1252039406a8019002e004c2a694650ce21ccc419872d0f5a152411488d90722246c16685bf12460f6448083cf0a82248408a83250d42197449385ab1232127c223852f08c90b36025838b0452))) (q (q (ReplayFast.packedGroup 6 0x14bc06c811500be15240258013002e15942b0854f05aa150c2a88185021601542c5954f0bae03e427084df063618440c08073095603fc2728eb481f3017c2a785610aca152406c82d50b16042c2a8804b0a86553c2eb818502ca045407c890f122a235c2e0839d1b0e4fec26d8d7481f3042c2a8804b0a86553c0c281f70c5a23a44af821d014e35446a48d4b0912125c2848aea81b3059408a805f0a92012c2b2856101b2162c0c285430aa2153c085954f0bae03e422181ea81f3012c00b8053003206dc1d4838507ee553c18d8611029212ac232941902f654bc05640d982ca152402581f703ea150c2a8810b2a9e036437181791a9e34f442e88e509fa15ac122835081b3042c02580170aa2014c00c8543036e0ea41c283f72a9e036408a856703ea0524a0c814b0c3e54bc07c86112aea235207cc165022a15240fb81f502f208740b481c71c2a07ec44740d9822a017c029804b0032004c00b80f90a8615440c2810b03d224340db954f112201cc0e088d701fe21140b580d90966342207cc0f903d107ae0fb81f51a9e34f41228b4883d3152402585430aa2042c371954f02f2235a07cc0f90301059602f854902ca22ac2c8854f05aa07a42a8810b0dc6019403a818082cb15440b241e982f207aa0bdc1f70a32029a0b2c11500be15240b2854f03d207ac371817b068d07ae02f842f08e607dc6a784a1091235e401b8fc882cb045402f854900a6012c00c80170a86153c08581b707520e141fb816502f207a616a862d0b2223020b2c6e302ca0d1a0bcc05f03ee357c6a7824909420a6c2498d90822b152408a854f12ad045602f85491216012c0fb85650ac21a6c2a18115116e05e416a858b0aa2042c4a8954f11be175c10e85c11a960c9c739417980be152408a88b70a86159c2b0869b0c8a242c025801303ee005c0f4817902161544032954f1136550446f884f01fe087406c8ccc83d3253c029804b0032005c0fa81bd2a3e507c47a83a70756233c4aa81fb0cba396a08ac54300be152434d81150b220b540bc817b80ea409a0bcc94f0ace158434d86451216012c0fb8179123e198c7828ea3064636620bcc5670ac21a6c322890b0792014c0c1804b03ee0694371954f1136357c6a781df11be0a6caaf411580a6006400b8551036d017e08a810b02f254b42a785670a9215840f1864500be0d84327823f002610ac029804b0032005c2a18551030a06dcaa78149029603fc3a1817b03d207ac422890d1122235c48480d909662b3a0f5c1f7014e18b4313851903ea35e46af8d3d0cf636420f4c1f7014e245445288e90a0a05a4124417b925a213c4858957128623d44a788cf113612b41f783410a5a0b2c3c5417980a6150c2a8941882d71094484411583c620142a785670a921584322887f00bd03ee4eb8eef03ba531a062c35728d1017e2a7810b01ca03e42b085490ace19142a886e300be124441182d5149e196202fc10b01ca15242a886e30096150caa7801700a600640db85670ac2191407d805f002610ac0fb85652516031422f83190bae163416a882081f703e402f8013009601e408a8a1681f30194085405f83c615240b5805f01f21b8c0bc80fb01aa004c03e85610856014c0c181f703ea07a40bd80fd030a016405383bd0a0a0d1427a8adb1af235b469e831f048a22bc44484310ab21c0202cc8b710d20164496417b8dc607dc59c817b077907a62b385610a5d05ee0fb8b391676014c0c180f71156235c4858891069e0a5c3a7817a80bf05ac009807d0a9211cc0258567002e15840be859703d203fc371828f0a9e017c2e88b3d16762d2c32284ff168a0dd43f28b4883d30794029416b83ee15840b582bb0ba2165a0b5c01300fa05ac0be85610a92012c00c81f7002e078c2cc85510dc62cf459d8b4b16722c6c1ba83bd053225aca45834511b621044538b4909f612b416787490ca62d1a0f1c0e50215064e072864482d7012c093811587ee0fec1c2810b80a6006400b85430aa206fa07ed56110c103de0fb855b16f207dc2ad886481cb0194407405f81fa014c00c805f042502be13c909a80cb012c56a405f809603f4aa7405380960454072805301ee0194147805f08e627ec191810b09aa2674057410b821603dc08a805313f60c8c032805f08e60a3c02585670032004c2b0842b0e42267426e94ff0ff1042e07b811500a627ec191806501ca017c239828f009610bc4df80af892e1c8202fc065015e0f642b0805f28d205ac3bc40af81ee014c02585610026017c214872100ca0a3c07280d5022a005c2b289fb0646241c33084d50a961504a83891508c224341e0866303262b046f8873308fa20cc351405f83d603dc02f82450886078a02fc0af03d2017c13081e280bf07a407b811500a602bc03289fb06460a3c019821f0e821bbc21781eb01ca007c2c7805f02163fda0f4c0af00ca0b5c8f5416586c2545a057c0f700a60454057832313f502be0f480af085e014c45589fb00ca0a3c07b80530096159c00981f70ac200cc19d9469043e4b5c35980550e821c8431d879702c902be032805313ca0e443268553015d07a603280f700a6039406a811503ea0fcc1fa82b507b207a41f089e51156222405782e906460c9418a951b11521cbc2c58311100e22f42fd864a83d7014c08a804b03ea4bbca14953283c7) (ReplayFast.packedGroup 6 0x1afc32286e3107612143be4143823215941d385b4820702a402a811900be014c00c8013002e15942b0814308c206fc08181e703ca154c2a6820728d210b40e8807d0b1606ba0e8c0a90286040c02a801900a6005c0df81e503ce06f4009859104be01e41ff81d10249040e00b814300be02a402a801303d216442c68a172a7a0b5c17181030ac2017c2b285d9002e118400984290dfe006402981bf0096159c0fb92030aa6179c2a682070efa131441e8915121a2404485866103c2198c26f8f1683d300640298017028606fc2b2805f08c202a402a81190096004c2b081e703ca154c2a6820728d210b40d7858b130e05f407b8915121a24043308663176106be02f81f70aca15842ea82bb06de179c3be883d120e21844898915120222ac48788d703e20d3c16383968287151c054854100aa017c02980190026005c2b28561036a050ca3481e90a8a177c2ea858d05b6162c03e83ff035e0744a7341e98026017c00b814307220424054854100a60154a3486e3003215842b385450c8a1964269924908121fcc2c581230bce036c64641e180be241c46b8901118e09947ee414380a6004c054854100be158402a8567028624dc1ec83e10c8a1964269805f00a6006400992490fe6539a0a1c54507ee004c2a0805f0ac210b40fb856502860f6415d85d5035f02a42c685670026158432286e30b1646dc03e817d038d050e1fb80170032014c0da805f0286036c0e681248287017c02981430a3e0dba0a1c0530a3e0f9402f85610aca177c1fb83bb00a6060c0258019002607dc00b814319b234441ba94651252078439988331ffe189419d414380be02a408c804b0026179c2c6858b00fa46dc0be8b33164e2ca423e8642824302a402a805f00a6159c00c801303ee005c2b281f50ac217ec0d78659069a1f4c0a181eb0cae081c0f481bf09fe15042a2864524060cd41ec81090bbe0dbc09280db0dfa1afc13185e70242162c17f817d163d07a62fd804b03d202a402a81af0cb2081c02981eb04f6073c32b805f00261f4c1a684c7002e15942b0836903620e14aa783f707ae0f4408485550bbe0dbc09284d5026e036c25c82e721761efa0f4c0a900aa06bc2fd8659040e014c0f5827b039e195c0a1805f00261f4c1a6804b0032005c0fa81e904c206fcaa7838502120fdc1eb822884c302a40d785fb00aa19640a181eb03d2081c029865700be004c3e9834d0ace07dc00b81f50ac215042a2864524060cd41ec810904530dbc09282ff01b632d2103c0530ace158410341eb829e13dc0f1414380a600640a141e9815217ec02a865900a609ec0e781e90ace15840f5820783ce51a417041eb91da217c08c88fd00a6012c00c8017037e223c2a0854511ea23fc0ae865f1b1907a602f80530096006400980170aca15840d281b1070a553c42483d7021210dc2ef81211a0906be2fd80a900aa00640fa9246834f23d42ff80f8818707d41d980c3035d02a602981e90152069c2a0854503d502a605480530032005c0df85530032014c0548017037e159c2b082070a9a18ea103c0a903e707dc19d801900a6005c0df856500be11842a682d5052e208a054c05303d207340e7805f0096159c00981f7002e15940fa8561034a06c41c2954f07ee0f5c1e881090bbe0a3431e812501b60b9c11480a919d633341918c9083d3014c025827b03c60594a8f83d703ce15040f541e380a6006400b940a8233078c08c85530a8a07a208cc2610232081c2a682d500be004c2b0842d0096159c31e81e303e60b046cc8d5f1ada35e41ba891f1236103c48b834d09410b061308119040e153416a85610ace18f40f181f3052f014c025856700320d342a381e5098a0a5430b89d71dde3b1452d8f36852b017c0098561085a012c0fb844d014e39dc7518375123d09f60fb8d791d060c8c7724261840e04642b381f70ac215343c642078096005c00c805303c607cc0da83b70d3207a408c85670a8207ac0a4814b0c3d07ce025953883d3014c0258019002e06dc0df83b70709078e08c805f00a6159c00c801303ee005c0fa856107e60fd41fb81e303d20d3410f8207051a07ac2a081bf127a0f4408487350706049406d82e7045202a430b8ccc815307cc05483270a5108a602f8665118e2f8413c8cd883d7159c0fb85610c760cec0f5421f80a6006400b854507ae06fa103c0530ace00640fb80170ac2081c1e881bf0a821e32103c05303d61504a0c41f391d2239431488d683d715842b38383069a1b8c16a882283d3079c02941e380a6079c08c81e9069a012c1f9869907ee0fd402f80530ace006400981f7002e15840a584d12a7606d40db8369127a0f440f141e9869a012c1f9869907ee0fd402f80530ace006400981f7002e158430f954902921b6ca9d81b5036e0da41ca81e387ae13fc2a0864105aa1cd421695c50efa208c37f91a10cca140407d8f6126ae333208cc01903ea185408c86132b42078c08c85910ac20b020f1c6830231071e2b0801300be10a407b8661167d061602f80530026005c0f281008233014c0258019002e1a641db83ab2815042e08c810b11e505e6a8581be82d70fdc1fd838482cb012c08ac3a50709042e08c894b0bfe252207cc04b1e023d241ba8ed681b323d447688f311aa0cf447f88fd02320efc29b827c80bf078c2a485670ac2)) (q (ReplayFast.packedGroup 6 0xe0a080cda301ba01dc07ec01309a61fb407dc40b0b524e8a06ec0dd01f601cc6da8def1ba61fc407c93011bbd03ee6d180dd0fe6134c03b40dd80e637bc6da80dd1ba61fc407c80fb1bbd03e69d980f881f736d403987852b1e131c0208d2315be327c14c8dc481f31104524903881ef131c7dd40f389060a8c36e40e5950a292411640dd96ae368c6da8245005201cc6f78dd326ea1cfc7c7904b05fe37b4527842f13ce10f46ef40bb84ba45fc05d90130f7603cca1540db87f240b2055c0130f8501ce05580728153004c3ac4073815256dc6e98def00e6377c6f48b570056348c27083270276133c8f69231085e1e5457940d985ea51ea062c327025e2152054cda3015201da056c55f2a1902ae53f8de8815337a403ec5f12a1901e6017937080ef15ac6f640738eae37a2038d2d11b8901967aa847d1365017e2b885f30d26194c8e4944b231e16642f58395074a0d6c31e86ab07fd01662c38af70c8e18ba02ac01328d5014e231842f2939012e009949a803310bc5794017898e2a12009c06500aa016402f81f70aca15840bf80130576564c00b855307be50542ea401783ee01540099593057601641a6807300e2046402f80530ace15942b080790c8a15542ea851b0592078c0a4814b0c42241416a810b052a275c7994013869a01cc02f80130ac201c4216805500a6159c00c81f7002e159403b804b036e151428d86450bbe01f4053893911be23bc44d407d80e6159c038856100b2005c03b80530032012c0db85450c8a017c2b285df0a3601f448285fb069a004c216805506de060c055838900be21dc43883250646572a025c06500b201dc0f1834d02fe01cc02f80130ac201c4216805500a6060c0258567003207dc2b281b30aa6081c89c84c5283e0dbc1c7807d120a17ec05480a7015a02ac062865d0a6214fc3468877103641a42dd40c583ee017c009856100e210b400c8567098a029c1a68073121a1864061c3250646360a055c07300aa046448980ab11cd02b60398055122a23a4055c32506460922054c0710232014c0c189551102255c4a7865d0a7d01f61a6807300be004c2b08071085a01540fb82d50efa208c33280fb02f614040c38ccc80ef019402c817f0232014c2b38149039e052c3108077034a154c1038547120a07ca03bc05f0aca158403c85df00ed01e6029804b0032005c10f854503b501de08c85670c4201c400c84c1069a01cc02c805f00a607d42b086450aaa24140d880d905aa0a5407d957480e7019402c80530032005c1ab80e528d20f6c0da814b0fe5019603880590ace158403283650c7619041ee80c480cb0164039814b030201940f1407380b206042b3811900b20d9430d81f7067601c40fa806506ba0d8403c810b05aa2f2c72c80f92a223a7a038c071081201642a0854d0032014c00b871480e3006402980590a9a005c2a081bf00ca110c0c0405580be014c02580190026005c02a854d0a8224dcaa781be80ab016402f8053002601540f2818500e6539c029801903020194394405580b2046402985670032005c03b807100aa078c0f281bf0a8a01f4224890480fb004c02f8053126e159c0fb85610c8a0f6419a407180b2159c0fb856100e2190431d835725f101c603b80791fa60b54038407980a6006400b85530a8a06fa038c11900f201dc02c856700e2247c4a9807d029a186c4a185fd01f101f64a985670c3a069a038c05300ee017c0098561085a016400c801703ea0d340f181e5030a208c0618149037e01c428d834702f602b483f407980be004c2b0842d127e2554498891312ca103c315827c80ef017c02980130202079449b83d30722173c02f8af680b302a408180590b1a040400981f503ee02a402a8059020601dc131859100f2014c03e8541024a1534a0c407d80b202a42c8807d00be004c2b0842d015201642c6810307a2047a03ec10300ee004c0fa81f70152015402c826300f204940258019070a059488c4077809605aa02cc01300ee01f42b0805f0852040c05480550aca036c19b859700b20b244c3817d01ee241c42288d701ba1f345938b2d0156198202cc1030152015406d8337069a004c03b807d0ac2017c2148053009607dc0f289372a9e150428d86e3038e208c02c870301f9036e08180a900aa017c029804b0ace004c2b0820701b624dc08083d32a9e0e442e785410325036e0548055040e004c03b807d0206048402f81090592261c0be80db0ca62cba084d51500ef040c09080a900aa017c02581f700ee162c08081090ca6081c08d82bb02860ea41c283f707ae049c2f380db1a19050e0548055020613dc324410180be014c0258013002e15942b081e5020224dc1e9954f072215147da4109821202a40818055066e19640e484ed0b16014c025811f070a05941d4827a823f040c02f85650ac20f5c1ea83d30bbe179c0d78554821302a403b858b0206017c029804b0032004c0fb80170aca158421687d30a9a15042a580cf0676553c0db85e702120ea41c283f7024e036c18e8c8d111222ac0ad885a80ef004c03b80a90206017c029804b002607dc2b2856122fe162c0a181e5126e047c1e9954f24560ae20a1c0a90b16040c02f8053009615942b08143070a0fdc1eb83d507a20f4c09285d50bce50640d7c34d0dfe017c029856703ee158427f85410a36) (ReplayFast.packedGroup 6 0xc6c1a280951d360612198c33f00e2018419e84b120660cc46ce4355952e115426387a313321022198cd9f026e0cf46d69473066236a47af82f11f5e1d9c30290e48663367c2f6833108c61b221a9c0712a32378c6fd86551b950d4623e827b0f464d3a1a7c0412b1d0d366e78dc3218237221a4c0410f610cfe030833d067e29fc6fc8dd5038e17b41a44103a60210f4081434983d637cc6e386791a490d1e14d809529a103ee2fa80a9099a03ea1a2c56b1b950cfe19e80711b5a369427485f51b42367c0f58da71b3a0a6c13d874d110d0cf62f981b0866f10bc3724335812a06ec0604331826e51cc7c187a71f564094975432ba35a4a5a18ec2ff25c90c6e09b901e8027004c4f143198026476218ac01321950c0e0098a9085fb004c9d342e780263efa069c01301a50b9600990928357004c0d542e380261082170c0131ef10b7e00990b085b7004c9fb42d78026477a16ac01323b50b4e00992ec85a3004c82742cf802619b20cdc01303350b3600991f48597004c7b542c98026474a163c0130fa90b1600991208583004c40e410f8026043a15fc0130eed071600981c48573004c3f641478026051a14bc0130f3d0a56009841e8353004c0d4428d80263da200dc013003509f6009856884f70a6c23e81da84bf0bd48c741db8fc24dea0d7c0311f0901860308dbd00e2097c5a7930108861fcc6d984c7035e36dc26d81db1b7e4d1c4f581f126a611cc6dc880100b1097e0308dbd1b3601c40d78db703b64d1c00f856b1b7607d46d984db005636c46d780952361076e6cd856b023636ea0d7c0611b3615ac03e8dba830f15ac6dd4061835e01846d58e051bb601c412f8df70a1204dc0c38b5f26021fcc2ee8de5098e118c25d87b90f4a09840018452830f376c6fb8e050a12061c6f281db04c7007c09b86c904c3118c2388c0f011246b4913425f80fa076a0c3d58f1a5201040988ca702fb023c74d4061835e05f4030818700e207d4129c2530327064c2848a4f09a610bc221840b16aa118c12f41938a12293c269842f0816118c00f82450052064c12fc4db158640e20c9cdd1026e4dd423887410326301a129cde704a61fec5b042539bba0914a2989e68493161c55f946c845304c4a2d4187896214ac038856b1c0654641148de313d6136c0f8847308ea37ec57b859d222217a434d8553051e033c52c81871b9508a6980843d16ba4454014801f181a0224a5b8d26843f118c2ee406182fa087c11481c700c215ac0e88b5c80c304ec8f684cf081610bc00f8245005215ac6ec847126ea425c3a081730dde0182114c07d1bc2375411487fb16b108a601b8245003e4dd43a086ef149e134c205842f08e24384030929102e6425a10fc43d03ea47b40e342078ad62d720fbc2792b6106162b58e0282fb06bc0be8dad00e206146ce41f5887a293a0c2cd9f0a1251cc0c282bf1b4107ce8cd8abf1f5107c623e89ea83d7004c85c417d80e206bc6d2807d1b3a367c6d28dad28e605f45a681d1888647b20bec32502fa2ffc04a801d071a34620becdad222a11c421e8da10ebe05f46d341af835e07440f4c11b03b715ac70041d1835e01c40e8811b03b607820f1d46d1546161a0f0c56b1bc637643a2803709b6074c6068021011203920edd301087a44542b58dd90e8a2d746068029048a007c04486d326e9074637981c98236071e2b58df48363004c82441af9b5601c40d78da51b3e0c9408d8da90362368401b860308e611f46d381b38d5a2bda0d8cda9064a04dc980843d169a00a488a8bff0112007451c86cf0c163eaca2d8d18835f004ca7d41a7840628e20d2c4d51432452a0c9c0890da9061e04a8755157229941b885e30e96077a0c2cd9f064a04dc04a94730dce25ac50284d5192a0a6c5018da682fb00dc14d847d02fa089a0bfc28f04e224d20bec9b50e7905ee2f781ef2896131c1b4839e81bb118c06e4165847e51b20a5c02f131d05263a1854f2221050e263807280ef10bca364073a4621e52038c07100ee09440a1807100e60cc41998077050a0852039c07100ee09440394109850a4d12039c07300e201dc0a1857f0212377c10a823b046e09c4691803f051e271c64f8f611b8a0234135414380ee01c41288def0212377c03984db00ee01c48b2916316ae008c01f8d23193e04c42cd91fd085e30246e28419003a4adc3cc412584a21ed2090c30f0652134c3114101898e48c203bcda3020201da08cc375011a3f8a080c11900e201ec5ab87051bbe00ac08086530bda15fc039804b1be2371408f83131ba6348c4be876b024213740e9412198124b44ada411f8afe0e0a08ccda300ee04246ef807100f62d5c0158da3003e04042ba8def00e6136c6e9811b1be2074c60481191bd617a40cc811f04a604841ff91131a4611cc4ee83751b8904862ce80710d2e16cc2da846304e228546e28c9f2502426a08fc071143e51b464f842f010608b208cc07100f62d5c0158119064e348a08dc01326ed046603984db149e134c21781ef24ba37c4992879482131c1403841018fe201ca06ec271126501c603895b7020101c606e81011b6a2d5c0148dd30ae2524c6f881091a460e846048071295d042e3598742821301cc6e987f1020236d411f821523fa09c46048dc521360dd410e82688207004c2b885ed0ca61fb4172859906aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ada212c13308610fa62b58f1885a7169c1f481c505a610941a64431864a2092212c431261e169c16881c522d63aa421284398ad6341a212c133011610943a0936d1d9910de0968d668863169c16881c5085a47047ae8d8a884b00bc212442d8ad63bd2215c24514764e6a212c6d5147600843608b1088433e5c52643e98b4e071416983e90346103e2b58f3887d3169c0e2834d8ad63c4a131c12d136d098604480211379094e7be934e83c3131c8b6419380c2157c2ae80710aea15c42b78573081e0fa40c98dbd1b7236cc6db81f1084236fa0c9c07100c215742af85750ae215bc2b9840f07d210940c981e11c0a37f46fb8ddb08fa04dc28480370ad638041318b5f0bba0d54001826083c315cc1a6825303c10d360c9856f1be637546fc847d0699064e2b885731bca379c6f0856b0326378a212c571084a15ac20f8e00884b01c42b58573084a107c0f04429848a4dd2212c41f1be90fa66cd8dab1b4a36846d383e909b600dc7aa87951f1e3eac3ff8d9f064a04dc3ed8fb6884315ac20f8dba879f0a6c23e8095006e0f3a20fc4d303dd103e056806087f715ac6fd43ef848a07da1f4cdad1b5636946d081f11b4d0f3e7aa86dd0f2607fc52343a9812a0e7614d883e8723022404a8c02869b4ad46924207811e11fc0e4c03107a1061626d917a81f704dc0978d2480c3018403881c907220ea41a683cf07d203ec1038137012a01ec0c28509073a00d486084dd297253d4373801f163a0c4c8a98b5a873b0dd403d809516aa007c0138fe326aa378c08fc3130bda194c08f418580f6081c04a8de716c200d426e801f27ce3d8c7aa8dff059a0612103c1371a563484284820700f62cd2103c095003e0e7401589bd007e11fc63e40fb87de01ec0978071012a03ec1038375081e00d418c8b591fc603f46fa4207863237e207dc07b025e01c404a83fb06ea103c01a82070bda03ec3298b59023e007c1899354840f081c1ba8095003e0e747f18f65007e37ec14f8ca4881f04bc6f08b5501f6009c7f18de287f737e407d818487df29fc69243e9879e01c41a6809507520e4403083e90962347c0988ddd1ba2407401a90c109ba52e46eb91470042007c239847f180a2d4c7c38c9a87d30e440e48dd501f640121a6c07107520e440e480611a3a373c1f48dc31b8204bc1f7834d09ba452ca7a87bf19321db48a98313149a03f46e543ef9b8e03ec1a243e99b9e370409783ef00860fa21f7c4e91b8d0f462698a4f081610bc2318f70877b13fc7fa43a9867a07221c8c1c900c201c46ce8d191b3e0e446d68a7f1b4a40cc1d48da100860ef496b8da6877b0dd4070848719290ea686084dd1b4e1b9ca7a831322a632521c8cd1900e207246cf812f1b3a025453f8da5079e368401a84dd129a369c1c7c47d1f82131c537411d812e047401d94308393018403881c907160e3c6d58dcd1bb638146948391096214ac1d484ed1bca137420f43a9825e025402183a916be10fc8598c5322550ea60978375003e0ea21c8cddb1a5204bc7028df70e0a379401a840f06ea02541ce8fe3084638021c7c1c900e201841de84b10a560e3c1e883cf09da0fec04a838b00f60e4426d841f07de061220fc3750a122ad21fdc095063601ec1fd43d18962367c6d694732066464c68c438f863636746e78dc11a3a142426f8327229647443db87bf1b923d8c3b6838f149e134c217840b15e6118c6e183d113dd0ef61e781c900e2107c210809500c201ec212842900fa025403d91ed085e0ef21c8cd2107222d540978a6d0ed50ef62b58de31a4e0ef45ae84e1025e007c11644299bf23784692925516b20c9c097801f26a910966ea8dd124b6347c5a984e1003e40142f884cd0efe48a4217812b04591086038809500c2367c6d694731a324174193812f0eca28147b1828f0e0a368427089dd1fca0d642398da70d361cd220fcd9d1b8e15ac03e8dca881f01ec5af439d86ea0e721fdc4b11bba2d4c80e8dd1003e00ac26d81c287df025452786c9085e118c1f7850908a61e8c3d38f631f1e3eac40a83fb06ea04dc4be866b0c5a452a1fdcb53152637421f7cde71bba2d8426d8137003e0fba1cec01f00560e721f7c02b04590fa6540843d0f62135488a8473180602248a343e1807e0a321eec5e90b690f5e41586e487a3272492541e9804e52da0e4c06100e207241e783d103d236aa1e8c3d1023601ec1a28095200a04dc2b58de316ba136c00f802b01c90f466d08d9d012a367c1e8807b16990f4609b84db0056074c072801d17fd0f3e382806083931bcc0e48da4878314244de43bf8822452a155c03f05562a321decb5d004e349a1ddc933059e0ece138828f0b590eae2318fd68753009c1ce43a189aa570a1cfc375073b02549aa8a291ec90e5e4f6926109510e564d38add13790e46690872120b90e3e68e8dc120a6372a1b3c32706cd0e261938a3886e311cc02cc42f00b10dbe0478a3a86cf04bc0168a3886630c9c0978a38830f1ea49a7406180c20cc46cd80fd030d0d8601a94b886bf3d5c7b186a70b4600dc7d3920b06260a3c801899b0bbd0d5e2398996869b0d3468e43538536551a19fc7f31d121772198c331067e01c4030833d01fa0d5c0388345012a061428484b1200a04dc1ba856b06a6378c01b835508e6444457b828f27490d6e231875e86af) (q (ReplayFast.packedGroup 6 0xb5c36284c70fe607bc2b584299dc63c7c2148bac8c2b3a9475c922d1d75184e09a92870c231dac09a859f05ae3c3476e922d1f6e3c2c302c3690bff17bca2545fd83de17ae26386c48bcf10ac77545e38ae6046a055c09301164b4a054c46f076202ac05485e30a7e36922f1c5e7015202ac65a85e306e604cc36683231a6d179e05480ab1c59178e0558e1f015353a405e80a8898304bc9f740a98a7e11bc05580a90982178c2d38c0b194209e416b8df7064a52322f1c46f1ba9130605480ab08de371a257c1312979124626d8fba81575624055443b8906090e14d802f011a49c4213936b01c61b1c03c8277078e1fac12186f7237612bc869431b826e04c469840ab876214fc055419788761e6c39740ab8982124418d80ab192a447c2359161032e369a2ecc1371b3d1306055831b092200dc260927908e63864697930709ba0c8c929814382864942260c0ab06363672248c31b0156124426084f58a7e3682248c53f063602ac64a8da117fe367c09b84910346369c412832509ea36aa248c01d26022d3221fc49124f10ec604f83b0863753a429f843f01560c6a2e9c2450db910fe29f843e8b7f0c8c26e899c887f16fc21f80ab17a2300c04682992a8e121458145bf8a7e10fc01b80ab0b7e008413c8087092e1b543a9909d19460b142e7c56b194916fe010843f006e02ac64c80830dae1e643df94a10a6e10bc6e69103129a49da21fc0ab087e04dc29f85a70912301c64e8021250e1d4c6e18279148910fe21f853f88d64b5221fc5a7091202ac6e84427811a00bc14c86f881ef02347c640ab896253a4055853f026602a42138c7f09ba03da213c53f0266109c1b986cd0646213405485e2884f169c16b80ab0a7e04cc0548e251a5e1c2c5248910815714fc05e80a90b7e02ac05485cf1eba30546568e1b003a0a8c0ec896116ca541c239843f09aa109a2e7c0a90b4e34bc8e084e50b2d1706007958e8b7f02a42df80ab8b9e170409980a9015516fe05485bf005200bc58f9301196116fe05485bf289e1d043a992c30bb2174a2f1c5a705ae34f22ecccad26da13d471245d38b4e32c49b685968ba311cc42c40ab909a02aa2e7ccb1034632da055c0ab0be6173c0d18e548b9f38f44a68e388b83386c0d18e208b7f02140458bd28157169c05585968a7f53a429f45bb9f5a1e5c26d91008b57305400e8b648b530074611459785ae38f229fc0bd0a7d03de23594a1081610bc07b458d929a389229fc58d0152169c7168caf182e04d404582d71c6214fc8d6801d16ce1fcc26389111a61163605485a7091238a22c4c02f163d0ec62d38491076113ee28082c509f515a623984ff1f8512ce09a84c709662b12054c0bd0151156e16b8f3e880711ac3c1909909fe11cc201452d8ad631ba054d4e90151148e3cb8fad0a6d146677984f7858a10b2237c5230bee3fd20cbc51d08b102b60cb84ba815302b401b85a7015211bc16b84f717b22f948e084a317c113de2d380ad006e02a423782d7004213dc379851889ef169c0568037015211bc01082d7089a128c27b446f889a33445eb813300420b5c36a8cdd0e821dac1929375149a091466d87fb164502a622680ad006e02a4237855b0a5a04cc3798c4c8a5b169c16b82992a8e14b22adc56508c204cc24286f3173911be2d382d701520a6422680ad026a551c237852d890a2c2c4268b1688df02b40548299026a00dc36140a9889a02b424280a908de30e45848c3f026610ac5728c4088df12142d382d7004211bc2fb8ea9171e3b34294c133048a14b2237c4850a5102a605684850b4e0b5c2268037026a02a461c8b09188a091451d846e815304d405684850b4e0b5c2268021235a02a42f784c30947169c25140a9826a02a4173842b0ab5159e2b58eca8acb091457d45558aaa52aa294c5a705ce54345c782450a5115862358aa08ab714fc76945598ad62c522aac1ff24e102a60548b950a7f1efc3cc81350a6f40e4297ca49139914b619293408a5330fc1238ec88a3333944258d088a033aa47668ecb064a293227dcea91d9a4db476444f7a89e1d4c27b884b08ea339a27bcceb2586343a1b1c4db06c513d62be82d089d300a4273c09108e902b605684e58b4e122624494ee898715ac5c98cdb08563b42260c5a70a3a43da255c02926f9127e010849688df1d049ba444d810a02440458bd6878b00a459340ad815a0b441e280ad0b4e07140d8878908de19cc2d985e90ad63c7c75c8ee323823c621e2c0ad05a211341e24493893e3b8a1e2c5a7015a07140d884ab07d2027c2f48493078912ae2d38431094711ac250c5e923520b3a24fcf1f1d72213467a444d8b4e02b40e2856b05a23c7c75c91c11dc502b6ac480ad0042007c2428b0c831315c42b78f1a815b1134ac481890159125e13c9270831304d42b78eb718b609e424b809f0311125e2b78eb704f2125c2489098892f15bc75b8135031349c467940b9831202e2226d4e90899117e2b58bac889b5624056844d026a117c23a8029005e2c9c242c46b0bb911d6a27874108cb1d4ca2681ff1f49117e22f8cd288c30a64361445f88d610ac2ee8b8a889b02140458bda888300bc07142d3971647045d740ad85a615cc05684411dbd112601c801a888302b416985710ade3c5478891c11d6902b605682d288633b8478d8cf32946) (ReplayFast.packedGroup 6 0x124e0ec927e843f15ac6c441fb8ad6129a0c5c6530c72275431e40f381e601dc00f8005015207ec0c58b8f17660a64426837317822be43a88f8f1f2603f45df418b83f603cc03b80050152124c0c5847f09e20a641b9821f1fad13c603b80f30042521c61f418b815201dc00280f303f6124c0c584e3109a25349808f1489c74c0475a418b800a062c14c837315f21d447c78f93094f4c042218a4f1e25062e0c58ec889273afc1b986cd064635f20fdc0f300ee007c5ce80f309ee02a403b80f303f63ba400180010c9a197414c84930a0e129c3a087530c9e5212253c47f0f2e1bec7be87e72b22233407794cf094e13c40f68ad709c519760798ea88c9f07f42d641db9d9a3b242b881da8c9b02a4774800308fe177423184510f46190477941fb81e601dc00f8b9d26023b7a0c5c01f03160a8c24081fb119a1bdc3d1821f064107ee9808d7283173c1c9808bb281e701dc0c580f30a16124c53e800108fe3ef40fd864d1ab5124e23f8299092519364a68d5e84c7168c17385f31ad903ce05480770316001407982630c9a21341b986cd064625346c1464d80ee02a4326894d1d89193600f8b8d000a136c100945d0971098e1318643841608142ab42639d82120c4b08d5681e702a407982630b460b5c77742638316136c32182630c8d192e2b58bb68c9315ac6c040f380ee062c0548ea70c923bac000848301e6106c0fe87931ec21822324c4dd0c8f02a46b2464381523a9a249c709269e07f43d18f57290910c62ee80f10fe508063df876d0f6e3d5c00093750402412a0c5c18b086201dc24986159ece03c43c244938ade168c00f8021000a0b9c18185f30926190c17f8615098e1fcc5c5884d175d1856285923509763e8430a46439892521c5cc418b80ee007c01080a9031510c631b843089b315c40d8443180ee007c01080a909b207ec2188f67260211c458944d9803e00840c5c18b1ece4c042388b0e86bf3adc9808b9083f752a43d18f57040a42d20c5cc57290e2e9a055ceb326022e3203bc0a9015600dc03b9363031633ec67281330d9e3e3c0fd8d090be60d7c3228d0486bf342401b81330d9e3e3c8d6879915962b3423e832b1eaa402c4de84f1085e129c28384e32246437c11f86431a0d07ee7db8325149a0da42ff8d06831702a403b9363015600dc1af847f03f604cc0c541fb89b202ac054807706be17cc16494e5085e17cc02f81fb081d136626c813300ee02ac054936306be00dc23f818b83163aa20cacf6304920636217959083170a640ca86f701de062c0c68fd8832b1d343d181951fa9136605580a900ee0d7c9b184d929ca10bc282c2c90bde092226cc0370d8e3d5c3678f8f22f6196c26c850505463bcc1928a4d1e7217bc32344d9a2f6539427880370d8e1bdc8d687eb0f5611fc79d82a3065644f407785cb094e141c26c46478a0a0a8c77983251f6e29341b4944b1e71141620685051e9919162d182e68c830a8c23f8f631eae1f843f391071f3d17263cc87ab13010d7e9b180371dd204cc36786c71f1e3d5c3208f290be615c42b58f2703f63c942e4908106bd190e2b891868c8304cc192936d149a3c94317c2c51e4d01de0558077015218dc3178093006e142c1b186c5098e15ac0f78d128c5f18bc31dcd010c6f15c419e462f99c600dc4258cd48c5b46b43cc87bf0a6d01de05480ab0a5201da2e4c42f0f2208b423984d5035a162c892443b8ad63cb20fdc57124da1fa401b808b0d8e120c1519373134e4e1418984d50bc21724322417b8a6e3bba03bc13524ce1e64936876b0ea61d04045803702f60a6421d80e314aa08fc18981fb00ee18442f490030a9206b2308ceeb24423cb203bc0370c223bac03b8eee83f7167c2f7944b06d2099c13881fb279654942f48eea82f73a9c0bd862b8ad63b0a0bdc17b0bde512c3498ec506d23e548c74529826a142c8d144258906076e15181da80ef136c03b8418809715c402540ab8a5202ac21246218ad63c9a0cac195269d14a605480ab0b3e00bc9b1852915560b5c3108299054a10b2310cea91d9a3b2c099832515d114a601793631d6a0a641528ede815714a405580a90c41189e17a84b28c431884314862108e2521c2058b27098e3f7a310c62719dd187e16b8ec48c271b14263840b08c61b7a294c0ab015204d4045802f289e1dac294861f0c2d18467c492211e6517ae7538ec5245a3b0a294c08b005e513c23886110bd6102a21cc2c518dd02ae30980ab084b33c42f184388157184c05480ab005e188430d842518e23134192813314721b549b982ff0ed618b463744258152178c30d9301087a15cc0f985e10bd210943158ef31e7614a45de462b903e21ca212cee91e5210947924621883e0d32309c0a90156184c3108bdb0c522f72310c135005e513c36b876b0f56188430f862a8c5b17bca25887b06d2313c7db8c768c5700bca27876b026a185a310c02f18ae52a462d894d18be1b1426381ef18ba48b462446138152184c31086270c5315cc21e8a270046187a313c5e30c4715ac67f46218c26107c30ec56b19e9184e05480ab005e184c30e861f8d8a131c3c2461d826a4a1c3b586168c3717cc2be81b08c3315ac77646178b3e4c042b98aab05ae07cc2f4861708563bac797922d1e59185e5cd8bb7245a2ee2309c613026a00bc94387410b3e))) (q (ReplayFast.packedGroup 6 0x186c68042278c6e33da0efc0df0156019405481df260210f42b98227012a069c014811b022d089e5948029048a10845278cfe83bf019419280df015602a403b819319de02540d38023057e2f6c13c856b215233d41b48521234d037e055806501be04dc0978cd303b72a3c64540df80ca02ac06f8cd30c36337206fc0df19a64c0421e8b23149e09142108cda81bf334c98084aa8157019405480770cb602ac06f82eb0aaa023414c883f0c3d06b604c8471032f073488740df81560194054807701be065c09786f31ab1065e05480770326019405580df005e065c0d6808f08fe45ec36384d520ca3b344a681da835b02a47628a7f1d7d065e0178625032e263c8bd87410ed6135483284fa832f065c9b684af1d7d065e19287410e7e4a1c7c78a4d05de0bd43798c6306fe3c9a06fc02f026e06b406f8241011e11fca72898f22f61b1c217874109ae1bdc0cb82a30c6e14147694197805e551c11380ef01d60c7c0ef84ad032d090631b8d82835b04dc26d852301c70c9409b802f0cb61d043b5880126ea089c8258fb70c66090415082fb0d7a0df455e835e8157019403b80ab0152090c0d68a8f26020e4c071812f0c36362a071c0e30c362f021c9c299011a196c192883f1afa0e4c240856b1b0e0b146c441ad848606b431b84978de63c520d6c29927aa1d0439e8f7d1ec2125c2d68fd504e215ac1b481ad0de63c4a24bc6f31e0d090e046802f026e4fbc24b86d50e824f5430b80e304860624980843d0c36445458b41899af2062419e42438902090a30bc02f0daa1dac30b84cd8c6e3c321afd009285d052e2669090815702ac032814b06bd0c7610d8ecd0206356418e8eca86bf023c1af8a8f26022e3c12291231ab10d7e3798eb48297023c03b813702961d043b5835f084e4c0410d842b02062534261442b972a10ac76982c52aa9109e31b8eba86bf04dc017865b064a52b49ba936d245a3edc11382fb04820914150837d157a0d7c80482c515ea50ba1bfc4d321a102ae054807703260194055808300160dfc3798ebe86ff00bc054837f1d66186c762437f86fe1d0439f8fad1f1e412c7db82f506d2174c61e40ab884e02ac097861f8de635f2055c02f0daa1d041bf861f05ae4bcc21580aa8c3f3ca45478f0c884f00bc09b86d50e820dfc055842b25e6187a1bfd375048a02aa175c299011a11fc2aa883f07260c7c1bf82eb1fae3f644b394f686ff00bc1bf842712ce4672071c02f048a038a2f3c1cd013241942a690f08ba743444fb88108b8f075c9f845558532023409b8554895f2b9476042df83de2e4a0c7c1ef1d71037e19180de80cb0194010801f031e2f64a438b24831f02a403b819300ca007c010800300020b7c257818f290e07f45cc847f07a214562b58ba083fb11c47b3418f91620a6401085dd2602118c624818f08fe07f453d44af9896521c5cd42df803e3a9c25786f301322e2475482df0bba354c752846309ba2902257c0211871129e589930118b50f0e10585e4835b469c7ba9076832b0b5c7574065835a02a403b819300ca2b941e1819519ca3aa406ec47f011e17a42b78299270a1d343d180dc832b167c16b856f032a0c0c03c41958ade023c23f8303032a1d343d184a70532037613580dd2155129e23f8eaf09b6092422183ed17120a3c2e943c38b3e0b5c0548077032606b403285e90ade0f0c43d81f2878715bc18194c880cb019467383c319c218dc2578ce520ca135425344af99ce33ac26d84a7879e33421e1c59f155601e62b58ce880cb167c03c840d093a0f0c16b80651de6149c83295a908350196017859f0546129c25785151dee17dc83284d512de222c03245158c821d343d186090c9e09c4231906703fe17842e344a789fe149c89e84a71ded12be754852720ca56a49e743c38b3e0b5c017808f08fe12bc1e182990a2a3bf44d784db0f261b747b081ff04d5145620f856b079e136c78043c39d56086c151839b08fe0aec75784db13c22aa427f95a880f3167c03c83c3151e2aac21643c39dbe149c83295a9299101e62cf82d70786107c03c841b8ad63bea03cc41f0cb6120403c8243026215ac28a43c38b3e3a9455593ce86f715ac66d4079811e120403c8131072506b60548077032606b483284d51d4e338c01785f70cb60a645478edd19c60b24775915b06f6106a0d6c0a919c6179c0548077035a3ba20c5c571031506b6753808d078617a46b2803701be12bc1968473035a3bba1f6c6ad0e850f0e7538299006e1034775915b0cb64e3c16b8eef18220dee3c9900f1ec21f8c24193570c1246ec86985cb078609dc1f6877b06f5037e09884dd01bd191e85395aa8bcf02a467180a91dd202a42f38eeb058a18622f3c0a90c8e04c476e8ea70b7a023498085e681e303c43ec466588fa4e32331c47d1379098e1318d688cc31b5c2e4465f8dae1eac9c6465d89aa2892328cb9908623b7a327c4810641193623e839480ef1bcc03b4421864a10849ba45e78bce2e6a0d3c6c71eae0c940d393748c7b0a647f444938266124a278cd5721be3b0a253c6410f4503ce6b486511df901de03b8021003e03cc2538bdf290e2caa253c0f300ee007c27884a709ee2c8a283c4db04021fd227bc20b041a3e8a278c0f300ee007c59284a781e602a42ee87f308c6131c54a8443149e188a078c0f114f1) (q (ReplayFast.packedGroup 6 0x13740724439858a10e20fdcd63026207ea21cca4f07a210bc23e87131ad110de054856b083e3bb2215cea71d4a354c2158eab08fa15ac92881131d5910ae16293ce83f707ec01482450daa1d04a26842b13920b14771442b9dc2178c77d41fb9732178c5d040b98052025436a87530e82091413c80b903f609b2107c20f04ca54921a9c463059d087604e852103ca06da0fdc2e9044902e613c86d514721cdc361821d041d01de05c80770152064c03286f3003e00840fd8b8f173a15ac5a18bbf1eba0b145de41fb8fe60b2c269852c81731bcc05c41958ad626ac76140b980ee02a40c980b9026610da05cc195006e01dc054819300ca02e40fd80930daa1d043a9835308561464214c03704810d4e214856b0ae2046c76541fb806e3afc77481fb244218ba195c82b211d07ee75f8bb31e4a02441a940b9806e177422482cb08c602048d686d5001a1eac3a9876b0de207ec195844b1f0602e4636856b0871112e76482c5129a14020fdcebf18c63ba413c9264817309e405c826c832b01dc054819300ca0654099834f1dbd0656054819300ca01dc0c881fb063a112c0ca8029175227245de4195893215ac04986d50dae1d4c3d5884b054a49941478271126a065478844999dbe2724779444b9d6a2724764431d8126086c18e802917524d845ce8b8f020647045e0431d8daa1d043a9842b1d523ad40d3831c885751349618245173910a675481a71d9906467838ebf00824c044e4828d03222ecc79283ef18c50d26048808518790c7e09982418daa5122105c56b168d06562b9859f0236156a0c8c02900662d0203bc0a90326019403b81910002000c010801f032a142c120850709ee10c45ca820b0be613747bb80aa84830d3c285801f08622cfc5c583731eba464c12041958322007c01080770152064c03284f70329064603b80a9032606440498349063e15ac43684310766008c014824317590c7e2858093026a0c7c01b91ad06c61eac3328429129a5552214c6370ad63d1218fc065063e108604986c523d2513c26384d50e821dac3f994d7084e18949168428869302a40c98191012601dc09a80650bde0b141a4886d08620ecc0118029051a108412184d9175d10861b9832523821f7413c84a6876704d442b43498152064c0c88349006e17f21a4c0a9032606442fe831f804600a42188b8b048715cc121419180ee02a40c9831f10da06446ab431f80ca02a418f856f06062724413431f81520d2421083b30ae64c0418f84e90c951086054862b069302a41a485e307673c248e084cc86930194054834f1d65063e263818e863f2ed408d80290c210a8e2f7944b2a524f2a0bdc76b0ced01de25880a90326019403b817b0042007c151834f0ca210c41be8b3c82f702a40c98077012204d41a48037235a1eac0bd850b0cca0d8c18f83938c6e3bf20bdc135012246b43df8799006e139c775894d02f50d2603b80a900ca064c1c983490ade0c0c31494c88693142c048813507660ed401484e9137a3b842398348876b0d3c5cc43b3a60217741658ee108c63124919837f84f20dfa1c9cedd260210f45cd849909d23baa1bfcf7f21390df626e8f9c86bf10c422f431f8a16024409a944f137a1b7c3a9847308c60bae88883b31265090e21e8a2680ef019403b8021003e090a151cc4b05962e6a121cc3905962e22105cb3b05962fb20cacc3d05962e3203bc0a90326019403b8ea681bf010400d40778a16024c6a980331fc252dc03b87ab032a01042d18ea50cca3aaa055c645172101de2858093026a01dc752803706c6167c0ca4077a6021ec45c48473005226f2032c0a900ee064c09c80a900ee064c03280ab01be090c0e68099041611c4887420b800600143f984d30a4220441b4820b0ad6336c9af8c8e8487037c055801f00422bfc3f984d30ad62f8a100c3d11d95038ea298ec281bf02ac03280a900ee037c0718643029700840a5801f290e1bcc5c7414b8de630fa071c6430296038ca43801f000a000c5ca894d01fa130a071c0050402136c07185368297052c23f8243004218dc622424389b63044071c79701c5052e0108c3c81bf02ac00f802100ca02a403b819302960a8c06f82eb05f62a3c588824317810bee3798ba885d70084980948705410a8e055801f05462e2c5478b8e85471bcc27142a18de631620a5c0ab0c86052a120cbaf129a2eaa0a5c0ab003e00840028003015201dc0c9814b04822e2c584842b048713ac290876284834c04213414b80ca02ac00f8021000a02a403b81930402052c5c58785098e12e425d945b09aa13fc3b18b00829700143f99301098e516c6aa40df85320c941059482815702ac03280df026e15ac379841f1a0d037e06f80ab00ca02a403b81930482052c150856b006e02543638241048615c44a6827b14fe3412150ccfb0a4e3ee4311414b8ad6335c0a58cda848302a412082a10ad618dc121c037012a1b543a081a70486344c2ee82c508c60cac68742a18c7600dc26d862d010e074c5ee424181523354120863719b9090601b832509b6069c0ed824504062c8c113d45d10cd076e7d383b50e82112c3de40df8156019406f8137025e076c3798cf083bf00a40d340df81be02ac0ef82272602090404a82a10052186c59842a1a6021b543a0861b04872cc4122944d1a1e0b14aab42418152) (ReplayFast.packedGroup 6 0x7432546519c3a1904723464b81160ddc1c646438266190a320c12f06ea0234320464386e603da320c02d29a918ee097802d0c5f0dd407b462d998a012c659461f9a6a012c6a34617853209a22fec325000a00042fe948c8c231f742fec271250917ae7be85328bc7178c00f802115fd178e58f801d17a516e659c801d17d515f65bc801d1851156e5c3801d186d15565a7801d180114de9b295b2840b00140008325040a083438793748a4f309400e8b748a330764283c3770a1e0eba282c7410ea64c2a280c57d292513ee2f481f289f352b4820937489e3448c11f821705ea4b92274d0570881139e183821689c755ec0c942838506550a26cc56b1e01135e044808f012a2f5a266d5a30431130e1938730896f143c4dd83770f4e3e3c40a921c895f1dac3a98375141912b61ba80e0894f17a42ce89330b660a1c34c44918046563a23ac473137502ee3e3803d0176006a08cc0250231119600f84e88493293c12440f9826e03e2225c09928010d8609883608873010c3e541038e0a040a0f9c57303e510de09c924881f704cc07d439181260e42214c46b0b71108609c8728809707e402543cf811e3db20f6c1ed0e010f0e04794d2876704cca2442a581220a92003c0931ef626f43d3871b1f1e001a1cdc5f103d50e4e2b58ed886fb14cc2318f6686bf1204a1943518ad6365a196c47303950c761bc94ba8613010c14b42e9812604d432f42d3929a38c2150d4bf04d9089e5b6801d1839080e2389115081610bc263849083c34b143fa41db94de131c9284195861201ba0a5c50b01260dcc9f0880914ae0eba089c01f0c2502ae09893a880ef0274224405f8f2e3df4131404b822601dc054804b0156017c0a5804a80bf012c08980770152017c055c4f70311017e025805f0226065403b80a90312007c01b84310155012e02f8113032a01dc054804b031200dc0958093235a1e643d58263085204ac36a876b0276112a025c05f006e044c0ca80770256076c04a842b034e01942b5804b058a25346ca404b9b1e012c6c841db806e04ac15081e1064613740ed82450406089c05541e183c24ab2150c0370256069c21593bf1abd078601b861280bf01dc054805f0311019636386d51eae119202fc0770276019403b819502260784065805f0042007c150948705f5017e0328077032a044c0f080cb1d6a04ac2b58f13058a3c4418e91c100be3c520f0c1e1003e10c417441e181960b4c16281e100520d7a0f0c09303c10b4e0658613005215ac2188bad17560b4c2b8937883c30ecc2104113822601dc0f0813b085907860f080a900ee065408992b1065a064c09e928e865b0b14019813b01263bcc13dc47d07a1078603b81e1022601dc06589ab1dbd098e23e91972105044e0ca80770152044c131827b279e0df40c4427b82260e6a131c11300ee078606594c88227065403b811303c2098c26e827b079e0b141c9427b83c201dc0ca811304c6137401b82c504f6142c0498f771d5509ee96d807684c7354c9598d6d04c6142c2b8835083f715c413d41e1822601dc258819503c2032c0fd801f0ca24b3a0fdc19500ee02a40c480cb006604ac36f84630816131c25b84d51dca1aa431c411380ee04ac03281fb022607ec03b80cb058a06541968033259e3a94770809305360f0c23a41fb832a01dc0fd84db25663e746a941fb80ee07860658d6282273e043db8112832b107c03b80a9086e07840fd8439032a062421d8f5d0c9110e6572894d1e5107ee0f08437083e01dc05481fb032604f431041fb8196209c01b81951f12212c3b28f57040a4dd20cac1951d7d078621b841f00ee02a40f081890196133401b862b03f610ec4a684f883f7024427b847483c310dc20f8077015206240658625104e00dc5258f890bd5044e08989cc831304e40c9405f8886017a03bc0772af606220c8c29b08fa1b720c7c4730db906260328077013a02a422481fb069e006c011818f0312064404a81e1048a007c891820f0ad6107c6c4420f803e091409b820e83c3027400d8023089207842b5841f177d078604a81e1064610ac102820d0e4510ae26e8427826e03920f0c56b083e2d1a0c8c09d0036008c2248191048a007c0f08d7d2246021c63182df839a08720f0c245026e15ac16f832309ba3e9c028873f0f6e078491842df883e36020c8cbb30ad60b7a0c4c34f089206240c882fb1ae60254122801f2245062600d8023069e112409b8225012a0ba4122801f0daa1d049ba944d22460622174c34f0ad6107c5d642258ad6107c785418f831e08945c78ebf1ab2091409783231f4e1d0439f87971f1e112c86f847d1d96514c20b4225826e08940558245003e0ba419184dd03b6448a174c56b083e3572055c1370ad602aa112c137171a355c122832309ba01444bb8765085e293c278418f9d6a35545c58245064604dc11287410e7e3eb47c78427245a063ca2d420faa8e1b5439b87410ea61dac1078fa685bf00dc09b8bb7058a167c5da82d705362ee436184db03a62c3a107c20f04120ba413640ab97260b7c2f784c70b3e02ac16b847d24de2e521dac08917d907ee0fd856b083e3bd20fdc06500ee027422481fb003e22c41da8b3d09ba18dc5d1832d040a525c88a41fb80ca01dc04e801b00460d3c22480a9085610dc04a856b03f610e46b584998262)))) (q (q (ReplayFast.packedGroup 6 0xac1c784dd1a790cae195919c8f9b04dc26d8779071d1f2e2f7949e86ab01ec072809508fa04dc3e5802b0f9a14241aa47cd81ca025423e81db1a7d1f2e5ba90c1166d1e0e3fb87a681cb09bc3c194dd1c8e1e2426d81370056074c60d808701c91e0e3c1878980f62daa3c1ce4906ea1e0c3c447c78fee1d423e1c08718351ef62f787bb8b3e527a3c4ccb312de137469a47838056392409b803f1a6a13740e98c1b010e007401595b50f611d2e01f80d283b713740ed474986e6142c7ec426f8e6a09bc3c48e2f1c9605d43a487371caa537413787891c5e38842d08e4b0f5a05d43a487371caa4784729857f2b12307c72b874b06ea021c00e95b50d9e3d943b587f7051e25f427f831322521e0a3a4c03100561d223a5c07b16dd09be1378e19223e027c8b08cae84df09bc39ac46b20e909be23585a10f1205d41378e1f0e6a1cdc71294dd23c2389c711911f08164ff426383770e951cd601887348e6f136c2358a3e84df1e2413794dd0e6e56243d6846b00f61eec5828c230056478a3ddc0872b1211ac88f809f22c2102c2f18b1f1976131c01584db150909be3c4826f0e6f1cdc88f426fab1201ec137911f013e45845e9474b8a1a3d7c90a426f8f5a1d2c137911f29d2458458f426f810e00ac00e95b50d9e1b5c3a98fab0f3209bc00784028e97021c5ba802b003a1b3c36b8fab0f321d2c20147b18ea609ba0ddc1bb13b11eb609781371a6d09be1ba826f0d9e0a3c7c7950128ed1ea601580e5803a03923d0c02b0f3f00743cdc4db01c919fe26389d88a2f133c09d85250aea01ec7d990970a2e563433f478b88d61b223c4c7890f163844717803708d6447c2ee80a1013e026c5b78da7196e307c00e829905491e2e3c4878b0f1200dc14d846b223e1774050809f0136458465785e3054a32523c6c08717fd1e2e88f809f22c232aa3c4ce191c0e388401b846b0bba2d94235911f080e027c04d93fd085e32b460a8133003a1cb23c0c29b1e991dfe050911e8efb00ac1b1477b885e530a3bcc02b006a2cda3bbc03724f91d662418c10832f028423681968e9f120c8dd474b813e458465e474996de0b9465b4735995a00ac39a4737813e392c70f916119691cd61728b648e6311ac54f45698f0615a484c472f9faa3d64a42472d8906022c847472b88da41d2386c48320350c86386832104be1cac00f80290cbe023c044958f00823d9c2388be48cbf04dc36b87bf0f563d9c3c28463098e197a395c0cb26021cac047808916620b8458b472b80964c045e78729826e3a6a386c3210096097c09b870d0e52091401493750e823eb4ac780410f0a131c11480c119251ca612f83210e1a4c0439480892b1e01047b3847115fd1ca612f8321009604dc98081a7004600cc53987b109aa11cc8a38b4a8e473ff4229470d826e023c01781a686430c849808705170a007c12f958f026e008c0208f670f0a333423184c7011e1b5c3df87ab0cbf27a432f845086431c34ac780230086010400f825f0f0a131c7b38463087a04dc190856b149e332a190c08f0dae2a143d584d5064211cc7f6471584f23ec2388c4d31ffa2652386c25f2602563c0218b39087a1e1452784c70e1a0f9a37ac4d30dd50d4e01282790d8628541478352873b0a7c01286c286fb204460e4205804a263a0d3c205034d097e3ab837d0612097a05bc6f5016d097e3ab837d1a6e1d5c1be930116da387c04a825f183a0074388802906460e749aa8e4b1ca227244a68cb50da6393a388c75706fa1c1470746cd851e0c4c86e425f86fa1d5c12f8309825e34da12fc75706fa0c24707825f1a6e0c8c70f813905c232d452d86cd1ca20da4290881086130c2412f437d8eae0df4097856b087a293c6c4437d8e22025438293010eae07f438a837d003e0914014856b01721b1c6378f5702064dd463847158eae15ac0fa8e9286fb1d5c5bf837d1686296c1a78b2a8e2740b41fe844a8e231d5c388812f1ab11c463ab87051cc64c045c781fd187e022400f8029048a15ac3638ecb1eae4dd40818ecc8c7b025489e8481053e4fcc9ab45c78112009407485c71379097e222875703261c1412f8e0f1c3e1c443ab834f1a6e18f465a47118eae1f7c69b437d96fe012c5e1425f8eae111498081930e0a097c04981330e22007c2b583b31efa1b540148e930ae60df408d8e968e234c043ab8b7f00962f0c1be870f9efa0eca12fc0930266398c5c7856b009600a400f8ecb1d9e1b5c367850f06ee20647c786691f6e1b8c343825f1d991c2e047808917b11b4e01786d327a91c0e09b832709be00b436781011509088614d813704411c06380936c84430c9482682208e0340643274617805e185a37fc3750c211a8e19186a28bfb00bc9ea85fd0da50cb6409832d269d1bf6047808917bd1be60179341208228e2308c3230066184232ec64f005e3df428244b78cba12da1f8d33b07e23522283c0930a0d1bbe14d86aa8dc704cc57846dd8d163b1404a808918891b6e04a8089184d1afea848e608d7b04ec00d46bb86ea0dcc69546ab812a0dd44438f5b1409152e2a595768d53025404880708d4704bc019928504e21792350c09525c201c234bc69d22691a3634c85b48d1702540438c688d131a741ac468381060234601467f918a060233dc083011a309a336c01d09e1197e23994d88c97) (q (ReplayFast.packedGroup 6 0x170c147912b1576163cadc4715810e1c52428c56b1e69213e0448c40865b02541ba897d0ed61d9c7be8f6106591c3e38794cc909b024c7be8fad289e4a744dd484b809e389c70c91530626486c6974847982e211c5f442538156094c69848499c66392469f884789ba286a422c47d0f19210e01080aa90831674535441187663df47d6938d0fea13dc208944e907f00ac120477d916a3bbc3be8b9a907b38ac7248e4709b648620f8ceab03e23aba373cd571abe35840f88d5a84a714244be839f0dce1dac208825290773bfc6b7847d135920e626392149067021c4d8482f89c24eec57942ab8aea0aaa416c02b0d85208e01a84dd20511f0e04a87c2901f268c4c690aa883b53b420e4589901e1622410c3790ed1207e0138612903b177416b84630e0238f240dc02900662cda342c3690d09203e01280291955201e12f8e4081cb009407241a58a1215cc21e81a529ad20162368f66883b107453947ff811252723fcc5632a191af601f86bc8fcb04dc3f247cd81261f3225bc47d096d1fc600e8c1a8fdb022400e89bc81cb020c07247e7810656d2174c47d05d11f96286837721991f8e54b87e1898e4312213c4db084d1f7e655808318251f5619384e106b227742e28a048f9b142c7bb47b186ee4d723c6c69d0a1e1f523bcc6d50f611b7e046808717a517660188483134d174e048878c858f168416343bda1ae28bc4084309826a1762137c31b061238b20a1c3750d11013e0a1813b0286074402741b1807e006a027c04f16de050c710826f081a38bc69c812f0ba6064c1b981b11c220c8c179876514fe50d402841b183260dcc72181b1003a307c1f08cb708fe124c0ec8e551fe617d41de41b183260dcc015812f1c8602548e7876b20ba39542fa857f036216fc65b41b1807e0e7c0d88e568ba7013c69c8e2f16de050c710826f1c861b7c70885d3064604bc01580950d8e4d54028906b1cad1b7e02781431c5e34e40978b6f005638841378e43082632dc2df85d3803a1de460f45bf88fe0caa0a1c04f04de390c7108e4b028638bc69c803509ba16fc6d38a69144516fe0c193028a9b142c53e42a18a1604d40158095003a55c4ada86df0e361d4c15043d789ba04c428483d729d5050e0278e4b1c5e09bc7218e21028615342188da68a9b04dc03b8cb708fe153415f8d390076384414c85be8a9b00c423f8095183e01ec2ee8e1108c60a648ce837d2b2e29ea0a1c04f1c9638841378e4316de00ac0a18da706e6142c1528c1f1a7213748c88a251c2211fc1f08cb6854b00743094143809e2dbc0158e4b026e38841378e43012a34e426e81431c220c8c02887650f6e4f9c17982ef003a0da417a85d3183d050e7258d3909ba2dbc04a82a512f2395c0a194dd1ca9050e26e802b064e050c38342a588fe1d2c65b404f809e0a9470c44498126014a152c26f0a9a1aa422482a5009e38ac03d8e09006e014a2a6c26f08920a9418a804f1c5632bc04a803100a515062a0854d036d0a9615280950892013c3bb8b6688930a9402787cd1c5a01ec224463d9ec21e9431e4449812a382401b84488f9b013c3e68e2c8fb7095c3a947d586f2061a2d4c5a916e51f36152804f0f991f4e09881108fa3136c1c747cd812a2d9c01584499a620c6c08842a5809e09bc715404f84de013c15287cd0276387469787d10102023c2248cac8fa300d402942638dae1e643d582628f9b0a94137804f16ca38743bb8089182a024c0c98779899e434488584368eef00ac02942a5809e0a9404a877900f61ddc0294779812a1de40294789806200dc6554781806200ac58f44e38bee1eea029c4cf0816014c20442a5809e09bc1528e0d1a6a19e47ae84e31c910d56724896b1c8d0a9669a835500f600d409784b116d60a94659808d053e226407281932546306c04c82bf0847108c26790d1086e0d7492142a5896200fc1524413807e043a1aac48319661e2401f8d3509620a9608780710d520a9460d929505190a961b98035025e0074ada82a50ed60a3c82e8e4729ba15fc724819baa0208f2072c01d13bd013e13780e5009e39047078e1f08fa0a6c69b83230f0226fc3a0842f1efa207c855404f81ca09bc0278e1d1c0e34bc01b847d026e13740888323247e47940408089224e13fc6ce8c1503ae4c1ca0b414181123052027c13701ca013c23e80950eee0444696841305360502027c04f01ca09bc7068d3509ba0c8c7ae9205032632cc0b7c09d0072066a027c13701ca013c23e809512560444696829b0f9a05069a88d3d0c6e34fa088c4dd071d013e09b826f225a38345b5829b1a6a0c8c26e816f0f0204440e98741009e306c04386d481cb039470f81411c4e5374712807b09b609bc70e8b650f9a00ac04481d3182905061378e1d218234ba072c07b04de03945b6814106120d521bed00f0dee1e4c3d1898086ab5374727802b1c82025423e8d3713ba13841b483731eee269c0c984ff003a0df2195c095065505060728b6d04de0d5472783090afe39441ba8e411a6e050465a82570ea64d5a0a0ce5106ea00ac720809508fa00fc1cf801d183a034c238828d206614ac1c58193081605047bb8ff302ba282a1aace511c8211f495a8d3681cb03941aa807b0fa1104e04a847d09b629bc26389cd0f6e1ee47b187a5082620ac85547d1a9ba025409b87cd16e6) (ReplayFast.packedGroup 6 0x464c536815d1e1a2e9c505857f00ea498a243c07b173111dea928faf0ed6131c7be8722878f070496640e383b6094c09680af078e0b6c0718ea7065f0cbc75540e38a1a04ac071809307ae356c373857f096e15ac2f68d5c81c7355c372856b01c50f1e0ed812d04a602bc16d850d01220f1c23b848707ae35a45f794cd0f4e1eac38d86d908e2160223bc50d1dd6359426e923f138e144c7b085c521c50f1e048841107663eb44e784db09ba360c2b580fd1b010b6e0968189015d07b623891150ef6102a0edc12d04a602bc0958015007e03540ed8f1d1dce3af457e8f0f012a06249cf83730766052c38e8f7d1f5a067c0ce938d1ea212ec1e3853908ee05a427781ec83b704b405782db1d8e3b5423e932f0126076c6b042db825a094c057818901220b6c2c78ef10cca11f47fd458f812210441d9856b0f2e3cd452793ad1b090c0604382a684a704b4057812b0b1e15ec8a983130ba6094c7148e1b1c6a14241964253815e04b42c791530626174c313884b025a060c286915306260acc0578015007e0c040a5885d1a6238c49538253009256f45b346278af604e403045d3802a00fc7198e491c4e052c982458f825a02bc00a803f009e38e409c8e291c7e386c69981931c6a4e7402b814b1042131c71e840b0afe118c50d81690e3d1606095801506f202443ce920f033906864ec81a10f3910e69ad83b2879704e405743c9806a0e22096c175015f1d2c05783c905c20f2c21c819305ee4c042a5858f06f2160412f8c4d173a359c419812d14da1d4a2c7cea904be3afa2c0cee9176604cc1d98a6d1af9152e795825f1df110e605783cb100e0f221e5d14d07931d2c057875b03260f241a483e1000f0f2c17b84391d523ad461f8ec91d7e0ddc099802108fa143c0038d5888730de421c8edf1e0e31649ce94b504f21c4478944398872318c626870f18d910e61bc88330ea63df41f581332b6a0e5c1f143eb9de6533477443e3976653345de43cb9e2e3b3c6398ef9004209e49398d8c87931d2c057875b0326215c72090330af6454c1898e511c3e0de40498e2d02660bcc3b587671efa3d84409847503950ebe04881331fa249921a4c2b302910b6e77f84111e610aa61ba8832854f00d424c42778ad63c82057c0af02cf00fcac740af87c61d2c16d875b0a56035410d838b07c2059c2de82b30af6454c030831305ee02bc13b8ea51d4e30e401080ab1aa509de286813506ee0bcc90c83af154e1dac1e582a90e3a3eb43b0819d13b21b8429c84ef0ad6132a057c75b0af6018417b850d22a60c4c15985bd07160de455380af04ee0a9c6248279132a118c2b586c91dc50a9e24383d717dd09de17b854a815f0de4286813501aa086c1d983af0fba02bc38e8fad079609dc139819d13b20a9c29c872682cf1d2c16d875b07c20f8c21c819305ee059c7558ea51d4e0cbe8608d5285ef024c1a4416786ee143409a85810b1e0bdc61d80211aaa496408f871d02ce513a08fc76b1f260bcc08f8eb885ef15fc312813505ee310425b856b0bda310a17bc3770a1a04d406a821b00422134055876b102e5494179866b0cd20bdc1e4832f0eea1dcc39983eb0ce225fc81d458f8ad603f4761458186ee14342c0858f1d6e3aec3b48d548b1f163c010801f08622c222c7c377109a1daca9282f50b1e3b4c218842700562e422c7c3770a1a04d423e94cd13e22a5c3d3871b096516067598ec10fca3b1221cd2d1032614341bc84390a9616046248279106626543a984631f5a19fc2054581890e313c8608bee8a97143476e8c4b00420d846b2448786f20084419884d0ea510e696883b30e3a3df47d689cf13b2131c21c8ffd0a6510e609a850d06f2067c21c84dd02d202bc62b4439826a2fcc313871487c71d2c16d875b07c20f8c75e8dcf1d8e311c01080ab1ac10f8e3a582db0eb60f849ca83e30af6454c030831308723b9c7788c55108635ba21cc13506e60bcc3b38f6106e620cc635841118c10f8e0c9939507c63b9c7788c55004220ea1f1c135272a0dcc1d98f7d08721c5417a83971f5a1c7409a83e31ea212cc25d443998f231ac3328c6087c704d4285939f18d656d45dd4309810e3f4441942db8e960c2417082db0a5640cc2c08061260200fc1c583e3182a38745b292d9003a228469743e387c61604030803f0ba61a24a3984870d1216042a58ab70d3a10e4718858f1c5d1a76723869d1c851a2671984391c910c261f0874b109200fc344857f107a454c39d831320660184129884b1c35094e2bf8061061251cc2e9830110b6094c423801d108211cc4048a2509ba34c2420c84109ba34c41cb8b36860338d471583011a6920f63a588490612013c3908e291b4238e470d88f90a1a1d6c71a8057098e102c23185330f4e1e9438d924523411a263a588490d1238647128e1b1b3a136c027928124311a263a58849061200fca39875b20661a242bd915300c20c4c41e885b10ba38c4a1c8a1a90bb450c26d84731081216e1968e28908315ec420483d907a38d2344c04f1c521a2471c4849807e38fc6d6804f0af61d6c4248e2690b304c45364807900e38b242bc04f1c6d2156284902a90a70acc2bd85c28d1316f40278e3f1c7a34cc51586888f1b0e141d280da8b8700fc11e8a3507b6027401f80ff28f208e22c7c50f06f21a743c6938908e6))) (q (q (ReplayFast.packedGroup 6 0x15ac00394e90eae50fc7968f351e163ccc6c084e102863b0a0c4c04f1c6905c602780138af6004a0b4c0910da9059e04e813901bd047e010801f161d001e0b38006823b008400f8b0c81c704d409b8dd0815f008400f8b10800f047400380af1c5a047c216400782d20474057885701c6001c2b593c71e25038e071811f0acd038ea74811f02e202442b58f271e7213dc071805e82e315ac44f411fa78e001a08ec007023e04720b4c007023f25342bd82b3007e28d42f49036823b047408f80af000e05a42b593c71dc505a608e811f015e001c0ba94dd0ad606240b48171278e3bea0b8c59f0f96094a0b4d3c71dd904760578007023a04b4a7481690ad64f1c75c4169800e53742cf865b0ad606240a580930a1605a4153923f09ba00d4010847d03a631020b4cd5b2792357a0a5d333293d04b60278e1a823b02bc003814b02d204742b5812d07663df47d68171278e3c2a0b8c12b2466142c4ff412d8ad6064c11593aa823b05a4057814b000e06242b5859f01220ecc096811d03b505a60ba80ae829704ac00a803f009e4b1c699809106e653a471a850b0296464c1898e3d0afe286c11e8169051e1b42057c0af02e206c471680070af60c0c21641b182e202bc0d88e1f0af6001c1818566836306c40b881e1000d06c60d88171015e1d6c100809522a60c4c2bd800707c20c0c139819302660dcc3ee82790a5908062bd8007060618820d8c171000e0acc057875b040239048a9831305660f841398c1d032604cc1b990a905e609c43b58f7d126905c6057885702e2001c3de842c82e302bc0b88857000e1ef41a64171815e05c442b81b10acd05c63ad80af10ae05c404a81b10e96064c2b583b309ee473c6c4417183621882057c75b000e02bc112825504c60784a64826304e6064c8a98313056618642b58f010e861a6c0b8427387c201dc42942638af60c0c0034255844a02bc3ad80071c5238ac8a9831305660f844a68e310e8601ec34d885302e2064a112c0af023e08940d894c8844b1d6c057811f044a06c400394dd0e96064c20d825388fa450c26c4225815e047c3ad861903631ef4003411f809e38a2057c00729ba001c3ad81b10326047c057822504a61ef441842538a1604dc1d98f7d1f5a27fc91942258a16386c71e8373033f464c699411f800e1d6c05782251c6902be3ad8007015e067c3a594dd023d07861598200823f001c0c9811f22a6287c0f0812d0566454c18987430d3605c4aaa411f800e064c096859f0cb61ef41f0949f00f6047a05fcbc5017e363a08fc56b026e3b5c5c993351886136c015811e836302740d8422b8d2617bc2cf803f0aea0aac115823b04aa28cc7e2422b8d2617bca118a3328f908062f4956283c3167c2ff869309920f720cfc19f29ba001a0cfc0af0eb6067c003859f0cb6527c2b59332833f1d6c057819f03261aa41d9811d0ad6001c2cf81db80f61f2c5db419f815e1d6c09b80070b3e0f8403b8575033d005e0438016833f15ac0e285c3176e319c147882c82e3136c0f08632825b024c208411f81120e3a08ec01f0056513a05fc01f06c102be3ad804f22a60c4c01f857b05662a6c00385a305561d0c88885e909521a9c357847307fe1a542da828b0b860a8c0c980bf10122d9471280af1c4502fe5b58e471c8a02be015860280eb15ac7008de316ba00ac39b405f8256098a003c0af019601d405783cb29d2064c05f8349025600540038ea91df23b7c1f586a1117e0de43d387ab0e361b640ce879d106607041388c4d08e20342003c00700be3ad47648ebf1ab2024c23e80350ad6080202fc12b002a00fc354837300be0ecc38e8f7d023a35cc783939d14da26ec0cf8ba908e627e208ec3b31efa1c741b9811d1e4a361c287853314da067423183c707c504761d98f7d299a15ac37a8f2680bf3c5c7958d8d1e7a00d402f83b2817f01d4057812b1ca2215c7168e1f1c82454c189897d0a0e1dac0eb8f7d08ea02fa071c07b24a901d603a80cb015d01d609680af0256038c8a98313023a01d47598ea51d7a142496580931592141c17981d70ed602fc7be899e80eb04b408e80e322a60c4c12980af002a00fc0c481830a560e2c03a814b087101d69cf8f0f00ea3b7208ec0e304a604b4057811d0312047c753807b1712007c0158612823f02bc0c49153062604ac08f850d24320ddc26e82f30ed63df47d684bb098e102c23185331aad047e0c1915306260acc057812b002a00fc763850b1ac2137405588230456008400f81d72ada27cc437411d81c6454c18982b304a604b4057812b0c4e02440b888bf03b6047408f807b167a496c089411d9aca0d84010801f189604745cd41db9de235bc0ae807b174905c68a983130b7a04ac06a821b06e60bcc3b38f61102605c428692190f3a438c33584db04e60f320b8c12b22a60c4c1b982f30eca3d8c823876b1f5a05c400a803f0296361208fc4dd12f2047c4114171a2a60c4c09584dd006a05c48b681d7098e02fc20484732209047e0eb889281c7094c09680af0256076c07182db1d663a9428492cb01260ddc23b82ff1aaa3ae48c984d31d76102c08f84630bd50b6e07181db025a094c05782db03064e7c295838b00ea3b7421ccd63090e057600f881e80eb0de4048812b08720ecc263871d1efa3eb4204840b033e273c23185331ae2) (ReplayFast.packedGroup 6 0x16c0e6871280b7386c1ba812f011a3d9414e8ae30d9e3e3c4be831715c20a4c83c82f10732281c3e7883505ea1b2c7b0800d0de21b1c3748641256e20643df863b1832043402d817302be056c0aa815101d2131c0e084731ffe12e405a81cb0cce14ec2238510841b07640c1870502322da4106801d18324b1c15f420d81ae04643828e291c7e32c45b48a991c36066c0978d3283b3046406b87051c7e38a470d8b69153232c46d081d91a660c7400e8c190796083495f431d9c5204cc71f83750c5e0c7496481b11c6a13fcab741d982321c147148da10266035c71f8e1b16d22a64658819b003a30640ec83cb8dda38da0ecc1190e0a38a46d080d71c7e386c1ba8cb1096214340eb8e3501c206c42bd81d91a65075e0ba805483370dd4046862f1eca1b3c0d8828f1f1e15ec0cd40e789fe009400686f10d8e1bdc08680e501ce111c0eb80b5038206e2102c1b707aa1e3208cc705023208142b5807d1dc5081638281191dbe2a0c38281191dbe3a941028edd02321c1406b8ee719c2121c284808d003e009489982e38f7e1eac1e342058e0a046406b807b17323384752808d14761d4c0128ee72b1231241ce827903b63b843ce8a150e42169496784630e2e0b8a08cc705023208141e1c56b00fa33d2102c07b0e0a046467880d719f22c9c6698375078633bc2848095040a04e41f083cb17b50f8613c89950ad6118c3648cf4840b33c40c9820519dd0f0e3828119055715ac3c58cf4832b134c52790d1032a10da102c15d190d046603d820502321c1406b83e105550dbe2b58d76855715ac25883c3011e0aac1f483eb06ea0dbc104c7530ed608221f5c07d1d710fa603e8f2084130bc4104826c87c70a5c04c842287c304bc2b5807d1aed08163828225040902de1548279016d0f2e0e691a11ec21e9413683cb1f05076606b852b03260e2c0ec43cb88c6488a0ecc08f0a320764189889514c50f1e06089fd08a5081603d87050232035c1e183c70ad608145d48eb51e2600941ba86f503b63162102c56b0a120d2400f80250a12023c10286d70d8e26f48d887530f7e1eac37484790182114c277853509961f143e084670f5e10d4234810d0552017457685da869315ac5c58bad06ea1b2437a8463069208244ca406f8a12023c38e8f7d1f5a1ec422980c10326118c26390d1086e10141ae806e878f035c3828ebd176215ac79086c90dea118ca608c6087873c3c5d38eb3003e0094046839586ea0d4e36a90790ed6511a1a4cb8b161a0dd438a430987fa19ba08cd5890e0a0c2403d83490e0a0d4c1ba811903b615ac012878b1759046608e8b0d004a04643178c5d18b62fc417e864118bd0d4e382856b0f163ae21a4c07b0e0a035c630808300422ec4012810d147600343a986f11d7a09e430480b31e3a070441986c306d21c8414780a10e86154c0ba81b4861304bc09982250a4a3482155cba900fa2eb20ddc08b0375095604a9366847b17a48d44201804a020c1a440d78402035c3828e288403035c3828575023653220cfc4bb09fe116206bc0d7047a1c141008255027638dc0cf92c684ab1c1406b82550e0a035c100823d033e3684658808d29ba38f403d8b69035a306400e87031a65067e71a83730a1653740cf8e3c81af1ef438280d70c39083626386ea81af1ef403d82ab047a080438280d7041a0a8e0d68192841b02340998373072e0dcc099808d09c63c4c1848ba881af1ef403d82ab035a0804382823d104e0aac0c983730a16038415185a3026e023432285e908e240dc20585b70b660b3c26393e90ce648e491a903b12ea083406b83c285470a8c5d54309804a3f8a155c2ab0e0a1ef4271834c85571ef415543038af60c0a155c1370e0a08042b58c5d00f62eb41ce83531e3108f638282ab047a32c2155c2010e0a0aac05e807b16d213d460c801d004a190c2518e3885574f9403d85a706120aac3828201072a11ac23792d51bc10e56151846f17510aae9f282aa86930434a4742ab84021c1415585a7061345ac25142db94761d4a155c07b026e169c8b5845f05460fa41ce853f180d0a8e012801f0c86488478c4275821a0094046826b01ce09d4a204273802a46fa131c4df0985080610087051c3509562718e3684a71fc45b5414b8cb6167c0a5423da7ca1872115d2dd19e108063828200844b04bc09b8d72840315ac20f8eb883c300b40138b2683b700841844189800e29fc0584141812a0502058c00709c602c20a1c47d003e00ac1ca40b1800e04ec05880070eae050c71487570ad650fc7714143869206240a18007009e02c42b581e1040201ec0ed4201888a064c049877683c350fc77d41dba87e2e82058c00702760d240ed800703c202c43ab856b287e3ae2058c14303c2076c22280070ad6104c0c9875707c250fc78f8f191e4202c462e41e183c2050c0ed8445000e15ac100847d0312064ca1f8ed913723b5a100d43f1da107860a1809503b61114003856b0312064c09983b306e613dc1cb86d51efa00aca1f8bc5299a2f320edc00702760d240a18445000e1d5c01f804f036238f471f8e1b051a30640588189032502c604a837502661a5c287881710321c747be86d9033a14cc05892648363013c71c4189813a1af40034143800e138c003813b000e53a40a18e2b0ad601f477641438692001c3ab94e90312)) (q (ReplayFast.packedGroup 6 0x1bc03e806f00b6046405b847f011a072208bc0fd1e8502de08c806f001a045c0d681370efe2ecc79586c90dea118c05b8c62835b107c037418589fe0d8208bc05b02320234018806f001a045c1a983750f7a1dfc7954117806244cc40187bf0f3202340b9835306ea1ef40d682cd030a045c79b41ad9e6206160508402823304640adc12f026e356208cc05b00de081c00681190efe3afa08cc05b006201bc006815b059a1dfc5c68ec5023230f404195b50d8e20047b1811682b70034037805b0efe3b040ad80fd1d89056e01884db023203bc2ec4143811e0f4208ccebf09b6074a08bc03109b630441b8925c81df020c61e406f80b6018c03780ef0ad633fc597802b09c6345466d809506ea0d4c0978c8e81df01bc02d896300b601bc031856b09c63cd4761837500ea04bc6c04075811a52c4104406f80c6003402d806f0c4615ac68381ad17c602241538c8e80df01d42b5806e80eb15ac03a805b00c600340d680310b7e0234a5887531e4e2edc6338173055253047968f3501af118c0e540758ad600340d6806f00b6018c03a80311d963b0c76c8c4308fe142413040b5811e11fc1e0407580de53747658ec3030a3b5a037c12f026e3622031c77f001b003403188b10dea0034031801f0a29018e03181930f16018c006900480c7018c006805b016a01d406b8ce300de01f4672406f964a00ac048813500de142c673836319d617b40a14075816a01f402d8031016a018c048800d01ae01d409a8ee908fe0f4203ac09101de22fc8d18ee90efa01d42bf85ed03d63baa077c30301de3bac2948ef281df00c430280f681af1e2c05ac00d00f203bc006805b016a15ac4b18eec816b03bc031800d00b6046493387bf016a22fc8d18ee90f92359205ad26d0ea6499c05a8799038e11c4a6e9115085e056c06b8933059e09c414785ad022e3ba20e3d2670f561e6401881c729ba035c0e584632982312c2948c4c81af035c77941cb8b3e12820e3c0910d8e1bdc14f80f7073a0f3c62540ef8a2e03ba0cad58918a103be006807900c60034077842c82a300c4241829f11a61822077c05b00ea15ac77d85e90b42562423591a9029101d60188091026a1b1c37b92670f32513c3f4875309060a7c0ad937f0c121d3c3ac85cb01de191c3ae4063801a37040068cd1001a016c03a80631d4e01f42948ea8829726b46b24119826a10b208bc08b24ce1e643df81170f5600c4777847f0a161b144fe844e822f00c40e040d79dd626bc77e40b58f561e645cd8b9d135e199406b8ba3173e25345d2407580b60034031807500fa3aa203ac031026a499c2d087bf0f3247840e08eae80c74f3c006c00d003e01d403185e30ad61bd45974075801a007c01081932b122c0a031c00d00b613dc031801f171a081ca1340638f161cd4031801f004201d417f958908d602bc58c8839081501d6ac48b1480c711bc0319589015d018e00f80210002169cac4873722e22c5a006c05b001a018c0c9807519421cc42e74075963a00ac64c81370ad632949f28ca906ea076cac48bd080c7003402d806300ea1aa418f803501d101d60998cd51646492c01586cf1f5615ac66d807500fa335a03accd5254e320a031c0630e62018c006805b00ea4f94059802b016a2cac1d98fad139e136c08c8b308167024418f407599ae2c8c01585a10e6e478466e406380b600341bd8091026620fc08b400d80ea01f402d800d032601d40318193006246cc3d580b30296035c2948ece82973afc76393311aad02ce059814b060614a4764414b8266514c0ad40b38bf6052a03ac05b001a064c03a813324da02cc04583730411050e2bd81ea816704cc01891b30f5615ac059405f80be1932059c08b00623b0c5c980d71db217dc3228ed100be050a03ac05b001a064c031856b1d8614a47654063826649b41d9400d8a2e003402ec00f223d003602d815100c61e2c0e38031081a04dc1a2808d226605cc363800d0f7e01d437486f105fe562423594a1181a102c217810d04f22854263805d016614f4927834b13d1018e3c5806282b700c43964063826649b43b5803100c6159c321922106e63ce4179857b2b125284189823b18de10bc11f820080c704cc93683b3006246cc3df879902661034031819502b60bfc57a8ed103963b5c4a68ed9266235720e5c08b00620d8c608925d139a140c23d8433070d056e099926d0ed600c48d987bf0f321b8c0ad81c18a5e49720cac0310ac21cb20b9c031026e023436386f722661fac3cc8483053e03dc3ac89ad0b964d0c077415f8aba45aa03ac137011a1b3c7c782f106ea0fec2bd85a50ad609f470185f300e9056e2b58ed927da3b5a0a8c03102a2056c5a88b5916b6023409b85a50d8e3d8c2b58b5d149e0b54217925d16bd056e3c5813324da15ac1d98b9282a3120c0a88b5116b202344d68b3482a300c409986430e5a10bc527942680ab09cc02a41198afe0b1a074c02b1635035e23f89ba816b00c40158b3280df024c285866280b701ec08c87051962035c71f8e2916d2386c046837503b2083400780111a6604bc02d801d183207342118197032a38dc71a830900de112c3a989a880b704643828e29041a34cc097801103b2060c06b8e3f1c360dd4658808d16d22a6431d8f650d9e41e40d8828f1f1e09c42bd897d05e20c4c17a8237047e) (ReplayFast.packedGroup 6 0x70a13dc00d00de004c659805b196a32b404a82a6847b01ec006806f04f632d40098cb300b6013c2bd8781195a02540b88cbd047a04bc63f427b80f604dc006806f002632cc02d804f0af61e046568095073e32f44a6879b197509ce1b982a08027004c02d800d009e169403782730076178c24790a084e70034037801300b6013c2d2805500f6178a0e1d18d1975004e02e807b00de003402d8cad002632f43c081c30a4a01bc02d800d009e15ec64a8a53026608f20e1c06f001a004c65e805b009e32b42d2857b043632d43d681c3047a1b7c13982be847b0dd436a8f650ed6240a0e1ccbd06ea013c2de8c9514a646bc28683af14ee109c40c866b05860f32009c07b001a016c02780130f5a01bc65a8cad0f02070c36f827a840b167411e81488397391c69a84e1130a41720cdcfdb09b611cc53540b5806202d2037c07b00dd061e23f87e280df016c006804f00de061c0cd847113a61d7a0cdc19b030e01bc02d800d0396013c18c89631c92194469a41cb92c6094a0cdc51700dd061e037817180b600340b8406f801a066c03781cb030e39441568e1f06ea00347208d37016e016c23f800d032640cc97b4187801a072c163819b00de0014001805b009e16f4151847f040a34fc5698d2f228e14241ba9351269e061c14987a70f563e3c36c82f305e209b41cc87d6840b11fc00184dd0a9a53d44f88193260a13fc04c81cd040a204211bc47f006208da151c00d00b6392469a8e1d06ea1c6415142c7855a066a0e5c19b0396016c00681c31c8211fc0278d37016e25340c984931c9d072e02d80310336070c006804f08e2253420591e3098e391c69e847f24a101be0cd800d03960ab4137805b001a01bc72041cb8396066c02d800d055a04dc01882cf011e11fc1e082c71a7d0b3e69a8e1d011a0a9a163c08f026e13740d78a49249d0ab602d800d01da013a0e5c19b001a016c0e581c31c8209bc037c08f00dd072e02d800d009e066c09b81c3039644544a6842f29ca391a0e5c1370062136c8bd8e1d011a109a0e1c05b001a070c027419b80b600340cd822703960ab412982c7003a3094a7a84dd17d10b1e5ba94f509ba2cda156c05b001a013c23586c90ebd072e0cd805b0062072c02d800d04a611fc0028031009e25342d4823789b61f847e041cb80b600340278737129a16a20cdc00d0336072c11b8b6d183a09bc02d847f001a013c072828f029108de02d847f011e00c4006804f026e1b1c7b189af078230945ba8e5b01ca081e147810a8397016c0cd847f0062003402781cb026e2db460e894d021a387c862837d21a60a3c16784010491072e02d819b08fe003402781cb16da3074072828f07d9072e02d80310336023c36587a50d8e3d8c006847f135e081c85584630396013a103c58d009d066e02d8031001a013c2bd8207033639247208c1b16d604dc04195b50ed638741ba897d1eca0c4c69a828f046e493c11f84c71fde08020cdc00d03360a7604693fe833700343d6805b0062103414e8e511c3e01740cd429d80b6003402787ad006209ee3678fab00c50836205842f098e02b2103c05b0062003402782071c82306c041842704172534723420780b60034251804e83b307bc2638fc0838f30fc6238c43242e300a0e1c09b0373169c28e94f0833f403c31e400d80f60032056c0310dae1e443df80ac8333024c7be8fad289e4a749c6414b8a4206e2037c0310cc1018e235840b098e067a006c00d00c601bc05b85e280df018c006806f016e22c2037c00d00de018c02d896307c6149408f406f80c6007c010800d00b601bc23f856b016e000c00083d1162902de2389115013204e437a81cd052e0c24aa180cc80f3007c0108005000600040578b130fa22c5a037c063003e0004006805b0efe047c5d981d30dea1374105406380c6052c03780b713a601e208dc4710ebd018e03780b719ca052c031805b164a00ac00681c70b3a33b4284856b19d20b542f4811b19d606644f584db19a211cc04a911303860ffc09581cf061a51520e3c30300f1052e006814b027a01bc05b943f00f1052e03780b719ca018c673805b029633b48608c84829702dc037856b0f7a33a2031c06f016e018c67140b780b6052c10380b6829702dc03e80b700de016c20681c70afe0b341638ea71dd2457c046814a838f016c006806f016e00c40e3877f1dd23bbc52786c90dea10bc2318c4b24ba3a9c13c95790f1d071e3bf8b9a835b1e643df81c0823311cc93c915e816f016c08c8963016d046e156814881b717a42ce85b522621a641db80da823301bc216805b016e11fc047806f0ad626b46b540b780de00342b5877f1dd901be037807d023202dc037805b023600ac0d681d9012a08342ce829d026e09ec1a98375038d0a76685837506a604bc645427b826e136c36389a7045a1ce41b8420d812a083409b835306ea34440888c92841b025413d8d0483b3046c01581d9059a337466b8cdf09b614248d881d309ad076666b8cdf19b2430464141c988fa1fb208dcb2b026e15d408d8b330a122c8c04a837504123df47b986c8823301bc03e80b700de003402d81190efe2ca467d802b026e15d408d8d0306ea0d4c12a81d309ba32220e3c2b91a2d046605b806f023204bc09b8c8a8233003402d8cd71646335401580a10aea0b1c2b48cdc816f))))) (q (q (q (ReplayFast.packedGroup 6 0x174705930116c609d400e81fd182509d601e800500ba382c9808b63004a3824703808d0cbd07be01e800500ba382c0f7841d1c1907be02e8005007a382c70b8e07011a3a6c06ec1311a5900f602e80dd007a107c71f8e1b1c5225ac07e8e3c81bb07d401ec05d007a03740548e351c360a64714813703de38e424087491b42167c02e80a91c6a120414c820b1832039440e8b6884170a5c88a8471039a0264066828321ad07be02e803d1c36037471d8e2903de09d41058da084eb0a647f48d328417168c09b80a91c6a0a640478ae115c600bc0c1894d1c7a4f5419287410e7a1cfc50285e50df63d847c785e904920dac1b68271209616dc221860b05f211c45b48adf04ea30620f7c5a3026e02a471a808f0da6165a01ec1ef01ba02a41058e43000a387417f8e2b26020a4c09b8193007a094c30d86d31c8d0a4e0548f5d0c3d082e06e81ef041602a470e80a91836020c4a68e2b2602391c09b82530da5082e06e81ef0152387401e81931c56528c105406f80de2d9a0f7c1fd011e03740178f6708c602dc0f788730c3617840f941efa602307c7178b6f031b007432f40b7887a2534124403d82720afc01e80b682fb142419f40dd81ba023c017818d02fa389c14c843d05264c0488a8e5716ea309424081ef01c90a4e2bc86c10236149c32f8e3282e305c49a741ef826234fa0bec0dd02fa06320ecc1311d3505f618d817c831b01740c68e288377110c124418d81ba017471f85091c76386c0c683750f8d062e28482e2828704d40dd40dd81ba38ac20e81428137026c2368457080e3ecc14a84c713ea116a0a1c0dd00ba38a206ec0dd0286392470e8a5b1a69050e20e805d1c7638fc70d8e39223e0dd4050935705e6368206ec13700ba08f471a8e491c3a4c049a6811b04a50176106800500ba03740cd8e0f1c5a3944018818b1c8211fc0a1418d8532221a0c5c04f05fa393c4b58e1e81bb001406e8e09031611fc14980dd00ba00c40028137031a385426d81d8831b0174149818b009e1a9c09b847f006207bc263818d1f810a4e06e80051c2e38240c5847f011e142422a87a7000a03744b6805d0bf64c6409b8a97098e4bac1ba8e06831703740028e09000a037402e818b1c2a3834018813709b6013c2d28005278a304c3ef879b003a1fec5b1418b809e0bf470640dd80ba03740cd818a831b135431c418b83160a8c0c58e33011e11fc027850908aa1e8c3298f63031a161a0c5c47f026e062c149896d217e0a647134293811e11fc3f18e5a840f023c0c3418b826e17b4047847f009e0b540c382571c4e1d0414c9485031608fc2e691c681bb037402e819b8bde0ab20b2d3b7240d037602e80fd02ca38ac027856f006216947198e191c62066c6cf80a105a603720b2c05d01fa0a4c09b805d0062013c076829d02ca1e6c291874127aa1fec2d541659cb6389452d8d3c81bb013c0768c170106136c018831b1f821ea426387f316cd01760b2804f041a001402e8e0f0152390406e8e1e80bb001402e8e09000a017409b82071c2a0b0c11b8e0c858700c439b4207809e25340b2405d809e059405482071c5611fc047805d0b92253436c82c309b6538c8a189e108c6064c27f83bd1c3101760b280a9040e38ac027894d00ba0b0a103c165009e04dc1038237129a0b0a103c207026e0594054804f129a080c72342c3858e013a103c04f02ca25340548031058611fc86284c724a2081a161c031009e306c72380830492109c2218252840f34f41618d3a82cb013c106800502ca383c70f823d01ba39020b2c207000a0b9c0b28e071c2e384c706837508fe14243c1934e82cb013c08d816485ff02340478e1c82cb013c14e82ff02ca389c06e8e4882cb04dc02781871c3a0dd4397844302c90bfe14e813705fe0c0c7138e49184a2dd414c847f01c90c0e09b8187269a387217fc253030e149a179c50d0f8d0b9e11e804e85870c943014207858600141738207009d0b9e1068e2c840f3824103823d1c55081e719804f0aee11fc047850908aa1e8c2f4820727090b4e23982cf8a3e467a163c0dd1c490b0e027859d041a17e417342a39c6625b4718427b849210043af420d8de61d5c10680051c1638fc1518e1b12d609ea151c7571c5109ee53f8e3c841b0834237827a84fb17d42bb827c84f7013c1068731047b11ac3af420d800a08f453f827b041a0a8a156c645009d0a8e4b1829386aa387213dc9631c1908f60028e091c56386406e804e841b17dc102c2c9009d070e2c283fe82e31e8c37b90d281af113464c405b89023ada02acb91172a1f445c640138a121b92006c46b0b4208342034005801a004c02a805b195e00144b18e2a800b00340098caf1c320234716805b00aa38ac23f80d7000a05c43f18e3282e3016c0068013195e015471580d7000a38b4027823705a5035e23f8e19011a38b44d68d3080bb035ca71405580ba003402d804f0b4a0154027846b040901be00e8c16802701ec037801302e21bb42f1401382e2000c037800d002632cc02d8cb518fe070c1eb8cbc838705c403781c30076178c0068cb50002016ca6e847123c632ea0e1c00d00de32d403d817100de00340098cb300b6013c2bd85e3052e32b40c98a1b09ba31fa0b8c06f001a004c659805b047a31fc13d8cad012a05c465e83750ff2013c8e7876b20ba) (q (ReplayFast.packedGroup 6 0x3df48cb90aa86db0db41b8813706fa0dd49da8d7f176a0c04632437d9b0a31ac1808bba86e33594625830117350db601b809506da04dc1b8837507ae12bc9da86d517ee00745a24371812a00dc1b881110a0a2ff41868b4a86e3364c5e4830118f10db604a803706da0f5c6b485051efa0c821b6cd6f0fa63bfa135d5b704ea0484135837106da3c5c76f8d730cf23c421b8cd711dba3c3c33c8f0886db0b7404a8363044a0d546308bb11af63c7400e83a886c7358c6248b991dc200cc098801d26110d5628484af1efa3eb41e3434b9d4e30e45c482a51b810d166368bbd1be600748c081330da90cb601b8ef918e63cf45e18df90a0a04ccada43218a123d3a18fcb9f189e3bac1528dd685cf0b742ce856f059217a42fc810907e6444c35a869908e61d0c2da828f056a09c49c282551fd5048652790550b220482135d5b705ba167416485e9094e04242fc846307e6444c35a869908e61d0c2da828f056a09c412a826b14f61d4c76e82e719dd0bde00e823f29550a8604a83d68397158c2af8161856a1ae42eb405d883a01720a0c2f7072201c202ec34f017610f4527814105ba166c11f8259039601740b08d5919ae3aa45c78c3f1d920c8c097801d1049058607782a102c103be26b80ef19a90a8609b80bb0e52355c5c68cd5187a0c8c106c01d0df105866688d531d4e05840ec405d9ece118c1a7825500ba06d41398a5b041a35f2139cc8b0cf23412106ca5b0cba361a0dacce51de61974774405d869e09543c284c70196170405d805d026e0dd410684af1f5a27644f484bb00e2135427f8fed0aa206dc0a7821904e21f741918c8917e6510c5a0405d9ece118c05d821b069e228c3c280cb0b8209d402e8299098e0b1c111830b029e1d0439e83ff1efa3eb47b089d91faa0da4137807103ce06d2137c5091f0505067b38463087a293c1a782d305ba166c11f81cb02823cac6858ecf1e7a023c32e41418176086c451814119be3b1c5cb8c471d62023c0c6414184aa02ec10d88a3028209bc6c28bbb295e31aa137cf6708c602ec32f826f003a2ccc32e8bc884df2f9c32e8c78839715cc27d85e9092a1acc3b8414199da2e9462a801d088104b624d9110802700f4a74803d069e05042698a4f01fa1fcc375842f04e609bc40d831f025a00f410d856f059217a424d8af715b21a6c14782a10026390470f83f10d55004e0e58d2f002638720e5c3750f861d5428481ca863f01bc60b8e291c5a38ac6988089054d09ce0a080fd09a61bac7288e27063e39220a0c03d069e09cc1908141025b06c4027812c828300f42b782c90bd217e40a084430b0e18d424d8770854338dc71a8e1b1a661424191832c828309cc08d826f007a0d3c19082a104e2050471b834b1c3d0a8613985e90592046c2ce803d069e0c8406d85b5027219d40c990330a560a820a0c345069634bc70e814107ad0d2e1ba87c30fba3ec413683232b021d4c59b830d17d10d1671a8e1b1c76142404a83751ebe3ec2150c13325de0a847268e411c6e387c5b68c1d068a0c3419fc60711f50a86977833f006e0a8470e85ab0c250a861a28f5f18422dc41508e44868b3e8c556827122610cfe71d8c1916d21fdc0149570864338a47168e191c5602541eb8d3084e700f41a78e511c4e38fc724804f012a046c6128e3304e636b498280771a7e149c1014273886209cc5ba431f812a00f41a78e3f009e09242218527054e34fa180c01d06010c76044866c86371bf4ada8bde862f097422180390e8d0c3604495b4861304bc37f4303898e10da17fc03707890bf6ada918085f31aa4136405d869e3214668805d19c504b609686791a650bce1a7803c85cf3c1c62b8ba7026e548a063c08f026e061a03fc5dd2396031c03f42e3853200bc2e48fcf0db2088c82b8a4485a70b4c77c812f1b190b4e09b81311add0b1e10c821704e208fc2ab42538eae0f0a113c75707d5035e3ab854a80df22c403740af815e089a045c08b01ad080600e8200823f047c12942c3812e4b32156c6db0d7d0a8e002958684ab023412a41e1806a078214ec1f906410a560fc825e8117022c34142938eae3f9a141c0071c1d06260c48004816302c4002427584b6139a107d169000908160fc8004800f001c0024203806a10aa05cc021017107be015820e83771d5c6be417f8eae362a01ec03d02fe32d40dd85f703dd06ee0dd803d02fe32d42f881ef8eae081465841bb807a32b401e817f196a1d5c658804f04ea00f465e803d02fe32d43ab8cb1009e0c6465d8095000a32ac3c484cf20ea10246578463085e0c947b893e30d5505fe01e8cad000a32ac0bf80a90c5a02540f78cb1009e1e246578137129a32ec3cd82030376178a0bfc17f007a1b24141846b19650a0e0bf8a4f085e1b24231803d197a00140f78cb10f1232b42848f830f463d8c92e80fd197505fe01e81ef1962013c0bf8275847a32ca0bfc03d197232b465e800503de32c43c4804f012a1424657813706ea1fdc7af87a70ea21b3cacf817f110d07be01e8cad000a32ac0f780a90c5a025465793010b12197c21e91150bc5083609b80951d3507be01e8cad03de107465941ef807a32f463f805d812a076201ec20d007a017471b81ef083a39020f7c20d00ba00f471b8445100d00f601e800503de0174705827509ca383213ac03d000a) (ReplayFast.packedGroup 6 0xe410d805703ee004c1b6803707264f3c09b856b1d86310c768850908fa098202bc2c9021617e424d86b315ed00e601c846b0d921074a74911f01021dfcac48013047a17741a6805700ca04dc1ba8075006e07bc0ed855880eb04749a682aa80cb532401b856b032a33a43a2846080af09dc01b856b00c900e601c8013017202fc1a780d7022e134c36480fd0fe6118c057805700ea047c6318f251e0e3ca41928162823f0dd404a838d1b0e0a6c3778fd7064a11f478a407580ea3ba202bcf3d0536015a08bc42d1e82103c310829b0dde221c192856b0e9a3cfc0fd8f1281af1bd47a0842d081e19e410f40bf817200e400980bf01ae3ba47958cfb1e4a0dd44b58a5b26ae3ca40dd874d0ae2109478340d781ae045c2698a4f0d921e143f9842f08c601d41ba811f05363f5c23e822a823f3c448618d0480eb3bcc14d8074822f10b414a83750ad60d347898f390bba11f414d83aa81af035c79e8f1718e6342c14d87db0d3d02fe10d80b9057600e400991150dea082c21e833503260e2c24e840f0536188423e90db154a0dcc77c40b98072004c10d856f059217a4085812d0936072c3b8828f0d361acc2a985450bf2092437a844305b2015c03c81930f0e143c45f8a5d1e5101e604e817880eb3b7c6268b9d0d3e0914a62874c80af3cac77c8117178631cc192802904f2179201cc01300ea0d3c0c3803909a6293c36480fd0dea1fcc217846300ae047c0ff8079006e0dc41ba813706a6076c3458c650536269203ccf090536088a02bc09500ae00dc03c949d09322d140f78d6880af02541a7816504de1eac7be86d900ae0dd409b820880af3124770829b0d3d00e60c38075069e004c02b8039104e00dc428856b18ce3bb401082e68073004c03a818700ae025405c80370ad606440328509017e00e421880d3032502fe5e28ba106ea1952032cc7b1e063d1c010813700c902e60098075030e015c1a782770a1215ac62e832f1dc6118c09b80b90bba0d2202bc34f222a1baca438471085e131c02b8827251a192202bc4c7012e0d3c04a82730a120a8c18483d70ad635ac02b80be8547131c0958139028a03040c980d10f7209c4ae0427384ee4a341a8418780ea0d3c009859d0ade0b242f4812d09361754147869b0d66154c2a285f904921bd4217844305b2061c08f81ff044600dc1b88375026e3e6c1a983250d15088e62b8edd1e1a2e9c13c8029131507fe7788c6b1e1e3cdc0438037084d061e1a78095030e14243aa878706d2084c0c94187812a059401b8187026e07bc3618b18830f3154782869f138a40e20b2cf231762047477382d303bd01d6009821b021605942698a4f0d9203f437a87850fe610bc2318255030e0a8c08f81ff00ea338c0f78b2880eb088c1ba813700e9088e5cd8565189507fe76e8cef12d63c320c3c18704de1e8c3d58f630db207fc17f8223293a4974687422399c20aa45ed41ff8f561b643d18f57005e0a6452281ff0445061e0c38037218a527468841879e463c7467c87011dcd05962b5818702ca0bb47768cff04e6319a176c2ed0a120cb401b8391004209e41cc8ce91a1a04dc1a343998a120a64063915f0e110e4662880c717c50cb678c8cf5095a3b8a176cf0318f609cc68a4187830e0bb2151cef11a0609cc635416584aa563c980832c8217167416485e90216134c37a87f302ca153c3a195930546481c30690c70b6905962f4859d222644448ff82a302c9042e2f482c90b3a046c2fc810b2b26431c34642479d9230fc66b8b8f048a091a1bfccd31b863af475a811d02850db6009862b03ee004c2b58ed91d72310c04481d91ab907de0099115087a20c42b386eb098e4454217928d0ad635720c8c037048a07dc18084dd18ea06446334187a90e00dc10581930d5204d41b68bcd176e061c597436d803e11943098f2c869b15ac5df8d070aca31ba19ad115087a0d32197cf0b1e42317478c837f04dd0cb6011856b065a0cbc5db81d9168d0cbe122801f03ee076409880651e5907de6c781f717f10cb67a38bcd07de31ea184c28d0046209c2b58bad1e4235dc00f813106690bb688a843d0236521c10581930ad62eb42328f1885cf04dc1ba808706a509ce09b849e84d712547f641c99afa0e1c6c3405182420b7413a95b70302014488f94e90b4211ac0ba877f294208f4040840b02ee2bbc545842f098e09c414382850b06162c92f905f05ea17e435b863f0626072413582731d9e356461f8b8f19ae371c3258ea884e74a346a98d61242a3472135cebd1aaa3ad46698ea5257e370a0e4c1c904d64a34196948d04e63392135d48d190a3e8c63e41c98e4209b43a88f8f05da0d8c76f4051ab6e0b7413580511ab23afc61f8b8f011200742788ea880a309ac09082dd2b6e0b9c0e48ec3171a355c09884dd1d4e0c8c02887650f6e0bbc305916c839309ac09082dd2b6e0b9c01b827506120db4284832f026e0724860884f07ad07265f68d5b03922cea1b6ceb11ac2311c76a813701120442184c2dd0b3a15bc16485e9094e17e408481cb08c6042c88980ef051e11ccaa8845085cf3af46aa8c3b1d6a3acc5c58509006604c4044801d0d961b3c3d28fab078d09aeadb827502420b7413582e706da0c247748d7d1e5619e47924309812a0e1c6c38ef306123cf21c3c09506fb00dc282847d0f2e))) (q (ReplayFast.packedGroup 6 0x19b206bc0d7187e356418e8b8e81f3004c0288075087e04e403b840d01f202bc27686dd01d6086c19d813701f200dc009865b020a0df408b8323138e137430886a3250a1e9451f836b052216c48da84630b5e2acc4b990ab13de2ac4298868f094a1fba08bc0a31b2104165dc8d83060231a2075cc451abe19b45ca40758026012c03a80cf809e0144051c6ad09362bda03ac05129d2050405780a3019e0e1c07581051bee01d407d832500a200dc9428271025a042e14785e4820b014401b813306e609a414795b7025a0d12075c38700a203e409b8a13181e01d413a95b7025a17a45af828f0cb20bdc3b740cf80a200dc038813306e64ed4134828f019e03e40968f24819f0a3c028812d03b9028e0a0803701ae028c6e38ecd187e04ccadb8b8f061a00743a084f8814700dc07c8dcd188a184c00e95b71729014610d8013009600f4028840d014604e415f807f0089028e009804b007a03cc0518051019e1dfc6688ce30026012c01e8ce5070e339c4a68ceb09b603cc13a85e90cb21dbc0a486ad047e0a3c0c78af6819f004c028853f0026012c01e80f301464e5c02880af006e01fc067847f05c63aa461c8b891d5e04344d78793201e03ac14781492809033e009804b007a01fc13a80af043603cc2068b9b18963a9c086801d0532048c32c80bf0492481c217823f02d902fe15d8119093a25c2051c013009600f403f8051015e14fc05f80cf020a33ec6848387064a028c12481490d5a10bc1478af708e626fa082c04b007a00dc07c813717ca2cc4680801d070e0cac0518473036502fe0578013009600f413a8037017e041412485e9085e1964356876f15ee08fc2398fc72909041605f80af0026012c01e8275006e035c12485e9085e19640a495910ede0a3c3cc823f128d02fe0578013009600f403f821b057602fc09181050532103424e810b08fe0e1c56389708217318c7928bb309065292082c03701f204dc082847f070e0cac63b801d178d04165dc8f2f18d200740b940bf815e004c025803d04ea014406b80bf218a08fc10b8215029e0a041428a3303ce052a079c5ef09a6293c82a830f20e50146009804b007a0b7402840a39a1e03e468240759bfa03e46f9405180ea02bc02880a30282004c025803d00fe00dc079810b020a33945ec8b25054a326a085c0711dd22e6c6258eef026a1e7a082c299020a0b1a079c075015e01440518013009600f403f803701e6045c099918125ea042c3cb8cfb0382340208bcca701f23282085c1332302284c18d8b2a81e70b1c14c80f300e2041686285c9028e3f3c36c89cb13b503ce09983730c2d01d60578075085e0144009804b007a01fc01b8079019e035cac8847f0b921e4c7e7876d0f4a1174ae492e7271a2e3c00e8c3e81af3afc07c8ec4819f335c07c8cdc817f00dc2e48fcf216a4dd476940af8c6e004a03ac0510146004c025803d00fe102403a81470436103402240758026012c01e859f05ae0924028807f015e004c025803d080e08642d8859f149e09d416b86590b5e164c2af8fcb06d20924028814100fe01d4009859f009600f420382190b6209d414286b1149e0b5c32c85af0b26157c33e84ff1f960da41248013009600f401b821b01f602fc1f88ec921fe335a05fc0f92322357a057c40708c610242638141006e01e416381b519c62a5464d407986963aa203ac21904e200dc163898905f20a6c3a98cfd068a280465140518026012c01e807f04ea00dc10d85a705ae1474a50842f08d6447c0ba95a708b20204239854f0aa20aec20b87930f2a1e643cb8f611f1e3f3c02886810d2a0cec1f28073850a122a028c275006e0da484a902d05ea014403c807300ea3d4c1388a4301e501e66e085051bad01d603982671ea641c2039ccd11d561c346a9405181f60bc2009c05105ba004a037d075043208c47c84013802629fc03780af2a1a157c03e812900e6133c09d81e50a3601e410984bf07a61524082406f80a2004c03a821b04ea133c2048a7f00fa1fe409d875700de544c15d80bf09e6079c022910d067606a41f240bf82120a149b440b98a661ff4371407580fe014600984cf0dd602bc0098051027601cc04e81e50a3605e41fa807480e7133c09d909703020fe484b81d506ba055a028c03d015e004c83a846b099e1bac3ab805500fa01bc2b58051017201cc129836f044e130477140b990a210ec7618eed0cf23602057c1d1002501d603e84cf027606049234073899e102c23191ed085e01f44b18be30ffe3432037d50d0abe1fe42f480cf0746150c5304065806e00cc9e6405d9ad213747704057892a13ac7f64055805e0bfa028c021003e2c52009c01300ba014201cc087012a2fca009c0390026086c02a85a108d653a488f95890efe5284244840b0d92177408584ab010210bc263837f048e015c09b81c7004202b41bd40579d62334403781431b81015601c80130436015c2698a4f01fa1bd43c287f3085e019402a8ec91d7e30fc75a847d011200dc1e8405580ea04dc057803700aa050436e86e702720c9481c84db00e5015601b813700aa091400f89e720163b4c23e8ec4815f30ec7598ebb1716047404481de80eb3a9475381f11d61019626987f30dea0b242f4810b025a072c24d82af15ee154c2a282d900f2425c3d98365240d015e01c80130ace) (q (ReplayFast.packedGroup 6 0x18e66080e3012e00f40319589028e2f5464b81330eae330c2428b2105fa32fa071c52500c5025e031856b0e62332a031c0971996047c16e81d116421d5c661802b198a4c6c04b8ccb0ad600f42678053081610246648463085e018c7b84097812e325c09e943e812f3304662875714fe33343798ccf03be1bcc6678757198629fc2b7839b1996038c2b58bd5012e00f2071c13306ee143c0498ccb0ad600f413a80e3164200ac00e830d067e52620efccc5199251d44dc40e983c203a464341dda2ca00120eac14319a5015e02b843d0491073e0098e5e839700ac3cd41c9810e36ba0c7c02b031d071e046931d1cc10706015802519dd06ee34a82870616073c1dc41b585ea0312030c56f00c101e681a85f300f106ce1258285146101e681a82510bde481c8ac80788363110c0f141ab807e458a0d4c251042e47c490391590c1e19620cfc0071c0d066e041800c832b123c05082ce8323025409b8354831f00946614187830e04cc09b8db6830f36c409a8e7082e335140b9802b19020b9459c40c19efa3eb406040b780a23512057c4210a8e2042028c5c100a2447c6a3405180a202bc05b8d50815f35041a78c81011a10f43ab8d49080e02bc23188550f7102be3ab8d490a12014421e8409098e12d426a826a80a34c041a788a31902350459c843d0eae35246a58481053e01446a8850902e2043488a8bea80a3352c6a18d41069e320414f8481011a4c044518b390b82032c3ab8d490cbe1d2400f85b91a3634b40e680af00a1037e06580de82ff186c14e4179812209020b9c031005a35120b6c46302b5059674593491d41058e3ab825f1d0d056e047802d1f16193a0abc43116f5052e9a58cce828f051c64b80831801051e0428990828702540468cee8253146c0db41238b3a0f7450e9110823f15ac01e411d812a0f0436b86d508e61eac3a982eb08c6532a08ccfad080503ee04a80fa822f0254ace40c184de27f40604069858201a4508410b826a1e6a083c037210902fe2ce80be81f7021c62b40cf86e6024406740f986ea03bea4c89d120f103ae686894d1a25018e239806281af0ed46ab408b89020392036d39302761344187905512f6022c06b815500da06aa071c25d00f1035e194808b050e0752067c133293102fe2f493448153073404c941d1021025e14481070b3a17a48984063a22609d40319110811704ec26895be80f3196490340779aae0234644407584aa03ba031c2852b360ada02ac275056a0abc14284cc80a309d413f85368027004c37980130096015401e8051069e38dc7148013009600f41a78063014606c2031c0130152012c01e834f1c3604dc14d859f00c60b5c0118e3d01a629740c94063802602a4025803d069e167c16b8e3d064a29747cd8193258e0da40f28521042501560098077017a169c03a805109123b7c62483b100fe338402a8b990a7e3a94046801d1ba2038c36b93130f7e018c770407780ee01d40098051069e0c5c76f8ea51dba028c0098b990052025477085051402374406b836280ef004c03b930100ea03cc13a87851ece563c21e85c10196131c231802305ba02dc280859b03e609642d782190616053c1ff80970e16022c54a8079015f14840f381b680f31c2c0458079063e197464d40979dde3ba47538d6519c60a6456f408b836a3aa203bc0750436004c07980511dbe3a9476e8ce1012a00bc14c82c7060e01fc5cc859f05ba0b5c0918c49003a043432c86131ba202fc90386ad047e174457b407580ea0d3c03a801305ba139403a843d0ae609d400980f3015e19642cc823f2b1e008c0f985e11ece4c0405b85af00ee032c2e0808b064a4dd4942873d025e04dc07d81bb1916067c6c3408b9ece118c0459285025e04dc0bf408b8646030c64888731b2101de07780eb064a056c9424075815e014400995b705ba01d4a74877f08d6147403b88f908b2022c24b8cf129463782045c137019e08842fe8cf280eb0b74adb80af00a2004c04580a3012e01d47838c5905f6025400e84f11ae501d603a80f9012a08845d58c5b003a13c46ba40f998ae3c24043822080eb04dc7868f1b142601d204bceb3171630ec044801d09e23552045c2dd2b6e02bc028808b2b6e015413a80af00a2004c04b84971e0e316467882fb064a4f540868299058e52343a0830b04e21bec10a90d304b211cc115911307fd025e12a95b700aa04dc04b80cf064a17f4110928519e609c40858148819f04dc67b8baf18be00742749442812f3c342fe8cee8117015475d8eb51d66334c5c58325026e023c9428289041a30ea03bcebb1d6a334c5c58c3b01160c9409b820c80eb01d4011802901a62d5203ac0950536141435186d517e2007459f405180a2004c02580ce80a3014404b805129d2004c03a80771d523ba41c380a31de501de02894e900ea03e40098275014656dc03b8521027207941098105870228cc142959a81f33a9cadb837080ef050401b834b06fa0c7a03ac0510026012c03b807500a2025e04b80d18dd611c41448107029e034206bc13905bd01d6009804b00ea03cc0cd407580a2004c025807500ef028c027407580ea04e40288077002600dc21f80f9015e035c082809504360fc419d8117025e1a8c9428611051e0da413a828503ca1ac41f2411780a2004c05181c8820b318c6be8bb3010e) (ReplayFast.packedGroup 6 0xba436786c701c63eac7b18403001a027c03141478eae3a040a380351a99051e3ab8e810e6a038c22480d39a9a034c3759115098e10bc21e8e81251a051a07bc6371d4103ce74d8ea081a735346dd80d301e6399c619808701c2384c010853f0c6e038c74f80f70d8e3d8c7f28e81053a39d207bc035004e065a069ce6701c2384c6198087004235346dd8ea11cea0dd4097863b06a6018c01180d281e704bc73a40e181c2077407b8e8103c64c045c18e6701c639d40f082dd186603cc045c29f0115078e07b841d1d0107863ab8e931cce36ec50981df883a038a0eec1650de63a4a0e8c46b01c503de07b81b3ab6e2e0a07bc0e101ee3a4c0d98dbb1cea399c04881651426460407195b5017a30ca0d9c0e1036614fc07141b381ee3a4c0b2802b1cce11f40d9832a81ef1bcc070ce671d42038403180f71d261d5c740873501c602540e8877717050746733873501c61d5c74083151b76211453f8e9e81ef03dc0718ea11cce064473a40f781c253a403140e181ee03840e3ce9302cb04dc73a40e181ee04ac7508e670e6a038c0e387571d02399c070835f12de13fc1d08e9e81ef03dc74981650e6a038a0e3c3751ce905963ab8e810062399c046805281ef3a8473395b7170600940d9816501ee0de43bf8dba8367007416e8c32832f3a049808b82829b26bc7404147899e3a4a09fce7501d304bc6a640e38176383440680bb1c1a038c73040bb85ba30b40748e87055a02bc73d80bb01960d3c5be8d4700c600740a38e6f0e063a32057c0e905ba02bc61640e985ba04fa057c0af01d1051e31b8e611d1e02ec5be813105ba30b40cb8e6e81d33a2c7438e611cde04dc0a38e8f0b3e03a20a3c08706ea41f412e8b7d225a007407c40af829a02bc74340e3828e3a1c37a8c2d2a1209e40d9875304da038c20f8e8e83671bd4a8487fb16fa21646a340af8ff62df437a8c2d003a07e47378e61055a02bc09b87fb16fa1bd4616801d069e39ec896879b01f23a3431b8e8e82d305a48c0414d953e11c409fc13f1cc1051e03e880c827f39bc3798e8f0eae39eca848c2d2b6e2df4896801d01f204bc6a340e981d215ac09f40e9826e30b4a8480e916fa56d42b581471c1a12bc74741478ad63834adb82dd05ae2df461695090f423a3209fc2dd1c19042e354808d01e7059c03140e98ad656dc70640e386ea39ba057c063038e39847068137004a1b5425780f31d1d025e0278e0a8067004c9eb8b7e805b00b401980628077001404b80af0076093c39290bd23fa56948be814d027e48a2057c0970de6038c206810b000a09448fe80e914fe458c2cd8217001e10bc17a911f028e02bc0e881b31912014c64641d199ce014c67141b3818a04bc68b8cdd032e2f92057cb2516360314598409781c6103408580af00f6001416e9163001e447c0a381b3012e33b467283d7190906ce5ee8b2919f633541808c88812f0014128821705ea453c138840d021602bc04b8d0b19ae322c0978116812f00148b1800f223e051c011810b012e04dc0888c930322320a0a3c2dd00e9038e08580e3000a09440a390d882f72ccc5f38c93003a28820a3c0052b720f6415e8281042904f63678fab04520c9c3058a3881c700140a3857f214a2c9c09e82510c6e47f467c8cd317b6321c00e808719c2038c1ba812f2931051e09e800519ee07741288b2723fa334c5ed801d010e0014a3d82f519c20cc4643413d800a047e01191628217001407e82b1029103f6817828503660852057c59f22e20774057800519e20b745ed8cf7164e007400282dd17b609448b1821719a633840118a87190e0bd4043838881c7036400240afa9ba00140578d0904a2166c10b8ce5191610bc0da40af815e001416e8be503ba2cc466e8301192102be057800509b609448fe91630b36085c0078023085e0bd488f807501c604dc062838f1911038e6718c8502620e3a057cd05012f001416e8be103ba2cb466c83011919018e04b8063024200f2031c0af01c62c840c78cc3012e33040858cc500c6331c00f80fd199a109c37a931a81fb03f404b410b8f16025e04b856b007a56dc0758c8081c71fcc07184d3012d03ae59080af01d6018c6638cc32b1232fc1808bd481d733140578cc101d6018c6638637199e15ac01e8191197d02be6608785098e02bc20e8cc481d733340318cc71986038c590818f0ad600f416e8bd5003a03ac662877f192e051c08540eb85ba018c663931b084e3302071c07f023d02be21e8063198e563c20380231902118c54a8c9701d6038c0578685199903ae9808b2100c6331c5ea931b0319038e2758fed0a861d8a04bc0e3012e323a071c13d01c6004c665916304a245948a78c8f0046010c10b8b2f04e233d417a888503a205ec00e8be319b633a4acf8d150de6341c0888a1301d6329418183e683a304f404a8cda82f7038c0098ccb04a2085c17a9163008633d40118c8f0932341c53f8d13079233a2071c00501c504f667f813d0e6a341a09ec13d1a2a004c2d38ccb000a45c46898c8f22c6094400780230086085c67a8ce905ea16ec193817a82bf447c0079162827b323c66d8ce9027a00f40098ccb02be2f8c0438197165e093ca2c89c1054e33d20cbc087003a009c07c415f8026332c0af8fb3214a131c9868197194904f610280e38026332a04bc12f19d1)))) (q (q (ReplayFast.packedGroup 6 0x346c0aecc811a9e4f446a4410781a2004c4a6801102ba02da068c16500fa05d404480d1028a167416a8013016e351c6a881071901059604480d1007a051400980f282c3004c6a141079a9225b46a740d1802203fa044c0110112034407fd163002605d405d8d431a8235440c892ae81a30224009817500d6034405d8d431a82346c5098ae51a9103464a68011002a15ec8528a1f0566093451a8107206e034488d80fe811302240a28013016d05160588319000d02260ba840d0312022423886eb002634b46a3814525560b0c0498b39019e007c0b04089831205d40448bf317d22fac0b2809517d905965f780370256069c5fd856b059a2fe2044c189081a05d40098d2d1a8e00840448161019e048c0c48d2d02ea351c2ce812b0ade35240b281c502fa35420b2c18901e505860ba8d4702c20c646a48613255505860958d4f0f36048c6a4415da2c602c20adc0071a59055e0ae8156829b0d0c00341479b66397c04883791cda04cc8c0907d1efa051c17a830f14121b8c3b38813029a19a43438129085239ea094c1290a650536287850d1cf61cd473e41479b66051c286806f1cf9051e72f8db306f2024410c827104da1d4440a8e6d02663ec43ee834123021c740fc819d0cd20c149868e7d00da181c02041299cbe118c32d817720ea102c1388e7d098e0682084c56f0bd216740b08108824f0b7470584710d9203ca091c07d01e504160798e0a81cb072460040a3807e0012035c0a30ad601ac039801301c9028e00980a300d601cc01e81671c15028e009806b00e6028c072c41f0081028e2b5806b00e6103401e80a3012d01cea6e80b080d71bcc09c82750a4204140dd807303ce06fc2e08013022a04e413a81050a4206ec03981e70426018c3588637083e1964adb80670a7e02ec8bb812322261d0c2c38473051e10bc053806b082a1e4c3ca8f610f4a3eaca67846308160eec2638e6322da3502035cc2b16f601ac0724123822a18dc13a8105037601cc35881e70272148410982bb06760f9208ad4dd0f76157c2f79163229e094419c800f0502085c2908115081616bc8178a88822b053c0de902f1465041e1f983db2901040604a93b081ef04dc07c40f5825e0f2206dd1590b29006600c86f31cf1006672e809500321d5c7368d43006a036c0298e728033350c3ab8e6d0f2e133c53f8409003239da06dc7530cb604ec3ab8e6d1a8600d404a807d20ea133c2318409085e3dc423987f30246260c06d40cf820e033601a8a70815302a413883af1cc502a610c82f5019e398a04cc0070506076c6174069802639b2033c13900ce56cc04c80690cae03d407b842102d6049c05483f5029902a603480670cae03dc0e6813901ea02643c6842080d3026403395b3027201a42a3842115aa04541fb80a901ee053409340a9813201a42a3842101522b541d2831109a610da04cc5210132073409c81b701ea01a60338013019a01a421b835d020101a603480a9000e00f426980f281eb019cad9865701ee079409383fd0301033604c81cd027206dc03381292b65019e23880f5015204e404c81cd07ea03340a38657029a019c887414d859606020a3c6f520b1019e03382be81eb082c1458471039a026409c80cd057e03d410e8385084104a607a829681530264068406b950e39f2034c06903ca01aa034c06900d6179c05483a7281d02a628d881080d7073404c8139025101a60a68099028e02a426882c1039a04e4ad980f700d201ac32b851b102215041d284c50622157ca06414d828e073414480690429051e0a380990272001486480fd05120fdc22540a9a1a210dc1ae80a90201051e1608757008902a6848813921a20eb428d80a8827f004c07141358026047688f80e2820303dc0c040578eae398c1a79301087a1704203911f00ae35040318b7708c6038c7328131003a056a07bc139013256cc033801a81e715ac02040e983b20142069c093264101060698e13036604fc0748e8101a6384c16e80411d4230cc00e8e67010e00ac07c8e74808330cc00e8e67010e00ac0208e9901e62b9474940f380823a644a68e9f02ca1e6a074c0411d3215e43608b8301d2009c6a640e981e63a7c07480411d3215e43608b8301a6384c16e8c33003a399c0d180e3012a1d5c74986130dae1b3c3df8e751a9a137c1148327202a0402079c0e900823a640698e131cce068c07180950eae3a4c28080f281d31d5c0e340d39cea03a40698b83003e010474c8e6701ee1d5c740802b0e6a038c04a8ae51cea0e5475040f780823a642b78e9301a62e0c00f8e6703d603dc031958501c604d4740802b023a028c75041358082272474c40f781a62e0c00f80411d32399c046802501ee038c0d1800d1d0103de0208e990bd2399c8998799023a3a842f98e9f03e60532069c0d30042521c61940d381a6038c39a80411d32034c07181a31d023a4ca74958900c6066c61940d381a63a4c0208e9901c3167413e81b081a7399c04a80411d3205f407b81b08083065c740804101c6034c4028c3281a7065c740804101c607745c180d3028e3a4c09a8e6701c2384c1ce848d00c501060708e1303ba2e0c00f81971d02034c0a38e93234a018c0208242832f03847098197003e07820cbc197005607865c181dd828e3a4c069843103a217720cbc0d3028e3a4c09a8e670122) (q (ReplayFast.packedGroup 6 0x35d2004c157001240bc036857504a2453c83a8a7f02cf16bc544400b8e96258c01d400982ca05740ab812f0016002405d806d002609d4abd805312c6352c084806282cb14940aec157002604bc0998d1b229e459483a84cf0462044a0abc013031204bc032cd2d0312048a017c02f00ca018a0aac0131c0d054e50a882b0401053609b8a66829701ac01b414780ce30c20a2c067160d04e60338c288067023c6188b811ce600940c64011802200ca095c01102e1044e008910c822300442e34103802212ca07fc011212d03c600882e481cf004416540db8022447204dc01102a90246008828c811300440a9401b8022006a041c24d0aea036a02cc56b008201f4ac48c2e8093019c6174037802e01f402080492b6e005c5c38d51006e385c00f8058806f00dc6a880170eae3a140418ea323da01bc21781b51cf1020e53f8016806f354400b80670ab6016200bc09101c63a5c00b8e172b6e020c74280371b7e026c2ad8628802f3a5c04480171d09022604480918122005c20e8e84811303cc0fc80e30206022203cc5a300f1033e20680ce805300a40c7402f805e05ca05dc0130175034e06a803c814f007407340839d2e005e00b8d5080b31d5c7428083014e016475140a78eae029c74240838e6a038c04a8e6a80b3005c74b80830e6a038c270803501a611cc23e8e9d0daa08b4400805881a7138401a8083134d029e00b8a7f1d2d005e00b81ed186d005e0538b87002e56dc70b4017814e2e1c26e8131006a00843f980171cd5029e1808e6a810704bc73c40378b82077c008816700c6006c0118037186e020c3ab8e9727ae156c32f8e788137026c16e8e168137004417080f1170e052c08940918e6a3a5a044c29d1cf101262b58e16806f4c0473c801105c2019c6df8b870eae3a5c01b801f007a20140718a131cd500de00882e100c604dc8d986130f7e026c071402d80d636ca00ac0071c15004601680370256022400980ff027200542b8894d05a2038c0088035009236e46d786a90221012601b802d0022137401a8013011203fc00a857105a2038c4a68145254e1f340248b80802b0244008c037002602240a280112b1e2dec01381391b6600b400a8127026a0a946154091812200b401b804922da131c25880130022563c04480a7027205140958015026a1bac3fa80d30aaa072c6de4091806e00d401684b100260044ac78089014e04e40a28091002a2e145a791e308c6506c09a41458886293c0448013008215ac00881392b6e03fcac78013011200b400a80971b3606e4096c43101c503fe008958f0026022407f8145025a382c09dd5b716f504b601b802d09ba051409d80ff002602240488139028e4304a7a8063029a2d8c5c0805580aa04b20a6c0ff0026022401695b70862366a0a3c089002a04d20a2c0890256004c09d802d006e051426e8049229605d40714145828a0224009813b0022563c09c8146828b04ec07f80112b1e004c044802d006e382c04b8049028904ee01b802d01120044ac780131d0a03fc70b8015265656dc5c38049254e04d207fc013011203fc09d8e6a828b00dc01684dd002602240958015229612f407184ff2ad504ee01b802d0276137407f8013011204ac0ba80e3229601240a286f516ee1b6c0be414580260224079413b81fe0044ac780130112397a07fc013011200b40ba80e30022563c01b80ff02ae408a07fc013011200b40ba80e3012a024401b803509ba0a8410181d3004230da048c0130112397407f8091264503fe016803701120044ac7806902762de402480ff1c12007c01a812b0dae1e64a2b413b811203fc7048e5d0022563c034813b290e30a209dc037006a00b40108087093103fe04480ff2b6e2de207fc0891cba0044ac78069005a00dc18082dd1851035e0098e088197458c70d402d827600dc095814d01ae004c9528e6306e6032c0fc80ff02c6115c246802d013103fe06580d7029a004c9528e63006e04ac73e803501a313dc0bc40cb81ae053400992a51cc60dcc09c803701fe0e2c068833b2676032c27680a7155d03460a6801300220344083d58f1cf90346009814d01a23a4407f8e97254a035c731828323023df400a94cd0269034606b814d0026398c952828302560dcc048907d2302041c068825d16fe56d40a0c2dd185d041e00892d681ff0044ac7814d00264a9406b8e63050646043cb8373012200dc09580d1277e4cec74a80a7140a1f543838359051e3a44239869b0ade168c2ef40d7829a004c73840d1802639f2061c211047608d411c4037806e004c05b8089802201ce8b18188807300e406b404b94fe02c201bc07303120224027804b02ea04ac0b080d11afe36140718d5705360dd401b8f9b0ad60c4c06185711b0217b4329838281a301cc0c4816101a2004c6a040d180e60624044804f009604ac04a80131aa2352c1ba856b008201f46a483211efa0822039c01101fe012e06881750096041c039861e820f05d400984e30175012e083841f0112013c039804b01e5041e068806b081a02240ba80110256004c16e81412b6e458c06785b900be352a068c01101a2458c03940d180d6004c2cf808902ea346c6a38d491a964f2416b8d4e811305d404480d100d6253400981070de605940a2819302ba187a0b2c10701120344009894d00d605d400891630176) (ReplayFast.packedGroup 6 0x44cc0c540a780be007402d8027017e03ec06180a7018a01c4035874b1e1e070407b40c5818604dc02d8027017e03ec06c40c3800a016c01380bf01f6030c6f0813301b1030e002805b004e02fc07d806b0e963c5c01d8375004a089407740a780be007402d8027017e03ec09b8a130322029c231840b098e03146f381770e9609c401d81530116009411f8f1d01de483410b856f06d2111c061800f0221031602d8a130195029e02d8a1300be0074065805b0322284c09b801d004e02fc07d8de70e9600ec0628025226603bc3d5836904ca029c22940cb826e016c01380bf01f601aca6e8de50242378c8b18023027a348202fc00500b6009c5d38b991752284c0c8805e8147001402d8013014639f2062c05b026e064450a8cf8817f004c7cc812680b70b7400280131cbe40bc75a8ea5026e009c7598101187601ec128947b22c62e2c8a882f5001e008c01f801d147252643098cd306260da46e1808f00b60442013c15f0026009c065402980c600a48994027804e057c03440278026031472f8027088a02fc0628b8b0026397c6698251041e036c10b801d008e30ea06dc0051d6a004c72f85751aaa098c9988ebb05a23af2062c445017e004ca74815f018903661b9907a818b2dec06280cb8efe36ca062c00500c602340128e7d2302513c00e9589185500560028014817f01ec2ee846b027d02c603581928147064401b409b869e4c72048c8eb1851023e002800729220ac40e1407d800a04bc0988e7080ef001403b8137025e361a03bc005000e01dc0368c77188218dc0588c7880ef00140038b91178e02c431b8bc880db0014003801d142a56d451c86d708c61d4c18987bf081600e42638d5b22da3b2202ec0051ad23bcc5cf8c4f00ba3bac098801d035d017e0028007176204545aa4055800a08945438ede80a70014609803d033e2d8c04b8e0b23ae021c00e81851a5900be00280131ce209d4090802f129a0d6c01b8375047a02fc14280e304e20d5c889404b800a060c00e8087030e39c48c080a92b6a008c08340479f66053c414402f800a004c731401b86ea0de46d84019828e36e2005c20500c5001653f8005031201f41288575229e085c183816720e90016009873501c6006401781891f320012004c327031215d4128821705ea0bbc3b28f630e72012a002ca7f005e06240238009005e00140c4800b006a459402a8053003a006a02ac18904a2085c17a80c5085e166a029c003178e014c39a8bb88037000c63b80530e6a31a2004c01b005e06240238a7f005e00140c48009001600d43638f63239e20043a9857504a2458c10b804b001e0bd488f8a39062600e476280531da5013601a91cf1002138419380f50c6228f427e86011e9615b4405404b864e20ba00dc02f0102006c01f911f00e9011e53f81a88073524450e914e804f00fc04f80da800b00140179165004e1494013806d0009009e00280270eae00e416e8c3a807300bc0138005007200243ab80470de602c4630404785ba001201cc757008e03ec01c8142808f1d5c61d8eb30072023c0ea4005804e011c0178757000a028c0488c18804f009c271802e804f011c3ab80271c36002c017804b009a334c0528eb30202543453f902f099e157c75d90a503022e2c04d801d05ea0d9a026c757004e00bc01f80470195012e3ab8027008e386c292848500d9009e0438047005e002c004875700960dd4058839701462da4013801d0ef1012e3ab804b14fe3c8a025c0470eae38fc043802f0016002419391651762009c00e80d91471011e01781f9009500be39a8757008e013400980e300aa382c02f80771b660384011810f005d03863ab813b0eae01dc6d98c2b012a002400e80cf8daa01ac257803680ef1d5ca8685f7230200dc7be812880bf011c3ab801300aa0b74705404d808e1d5c0e74047809a01540aa8047002656dc5bb40558026048a026c013009a01f4020804700aa15ac0708b6280ab013403e804101c6002cadb896300aa03aa026c07d0082038c04a8047001600d402695b700a62e02026c56b009d011e03e813f001600d400480770026011c16e8c27055a007433080630026014c379827502123992023c00b027e01dc04a800b006a011c026801d00260b740298c30809b025400980090daa03e401b805f00d646046dc4047812a004c023800b006a0024572803701f2270412d818115ca02fc18c827b009a05642054077806a002400980410ad605540278ae50632046c01b8e1518260c9c00e93548017002c39a8077017634d42b5807d1b0101de00587351aae00240c4806f00ee02c43798d8480df00fc039406d899e01bc395888501fd0196078807e807300fc048400b80ca004c0368009007202540058157019e0b742dc80f901de00dc1b9806b1a35055eadb80648017002c01c40b184a227040ab400b812a0194036800904a241f4379800b0d7500e6032806d001211140098d410eae4594128916305ba166c59d803f00722fb4217803b1fba00743c840658312004c032406d8eae35540368625002602dc058816504a227040ae41658eae01b43128013016e02c46aa80950eae3554004815702bb1bcc6bd415781f2008c8b386cd206101b63ab8a7f1af100260ab8013025e002405b81650eae35c40ae874b00763554abd8a7f1af635e41ba835f0352))) (q (q (ReplayFast.packedGroup 6 0x28dc7d1825700e100d60068005000e453c1389163004601ec7d18a3916b20074605402d800a001ca3d82f50626019c004803b005a0034002807b000e51ec17a80670076023412882ef208a1dac14f8041032a318c3f38bb2805b0014006808d00ce001ca3d82f522c6008c12883130cee41143b6829f035a0014006808d000e453c13891630466008c03d814900ed002600486770ed6095c01d4009801a001404a8007229e09c48b1802300f600d4004803f008200b401d4041800a001c8a7827122c6008c03d8bbd18da01b4682403f801a00141388117012a28dc12b817b129a342201ac005001a322c5a18bf508fe00741954031801a001400a8007025e04dc099916300f6453c1198c8b16863494138806717ea04340a881491b0d009e7b7800c804b004c0a64021800a007e009801b80fa3522006c00500363aa4002801b003e2e3c0068e1f0026398c8b1800f0046010c01f8d5905ba447c00a8cd700ea04bc61f8ebf003a198200fc0050036003470f801322ca398a00dc0050036003400f8021002a004c0cf80632b6e0b74a748b77184e0ab400e82a71a810086009834f00c5007e00680d30026397409b80d500fe2ddc01282dd184e19ec02b801d002a066c33080ae80370014003801f22c600fc01d80050036001c12887b5002a458c01f800f23fa447c2cd8075085e0084ac8847f0f261e9422a85091d5601e47584021800a001c8b1800f0041006e002800704a21ed400a81370036189400481a91ab5006e0028137000e09443da801522c600fc007801b1abe356c641894d1ac2081c88f8d56803f007c002800700f609448b187b5042a008c01f801504e2009c09b800923c6320c59d8463046e28546ab846d17d9009e6a98005000e09448b1803f001e001409880070f6a005466882370043447c753401f800a001c12891630f6a003c01f8015003e354c6689201098e447c8628ea6803f001400382510f6a00548b1803f001e15d409b801b1906357c241801f0816131c8fe911f292601d46ab8a971ac1007e002807b000e2cec128821504e2118c2d78a150d222fb420080c90225006e002813700f6001c1288217110a0bd43da801522c6008c007821509ba28fc2d78691010610bc20086e5145a13fc3ca8f8f0cee0bc41898369292208bc1ef913b04620222006c00503f2001c009800b803600840358037004e002c040911f01c60ab4284809b222a005419b8d408017008400d806b006e009c72e8137001a002c04e816f16ee007c08e8509034a00541b08d40801b008400d806b006e009c72e813700622ddc00f800d01c63a6c0638014801b10740068014806305f43bf80e2804300842b581f50081009e00281f91cc639c4010841d02c5006e002801b03f2398c0108e7102c6068c748818724121234ac48b7f00c60e74617401b800a061c0fc8027003600c40c98daf0b425624235802101ca30048b987d90552018c16d8b4e80630ddc2b5804100621bd4613808509a6102c231846b01c602e49198a9528360bd43d3871b020500c601083b301a23eb40118a75139d006e0028027030e3974010801b03fa30a424881da804f00dc01880e303f2009c079403183f211140c9850b012600c472e8021081a186c9808e7716f2007c0f480b68063167c0bf8015004215ac02082b9058a39a49e48e64805b471441586a4804f02f402c4021805a038ca748035005a038c00a8031001602340108b79003e00143bf8187001900860468027004243e46144035802a00b401880e3026e562401a80d100b6002c02f80551801017e09b80210335016e071809f026900d600a80350255016623592d50bfe54a483b403181c600c40528058806300140718e71006230bc0108279075e36dc02ac0a1026900c60029275006203c4005402d802a00b40028e71088a07e402d805500ce064c27b80b280ab001402d844503f230bc0108279075e064c02a812f1a91015600281f900aa026202dc005006a3522016c44503f2005401680ab00b6000401180310056029c0058193052e05bc583405b815600b40518095002a016c02f86d5014e082402a8c0080bf025400f84f7160e30040b7806880b702ac0fc802d0146111400a805f0016039c02d801f09ee05140c9405b8156005404a81f9005a028c22286d5014e016c104405f888a07e40588529016a017a058c44503f213dc0338192815700b400a8c29016236c4055800b0a9a350a055c0e716f2350c00f80aa816300b409c40a3800a04dc09c8186805b00540a6802c80d3002c23f83d101e500b6010844503f200b403480a3006e02c4053c1990765028e28482a90ea63df47d683bf269d01a60168279004211140fc81db075e016a02fc14b0325016e0c9805586ea052a016c021012a009e1538d42802b001402d8013004e001c00a8055006e397c73e86c91cda04dc01681d080b7001401380070026041202ac005004e004c00a8007083e03ca016c375012a03041044027800a009c02d80bf005a315c62c8c4900aa31840358a13180d0156002802d017e3164624802718ae064402d402d805a0154034402d80be015402d80270026038c509802d0145017e00280131cfa01568b2800500be007401380a71dbe3b7402a8dd1023e184a02ac005004e3b7476f801d00b602fc07d806b0e963b9c670802500aa) (ReplayFast.packedGroup 5 0x1140eb4003800a00f40038013069e0a0c04b800301e223ac0294003800a00340008013000e00f41a78097129a385c00a828301c60a846964001800200541798001002a10740908001002a3d9c000801500060014009800701be018c23180bb260201440f9800f002e004430a8131001a004c00382dd0bd201ac0198b4f01163002008c00d000a004c003801105ba01ac617804b1b6d003e002800d0026001c031810b0176076474a85e91d2220dc240880e800700042e080148003000c00795b70001003e002800f000e007a007c0070049000e00280070006004c06e8282800700040098005009e00f4078816f00c2001c09682828003004c003800f1256000c00080191c2a009c01180e2804f00140068283012a109a011d5850079003e002800d0006000400c80070026003c93a80a91b6e008c031808d0cc21dfc05d4023801a00140038e951a92561407180950099003e0098007019a00340098007001e2e1401180ed01c602541018d4e804700340028013000e30d404395b501f2460400b806b1b790066002800d081a001c00980d71ce22de473b802b0f3606b404a80870052024405d4001800e000401180d68003000c00c8013000a000400382831c2a2d8c0d6801d0eda304c0338d9b02b60c9c0134019800a00340008007002600645bf8b85035a1b643b69007169e0484002856f005900660068005002600042b78007003a002416e8c35024206b436c876d200e00b46004009800a004c003814080070014003804f00260024011800316fe00740a0400380060004009800700322e145c0803123c5006600180010026001c00e801905ba30d200cc00d0026001c0d691e30db21db4803801900631f4423580ba8047004c00382dd0af90026002800d0026001c0048e7116f239dc0e58095010e02ec6148fb322ea1dec0b040098026001c066800d004605a400980070012003c6de4023801a004c003800900ce003c5c28c350602353a007c00d000e1e6c04080950269002600680050026001c93a80a91b6e012404380ce800f00340028007205e01bc00480fd00760fcc0468073001e008c021911f002a09448a78039011e166c138874d0db210bc7b185c90d4a106479284dd1afd00260028007035600140038125001100b603585f903d50026002800700fe00140038009066603f2004c005000e002416e803b000a003400a800722c609448a781a9001e166c138911f085e1a9402e4009802a00c401d8005001a00b4003914f04e251ec17a91630046003c1078313011a00fc00480350cee3e8c3b2876b00e23d8c08c403f800a0034003914f04e251ec17a8313008e)) (q (ReplayFast.packedGroup 3 0x2400780bb000218dc01b82a102c100160068005000e000c0098009000215c400780bb0322004200bc00d000a00042b880090006001c00780bb012a004c0748011867a005a004c0030012001400180072b6e004400a92750031004600280030026001c0088e912b6e2dfc00e800f0176563c7b38051052600840b64019801a00140018013000e56dc5bf80111d22007400780bb08fa006c1954011800e000c0178000801f1074001806500020044007894d0479003e00680050026001c00794e900c6023400a8445026a168423594a10efe102c8b0842f030e131c7488c311702007405640118242000a007d4e9000e) (ReplayFast.packedGroup 0 0x13000e002c00680050006004c0038017002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45375 : (runProg 6 (evenMask 217) (s45375,get4 s45375 0) p45375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h74 h75 h85 h89 h98 h111 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s45375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3856,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z5000,Z897,Z897⟩,⟨(R u98 Z1749 98),Z6933,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 Z2961 50),Z7486,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z194,Z4166,Z194,Z194⟩,⟨(R u118 Z1134 118),Z5351,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1993,(R Z7055 u75 75),Z1993,Z1993⟩,⟨Z3155,Z7602,Z3155,Z3155⟩⟩,⟨⟨Z348,Z4470,Z348,Z348⟩,⟨(R Z1328 u10 10),(R Z6715 u75 75),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2300,Z7150,Z2300,Z2300⟩,⟨Z3395,(R Z7730 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z4910,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1508,Z6814,Z1508,Z1508⟩,⟨(R u113 Z2617 113),(R Z7374 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5029,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1800,Z6956,Z1800,Z1800⟩,⟨(R Z2997 u114 114),(R Z7508 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z4242,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1165,Z5405,Z1165,Z1165⟩,⟨(R u48 Z2035 48),Z7075,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3234 u47 47),Z7631,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R Z400 u80 80),Z4534,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1372,Z6735,Z1372,Z1372⟩,⟨(R u111 Z2337 111),(R Z7298 u75 75),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3451,Z7795,Z3451,Z3451⟩⟩,⟨⟨Z645,Z4931,Z645,Z645⟩,⟨(R u32 Z1534 32),(R Z6836 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7402,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨(R u116 Z1854 116),(R Z6978 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3049,Z7539,Z3049,Z3049⟩⟩,⟨⟨Z282,Z4310,Z282,Z282⟩,⟨Z1201,Z6047,Z1201,Z1201⟩,⟨(R Z2133 u97 97),(R Z7096 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7663 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 Z489 74),Z4646,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1414 32),(R Z6771 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7320 u75 75) u85 85),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3505,Z7831,Z3505,Z3505⟩⟩,⟨⟨Z671,Z4947,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6867,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2796,(R (R Z7423 u85 85) u89 89),Z2796,Z2796⟩,Z3708⟩⟩,⟨⟨⟨Z165,Z4074,Z165,Z165⟩,⟨(R u116 Z1035 116),Z5241,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1923 u97 97),Z7008,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3115,(R Z7570 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z315,Z4402,Z315,Z315⟩,⟨(R u96 Z1242 96),Z6365,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,(R Z7119 u89 89),Z2209,Z2209⟩,⟨Z3337,(R Z7701 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z524,Z4714,Z524,Z524⟩,⟨(R u96 Z1456 96),Z6792,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2514 113),(R (R Z7342 u75 75) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3542⟩,⟨⟨(R Z748 u47 47),Z4974,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u96 Z1607 96),Z6897,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2840,Z7454,Z2840,Z2840⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z901 50),Z5006,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6938,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2965,(R Z7490 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),Z4190,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1140 118),Z5358,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u111 Z2014 111),(R Z7060 u75 75),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z3179 u54 54),Z7608,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z352,Z4486,Z352,Z352⟩,⟨(R u74 Z1349 74),(R Z6719 u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2312,Z7156,Z2312,Z2312⟩,⟨Z3427,Z7772,Z3427,Z3427⟩⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R Z1516 u85 85),(R (R Z6818 u85 85) u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u116 Z2664 116),(R Z7380 u75 75),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z5035,Z967,Z967⟩,⟨(R Z1814 u97 97),(R Z6960 u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z3006,(R Z7513 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z259,Z4262,Z259,Z259⟩,⟨Z1174,Z5560,Z1174,Z1174⟩,⟨(R u48 Z2044 48),Z7081,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u111 Z3249 111),(R (R Z7636 u85 85) u89 89),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4550,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1377,Z6740,Z1377,Z1377⟩,⟨Z2341,(R Z7305 u75 75),Z2341,Z2341⟩,⟨Z3456,Z7801,Z3456,Z3456⟩⟩,⟨⟨Z650,Z4935,Z650,Z650⟩,⟨(R u96 Z1548 96),Z6849,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 Z2768 118),Z7408,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3668⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,⟨(R Z1015 u52 52),Z5194,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1880,(R Z6983 u89 89),Z1880,Z1880⟩,⟨(R Z3073 u52 52),Z7545,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z293,Z4326,Z293,Z293⟩,⟨(R u32 Z1212 32),(R Z6127 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7103,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3320,(R Z7669 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z497 74),Z4662,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),(R Z6777 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7325 u75 75),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3514,Z7852,Z3514,Z3514⟩⟩,⟨⟨Z695,Z4951,Z695,Z695⟩,⟨(R u32 Z1579 32),Z6880,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2812 u51 51),(R Z7430 u85 85),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3719⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,⟨(R (R Z1064 u17 17) u53 53),Z5327,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1950 u34 34) u54 54),Z7014,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7576 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z322,Z4418,Z322,Z322⟩,⟨Z1255,(R (R Z6449 u85 85) u89 89),Z1255,Z1255⟩,⟨Z2229,(R Z7125 u89 89),Z2229,Z2229⟩,⟨Z3352,(R Z7705 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z531,Z4730,Z531,Z531⟩,⟨Z1466,Z6797,Z1466,Z1466⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z7349 u75 75) u89 89),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3559⟩,⟨⟨(R u111 Z770 111),Z4981,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u32 Z1629 32),(R Z6918 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7461,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5011,Z920,Z920⟩,⟨Z1783,Z6945,Z1783,Z1783⟩,⟨Z2982,Z7497,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z211 1),Z4206,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1149,Z5366,Z1149,Z1149⟩,⟨(R u111 Z2018 111),(R Z7066 u75 75),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z3184 u54 54),Z7614,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z360,Z4502,Z360,Z360⟩,⟨(R Z1355 u89 89),Z6724,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2317 u47 47),Z7169,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3434,Z7778,Z3434,Z3434⟩⟩,⟨⟨Z633,Z4923,Z633,Z633⟩,⟨(R u32 Z1520 32),(R Z6825 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 Z2674 116),(R Z7393 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,Z5046,Z972,Z972⟩,⟨Z1825,Z6967,Z1825,Z1825⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7520 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z267,Z4278,Z267,Z267⟩,⟨Z1192,Z5694,Z1192,Z1192⟩,⟨Z2083,Z7086,Z2083,Z2083⟩,⟨(R u111 Z3253 111),(R (R Z7642 u85 85) u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨(R u1 Z421 1),Z4582,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,Z6746,Z1395,Z1395⟩,⟨(R u48 Z2351 48),(R (R Z7309 u75 75) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,Z7814,Z3464,Z3464⟩⟩,⟨⟨Z654,Z4939,Z654,Z654⟩,⟨(R u96 Z1558 96),Z6855,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u118 Z2780 118),(R Z7412 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3677⟩⟩,⟨⟨⟨Z157,Z4030,Z157,Z157⟩,⟨(R u116 Z1019 116),Z5198,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6989 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z3078 u52 52),Z7551,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z298 u66 66),Z4350,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1219 32),Z6159,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2172 74),(R (R Z7107 u85 85) u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3324,(R Z7682 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4678,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1432 32),(R Z6781 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7331 u75 75),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3522⟩,⟨⟨Z705,Z4960,Z705,Z705⟩,⟨(R u96 Z1599 96),Z6886,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2823,(R Z7435 u89 89),Z2823,Z2823⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,⟨Z1095,Z5337,Z1095,Z1095⟩,⟨(R u118 (R u98 Z1969 98) 118),Z7020,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z3135,(R Z7581 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z329,Z4438,Z329,Z329⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6465 u85 85),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2247 48),Z7138,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3372,(R Z7711 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z538,Z4818,Z538,Z538⟩,⟨Z1481,Z6803,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7362 u75 75),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3566⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4988,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6923 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2927 113),Z7467,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3872,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z934 u66 66) u114 114),Z5017,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6950,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2991,(R (R Z7501 u85 85) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z225 65),Z4226,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1160,Z5390,Z1160,Z1160⟩,⟨Z2022,(R Z7070 u85 85),Z2022,Z2022⟩,⟨(R (R Z3207 u110 110) u128 128),Z7627,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z378,Z4518,Z378,Z378⟩,⟨Z1368,Z6730,Z1368,Z1368⟩,⟨(R u111 Z2333 111),(R Z7293 u75 75),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩,⟨⟨Z639,Z4927,Z639,Z639⟩,⟨(R u32 Z1530 32),(R Z6830 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7397 u75 75),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨(R Z1843 u52 52),(R (R Z6971 u85 85) u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3035,Z7535,Z3035,Z3035⟩⟩,⟨⟨Z272,Z4294,Z272,Z272⟩,⟨(R Z1196 u85 85),Z5853,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7092,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u111 Z3257 111),(R Z7657 u85 85),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4626,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6766 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7316 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3498,Z7827,Z3498,Z3498⟩⟩,⟨⟨Z667,Z4943,Z667,Z667⟩,⟨Z1570,Z6861,Z1570,Z1570⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7419,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3701⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,⟨(R u116 Z1028 116),Z5202,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1918 u97 97),Z7002,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7564,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨(R u96 Z1235 96),(R Z6285 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2193,(R Z7114 u85 85),Z2193,Z2193⟩,⟨Z3328,(R Z7686 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4694,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1446 96),Z6786,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2464 48),(R (R Z7336 u75 75) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3528⟩,⟨⟨Z735,Z4969,Z735,Z735⟩,⟨(R u96 Z1603 96),(R Z6890 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2836,(R Z7441 u89 89),Z2836,Z2836⟩,Z3762⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4146,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1101,Z5345,Z1101,Z1101⟩,⟨Z1981,Z7033,Z1981,Z1981⟩,⟨Z3143,(R Z7587 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z335,Z4454,Z335,Z335⟩,⟨Z1311,(R Z6525 u89 89),Z1311,Z1311⟩,⟨(R u48 Z2254 48),Z7144,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,(R Z7717 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z588 u10 10),Z4905,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1486,(R Z6807 u89 89),Z1486,Z1486⟩,⟨(R u113 Z2613 113),(R Z7368 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨Z883,Z4995,Z883,Z883⟩,⟨(R u96 Z1648 96),(R Z6929 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2942 u89 89),Z7473,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3857,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u50 Z898 50),Z5001,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6934 u85 85),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2962,Z7487,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1137 118),Z5355,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1996,(R (R Z7056 u75 75) u85 85),Z1996,Z1996⟩,⟨Z3156,Z7603,Z3156,Z3156⟩⟩,⟨⟨Z349,Z4474,Z349,Z349⟩,⟨(R Z1330 u10 10),Z6716,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2302,Z7151,Z2302,Z2302⟩,⟨Z3397,(R Z7731 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z618,Z4911,Z618,Z618⟩,⟨(R (R Z1513 u85 85) u89 89),Z6815,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 Z2660 116),(R Z7375 u75 75),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R (R Z959 u17 17) u51 51),Z5030,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1809,Z6957,Z1809,Z1809⟩,⟨(R Z2998 u114 114),(R Z7509 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z244 u85 85),Z4246,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1167,Z5416,Z1167,Z1167⟩,⟨(R u48 Z2038 48),Z7078,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3235 u47 47),Z7632,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4538,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1374,(R Z6736 u85 85),Z1374,Z1374⟩,⟨Z2338,(R Z7299 u75 75),Z2338,Z2338⟩,⟨Z3452,Z7796,Z3452,Z3452⟩⟩,⟨⟨Z646,Z4932,Z646,Z646⟩,⟨(R u32 Z1535 32),(R Z6837 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2718 113),Z7403,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5085,Z991,Z991⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6979 u85 85),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z3050,Z7542,Z3050,Z3050⟩⟩,⟨⟨Z287,Z4314,Z287,Z287⟩,⟨(R u32 Z1203 32),(R Z6053 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2134 u97 97),Z7098,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7664 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z491 74),Z4650,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1418 32),(R Z6772 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7321 u75 75) u89 89),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3506,Z7832,Z3506,Z3506⟩⟩,⟨⟨(R Z692 u10 10),Z4948,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1576 32),Z6868,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2797,(R Z7425 u85 85),Z2797,Z2797⟩,Z3710⟩⟩,⟨⟨⟨Z166,Z4078,Z166,Z166⟩,⟨Z1036,Z5263,Z1036,Z1036⟩,⟨Z1924,Z7009,Z1924,Z1924⟩,⟨Z3121,(R Z7571 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z316,Z4406,Z316,Z316⟩,⟨(R u96 Z1244 96),Z6367,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2212 u47 47),(R Z7120 u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3339,(R Z7702 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z525,Z4718,Z525,Z525⟩,⟨(R u96 Z1457 96),Z6793,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2515 113),(R (R Z7344 u75 75) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3543⟩,⟨⟨(R Z749 u47 47),Z4976,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u96 Z1608 96),Z6898,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2861 u52 52) u54 54),Z7458,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u50 Z902 50),Z5007,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6939,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2966 50),Z7492,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u1 Z205 1),Z4194,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1141 118),Z5360,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2015,(R Z7061 u75 75),Z2015,Z2015⟩,⟨(R Z3180 u54 54),Z7609,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨(R u74 Z1350 74),(R Z6720 u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2313,Z7157,Z2313,Z2313⟩,⟨Z3430,Z7773,Z3430,Z3430⟩⟩,⟨⟨Z630,Z4920,Z630,Z630⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6820 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u116 Z2671 116),(R Z7381 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z968,Z5036,Z968,Z968⟩,⟨(R Z1815 u97 97),Z6962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z3009,(R Z7514 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z261,Z4266,Z261,Z261⟩,⟨Z1180,Z5592,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z7082,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3250,(R (R Z7639 u85 85) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z406,Z4558,Z406,Z406⟩,⟨Z1379,Z6741,Z1379,Z1379⟩,⟨(R Z2346 u110 110),(R Z7306 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3460,Z7802,Z3460,Z3460⟩⟩,⟨⟨Z651,Z4936,Z651,Z651⟩,⟨(R u96 Z1549 96),Z6852,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 Z2774 118),Z7409,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3670⟩⟩,⟨⟨⟨Z153,Z4014,Z153,Z153⟩,⟨Z1016,Z5195,Z1016,Z1016⟩,⟨Z1886,(R Z6984 u89 89),Z1886,Z1886⟩,⟨(R Z3074 u52 52),Z7548,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z294 u66 66),Z4334,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1215 32),Z6141,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7104,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3321,(R Z7670 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z498 74),Z4666,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),(R Z6778 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7328 u75 75),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3515⟩,⟨⟨(R Z697 u10 10),Z4952,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1580 32),Z6881,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7431 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3733⟩⟩,⟨⟨⟨Z174,Z4102,Z174,Z174⟩,⟨(R (R Z1065 u17 17) u53 53),Z5328,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7015,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7577 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z323,Z4422,Z323,Z323⟩,⟨Z1266,(R Z6457 u85 85),Z1266,Z1266⟩,⟨(R u111 Z2232 111),(R Z7126 u89 89),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3353,(R Z7708 u89 89),Z3353,Z3353⟩⟩,⟨⟨Z533,Z4734,Z533,Z533⟩,⟨Z1471,Z6798,Z1471,Z1471⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7350 u75 75) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3560⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4983,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R u32 Z1632 32),(R Z6919 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7464,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3869,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u66 66),Z5013,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6946,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2984,Z7498,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z212 1),Z4210,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1151,Z5367,Z1151,Z1151⟩,⟨Z2019,(R Z7067 u75 75),Z2019,Z2019⟩,⟨(R u118 Z3189 118),Z7615,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z374,Z4506,Z374,Z374⟩,⟨Z1360,Z6727,Z1360,Z1360⟩,⟨(R Z2318 u47 47),Z7170,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3436,Z7779,Z3436,Z3436⟩⟩,⟨⟨Z634,Z4924,Z634,Z634⟩,⟨(R u32 Z1521 32),(R Z6826 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7394 u75 75),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z5055,Z979,Z979⟩,⟨Z1827,Z6968,Z1827,Z1827⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7521 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z268,Z4282,Z268,Z268⟩,⟨Z1193,Z5696,Z1193,Z1193⟩,⟨Z2084,Z7087,Z2084,Z2084⟩,⟨(R u111 Z3254 111),(R Z7652 u85 85),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u1 Z423 1),Z4586,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,Z6747,Z1404,Z1404⟩,⟨(R u48 Z2352 48),(R Z7311 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,Z7815,Z3465,Z3465⟩⟩,⟨⟨Z660,Z4940,Z660,Z660⟩,⟨(R u96 Z1559 96),Z6856,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7414,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3680⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,⟨(R u116 Z1022 116),Z5199,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6990 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 Z3080 116),Z7561,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z299 u66 66),Z4366,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1221 32),(R Z6237 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z7109 u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3325,(R Z7683 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4682,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1440 96),(R Z6782 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3524⟩,⟨⟨(R u74 Z714 74),Z4966,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1600 96),Z6887,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2833,(R Z7436 u89 89),Z2833,Z2833⟩,Z3758⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,⟨Z1096,Z5340,Z1096,Z1096⟩,⟨Z1977,Z7021,Z1977,Z1977⟩,⟨Z3137,(R Z7584 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z330,Z4442,Z330,Z330⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z6477 u85 85),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2248 48),Z7141,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3375,(R Z7714 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4843,Z565,Z565⟩,⟨Z1483,Z6804,Z1483,Z1483⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7363 u75 75),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3574⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4991,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),(R Z6924 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2930 113),Z7470,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3873,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z936,Z5018,Z936,Z936⟩,⟨(R (R Z1791 u33 33) u51 51),Z6951,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R Z2993 u114 114),(R Z7503 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u65 Z227 65),Z4230,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z5394,Z1161,Z1161⟩,⟨(R u111 Z2023 111),(R Z7071 u89 89),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3211,Z7628,Z3211,Z3211⟩⟩,⟨⟨Z379,Z4522,Z379,Z379⟩,⟨Z1369,(R Z6732 u75 75),Z1369,Z1369⟩,⟨(R u111 Z2334 111),(R Z7294 u75 75),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3446,Z7792,Z3446,Z3446⟩⟩,⟨⟨Z640,Z4928,Z640,Z640⟩,⟨(R u32 Z1531 32),(R Z6831 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7398,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,Z5076,Z986,Z986⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6973 u85 85),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3046,Z7536,Z3046,Z3046⟩⟩,⟨⟨Z276,Z4298,Z276,Z276⟩,⟨(R Z1197 u85 85),Z5865,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7093,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z3259 u128 128),(R Z7658 u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4630,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6767 u75 75) u85 85),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2362 48),(R Z7317 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,Z7828,Z3500,Z3500⟩⟩,⟨⟨Z668,Z4944,Z668,Z668⟩,⟨Z1572,Z6862,Z1572,Z1572⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7420,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3703⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,⟨(R u116 Z1030 116),Z5203,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1919 u97 97),Z7005,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3105,Z7566,Z3105,Z3105⟩⟩,⟨⟨Z309,Z4382,Z309,Z309⟩,⟨(R u96 Z1236 96),(R Z6287 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z7115 u85 85),Z2203,Z2203⟩,⟨Z3331,(R Z7687 u85 85),Z3331,Z3331⟩⟩,⟨⟨Z518,Z4698,Z518,Z518⟩,⟨(R u96 Z1450 96),Z6789,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7339 u75 75) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3531⟩,⟨⟨Z741,Z4971,Z741,Z741⟩,⟨(R u96 Z1604 96),Z6892,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2837,(R Z7442 u89 89),Z2837,Z2837⟩,Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4154,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1116,Z5346,Z1116,Z1116⟩,⟨Z1984,Z7035,Z1984,Z1984⟩,⟨Z3147,Z7597,Z3147,Z3147⟩⟩,⟨⟨Z336,Z4458,Z336,Z336⟩,⟨Z1312,Z6585,Z1312,Z1312⟩,⟨(R u48 Z2260 48),Z7145,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,(R Z7727 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z590,Z4907,Z590,Z590⟩,⟨Z1489,Z6809,Z1489,Z1489⟩,⟨(R u113 Z2614 113),(R Z7369 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3594⟩,⟨⟨Z894,Z4996,Z894,Z894⟩,⟨(R u96 Z1649 96),(R Z6930 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2946,Z7483,Z2946,Z2946⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u50 Z899 50),Z5002,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6935 u89 89),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u50 Z2963 50),Z7488,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u1 Z199 1),Z4174,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1138,Z5356,Z1138,Z1138⟩,⟨(R Z2001 u47 47),(R (R Z7057 u75 75) u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3157,Z7604,Z3157,Z3157⟩⟩,⟨⟨Z350,Z4478,Z350,Z350⟩,⟨(R Z1333 u10 10),Z6717,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2303,Z7154,Z2303,Z2303⟩,⟨Z3422,(R Z7732 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z621,Z4913,Z621,Z621⟩,⟨(R (R Z1514 u85 85) u89 89),Z6816,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u116 Z2662 116),(R Z7376 u75 75),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5031,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z6958,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2999,(R Z7510 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨Z1172,Z5534,Z1172,Z1172⟩,⟨(R u48 Z2039 48),Z7079,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3236 u47 47),(R (R Z7634 u85 85) u89 89),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4542,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1375,(R Z6737 u89 89),Z1375,Z1375⟩,⟨Z2339,(R Z7300 u75 75),Z2339,Z2339⟩,⟨Z3454,Z7799,Z3454,Z3454⟩⟩,⟨⟨Z647,Z4933,Z647,Z647⟩,⟨(R u96 Z1546 96),(R Z6838 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2719 113),Z7404,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4002,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z992,Z5087,Z992,Z992⟩,⟨Z1871,(R Z6980 u85 85),Z1871,Z1871⟩,⟨Z3051,Z7543,Z3051,Z3051⟩⟩,⟨⟨Z288,Z4318,Z288,Z288⟩,⟨(R u32 Z1206 32),Z6115,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2135 u97 97),Z7099,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3317,(R Z7665 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z492 74),Z4654,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1419 32),(R Z6775 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7323 u75 75),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3510,Z7849,Z3510,Z3510⟩⟩,⟨⟨(R Z693 u10 10),Z4949,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1577 32),Z6878,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2807,(R Z7426 u85 85),Z2807,Z2807⟩,Z3712⟩⟩,⟨⟨⟨Z167,Z4082,Z167,Z167⟩,⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R (R Z1945 u34 34) u54 54),Z7012,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7574 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z320,Z4410,Z320,Z320⟩,⟨(R u96 Z1245 96),(R Z6401 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u111 Z2226 111),(R Z7121 u89 89),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3341,(R Z7703 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z529,Z4722,Z529,Z529⟩,⟨(R u96 Z1458 96),(R Z6794 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2517 113),(R (R Z7345 u75 75) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3555⟩,⟨⟨(R u111 Z765 111),Z4978,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1624,Z6899,Z1624,Z1624⟩,⟨(R Z2865 u52 52),Z7459,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3863,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u50 Z903 50),Z5009,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1765,Z6943,Z1765,Z1765⟩,⟨Z2973,Z7493,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z206 1),Z4198,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1142 u85 85),Z5362,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,(R Z7064 u75 75),Z2016,Z2016⟩,⟨Z3181,Z7610,Z3181,Z3181⟩⟩,⟨⟨Z354,Z4494,Z354,Z354⟩,⟨(R u74 Z1352 74),Z6722,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2314,Z7167,Z2314,Z2314⟩,⟨Z3432,Z7774,Z3432,Z3432⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6821 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u116 Z2672 116),(R Z7382 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z969,Z5042,Z969,Z969⟩,⟨(R Z1817 u97 97),Z6963,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z3018,(R Z7515 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z262,Z4270,Z262,Z262⟩,⟨Z1181,Z5603,Z1181,Z1181⟩,⟨(R u48 Z2048 48),(R Z7083 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u111 Z3251 111),(R (R Z7640 u85 85) u89 89),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R u1 Z417 1),Z4566,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1380,Z6744,Z1380,Z1380⟩,⟨(R u48 Z2349 48),(R Z7307 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3462,Z7812,Z3462,Z3462⟩⟩,⟨⟨Z652,Z4937,Z652,Z652⟩,⟨(R u96 Z1556 96),Z6853,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 Z2775 118),Z7410,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3672⟩⟩,⟨⟨⟨Z154,Z4018,Z154,Z154⟩,⟨Z1017,Z5196,Z1017,Z1017⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6985 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3075,Z7549,Z3075,Z3075⟩⟩,⟨⟨(R Z295 u66 66),Z4338,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1216 32),Z6143,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z2170 98),Z7105,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3322,(R Z7671 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z501 74),Z4670,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z6779,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7329 u75 75),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3519⟩,⟨⟨(R u74 Z702 74),Z4956,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1581 32),Z6882,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2815,(R Z7432 u85 85),Z2815,Z2815⟩,Z3735⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,⟨(R (R Z1067 u17 17) u53 53),Z5332,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u98 Z1957 98),Z7018,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3132,(R Z7579 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z325,Z4426,Z325,Z325⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6459 u85 85),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z7127 u89 89),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3355,(R Z7709 u89 89),Z3355,Z3355⟩⟩,⟨⟨Z534,Z4737,Z534,Z534⟩,⟨Z1477,Z6799,Z1477,Z1477⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R Z7351 u75 75) u89 89),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z3561⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1635 32),(R (R Z6920 u75 75) u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2921 113),Z7465,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3870,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z932 u66 66) u114 114),Z5015,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1787 u33 33),(R Z6947 u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2985,Z7499,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z213 1),Z4214,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,Z5368,Z1155,Z1155⟩,⟨(R u111 Z2020 111),Z7068,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u118 Z3193 118),Z7616,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z375,Z4510,Z375,Z375⟩,⟨Z1362,Z6728,Z1362,Z1362⟩,⟨(R Z2319 u47 47),Z7171,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3437,Z7780,Z3437,Z3437⟩⟩,⟨⟨Z637,Z4925,Z637,Z637⟩,⟨(R u32 Z1522 32),(R Z6827 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7395 u75 75),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,Z5057,Z980,Z980⟩,⟨(R (R Z1839 u34 34) u52 52),Z6969,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3026,Z7531,Z3026,Z3026⟩⟩,⟨⟨Z269,Z4286,Z269,Z269⟩,⟨Z1194,Z5738,Z1194,Z1194⟩,⟨(R (R Z2104 u33 33) u57 57),Z7088,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3255,(R Z7653 u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z424 1),Z4598,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6764 u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7312 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,Z7816,Z3467,Z3467⟩⟩,⟨⟨Z665,Z4941,Z665,Z665⟩,⟨(R u96 Z1560 96),Z6859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7415,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3684⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,⟨(R u116 Z1024 116),Z5200,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6991 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 Z3087 116),Z7562,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R u96 Z1229 96),(R (R Z6245 u75 75) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2189,(R Z7110 u85 85),Z2189,Z2189⟩,⟨Z3326,(R Z7684 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4686,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1444 96),Z6784,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u111 Z2453 111),(R (R Z7334 u75 75) u85 85),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3525⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4967,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u96 Z1601 96),Z6888,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2834,(R Z7437 u89 89),Z2834,Z2834⟩,Z3759⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,⟨Z1098,Z5342,Z1098,Z1098⟩,⟨Z1978,Z7031,Z1978,Z1978⟩,⟨Z3138,(R Z7585 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z331,Z4446,Z331,Z331⟩,⟨Z1307,(R Z6483 u85 85),Z1307,Z1307⟩,⟨(R u48 Z2249 48),Z7142,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,(R Z7715 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z573,Z4854,Z573,Z573⟩,⟨Z1484,Z6805,Z1484,Z1484⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7366 u75 75),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1644 96),(R Z6925 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2933 113),Z7471,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5019,Z941,Z941⟩,⟨Z1796,Z6952,Z1796,Z1796⟩,⟨(R Z2994 u114 114),(R Z7504 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u65 Z231 65),Z4234,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1162,Z5397,Z1162,Z1162⟩,⟨(R Z2026 u104 104),Z7073,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3222,Z7629,Z3222,Z3222⟩⟩,⟨⟨Z380,Z4526,Z380,Z380⟩,⟨Z1370,Z6733,Z1370,Z1370⟩,⟨(R u111 Z2335 111),(R (R Z7295 u75 75) u85 85),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3447,Z7793,Z3447,Z3447⟩⟩,⟨⟨Z643,Z4929,Z643,Z643⟩,⟨(R u32 Z1532 32),(R Z6832 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7399 u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5078,Z988,Z988⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6974 u85 85),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z3047,Z7537,Z3047,Z3047⟩⟩,⟨⟨Z277,Z4302,Z277,Z277⟩,⟨(R Z1198 u85 85),(R Z5981 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7094,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7659 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u65 Z450 65),Z4634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z6768 u75 75) u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7318 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3501,Z7829,Z3501,Z3501⟩⟩,⟨⟨Z669,Z4945,Z669,Z669⟩,⟨(R u32 Z1573 32),Z6865,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2787,Z7421,Z2787,Z2787⟩,Z3704⟩⟩,⟨⟨⟨Z163,Z4066,Z163,Z163⟩,⟨(R u116 Z1031 116),Z5205,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u97 97),Z7006,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z3108,(R (R Z7567 u85 85) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z310,Z4390,Z310,Z310⟩,⟨(R u96 Z1238 96),Z6295,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z7116 u85 85),Z2204,Z2204⟩,⟨Z3333,(R Z7697 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨(R u96 Z1451 96),Z6790,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2511 113),(R (R Z7340 u75 75) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3533⟩,⟨⟨Z745,Z4972,Z745,Z745⟩,⟨(R u96 Z1605 96),Z6893,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2838,(R Z7443 u89 89),Z2838,Z2838⟩,Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1121 u54 54),Z5347,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1989,(R Z7053 u75 75),Z1989,Z1989⟩,⟨Z3152,Z7598,Z3152,Z3152⟩⟩,⟨⟨Z346,Z4462,Z346,Z346⟩,⟨Z1314,Z6599,Z1314,Z1314⟩,⟨(R u48 Z2261 48),Z7148,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,(R Z7728 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z591 u10 10),Z4908,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1490,Z6810,Z1490,Z1490⟩,⟨(R u113 Z2615 113),(R Z7370 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3595⟩,⟨⟨Z895,Z4997,Z895,Z895⟩,⟨(R u96 Z1652 96),(R Z6931 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2958,Z7484,Z2958,Z2958⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z900,Z5004,Z900,Z900⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6937,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2964 50),(R Z7489 u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1139 118),Z5357,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2002 u47 47),(R Z7059 u75 75),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3158,Z7605,Z3158,Z3158⟩⟩,⟨⟨Z351,Z4482,Z351,Z351⟩,⟨(R u74 Z1347 74),Z6718,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2304,Z7155,Z2304,Z2304⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩,⟨⟨Z622,Z4915,Z622,Z622⟩,⟨(R Z1515 u89 89),Z6817,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u116 Z2663 116),(R Z7379 u75 75),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5033,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1813 u97 97),(R Z6959 u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z3005,(R Z7511 u85 85),Z3005,Z3005⟩⟩,⟨⟨Z250,Z4258,Z250,Z250⟩,⟨Z1173,Z5537,Z1173,Z1173⟩,⟨(R u48 Z2041 48),Z7080,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3248,(R (R Z7635 u85 85) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4546,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1376,Z6739,Z1376,Z1376⟩,⟨Z2340,(R Z7304 u75 75),Z2340,Z2340⟩,⟨Z3455,Z7800,Z3455,Z3455⟩⟩,⟨⟨Z648,Z4934,Z648,Z648⟩,⟨(R u96 Z1547 96),Z6848,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2724 113),Z7407,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3666⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R Z1014 u52 52),Z5193,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1873,(R Z6981 u85 85),Z1873,Z1873⟩,⟨Z3052,Z7544,Z3052,Z3052⟩⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨(R u32 Z1210 32),(R Z6121 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,Z7100,Z2136,Z2136⟩,⟨Z3319,(R Z7666 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z495 74),Z4658,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1420 32),(R Z6776 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7324 u75 75),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3512,Z7850,Z3512,Z3512⟩⟩,⟨⟨(R Z694 u10 10),Z4950,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1578 32),Z6879,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7427 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3713⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,⟨(R Z1063 u17 17),Z5319,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z1946 u34 34),Z7013,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7575 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z321,Z4414,Z321,Z321⟩,⟨(R u96 Z1247 96),Z6433,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 Z2227 111),(R Z7124 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3351,(R Z7704 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z530,Z4726,Z530,Z530⟩,⟨Z1463,(R Z6795 u89 89),Z1463,Z1463⟩,⟨(R u113 Z2519 113),(R (R Z7346 u75 75) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩,⟨⟨(R u111 Z766 111),Z4979,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u32 Z1627 32),Z6900,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7460,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u17 17),Z5010,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1770,Z6944,Z1770,Z1770⟩,⟨Z2976,Z7494,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z207 1),Z4202,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5365,Z1148,Z1148⟩,⟨(R u111 Z2017 111),(R Z7065 u75 75),(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨(R Z3182 u54 54),Z7611,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z359,Z4498,Z359,Z359⟩,⟨(R u74 Z1353 74),Z6723,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2315,Z7168,Z2315,Z2315⟩,⟨Z3433,Z7775,Z3433,Z3433⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨Z1519,(R Z6822 u85 85),Z1519,Z1519⟩,⟨(R u116 Z2673 116),(R Z7392 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,Z5044,Z970,Z970⟩,⟨Z1818,Z6964,Z1818,Z1818⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7518 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z263,Z4274,Z263,Z263⟩,⟨Z1184,Z5657,Z1184,Z1184⟩,⟨(R u48 Z2050 48),(R Z7084 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3252,(R (R Z7641 u85 85) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u1 Z420 1),Z4570,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1385,Z6745,Z1385,Z1385⟩,⟨(R u48 Z2350 48),(R (R Z7308 u75 75) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,Z7813,Z3463,Z3463⟩⟩,⟨⟨Z653,Z4938,Z653,Z653⟩,⟨(R u96 Z1557 96),Z6854,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 Z2776 118),(R Z7411 u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3675⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,⟨Z1018,Z5197,Z1018,Z1018⟩,⟨(R Z1893 u33 33),(R Z6988 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z3077 u52 52),Z7550,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z296 u66 66),Z4346,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1218 32),Z6153,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7106,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3323,(R Z7672 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z504 74),Z4674,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z6780,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7330 u75 75),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3521⟩,⟨⟨(R u74 Z703 74),Z4958,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1582 32),Z6883,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2822,(R Z7433 u85 85),Z2822,Z2822⟩,Z3741⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,⟨(R (R Z1068 u17 17) u53 53),Z5334,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u118 Z1960 118),Z7019,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3134,(R Z7580 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z326,Z4430,Z326,Z326⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z6461 u85 85),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2243 48),Z7137,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,(R Z7710 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z536,Z4743,Z536,Z536⟩,⟨Z1480,Z6802,Z1480,Z1480⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z7352 u75 75) u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3564⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4986,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1639 32),(R (R Z6921 u75 75) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2924 113),Z7466,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3871,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z933 u66 66) u114 114),Z5016,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6948 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2988,Z7500,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z221 65),Z4222,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1159,Z5379,Z1159,Z1159⟩,⟨(R u111 Z2021 111),Z7069,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u118 Z3202 118),Z7617,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z377,Z4514,Z377,Z377⟩,⟨Z1363,Z6729,Z1363,Z1363⟩,⟨(R u111 Z2332 111),Z7172,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3443,Z7781,Z3443,Z3443⟩⟩,⟨⟨Z638,Z4926,Z638,Z638⟩,⟨(R u32 Z1523 32),(R Z6828 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7396 u75 75),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,Z5074,Z984,Z984⟩,⟨(R Z1840 u34 34),Z6970,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z3032,Z7532,Z3032,Z3032⟩⟩,⟨⟨Z270,Z4290,Z270,Z270⟩,⟨(R Z1195 u85 85),Z5746,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2105 u33 33),Z7091,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u111 Z3256 111),(R Z7656 u85 85),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u1 Z426 1),Z4618,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1408 u89 89),(R Z6765 u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2360 48),(R Z7313 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩,⟨⟨Z666,Z4942,Z666,Z666⟩,⟨(R u96 Z1561 96),Z6860,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7416,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3699⟩⟩,⟨⟨⟨Z160,Z4046,Z160,Z160⟩,⟨(R u116 Z1025 116),Z5201,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1911,Z7001,Z1911,Z1911⟩,⟨(R u116 Z3093 116),Z7563,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z305,Z4374,Z305,Z305⟩,⟨(R u96 Z1232 96),(R Z6267 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2191,(R Z7111 u85 85),Z2191,Z2191⟩,⟨Z3327,(R Z7685 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4690,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z6785,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2463 48),(R (R Z7335 u75 75) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3527⟩,⟨⟨Z724,Z4968,Z724,Z724⟩,⟨(R u96 Z1602 96),(R Z6889 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2835,(R Z7440 u89 89),Z2835,Z2835⟩,Z3760⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1100,Z5344,Z1100,Z1100⟩,⟨Z1980,Z7032,Z1980,Z1980⟩,⟨Z3141,(R Z7586 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z334,Z4450,Z334,Z334⟩,⟨Z1309,(R Z6485 u85 85),Z1309,Z1309⟩,⟨(R u48 Z2253 48),Z7143,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,(R Z7716 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨Z1485,(R Z6806 u85 85),Z1485,Z1485⟩,⟨(R u113 Z2612 113),(R Z7367 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4994,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1645 96),(R Z6928 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2936 113),Z7472,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u17 17),Z5020,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1798,Z6955,Z1798,Z1798⟩,⟨(R Z2996 u114 114),(R Z7505 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u65 Z233 65),Z4238,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨(R u48 Z2032 48),Z7074,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3233,Z7630,Z3233,Z3233⟩⟩,⟨⟨Z385,Z4530,Z385,Z385⟩,⟨Z1371,Z6734,Z1371,Z1371⟩,⟨(R u111 Z2336 111),(R (R Z7296 u75 75) u89 89),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3449,Z7794,Z3449,Z3449⟩⟩,⟨⟨Z644,Z4930,Z644,Z644⟩,⟨(R u32 Z1533 32),(R Z6835 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7400 u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5080,Z989,Z989⟩,⟨(R u98 Z1848 98),(R Z6975 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3048,Z7538,Z3048,Z3048⟩⟩,⟨⟨Z281,Z4306,Z281,Z281⟩,⟨(R Z1200 u85 85),Z6043,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2131 u97 97),(R Z7095 u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7660 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z488 74),Z4642,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1413,(R Z6770 u75 75),Z1413,Z1413⟩,⟨(R u48 Z2364 48),(R Z7319 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,Z7830,Z3503,Z3503⟩⟩,⟨⟨Z670,Z4946,Z670,Z670⟩,⟨(R u32 Z1574 32),Z6866,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2795,Z7422,Z2795,Z2795⟩,Z3706⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,⟨(R u116 Z1034 116),Z5235,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u97 97),Z7007,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3109,(R Z7569 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z314,Z4398,Z314,Z314⟩,⟨(R u96 Z1241 96),(R Z6301 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R Z7117 u85 85),Z2205,Z2205⟩,⟨Z3335,(R Z7698 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z522,Z4706,Z522,Z522⟩,⟨(R u96 Z1452 96),Z6791,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2512 113),(R (R Z7341 u75 75) u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩,⟨⟨(R Z747 u47 47),Z4973,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u96 Z1606 96),Z6894,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2839,Z7453,Z2839,Z2839⟩,Z3780⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4162,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1133,Z5349,Z1133,Z1133⟩,⟨Z1990,(R Z7054 u75 75),Z1990,Z1990⟩,⟨Z3153,Z7601,Z3153,Z3153⟩⟩,⟨⟨Z347,Z4466,Z347,Z347⟩,⟨Z1316,Z6713,Z1316,Z1316⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,⟨Z3394,(R Z7729 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u74 Z605 74),Z4909,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1502,Z6811,Z1502,Z1502⟩,⟨(R u113 Z2616 113),(R Z7373 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨(R u50 Z896 50),Z4999,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6932,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2959,Z7485,Z2959,Z2959⟩,Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45375 ok45375)
