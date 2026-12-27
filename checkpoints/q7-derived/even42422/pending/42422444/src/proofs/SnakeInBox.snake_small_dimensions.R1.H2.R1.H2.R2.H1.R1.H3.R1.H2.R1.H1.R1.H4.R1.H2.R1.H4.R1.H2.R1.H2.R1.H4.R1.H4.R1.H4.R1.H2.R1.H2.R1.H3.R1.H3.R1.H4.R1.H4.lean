import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s30723 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 161631833538599) (lf 9371657643955939688476) (lf 161631833538599) (lf 161631833538599)) (node (lf 963883583378350214) (lf 1107960283043086344) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 942187) (lf 909835981346619442) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9371927876426256826426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104534087) (lf 9076689873965052117004) (lf 52232104534087) (lf 52232104534087)) (lf 69826975031351)) (node (node (lf 114908697059465) (lf 963862690173468712) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 1098956383061966862) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 7305649328194964455450) (lf 16443416773) (lf 16443416773)) (lf 14020102025498824769596)) (node (node (lf 120407194837147) (lf 119857707090010) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 1157559257807093828) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 9076680879959936892964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 8043564129339985739806) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 6051171644292049518604) (lf 14564270279) (lf 14564270279)) (node (lf 1671340) (lf 9002920943954426413126) (lf 1671340) (lf 1671340))) (node (node (lf 112711552868493) (lf 963859940119330832) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1144031961552912470) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 9224065669270903930894) (lf 14966972615) (lf 14966972615)) (lf 1144050111280234678)) (node (node (lf 14295670937) (lf 963865988708352046) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 1157533966220705818) (lf 16711622837) (lf 16711622837)) (node (lf 1761479) (lf 7453250302382673575962) (lf 1761479) (lf 1761479)) (lf 9445881521099733975230)) (node (node (lf 10537361549) (lf 8043465042451602014224) (lf 10537361549) (lf 10537361549)) (node (lf 12819226783) (lf 630578717978099720) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9076563787469136674854) (lf 14832803997) (lf 14832803997)) (lf 3211559))) (node (node (node (lf 1188989885655154697) (lf 3441009) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1400875) (lf 9371927861033094037534) (lf 1400875) (lf 1400875)) (node (lf 1486246157188972619) (lf 6125057699778824273932) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8255348851)) (node (node (lf 96216999387275) (lf 89620399128600) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 765686706262515720) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 9076545759876487626766) (lf 14027448465) (lf 14027448465)) (lf 69827377979483)) (node (node (lf 12282224775) (lf 837769597188259894) (lf 12282224775) (lf 12282224775)) (node (lf 103916399583387) (lf 1157533966891794468) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901657) (lf 9002902905366661087258) (lf 8120901657) (lf 8120901657)) (lf 3482023)) (node (node (lf 122606218076303) (lf 6346382606463792283672) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 6125012661583527231496) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 9224263840848648126502) (lf 17114587355) (lf 17114587355)) (lf 3309875))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 837768494254080052) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 7453250294686092181516) (lf 121509793849541) (lf 121509793849541)) (lf 13724936103172250681396)) (node (node (lf 7600842271574581174406) (lf 837759151492251678) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363716799950966136868) (lf 1157533965281181708) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531274456747122756) (lf 9002893891570336563214) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 140204713140467)) (node (node (lf 14563877001) (lf 1144024267454660680) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 882798990016725025) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955624935450) (lf 9224119724561060380708) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 1400995) (lf 7600770210677578252312) (lf 1400995) (lf 1400995)) (node (lf 178126521466949) (lf 747672308289945608) (lf 178126521466949) (lf 178126521466949)) (node (lf 663585) (lf 9076680883258471776298) (lf 663585) (lf 663585)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 9371783744745506291740) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 9002893888271801679880) (lf 1646665) (lf 1646665)) (node (lf 16711753897) (lf 1098989367538040882) (lf 16711753897) (lf 16711753897))) (node (node (lf 1206988891270283277) (lf 734170311808974864) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 1144024264971518024) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322848423588720623630) (lf 9224281840953506480140) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13798732086116386258998)) (node (node (lf 6493974569610265067656) (lf 1144006675268616232) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 747682203089248282) (lf 3825639465) (lf 3825639465)) (node (lf 1540282755513507910) (lf 9224110711864247484442) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 16980353213)) (node (node (lf 102815008776331) (lf 136350381572208) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 1157562556476244038) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 9224263839749136498724) (lf 6241869853) (lf 6241869853)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 9371765731446508404766) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270277) (lf 7305550241306580729868) (lf 14564270277) (lf 14564270277)) (node (lf 2080974) (lf 9224471024023693590598) (lf 2080974) (lf 2080974))) (node (node (lf 7527046280383705464964) (lf 1134996725959720976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9372063002007264231514) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 7231862345302922264590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710259286072)) (node (node (lf 14295670917) (lf 1144009973803499566) (lf 14295670917) (lf 14295670917)) (node (lf 1531963) (lf 1157559254988521498) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 882790193923768346) (lf 16577716439) (lf 16577716439)) (lf 1056889)) (node (node (lf 12684861581) (lf 6862900443329807499280) (lf 12684861581) (lf 12684861581)) (node (lf 516153) (lf 9224002615577585745928) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 909818389160411174) (lf 1826911) (lf 1826911)) (lf 3424553))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130966965370923) (lf 9371765736944066543656) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119860593524939) (lf 7453223273088327909388) (lf 119860593524939) (lf 119860593524939)) (lf 8255332403)) (node (node (lf 113810124972175) (lf 810737553593761820) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691421747) (lf 1157559253780561928) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 7305676343195658960910) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727732002875)) (node (node (lf 117658348617862) (lf 1144014371850010678) (lf 117658348617862) (lf 117658348617862)) (node (lf 138001260044443) (lf 765703206922960934) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 9076707896060143026202) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 7526974227183351070744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 7453178234893030866952) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 9076897053841562697766) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 7379454317793767399556) (lf 3244411) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 9372080995515052818484) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 882782497342373900) (lf 121509793849485) (lf 121509793849485)) (lf 139104933028021)) (node (node (lf 26939175854093) (lf 954852741804097566) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 725164211931660302) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 9002902898769591320590) (lf 16443449557) (lf 16443449557)) (lf 139105067229371)) (node (node (lf 2080612379) (lf 981897979403911246) (lf 2080612379) (lf 2080612379)) (node (lf 12685107381) (lf 909820588183601185) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 7453250307880231714852) (lf 16846135515) (lf 16846135515)) (lf 3490065)) (node (node (lf 160531650773029) (lf 9297870665461944008728) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965060) (lf 9224119709167897591816) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827025) (lf 9076689890457726533674) (lf 1827025) (lf 1827025)) (lf 3162439)))) (node (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 9298140883638609985564) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 9002902895471056437256) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644636840) (lf 1126034055449444402) (lf 16644636840) (lf 16644636840))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702699) (lf 1144027563506401358) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 6125012664882062114830) (lf 14027448519) (lf 14027448519)) (lf 136905775308983)) (node (node (lf 7674638256168252833928) (lf 963864889196724268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 765696601867165722) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 7305658335394219212826) (lf 16577667287) (lf 16577667287)) (lf 115457138711704186634616894)) (node (node (lf 981871590655615114) (lf 1144052854756982908) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 1126010965704917025) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 9076897052742051069988) (lf 6241755165) (lf 6241755165)) (lf 3522847))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 11342766217) (lf 8043699237328807100446) (lf 11342766217) (lf 11342766217)) (node (lf 14564270217) (lf 6272586616372495335436) (lf 14564270217) (lf 14564270217)) (node (lf 17047339182) (lf 9224480033421971603530) (lf 17047339182) (lf 17047339182))) (node (node (lf 43432789811215) (lf 774708756306296856) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288703017) (lf 9372081032898448162936) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 9076536752677232869390) (lf 7583965263) (lf 7583965263)) (lf 16712130777)) (node (node (lf 116560313385092) (lf 918833290969448500) (lf 116560313385092) (lf 116560313385092)) (node (lf 34638576050203) (lf 1157516374705487908) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 1107970178647736346) (lf 5973401673) (lf 5973401673)) (lf 2105593)) (node (node (lf 10551960966121102983182) (lf 9297870661063897497616) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 466993) (lf 6272532570977943535624) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 7305793449980110340134) (lf 6376054863) (lf 6376054863)) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3162487) (lf 84122371432581) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 1144008871808729132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 7231871351402665394188) (lf 1679437) (lf 1679437)) (lf 16846348531)) (node (node (lf 113811198697611) (lf 963859940924637212) (lf 113811198697611) (lf 113811198697611)) (node (lf 7717969971) (lf 725164211797442572) (lf 7717969971) (lf 7717969971)) (node (lf 16309248215) (lf 882783596854001678) (lf 16309248215) (lf 16309248215)) (lf 69827243630683)) (node (node (lf 1253401) (lf 954865386523361338) (lf 1253401) (lf 1253401)) (node (lf 1126003273486385306) (lf 141298384650278) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885001) (lf 9224480007033692536858) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 270361) (lf 9297861658262689251352) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 6125057697579801018376) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 891806189405749290) (lf 778329) (lf 778329)) (lf 3408193))) (node (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 9371846809433940754486) (lf 11611234469) (lf 11611234469)) (node (lf 14832738501) (lf 1107962482066341900) (lf 14832738501) (lf 14832738501)) (lf 1135043461982863540)) (node (node (lf 44533509398537) (lf 1116982328389730334) (lf 44533509398537) (lf 44533509398537)) (node (lf 65425170161715) (lf 1157515273717448718) (lf 65425170161715) (lf 65425170161715)) (node (lf 1810645) (lf 9076707889463073259534) (lf 1810645) (lf 1810645)) (lf 1144052860663316666)) (node (node (lf 6107144219) (lf 963886879429279828) (lf 6107144219) (lf 6107144219)) (node (lf 12685058221) (lf 1107978974740693025) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 882795691481907236) (lf 14967070923) (lf 14967070923)) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 9372062965723380514840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 9224281857446180896810) (lf 1810641) (lf 1810641)) (lf 3293511)))) (node (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 9372080982320913285148) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 9076707886164538376200) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 9224281871739832057924) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093899) (lf 837759150552727568) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452199) (lf 9371927890719907987540) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 7305604285601620901902) (lf 113813078204559) (lf 113813078204559)) (lf 1144050661371822294)) (node (node (lf 12147990681) (lf 900815593925050414) (lf 12147990681) (lf 12147990681)) (node (lf 12416639129) (lf 84671052791834) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 9224119719063502241818) (lf 16577667287) (lf 16577667287)) (lf 17114816703)) (node (node (lf 1286173) (lf 6420151563962208682000) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 5682227753418909384712) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 7231889380094826070054) (lf 16980353243) (lf 16980353243)) (lf 3260709))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524453) (lf 8043744273325080887326) (lf 12416524453) (lf 12416524453)) (node (lf 58829174317131) (lf 7453178237092054122508) (lf 58829174317131) (lf 58829174317131)) (lf 1657395039200477232)) (node (node (lf 1216014782356914191) (lf 837759151089598488) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7583703057) (lf 1157503178686709768) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 7231871352502177021966) (lf 5436416017) (lf 5436416017)) (lf 136905641107641)) (node (node (lf 14429708441) (lf 98966986162228) (lf 14429708441) (lf 14429708441)) (node (lf 67623924949019) (lf 90168610930724) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 9002893898167406329882) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 10671579279) (lf 1143993478645940240) (lf 10671579279) (lf 10671579279)) (node (lf 1564861) (lf 9002650693891923230728) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 9224254833649393369126) (lf 6375989279) (lf 6375989279)) (lf 3391789))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199679471754) (lf 1144009971320356910) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052440094493458444) (lf 9224119711366920847372) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 68727597867093)) (node (node (lf 6420178585566483398790) (lf 1144003926019784732) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834789) (lf 765688905285771276) (lf 33538661834789) (lf 33538661834789)) (node (lf 16242131158) (lf 1107963581577969678) (lf 16242131158) (lf 16242131158)) (lf 67627146502203)) (node (node (lf 1253513) (lf 1116994973108994106) (lf 1253513) (lf 1253513)) (node (lf 4094124061) (lf 909818392851595302) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978123) (lf 7305658340891777351716) (lf 67626206978123) (lf 67626206978123)) (lf 3293453)) (node (node (lf 1319065) (lf 6641539518842936737816) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 7453223270889304653832) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 1125993373518676010) (lf 761937) (lf 761937)) (lf 3522881))) (node (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 11879686285) (lf 9372062982216054931510) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9002893890470824935436) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 82209907429036952849055752) (lf 837761900606865448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 78073983025166) (lf 12819292327) (lf 12819292327)) (node (lf 14564368581) (lf 6125057707475405668378) (lf 14564368581) (lf 14564368581)) (lf 68727732084797)) (node (node (lf 50031738740763) (lf 117658683834454) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 111059332055090) (lf 16980091053) (lf 16980091053)) (node (lf 16846119115) (lf 1107975676205875236) (lf 16846119115) (lf 16846119115)) (lf 3490073)) (node (node (lf 1368103) (lf 6862900449926877265948) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 882780298319118344) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 909834881834975282) (lf 2105561) (lf 2105561)) (lf 3244363))))) (node (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263121064070) (lf 1125974681821003784) (lf 113263121064070) (lf 113263121064070)) (node (lf 23757471850) (lf 1098987168514752562) (lf 23757471850) (lf 23757471850))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1144016568390123578) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9224263826554996965388) (lf 43435743043599) (lf 43435743043599)) (lf 13798732086666477846614)) (node (node (lf 114910844559503) (lf 981877088682983464) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655849) (lf 1157559254183215118) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 7453223280784909303834) (lf 1761367) (lf 1761367)) (lf 16980599029)) (node (node (lf 102814874558603) (lf 1117012565295038554) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 909835981346619425) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9224254832549881741348) (lf 6241869909) (lf 6241869909)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335525) (lf 8043591150937750011934) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512009) (lf 6124958620587021942796) (lf 13490512009) (lf 13490512009)) (node (lf 16913105068) (lf 9076707920249398837318) (lf 16913105068) (lf 16913105068))) (node (node (lf 112711552966797) (lf 981874338628845584) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419407) (lf 9372062999808240975958) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 6125057700878335901710) (lf 122609439662223) (lf 122609439662223)) (lf 2039929)) (node (node (lf 12147990661) (lf 981880387217866798) (lf 12147990661) (lf 12147990661)) (node (lf 12416524441) (lf 909811792090505242) (lf 12416524441) (lf 12416524441)) (node (lf 2023639) (lf 9002776804577094483994) (lf 2023639) (lf 2023639)) (lf 2105473)) (node (node (lf 12684861595) (lf 9297843639466133225488) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 7305541231908302716936) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 9224137740059081523238) (lf 16980353229) (lf 16980353229)) (lf 3260711))) (node (node (node (lf 1188989886728896521) (lf 3457393) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 32438747504683) (lf 1144001175227334686) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 6272631652368769122316) (lf 120410416455883) (lf 120410416455883)) (lf 7852679219)) (node (node (lf 113809185431691) (lf 734173611149213724) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 74770146402312) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9224119712466432475150) (lf 14027432137) (lf 14027432137)) (lf 69827377979451)) (node (node (lf 14429708423) (lf 900819991971561526) (lf 14429708423) (lf 14429708423)) (node (lf 138001394393243) (lf 1157536165915082788) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 9076689881661633511450) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 122608365592731) (lf 6420169582758764707864) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548473) (lf 6272586614173472079880) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 9002920926362240368678) (lf 14967070879) (lf 14967070879)) (lf 3326259))) (node (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898317) (lf 9371900851529957670964) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980293) (lf 9002776796880513089548) (lf 13758980293) (lf 13758980293)) (lf 13724918087124272185396)) (node (node (lf 7600842271574514024582) (lf 900809546275553310) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 1157559254048997388) (lf 12416622757) (lf 12416622757)) (node (lf 1531287651155116117) (lf 9076680867865308987406) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 140204713140443)) (node (node (lf 14564139161) (lf 112161125695564) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 1157532867782803498) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185242) (lf 765702099962249252) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3293455)) (node (node (lf 1351717) (lf 8043492068447412797464) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7305658325498614562824) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 9224254835848416624682) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 9371900838335818137628) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453701) (lf 9076680864566774104072) (lf 44535120453701) (lf 44535120453701)) (node (lf 2031816) (lf 1107996566926999602) (lf 2031816) (lf 2031816))) (node (node (lf 1207006483456327693) (lf 734172510832263184) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 9372062992111659581512) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720590862) (lf 9224470992137856385036) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140204444672243)) (node (node (lf 7674566190327676371080) (lf 837764099630121004) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 747686059164614682) (lf 3825639449) (lf 3825639449)) (node (lf 1540295950055702615) (lf 6272640667264605274138) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 9445872513900345000124)) (node (node (lf 120407194820747) (lf 138549404860528) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 1098989367538040865) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 9002920925262728740900) (lf 6241820749) (lf 6241820749)) (lf 3440927))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 119310502109321) (lf 7453124193896525578252) (lf 119310502109321) (lf 119310502109321)) (node (lf 2080942) (lf 9224480031222948347974) (lf 2080942) (lf 2080942))) (node (node (lf 7527046286980775231620) (lf 734172511369134104) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 9372081016405773746266) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 7305649321597894688782) (lf 1712209) (lf 1712209)) (lf 13872528070710125068344)) (node (node (lf 98966516727940) (lf 819754099167117364) (lf 98966516727940) (lf 98966516727940)) (node (lf 67624059232307) (lf 1107974029354909722) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577650887) (lf 891797393312727066) (lf 16577650887) (lf 16577650887)) (lf 1056881)) (node (node (lf 14832345229) (lf 7526983229984559317008) (lf 14832345229) (lf 14832345229)) (node (lf 516145) (lf 5682236760618164142088) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 1098969576328544294) (lf 6376087639) (lf 6376087639)) (lf 3457321))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082665643) (lf 1144006672785473576) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532298) (lf 9224110704167666089996) (lf 113263389532298) (lf 113263389532298)) (lf 16577896691)) (node (node (lf 113811198713999) (lf 819744752848519196) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 1157560353292206088) (lf 3959857203) (lf 3959857203)) (node (lf 14698602709) (lf 7453250295785603809294) (lf 14698602709) (lf 14698602709)) (lf 68727731871803)) (node (node (lf 117659959279768) (lf 900822190994817082) (lf 117659959279768) (lf 117659959279768)) (node (lf 855787295844155546) (lf 765703204775477286) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368585) (lf 9224281848650087874586) (lf 14564368585) (lf 14564368585)) (lf 3211529)) (node (node (lf 1318945) (lf 7600761203478323494936) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9002704737087451774984) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 9224471006431507546150) (lf 17114587343) (lf 17114587343)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3277179) (lf 9597722763) (lf 9597722763)) (node (lf 11879686315) (lf 8043618185729653817398) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 891789696731332620) (lf 13758980237) (lf 13758980237)) (lf 136905641074869)) (node (node (lf 44531361898509) (lf 963859941058854942) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 693632416597884942) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 9076689875064563744782) (lf 1777877) (lf 1777877)) (lf 139105067032763)) (node (node (lf 32437673631771) (lf 113260637323342) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 909820591874850858) (lf 12685107373) (lf 12685107373)) (node (lf 14832853147) (lf 9002776810074652622884) (lf 14832853147) (lf 14832853147)) (lf 3391763)) (node (node (lf 160532187643941) (lf 9371765728147973521432) (lf 160532187643941) (lf 160532187643941)) (node (lf 112163609419908) (lf 765686706799460360) (lf 112163609419908) (lf 112163609419908)) (node (lf 2105567) (lf 9224263843047671382058) (lf 2105567) (lf 2105567)) (lf 3211591)))) (node (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9371927859933582409756) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 9076689871766028861448) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644636840) (lf 1126035154961088562) (lf 16644636840) (lf 16644636840))) (node (node (lf 95117487743115) (lf 783715955024183312) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702695) (lf 9372062995410194464846) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 6272586617472006963214) (lf 114912858267791) (lf 114912858267791)) (lf 140204310421719)) (node (node (lf 417819) (lf 1116987276527599660) (lf 417819) (lf 417819)) (node (lf 8120639513) (lf 765700457674129434) (lf 8120639513) (lf 8120639513)) (node (lf 1777879) (lf 7453232287984164061210) (lf 1777879) (lf 1777879)) (lf 14093889002893577273406)) (node (node (lf 981886983952629915) (lf 5756068777307456864272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 1157560360539963508) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9224471005331995918372) (lf 8389369885) (lf 8389369885)) (lf 3178789))) (node (node (node (lf 1630343) (lf 3228003) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 8043708244528061857822) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 693631311784656908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 202318730371152) (lf 9224480056511715786868) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 43433863553039) (lf 783715955561054232) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703085) (lf 141296773898254) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 9224110705267177717774) (lf 5436465169) (lf 5436465169)) (lf 16712130745)) (node (node (lf 116560313417860) (lf 927840490224205876) (lf 116560313417860) (lf 116560313417860)) (node (lf 67624193450011) (lf 765702099425329185) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 1125984577425653786) (lf 8120901719) (lf 8120901719)) (lf 3187075)) (node (node (lf 10551960982613844549658) (lf 6715425569931664982032) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 466977) (lf 639585917232857096) (lf 466977) (lf 466977)) (node (lf 8523604055) (lf 7453367402570055188518) (lf 8523604055) (lf 8523604055)) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3211639) (lf 92918464454789) (lf 92918464454789)) (node (lf 837765199746654370) (lf 9372062976718496792620) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336231399437) (lf 7305658327697637818380) (lf 42336231399437) (lf 42336231399437)) (lf 2023667)) (node (node (lf 113810124955783) (lf 981874339434151964) (lf 113810124955783) (lf 113810124955783)) (node (lf 7718002739) (lf 738678858970333196) (lf 7718002739) (lf 7718002739)) (node (lf 14631485652) (lf 891790796242960398) (lf 14631485652) (lf 14631485652)) (lf 69827243630651)) (node (node (lf 1261056277933719577) (lf 963872585778118714) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1126004372998013082) (lf 1157532867514368038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 6272640672762163413028) (lf 14564270233) (lf 14564270233)) (lf 3178765)) (node (node (lf 270353) (lf 6198817661073102192664) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 6272631650169745866760) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 909820588183666730) (lf 778321) (lf 778321)) (lf 3440961))) (node (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 12684992683) (lf 9371864823832450269238) (lf 12684992683) (lf 12684992683)) (node (lf 13758931085) (lf 1125976880844259340) (lf 13758931085) (lf 13758931085)) (lf 1117027414004367540)) (node (node (lf 82208726765350394861289480) (lf 1144003926154002462) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633258023) (lf 1157516373229092878) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 9224281842053018107918) (lf 16443416773) (lf 16443416773)) (lf 1135045111048782010)) (node (node (lf 50031738724379) (lf 1117009266760155220) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 1125993373518610465) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 891802890870865956) (lf 16846151899) (lf 16846151899)) (lf 3408153)) (node (node (lf 774711505958748292) (lf 9372080980121890029592) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 47834058006599) (lf 9002776794681489833992) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 9224471008630530801706) (lf 2105565) (lf 2105565)) (lf 3342663)))) (node (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 8043537107742221467678) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 9224281838754483224584) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980222125) (lf 9076897070334237114436) (lf 16980222125) (lf 16980222125))) (node (node (lf 112711552835723) (lf 900809545336029200) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 1144030862041284692) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966972619) (lf 7453178238191565750286) (lf 14966972619) (lf 14966972619)) (lf 1144050661371822262)) (node (node (lf 14295474329) (lf 918829992434565166) (lf 14295474329) (lf 14295474329)) (node (lf 16711622839) (lf 882794047985975322) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 765696602404110362) (lf 14967038151) (lf 14967038151)) (lf 140204578693311)) (node (node (lf 10478164998020239958042) (lf 6862873421732043227152) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 6051162634893771505672) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 7305676356389798494246) (lf 14832853149) (lf 14832853149)) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 981871587702292510) (lf 11342749833) (lf 11342749833)) (node (lf 1486237360290627659) (lf 9002704739286475030540) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1657395039200477232)) (node (node (lf 1216014783430656015) (lf 954852741401444376) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879702701) (lf 725164211529007112) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 7305658328797149446158) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812229816)) (node (node (lf 12282175623) (lf 1116991674574110772) (lf 12282175623) (lf 12282175623)) (node (lf 67623924883483) (lf 1157532867380150308) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385241) (lf 9076680874462378754074) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 12819095707) (lf 9372062961325334003728) (lf 12819095707) (lf 12819095707)) (node (lf 1564857) (lf 9076437670186895654920) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 7453376409769309945894) (lf 8523603999) (lf 8523603999)) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 765688905822715916) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867061)) (node (node (lf 7600770206283894702214) (lf 756694358199435294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 76969169657868) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1125977980355887118) (lf 1744981) (lf 1744981)) (lf 114248139091603013227069498)) (node (node (lf 1515673) (lf 1135009371618508858) (lf 1515673) (lf 1515673)) (node (lf 8389107771) (lf 1157559255793827878) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 7453232293481722200100) (lf 51133398212635) (lf 51133398212635)) (lf 3326221)) (node (node (lf 1319057) (lf 6862900447727854010392) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9076536749378697986056) (lf 46734412161093) (lf 46734412161093)) (node (lf 761889) (lf 7305793452179133595690) (lf 761889) (lf 761889)) (lf 3547567))) (node (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 12684992677) (lf 9372080996614564446262) (lf 12684992677) (lf 12684992677)) (node (lf 44535523139655) (lf 9224254819355742208012) (lf 44535523139655) (lf 44535523139655)) (lf 69827109511255)) (node (node (lf 79724190736521) (lf 900812295390167080) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388711) (lf 1157532865903755278) (lf 16577388711) (lf 16577388711)) (node (lf 16443449557) (lf 6272631660065350516762) (lf 16443449557) (lf 16443449557)) (lf 14020102025499227619420)) (node (node (lf 6107389979) (lf 1117010366271782998) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 141303619682354) (lf 16980091037) (lf 16980091037)) (node (lf 14698504347) (lf 1125990074983792676) (lf 14698504347) (lf 14698504347)) (lf 3522841)) (node (node (lf 30239724216359) (lf 8043492070646436053020) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 891787497708077064) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 1098986069003108402) (lf 1777825) (lf 1777825)) (lf 3293515))))) (node (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 9371765730346996776988) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661167575174) (lf 7305793433487435923464) (lf 117661167575174) (lf 117661167575174)) (node (lf 1990819) (lf 1107994367903711282) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 9372062984415078187066) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534031) (lf 9002920912068589207564) (lf 52232104534031) (lf 52232104534031)) (lf 13798732086666477846582)) (node (node (lf 97316510998665) (lf 92369916395560) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 738675003700289562) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 9002749782979330211866) (lf 65426915254343) (lf 65426915254343)) (lf 139105067245757)) (node (node (lf 120407060603019) (lf 1135026963804553306) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341883) (lf 1157559257941311558) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 7453376408669798318116) (lf 6241869901) (lf 6241869901)) (lf 3522845))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 6863008537417445982238) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399365) (lf 6272532573176966791180) (lf 14027399365) (lf 14027399365)) (node (lf 16913105068) (lf 9224281872839343685702) (lf 16913105068) (lf 16913105068))) (node (node (lf 6346382602072256233604) (lf 89619862257680) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226767) (lf 9372081014206750490710) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 6272631653468280750094) (lf 13893165199) (lf 13893165199)) (lf 66528305946681)) (node (node (lf 14295474309) (lf 1116988376039227438) (lf 14295474309) (lf 14295474309)) (node (lf 16711622825) (lf 909815645750247450) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 9076563780872066908186) (lf 135804653068487) (lf 135804653068487)) (lf 1056895)) (node (node (lf 14832345243) (lf 6346391609265000529936) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 7453115184498247565320) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 882796790993535014) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 1188989886728962057) (lf 3482023) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342130966160048171) (lf 9372062969021915398174) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 113813212455051) (lf 738667308058443788) (lf 113813212455051) (lf 113813212455051)) (lf 8255365235)) (node (node (lf 113809185431687) (lf 774708756574732316) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 74775448141832) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 765690005334343694) (lf 14027432081) (lf 14027432081)) (lf 68727732068443)) (node (node (lf 14429905055) (lf 963870386754863158) (lf 14429905055) (lf 14429905055)) (node (lf 105015911211163) (lf 1157559255659610148) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 9224263834251578359834) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 12819095695) (lf 6862891440528599253016) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 693629112761401352) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 9076707902657212792870) (lf 14967038159) (lf 14967038159)) (lf 3391797))) (node (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068316686594672508940) (lf 1144013269855240244) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 112713566560397) (lf 9076563773175485513740) (lf 112713566560397) (lf 112713566560397)) (lf 13724936101522781667380)) (node (node (lf 1187857) (lf 918823944785068062) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 1107962482805096460) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 9224254820455253835790) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204713140411)) (node (node (lf 14563877001) (lf 1117004868713644108) (lf 14563877001) (lf 14563877001)) (node (lf 8389107757) (lf 891806189405683745) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 7231889378995314442276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440913)) (node (node (lf 29140078370853) (lf 711652311524687896) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 7453232278088559411208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 7453376411968333201450) (lf 1827037) (lf 1827037)) (lf 3293509)))) (node (node (node (node (lf 89069703970948) (lf 3473749) (lf 89069703970948) (lf 89069703970948)) (node (lf 819750800901554310) (lf 981870488190664732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 9224254817156718952456) (lf 48933166964805) (lf 48933166964805)) (node (lf 2031784) (lf 1126010965704917042) (lf 2031784) (lf 2031784))) (node (node (lf 1207006484530069517) (lf 734173610343907344) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11142112670088899641358) (lf 9372081006510169096264) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448523) (lf 9224479999337111142412) (lf 14027448523) (lf 14027448523)) (lf 140204444672215)) (node (node (lf 7674638256168252850316) (lf 918828892922937388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 747682209196195866) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856315822150) (lf 747682203894595610) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 2089087)) (node (node (lf 120409073901723) (lf 139648916504688) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 1098989368410800202) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 9076707901557701165092) (lf 8389369941) (lf 8389369941)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 9371783745845017919518) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495625) (lf 9002650696090946486284) (lf 13490495625) (lf 13490495625)) (node (lf 1687726) (lf 9076897073632771997770) (lf 1687726) (lf 1687726))) (node (node (lf 1171471) (lf 734173610880778264) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1144050653250650224) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 7453223274187839537166) (lf 5436465229) (lf 5436465229)) (lf 16712130805)) (node (node (lf 116558702772356) (lf 837768497676632116) (lf 116558702772356) (lf 116558702772356)) (node (lf 67624059232299) (lf 1125988427864424474) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 909811792090644506) (lf 1777753) (lf 1777753)) (lf 2105599)) (node (node (lf 8117414157133615939724) (lf 7822131135164449013776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 6051171642093026263048) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 1107976775717503014) (lf 6376087631) (lf 6376087631)) (lf 3522857))) (node (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 102815948431499) (lf 9372080988917983051816) (lf 102815948431499) (lf 102815948431499)) (node (lf 119860459298954) (lf 6272640659568023879692) (lf 119860459298954) (lf 119860459298954)) (lf 16846332147)) (node (node (lf 96217938911371) (lf 837759151358033948) (lf 96217938911371) (lf 96217938911371)) (node (lf 7717953587) (lf 1157503178955145228) (lf 7717953587) (lf 7717953587)) (node (lf 16309215445) (lf 9002776797980024717326) (lf 16309215445) (lf 16309215445)) (lf 69827243696219)) (node (node (lf 117659959230598) (lf 918836589504331834) (lf 117659959230598) (lf 117659959230598)) (node (lf 1126004373065261226) (lf 91262820859937) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885013) (lf 9076897047244492931098) (lf 16711885013) (lf 16711885013)) (lf 3227913)) (node (node (lf 270367) (lf 7895909108658213191704) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9076491713382424199176) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 9224480013630762303526) (lf 14966972575) (lf 14966972575)) (lf 3350935))) (node (node (node (lf 10403029131) (lf 3309947) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 9297996782744185028662) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432133) (lf 909804095509250060) (lf 14027432133) (lf 14027432133)) (lf 139104664330421)) (node (node (lf 26939175854089) (lf 981874339568369694) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 1157509776159227918) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 9224263827654508593166) (lf 14832804037) (lf 14832804037)) (lf 1144052860663513306)) (node (node (lf 50029859676187) (lf 1135020366734786638) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 1098971775351734305) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 9076563786369625047076) (lf 138003542139083) (lf 138003542139083)) (lf 3424531)) (node (node (lf 160532187676709) (lf 9371900836136794882072) (lf 160532187676709) (lf 160532187676709)) (node (lf 116561655931012) (lf 7231889363602151653384) (lf 116561655931012) (lf 116561655931012)) (node (lf 1826977) (lf 9002920928561263624234) (lf 1826977) (lf 1826977)) (lf 3227975)))) (node (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 1144000075715706908) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 9224263824355973709832) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255266891) (lf 9002902928456405270596) (lf 8255266891) (lf 8255266891))) (node (node (lf 112709673787531) (lf 810737552788455440) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702671) (lf 9372081009808703979598) (lf 11879702671) (lf 11879702671)) (node (lf 14027448463) (lf 693632411296284686) (lf 14027448463) (lf 14027448463)) (lf 140204310421687)) (node (node (lf 18388238362) (lf 810743601377476654) (lf 18388238362) (lf 18388238362)) (node (lf 12416639157) (lf 84665751052314) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 9002758790178584969242) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893308837950)) (node (node (lf 981886983818403978) (lf 5829855753602429288464) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 1157562559563251828) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 9224480012531250675748) (lf 14832853205) (lf 14832853205)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 11879653541) (lf 8043735266125826129950) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 7231817308207136849932) (lf 1663051) (lf 1663051)) (lf 202318730371120)) (node (node (lf 43433863667727) (lf 810737553325326360) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288670225) (lf 141303619682337) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 6272640660667535507470) (lf 7583965261) (lf 7583965261)) (lf 16712114393)) (node (node (lf 10671562887) (lf 963869287243235380) (lf 10671562887) (lf 10671562887)) (node (lf 32439015923739) (lf 1157518573728776228) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401625) (lf 7305793443383040573466) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 9371765723749927010320) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 401441) (lf 7231763262812585050120) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 9002893904764476096550) (lf 6376054815) (lf 6376054815)) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 783720904639398026) (lf 9372080991117006307372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 7453232280287582666764) (lf 44535388872717) (lf 44535388872717)) (lf 2056435)) (node (node (lf 113811198697607) (lf 89620667564060) (lf 113811198697607) (lf 113811198697607)) (node (lf 11289920815357227335731) (lf 1157515273583230988) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16242098388) (lf 909805195020877838) (lf 16242098388) (lf 16242098388)) (lf 69827243499579)) (node (node (lf 10330573028833030774792) (lf 981886984287633466) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548349) (lf 1157533967026012198) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 747687701452734500) (lf 16711884953) (lf 16711884953)) (lf 3195149)) (node (node (lf 1319071) (lf 6346391613663047041048) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 738665109035188232) (lf 2105505) (lf 2105505)) (node (lf 778273) (lf 1098971775351799850) (lf 778273) (lf 778273)) (lf 3473729))) (node (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 9298140897932261146678) (lf 11611234445) (lf 11611234445)) (node (lf 14832738445) (lf 7305793435686459179020) (lf 14832738445) (lf 14832738445)) (lf 1135041812513849524)) (node (node (lf 82209907429036952849072140) (lf 810740302842593320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 765690004797399054) (lf 12416639143) (lf 12416639143)) (node (lf 1745093) (lf 9076897040647423164430) (lf 1745093) (lf 1745093)) (lf 1144052310303523002)) (node (node (lf 3959676955) (lf 1144030864524427348) (lf 3959676955) (lf 3959676955)) (node (lf 16980091061) (lf 141300532297778) (lf 16980091061) (lf 16980091061)) (node (lf 14967070875) (lf 909817289648783396) (lf 14967070875) (lf 14967070875)) (lf 3424537)) (node (node (lf 810740302977712260) (lf 6346391615862070296604) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1468220762757857351) (lf 9076563770976462258184) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 9224480015829785559082) (lf 1810593) (lf 1810593)) (lf 3162443)))) (node (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 6862963501421172195358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 9224470989938833129480) (lf 14027399367) (lf 14027399367)) (node (lf 2064588) (lf 9224471022924181962820) (lf 2064588) (lf 2064588))) (node (node (lf 95118293082253) (lf 918823943845543952) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9372062998708729348180) (lf 12819226795) (lf 12819226795)) (node (lf 122609439694991) (lf 9002704740385986658318) (lf 122609439694991) (lf 122609439694991)) (lf 1117028513516011702)) (node (node (lf 12147957893) (lf 927837191689322542) (lf 12147957893) (lf 12147957893)) (node (lf 12416622761) (lf 1157532866709061658) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 7231889373497756303386) (lf 1827031) (lf 1827031)) (lf 17114783967)) (node (node (lf 85837127663781805736280076) (lf 7526956208386795044880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 6124949611188743929864) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7453250308979743342630) (lf 14832804045) (lf 14832804045)) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524425) (lf 9150566932148176764958) (lf 12416524425) (lf 12416524425)) (node (lf 1486246156383649867) (lf 9076491715581447454732) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1990771)) (node (node (lf 1216014783430770703) (lf 963859940656201752) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702697) (lf 1157509775756574728) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7453232281387094294542) (lf 14027448525) (lf 14027448525)) (lf 2056315)) (node (node (lf 14429659271) (lf 1135006073083625524) (lf 14429659271) (lf 14429659271)) (node (lf 94905178124558541550665754) (lf 891802890870751265) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 9224254827052323602458) (lf 8120901705) (lf 8120901705)) (lf 3416479)) (node (node (lf 14966579355) (lf 9372080975723843518480) (lf 14966579355) (lf 14966579355)) (node (lf 1564849) (lf 9224011622776840503304) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 9002902911963730853926) (lf 14967070935) (lf 14967070935)) (lf 3195187))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131685) (lf 6863008549512073887796) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 7231889365801174908940) (lf 14027432139) (lf 14027432139)) (lf 66528305913909)) (node (node (lf 7600842263877932630150) (lf 783715955963707422) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 76974471397388) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 64327403610181) (lf 7305793436785970806798) (lf 64327403610181) (lf 64327403610181)) (lf 114248065300118170422165562)) (node (node (lf 1777817) (lf 1144016570873266234) (lf 1777817) (lf 1777817)) (node (lf 4094074925) (lf 93461844148257) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195851) (lf 9002758795676143108132) (lf 67626341195851) (lf 67626341195851)) (lf 3162383)) (node (node (lf 1351843) (lf 7379409281792660979736) (lf 1351843) (lf 1351843)) (node (lf 178125984563269) (lf 9224110701968642834440) (lf 178125984563269) (lf 178125984563269)) (node (lf 729169) (lf 7453367404769078444074) (lf 729169) (lf 729169)) (lf 3178821))) (node (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 11611185293) (lf 9150566947541339553850) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139599) (lf 7453376395475658784780) (lf 44535523139599) (lf 44535523139599)) (lf 69827109511223)) (node (node (lf 114908697059469) (lf 918826693899681832) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 1157533965415399438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804037) (lf 738675004639838234) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672658288700)) (node (node (lf 87421711769739) (lf 1135024764781297750) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564735) (lf 1157533969039278148) (lf 1564735) (lf 1564735)) (node (lf 16846119067) (lf 7305793448880598712356) (lf 16846119067) (lf 16846119067)) (lf 3375389)) (node (node (lf 161631296618535) (lf 9150296715071022415900) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 909801896485994504) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1107993268392067122) (lf 2105553) (lf 2105553)) (lf 3342667))))) (node (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 8043618171436002656284) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661570228358) (lf 7453367386077380771848) (lf 117661570228358) (lf 117661570228358)) (node (lf 1982626) (lf 1126008766681628722) (lf 1982626) (lf 1982626))) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 9372080998813587701818) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 9076707888363561631756) (lf 52232104501263) (lf 52232104501263)) (lf 13798705064518622036022)) (node (node (lf 114908697043081) (lf 1116985077504344104) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 738678859909857306) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 9076536759274302636058) (lf 65427317907527) (lf 65427317907527)) (lf 16980549853)) (node (node (lf 120409073885339) (lf 1144034163059310682) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 1157560357452955718) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 9076689887159191650340) (lf 8389369947) (lf 8389369947)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 11342766245) (lf 8043600158137004769310) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 639588116256112652) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114456239) (lf 9076897071433748742214) (lf 17114456239) (lf 17114456239))) (node (node (lf 7526974222789667537028) (lf 1116982327450206224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 1144034160576168026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972559) (lf 738668407570071566) (lf 14966972559) (lf 14966972559)) (lf 113643749955258445950812216)) (node (node (lf 14295670941) (lf 1135002774548742190) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 1098966830100152346) (lf 16711622809) (lf 16711622809)) (node (lf 14967038151) (lf 9224137733462011756570) (lf 14967038151) (lf 14967038151)) (lf 1056893)) (node (node (lf 103914386186381) (lf 6641539514444890226704) (lf 103914386186381) (lf 103914386186381)) (node (lf 516157) (lf 9002641686692668473352) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 891803990382493734) (lf 16980353181) (lf 16980353181)) (lf 3326247))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342130966965354539) (lf 9372080983420424912926) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410282221707) (lf 7305649320498383061004) (lf 120410282221707) (lf 120410282221707)) (lf 7986896947)) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439284441139) (lf 1157533965012746248) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 7231889366900686536718) (lf 14027399313) (lf 14027399313)) (lf 68727732002907)) (node (node (lf 100066162573446) (lf 100066497790006) (lf 100066162573446) (lf 100066162573446)) (node (lf 138001528610971) (lf 765703198936973345) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 9002920919765170602010) (lf 16711885015) (lf 16711885015)) (lf 3383707)) (node (node (lf 14966579343) (lf 7379400274593406222360) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 7231817306008113594376) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 9224281855247157641254) (lf 17114587351) (lf 17114587351)) (lf 3424565))) (node (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292645) (lf 9372062981116543303732) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738507) (lf 9224137725765430362124) (lf 14832738507) (lf 14832738507)) (lf 139104933028053)) (node (node (lf 9346855575561) (lf 927831144039825438) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154597) (lf 1157560353560641548) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 7453376396575170412558) (lf 14564368581) (lf 14564368581)) (lf 139105067229403)) (node (node (lf 1269787) (lf 963883580894396494) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 891806193365336106) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 7305676355290286866468) (lf 14832853195) (lf 14832853195)) (lf 3457297)) (node (node (lf 1315079681447624741) (lf 9150296712871999160344) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 116561924391109) (lf 9002758780282980319240) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 9002902914162754109482) (lf 1827033) (lf 1827033)) (lf 3342661)))) (node (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9150566931048665137180) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 7453376393276635529224) (lf 40136939708425) (lf 40136939708425)) (node (lf 1638568) (lf 1108019656671526962) (lf 1638568) (lf 1638568))) (node (node (lf 1207006484530167821) (lf 756694357259911184) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 97318524510351) (lf 9372081008709192351820) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 6051225688587089690638) (lf 114912858300559) (lf 114912858300559)) (lf 140204444672183)) (node (node (lf 7674638256168252850312) (lf 927836092177694764) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 1157516374034399258) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 7231871359099246788634) (lf 14564384967) (lf 14564384967)) (lf 14093889002893577470014)) (node (node (lf 837756402579759242) (lf 1144050655733727352) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341871) (lf 1157559258209747018) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 9224281854147646013476) (lf 6241820701) (lf 6241820701)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 8043681222930297585694) (lf 12416524455) (lf 12416524455)) (node (lf 14027399305) (lf 6125012663782550487052) (lf 14027399305) (lf 14027399305)) (node (lf 17047339182) (lf 9224471026222716846154) (lf 17047339182) (lf 17047339182))) (node (node (lf 25840603766799) (lf 756694357796782104) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703087) (lf 1144052852273938544) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 9002749776382260445198) (lf 5436465225) (lf 5436465225)) (lf 136905775554777)) (node (node (lf 116560313417880) (lf 900818892459933748) (lf 116560313417880) (lf 116560313417880)) (node (lf 34638576115755) (lf 747687700647411745) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 1098962979258777626) (lf 5973401685) (lf 5973401685)) (lf 2105597)) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 6124958618387998687240) (lf 499745) (lf 499745)) (node (lf 6376087583) (lf 1125991174495420454) (lf 6376087583) (lf 6376087583)) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3309941) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816082649227) (lf 9371765739143089799212) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860593516682) (lf 747674507313201164) (lf 119860593516682) (lf 119860593516682)) (lf 2007283)) (node (node (lf 113810124955787) (lf 927831143905607708) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873587) (lf 693631310643806220) (lf 3959873587) (lf 3959873587)) (node (lf 16309248213) (lf 9224137726864941989902) (lf 16309248213) (lf 16309248213)) (lf 69827243696187)) (node (node (lf 117659959279750) (lf 927843788759089210) (lf 117659959279750) (lf 117659959279750)) (node (lf 1126004373065261210) (lf 91268122558502) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 9224470999834437779482) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 270365) (lf 8043483061248158040088) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9224065665972369047560) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 882798990016790570) (lf 17114587295) (lf 17114587295)) (lf 3375425))) (node (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 9371783759039157452854) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 1098955282677383180) (lf 14027432077) (lf 14027432077)) (lf 1135043461982863572)) (node (node (lf 44531361898505) (lf 89620801781790) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508531) (lf 738668406630522894) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443482325) (lf 9002920913168100835342) (lf 16443482325) (lf 16443482325)) (lf 1144052860663513274)) (node (node (lf 3959660571) (lf 1144027565989544014) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1157559256062263338) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 9224137738959569895460) (lf 121510733373595) (lf 121510733373595)) (lf 3522835)) (node (node (lf 99517413531813) (lf 1143997876692451352) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 7305676339897124077576) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810649) (lf 9076707904856236048426) (lf 1810649) (lf 1810649)) (lf 3260743)))) (node (node (node (node (lf 1155205) (lf 3473751) (lf 1155205) (lf 1155205)) (node (lf 31338833174537) (lf 9372062967922403770396) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125765) (lf 9002920909869565952008) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266859) (lf 9224263857341322543172) (lf 8255266859) (lf 8255266859))) (node (node (lf 95118293049483) (lf 819744752043212816) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 9371909876321398472788) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893198023) (lf 7231817309306648477710) (lf 13893198023) (lf 13893198023)) (lf 140204310192311)) (node (node (lf 10537345157) (lf 837765199141748782) (lf 10537345157) (lf 10537345157)) (node (lf 12416639145) (lf 88521021210650) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 9076545766473557393434) (lf 14564384967) (lf 14564384967)) (lf 17114816759)) (node (node (lf 981886983952621706) (lf 6346364587667236257808) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 5239505895649074839560) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 765703199473877030) (lf 14832853197) (lf 14832853197)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9371900839435329765406) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 7305604284502109274124) (lf 50033081294923) (lf 50033081294923)) (lf 1657395039200477232)) (node (node (lf 1215997190170869775) (lf 819744752580083736) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703081) (lf 1157502079175065608) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 747675606824828942) (lf 7583965257) (lf 7583965257)) (lf 16712114361)) (node (node (lf 12282224793) (lf 981883685752750132) (lf 12282224793) (lf 12282224793)) (node (lf 67623924949035) (lf 90163309215777) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 7453367395972985421850) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 10551960982613844549646) (lf 9371900831738748370960) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 7453124191697502322696) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 9076680881059448520742) (lf 8523604047) (lf 8523604047)) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3277175) (lf 92919001391241) (lf 92919001391241)) (node (lf 837764100167843978) (lf 9371765740242601426990) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458639373) (lf 9002758782482003574796) (lf 51132458639373) (lf 51132458639373)) (lf 2007157)) (node (node (lf 113811198828687) (lf 1116982328255512604) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 1157516373094875148) (lf 1482805) (lf 1482805)) (node (lf 16242131156) (lf 1098956382189010958) (lf 16242131156) (lf 16242131156)) (lf 67627683373115)) (node (node (lf 10330573028833030774792) (lf 102265521045562) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 909818389160312865) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 7231871364596804927524) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 1319069) (lf 6420178589958019465240) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 7305649318299359805448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 1107978974740758570) (lf 761945) (lf 761945)) (lf 3506497))) (node (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 11879686309) (lf 9371927874227233570870) (lf 11879686309) (lf 11879686309)) (node (lf 8117504253868195217548) (lf 7453367388276404027404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135043461982617780)) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 78068681285646) (lf 16577405111) (lf 16577405111)) (node (lf 2007253) (lf 9224470993237368012814) (lf 2007253) (lf 2007253)) (lf 2072701)) (node (node (lf 6107160603) (lf 981902377450422358) (lf 6107160603) (lf 6107160603)) (node (lf 12684992669) (lf 111055640870945) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1098968476816916516) (lf 122610245001371) (lf 122610245001371)) (lf 3473689)) (node (node (lf 810742502000967812) (lf 6641539521041959993372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 179225630408775) (lf 9224137723566407106568) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 891820483057057842) (lf 1777873) (lf 1777873)) (lf 3195211)))) (node (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 8043555122140730982430) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455614601) (lf 5682236762817187397644) (lf 114912455614601) (lf 114912455614601)) (node (lf 2064556) (lf 9224480030123436720196) (lf 2064556) (lf 2064556))) (node (node (lf 112710479126669) (lf 927831143100301328) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452175) (lf 9372081013107238862932) (lf 11745452175) (lf 11745452175)) (node (lf 13893197967) (lf 9076491716680959082510) (lf 13893197967) (lf 13893197967)) (lf 1144050661371592886)) (node (node (lf 14295441541) (lf 954858789453594670) (lf 14295441541) (lf 14295441541)) (node (lf 12416622745) (lf 891801247240732698) (lf 12416622745) (lf 12416622745)) (node (lf 16577650887) (lf 7305676349792728727578) (lf 16577650887) (lf 16577650887)) (lf 17114783935)) (node (node (lf 10478164998020239958028) (lf 7600743184681767469072) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 6272523563778688778248) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 9002776811174164250662) (lf 16980353237) (lf 16980353237)) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 9298140884738121613342) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188956235) (lf 9224065668171392303116) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7986913395)) (node (node (lf 87420906365067) (lf 981874339165716504) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 1157516372826439688) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 9002758783581515202574) (lf 14027448521) (lf 14027448521)) (lf 69827377979499)) (node (node (lf 14429905049) (lf 1144013272338382900) (lf 14429905049) (lf 14429905049)) (node (lf 94905178124558541550600218) (lf 891802894830452772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 7453376403172240179226) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 105014032031887) (lf 5829873772398985314328) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 6051225685288554807304) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 9076689888258703278118) (lf 14967070927) (lf 14967070927)) (lf 3277107))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 9371765743541136310324) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 7305676342096147333132) (lf 114912724082829) (lf 114912724082829)) (lf 68727329169461)) (node (node (lf 7600842271574581174410) (lf 810737553727979550) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11363716799950966136882) (lf 1157532865769537548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045637) (lf 7453367389375915655182) (lf 64327672045637) (lf 64327672045637)) (lf 114248139087094465260372026)) (node (node (lf 12416393353) (lf 1135017068199903304) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 93467145814058) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 9076545771971115532324) (lf 67626072629275) (lf 67626072629275)) (lf 3211535)) (node (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 178126521434181) (lf 6272640657369000624136) (lf 178126521434181) (lf 178126521434181)) (node (lf 729121) (lf 9002893906963499352106) (lf 729121) (lf 729121)) (lf 3195205))) (node (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 9298140900131284402234) (lf 12684992653) (lf 12684992653)) (node (lf 44535523106831) (lf 9002902897670079692812) (lf 44535523106831) (lf 44535523106831)) (lf 66528440148023)) (node (node (lf 97316511015049) (lf 927833893154439208) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 1098956382188871694) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 7231862351899992031258) (lf 16443482325) (lf 16443482325)) (lf 14020102025499227422780)) (node (node (lf 102815008792731) (lf 1144031964036055126) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 1157536168062566468) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 7453367401470543560740) (lf 138003407790235) (lf 138003407790235)) (lf 3391773)) (node (node (lf 161631833489447) (lf 9297870667660967264284) (lf 161631833489447) (lf 161631833489447)) (node (lf 113812943986823) (lf 1098953083654127624) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 1126007667169984562) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p30723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a96398872f0e5a2ac433f8aa48ce319c4093866e9ebf1cc42fc85fd0866184a7aec7310c253d6e39885fd0bf23d66219860a9eaf1de40a94f559e9e0f727a9c42d07d53d461f08f4f949e07aa7a6c73104621832729c0751ca53d2e72786029e9315040ab4f4785ce00740fb4f458e623d0e113860c9c87180c721843c9e830f7479fca4f03d13cf63bf88730ee53cee3a088429e731d143d64f37803e0fba79ac03300193cce0d68f3180f60032797c77502a93cb604c800c9e570fe4794c3df1e4f396c3f44f25857218ea791c2b9097618ea790c3610e013a2e7238246972b17f41ea83d3172939d62668606972b0284088404f809e2dba5bdcb2907c12dbe398860c96531f9c3ce81ec94f3193c73a4a579d6207fa527c79b136b207c3f2404f809e2526398860a809f1cbc30f872d0e6229e453d8949079e0f241e08a770c0e19547658a5f0cb6013c5278a56809f1cbc30f83d3079e3a2c13a89b515c6013c791802d047d29de327860694e7217c43a477b8e8a1dea428c7dd10ca2142538c0731cad295e1a68a6e949f2e545b7833716f528a61ee8a058c061f744f5c865105d26d6396894913d626d403c800d170a1cb42fe85f9140926d64f58b850e5a25242fe85f907aa26d477e8075001a2816008801f15922e04219840f14e126d65948ae30e5a17cc1e483d5035a28142fe83d31452051c0b5815914de044479189b500ea020c06c824b149d27ae571872d129217f42f983d507a60f244f58b29035a2814539800d00ea2c0c77e810d145226d40b58083015e29bc527824b14ad29ce4f58ae30e5a17cc1e483d5035a28142fe83d30006004400f81111e4626d40428a7308ee126406e82971e4127ae0b3872d0e5e29ec55a872313d628142c98367033629263c1874310f21c024f5c72d03422b8c7928a77022e29244f54a778e5e1cb453d8949001a060c0c28a6f14ee3ba636586f117292926571872d129217f41ea83d3079e0f24008801d159204447918b45136a00e4524823f1dd20a5c5b7828104c2293a792c029005e3c8e581872d0bfa0f541e98ac9021e039c4da4f21803a2d6c39683d3079e2d140088ac9047e084c5244f1f80e6065a78ec1b903213c6e036800c9cd7114c7354f1983fa3a8e021879f0e9321943a447a78f4e3a8c1fc4f1787a60f0401a802f054d3c5629084069e2700cc2034f1180e60032787c72f0c393c3639685cb0bfd3c2e2cd818503593c261cb818903913c1e7738ee89e0b0b040f7823e9e0714cc3948307070e19fc1db86a91dba1f4a77bc4c31ded3c0676d819e9dff1cb43154c5d98ba0a2c6284efd878217ac0e441838306003277dc5e31d7a21f44104eef83ae166c7774ef983ae0db41c983d69c6f0f2c1dd8e369def0f8c2194eef8b7e17fa20bc4bf0b7e3bbc20b85ff08863bd62a583ee9de717ac2f683d69de30f8c2ce84769ddf16542cb83ee9ddb110c2544e458c0639141224417897e105c2ff4eeb89a6135432a85809dd3083411f4ee783ba077c11f4417882e12a2772c3ff00193b8e03680a49dc3194434c4edf8e8a20b276ec73f10b93b6e2f1877f10e6208a76bc5831dad1ee643987b89daf16ac76b42dd86fe0b7276cc1d70b4a028c0d64ed78a5e178c76ac4e110463b4e439880890531d0c41485e29da3179c25448039056200a43ec87f10f90b761ab8301058e0edc16e87c510e61f4256ac3391b9d279e4f4865b13cd2b4e160837103de2b5456983d69d9f0b041b881ef05011f1e42f87c69d9b19443034ecb83de3b261b882e89d8f0dc416083d69d8b0e4c1a54ec383ba0b8c11181f49d8310f4733ce67048d21b640f886c9d0f180c74381fc9d7f1f243f64ebb86ce3aea3e4c8550ec11c5643f87c88b6f1c942db87149d7b1c9438a4ebb8e4e164c1db819f0fa23ae6439877e9d6f13d426b486990aa21a272cc87f10092a1e3298e588d7f1afc54086c78d8e2a1a35fc6d10d7e29fa74ece9d07ed1fc640f87f08f67140c0a747378e6e1eca75ac28b04913ace0fe81eb1d6339f43cf4eaf802a13d40ac812c8f6f01ac741473b8e761eda756c7b707ba1cec3f34eab8c32110473382489d5339841fb4ea78e761e9a752c7a707f63a8e39d87f28ebf219c3af4ea18a4200cc0a74e9f8e62182c3068409041e0fdc0fe8e9d8fe2207c3d24e9b82262c8274cc01d00193a5e397872d07920f0432a86ef06963a560f086069cdf39bc30147f990aa1fe23cec73b0f393a4e3978e849d2307b4747ce7d0f5d3a2e3978e8a9d1b00940064e8b84e2187a744c6031d0f1e8443388309d0b118c30e4e838036003272cc7310e5a3962740c01d026539fe71e87bc9cfb21943c94e7b90ca1d4a73cc01f09ea04ca73bce63087d390e72187f89ceb1cc439784f70cdd1efe41d87be9ce701240874e7181f6008c03580dc9cdf20dc736ce65088139ae21f8e699cba0f72733c7b51ccb207c3fd4e638ff6180c39c88369cc31fac3fb4e5f887e0f8472ec7f51cb721943ee4e598a461a6272bc02b001939560358e5380460032728c06b0019393e41887eb90ce1faa3d9c7b3048d39363018e450491392e42a87b2906720cc30147358e6a1e841004e498a421362723c6031c8b1ecc721c855106539061008e3f8f6238f643387a09c771cb471cc2990c5538de0ef81e1054d38d625b82b70c71) (ReplayFast.packedGroup 6 0x4f4027869f154219fc5c940998e5e026404b8622833b073c0b685af1db606721b0c72d0bfa17cc1ea83d3079211dc223807700f61114553810d035a3bf454889b9142a290c058816d15d9026e39885fd0bf2026c7ac42ab89ea0fb204dc7310c16012c398872d0bf2026c1b08a9c8137012c39687230bfa17e41ea83d301363c3c2398ef702222a6c54b89b703a612ec15c863b107e2104421873d0e7e1d04438877510ba1f541558a63074e15841d68313060e27b409f804e875b1cb439181530759158639687230a821a941d6c9ed023204e409f8a0b146e013c1b38389076d0e9e39687230556298c2b08701075a0d9c3558a0b0a820e9a2b0c72d0e46175c2c986ab14160c4c1d3c11913d90aae32d830d030e175c35540cf86ce067a04dc04b0136033c2fc82ab06c33bdc78742ab8a061352067c7310e5e1cb439185f90c1a187430f8ef7172a2a6c4db84bb057218ec41f88410e7a1cfc438885d0556033c54b42ab8e5a1c8c1e784d115323b2c2c38a63030f196c79040cf8e5a1c8c1e785331d96298c32d830d0d55026e398872f1eb614045c7404b819e3d6c0258659019e3c3c26d87310e5e2e3c2288b81170a3d345ad8ab50e62182c3068409041e08ec5a283dd0fba1f9439987390f3e1fa43cd81ff03fa0fe40f581e905560d84781404d8e5e187a025c0cf1e1e163426d87310e5a2ab41d3804b13e214ec0268001025a04c42b0809b010211ac051809f0342294c4dd82b30ba61cc439687230bfa17ac1ea8efd0952291454985b90162178c07a8767104d026e2b080070e621cb439185fd0be60f541e983c908ee06b40b385d3013604342278a93137606040c38a45150a16e405883830c6f178c0da835b1041026e3968731155a1c8c2218aa9013626ec15c863710861d0441385e30b5616bc55181431489174e39783cf004600b47af8f050c3d026e2fe83d507a6026a2b0c72d0e622ab42fe83d507a612c425d8753152626ec235809b818a0432026cf0f1eb60044026872d0e62263c26d85fd0be611dc2f983d507923ccc096404d8e621cb44c78f0f002e3cb426d812c80970e9c398872d131e033c787858d0bfa17cc1ea86fb142e0d9c2e9865f14ce0474025800d0ac229140ac804d08ee026c04a8ee300d63bf22b0c7310e5a17f42f983d507a6158401b881d08ee01ec404844500ee2bb4549810d016226ea40ec72d0e622ab4040809b012a067c52989bb0f020acc25d80f90ecf1d043b345618e5a1cc455687230bfa17e42f985eb08662a2c29b84b7009a11dc040806b1e0212a42dc8a92809b1cc439685f90bfa10cc545807b10122c74590840f1579012e398872d142e2ab439185fd0bf204d4522804b08662a2c09e8537096e2a8c2da8f01010217f42f98477086a1cc43968135148a01345498443155205b42d7819b0f0a15843c3c74510390136398872d0bfa17e41ea83d3009610cc0888a8b137604f401580b115460fcc57e404b8e62013402545d38e621cb478780cf0df6285c1b383a7131e163426d872f0e4617f42f9870110f21d0c3c1819f0336020423b8787023a20240068b8f0ba520260b387310e5a0f54223807715523bf40b68a448f0f1cc4397872d0bfa17e433b8b81170a04cc00884331592103c54546fb8e621cb44c785fd0be60f541e481171ec20464533865f0ba6003404c847700f606b22e9cb85170217f42fc85d3009a10ca2e9c7310e5a2a2c2078ac90097012c30943a78e621cb40e781d1142e27c47b08119156a197c53340cf9e1e136c398872d0bfa0f541e9801f08e60fb437d80cf03a2074c4f889bb00b20442067c7310e5a1bec7878473019e17442ee852f0a762a8c4f885d302ce1cb43988aad0e4617f41ea83d302b204fc09c8111009e29144dd8389074d174e39686fb0e62033c2978aa30a7627c42ee85d1155a3c3c23984630b1a1c8c2fe85f30bd60f541e983c9035a285c1b385d30b021af437f88710e7a20fc75781111e4a26ea2e9c7310e5a2aa43968731155a1c8c2fe83d507a6056409f81390222013c52289bb071205b41d3c2b90c7606cc41e835b90fe1e1a067c7310e5a1bec4c78aad1e1e118c00f83d90b1a1c8c2fe85eb074e033c40485e2819f3c3c1ec801f08c61bec1ad84db08e617cc1ea83c90ba6033c0d68a72819f1cc4396898f0bfa17ac0678aa91daa29142dc8a93095201cc00680d50c553b560c58181001a04d409640cf8e621cb44c785fd0bd616b42d78a93148a12a406980cf001929ce2c687310e5a1c8c2f985eb1daa2aa42c086bd09c21bfc539880a9dab136c398872d0e463b5c2d78aa3148a04e40964809896212ec3a98a93137612a4061800c874f163476a435b8e621cb44c7858d0e460f241d3836706b60d9450b8a8514a63b640b3818702fe060c5548a450b5e1d4c2f188210e8e1e1c0d947538e5a1cc455685fd0bd612c425d8a931376031425446fb89b63c3c239846307b211442c687310e5e1c8c32c853909ca2024405873d0e7e208c43a87010df60ebc1b383650ea62e3e327866e8ea71c8c5c28b8f15c618547b8843d0fea1ccc3a9808e9ee311ec24085e29edf01f40064f6d82b227ca7b5c1571e7a067a429c86710a5214642883de9ed301b477e4f6782b205327b2c0710019293e52783de9ec707740fa4f618e621cbc08d81190ced)) (q (ReplayFast.packedGroup 6 0x17e41e983cf078210cc3068205047e0a9c32586590d4a3a7c55f80e715ad1a9656380e715c11966000800704de1194054464b95fa3a7c5794561908e1426415876889730f542fe83d31ce512ce15c84bb01e9106e0e88154875b1cc439686988753025400643a7810629521b0c3110626293402e89f285c30044006424f8c96181a126c87f100a12220c3c82b02f3211c31c40cf839e0d9c2c98a49019d04a6302800c8247077474c409b8136284c50481791401026e04d8a2d02da2a02079c64f1c91034e3a28790813705cc0b58a4081330cec123404b8e5a17f42f983d507a60f244c6809901a628540d6809b002203cc7b08f0f009600a4006807306c2043420d80608097026439680f31e1e026c008898d0e5e2abc091800d06c214040258a9a8247009404d40f3813600941e480990be60f5439680d3142a026c00880f3035a26343978aaf001a060c7858a831dd22a9a04dc0f30132026c0948ae281373c3c04c872d01a628544c6872f155e1cc409181870cee14041b08f350135061e39680d3142a0f2404c85f307aa048c0d6898d07a60b9c0c38033001a01e4140804c830f1cb4397809b155d048e398872f0246049433b41299e1e1cb42fe83d307aa026408889b901e617cc1e480d3142a06b42fc8ac901ce2c0c039812913de00ec54481870002007c23b84330932113c0c080da830f1cb41ea80990be60f240698a15035a01cc4c68e5682531cb40698a15131a045c1d3800c81e71cb40698a150e5e2abc3988aad0cb2196c2b040ef8a72073c18981571e7a066a076c2810c3d03ae1e483d3050203a6397862281a71cbc3968aaf06ce164c0e78099131a1cc4556872307a60f24074873d0efe21c40758f0f030e1c0437f8a650cb22a6c1d68129033627bc0b385410626054c3b887750e8e1cfc408882501de294414080ed001a03cc069844309962a4455085b10bc6142425984af07e226e454480490135034e787872f0e5a2abc1b380e90e7a21c42c987230dfe03ac3988aad030e29941e487010cb22a6c0e7877f033603cc094898d02ce03bc52883d301320a04076800d07aa2a9c227816d1486034c77e40f3813217f42f984f508ed03b635e872f0e5a2abc2f985eb00fa093407640ef84b60132075c72f01d61872076ca830b0212e2075c72d0e5e2abc3988aad06ce03a439e88710b261c8c3808659153603b40758013013226341f183611d1903b6074873d10e21cbc3968aaf06ce164c3988aad0e4603bc0768a9a81df03ac00981e301d21cf43e2877f0e5e1cb455783670b26073c04c8731155a17f41ea83d3019e03cc53280ef13720434011823b0242019208ec077001903be39680e5010603bc52840f38cb60c3417040ef802607bc090806881db196438040eb8e5a17f41e983d5013204444dc80e90e7a21c43bf872f155e0d9c2c98731155a1c8c30680eb010629440f7818714c903ae0e7819e81d31cb40e78731155a1dcc07489ef0a820c4c0a940e981321cb42fe83d507a603a44dc8159022103a63968731155a03b4550853310461e243978aaf0b26073c04c872301d20ea4183804f026e056452185b50bc606dc07780eb156d03a642d872d01d229943988aad01da2a8429980f310461f443c4872f155e0d9c2c981cf0132263439183c907820edc1d68159023a1a9c33f804f026e04ec521800d0b6a0e341c185e314b22a0c127834b02ce1a940d880ef156d0ec60c5800c81e70ec43968731155a1c8c1d686aa81db1cb40748a6510b61cc45568723027e013c18383ad02422a6c29c86aa81d31f443c487730e5e1cb45578367039e02643988aad0e4617f41ea83d3061a03c44f780f30ba214cc5508139027e290c0278389076e06dc056810d137203b439683ab01d206dc09c8a4281db1cb43988aad01e614f45448533154217443b980f113de0c343e887890e5e2abc1b381cf01321c8c09c813f1486013c1c483b7036e0ad40768a4b00ba2ada352c8230f121cbc3968aaf0b26073c04c8731155a1c8c2fe83d507a619fc0278137148616d42f181b1015a03ac08689b881e71cb43988aad061a1cbc557865b0e46216c35540f1861a073c2a0815281331cbc3968aaf0e622ab404080f113de07442a083130d4a1cb400b80f3131a026400647398eee21143d5473383a23daa37dc85f0ee91a9650a8593019e3cf40a9463b8fa60eda2e9c3d500d63da225cc6cb154d03ce079802b0bfa0f541e98025021d03ce0128949005603cc01985f90bfa10cc00380010bd60f4c1e783c101f212a477f8465040a0a9c054826f047d03e6396862881e71cb44dc8007000203c44f781d1010226345258039056a00947ae85d30e7e1d9407c80f3096602b45488ee50971174e01c872d0e622ab4189854103a23cba2c6c1d110c61d0c7ab45619536049c53244b98e5a17f41e983d5021e26e42fc85eb096612e45488a891e1e12a4232843281e30204397872d155e1cc455687230bfa0f541e98561026a009409d813d00560e9c521804f0d3e2a840878a15039a0c1c1c485330b6a19fc4dc859306ce3aec78080f11595158604080170e5a26343978aaf0e46003404c8a15039e164c1b380cf0f061d0c43c8701075b1cbc3968aaf0e622ab432c865b1536048453243a78e5e1cb45578731155a046c7b08a9b0cb21cb43988aad0276) (ReplayFast.packedGroup 6 0x1cc40258af316aa15ec305840907ee1fb442a8761009a0a0c1258197035e02f2025c73d0bfa1cb431485eb0c560a7c254807d050611e471d83cf07820bf43a28e9f15fa2e1c5c48b750c8a0bcc10087a50f42207c43387630f7a15ec025832905aa02f405d81af01d22dbc0c88b8503420b6c352823b16811d16397872d06921de4378473d9c761cf4396862b050618a423c8e9f0e89079e16d81e68f5b207c3b147ab80223a323c9c807108a205a3c8c57b089d04be09f812e8f0f20ec42b4783907621aa3bfc00d023e05223bcc57f1d2d1dde013800c8eeb083c74347739c8e3ad23b8c7a110ce1e540f6463983da013e30189eb0f25012e31c804b0e5e013c31c86c314e91da674e82008ecb28141f047538abe39ba3a3c6150abe11023a2ce9b16e91d0601587408e871fc41fd47418372053a39fc8350c051cf6587811316a11ce602d80da8e673a240ff4723805606e4071470184b6187a37fcea504011aae74482008d3f20e430146599062180a325c50307f518e6397804f14d61b04536404b8daa1b2c02546138c323b022eec6031c9e0fda034c4730c39019e034800100cd1766161810c8ba712f477644e18986165c2ff44b98e5618e224cc4c702190ffe336859f0e150f5639783210cd21aea1d6c3670dfd0ea600a8f52874f15142e284bf0bfd0d8601580d8840b06cc2b187870f2107d630d8f36833f14d40a94187803a07d20bcc1d3010a16440cf40e98c9e13dc26b404b81d200ac025801701d201ac0c3404b82f200442f985fd00963c3c23b80e900ee05e401181878e5e1cb44c8800c82f31cbc30e85fd009603a42f9847702f2126407c41799eb6012e396872f0be603a400f817900e60f241ea806b035a28642fe83d30e6201d40c38111137a012c0e780ad0e463c8c423882b0ed212cc0418a55010a2a3c0aa85f91292183477b8ecf0265061e2168613047603b20bcc0e90e5e1cb44c88e5682db1e9c0ff40eb852e0962074c0eb01d2055639884190c1503a6075872f0e5a0f542fe83d301d226f4087842302a903a60bc8ab300961c8c0c380e902da020425985611e4503a626d80e902f22bc457d872f0e5a004400b811f024a2ae456689f3143200ec01c80831e7e0f7a0c3ca7902f22c0c074872f0e5a1cc455883cf07922a7c32e82e914d105b6397872d030e291c1028991001a05e456680e90e5e1cb41ea85fd0be60f241b081ad15da28640b6808515562a3c223847686c31cbc2fe85f307a60f2403c807b050211dc311418782f203a4102872f0e5a26441ea85eb07a60f241e081c91e360034566817d00f2286414083a682f303ac102872f0e5a264439883d50bfa17ac1e983c102aa108c08789bd02f2061c0e48139026e29ec34f8aa51596039c57382b7802e3c6a0c3c0e901d6055421183cf07a6061c11f8b6e83df005c037800c830f1cbc3968a4702aa03ac2fe83d307aa108c08789bd01622a541fe8205029e02bc52d820316dd05e6397872d0e622ac44f98541062603ac0aa8423009617f41e983d5021e26f425d82b903a61c8c0a981870ef1055e00b813081d3055415b815102f203ac53c872f0e5a1cc455884090832183410780e916062bec02287510f9a1f9c1ee83df08a2197453481ef0c4503a639880eb0c1a10647a28409056e0544102872f0e5a264400e800d02f217f41e983d502ae043c4de81e30782039c07485d300de291c15380af14b503a61078a790e5e1cb43988ab1079e0f0456f8ae3008a1d443e687e707ba0f7c228865d01d22b4c53442b78e5e1cb44f9872d0e5e17f41e983d502ae043c4de81d30e622ac42a0831302a61de44158847009612ec15c87230c7105e60ab80eb1e8a1484397872d079e0f040bc8acb154a0bf453d41798ca60eb20abc1e30e5e1cb43988ab1006e055415b836100b6016452689f3062205e40e885410e72055a1b0c72d0e5e26f40e981550bb20adc01b81e30e622ac402587230c72210c42488450fb61ddc3d68179149a01741ff89f282f30c4410f415581d60814202852101d71cc4305872d0e5e17f41e983d502aa043c4de836107521cc425c860d07b205e402584bb0572074c55887230bf23bfc71d86390406210c53d8845060e03ac4308777101a3bdc54f85390d561974534815309c227cc2c78119143112e61e981550e620f3c11f860c86c30d84396872f0bfa0f4c10289910bd60f047a28eff054e18a47b784a8875305547ad436182aa007c7ad4179840a1cbc3968991002e3d9439685fd0bd612a431441558e5e1cb43988ab102aa0d840aa872d0e5e0ea44de81d3006e05e441587790e622ac425c8a4d00ba3d244f944b9841e2dba0bcc1550bb20adc025872302f10ea60aa8037040a1cbc396873115620f542fe83d300aa043402d8059149a27cc188872d0e5e0ea45478731156215040408991001a02440498a1914aa164425c43a98e5e1cb44c883a88bb300dc397872d0e622ac402583d50bfa0f4c2ee85d9097612d44de8a8f021a016c02c80a1013e020452689f314aa286418884b986c61cca1ffc3131e910ade025872f0e5a0adc15c8a4d00b626f20aac72f0e5a3db4397872d0e622ac43918313151a14f401b81d102aa1de4415804b096e211c319420592921cbc39685fd0bd612e44de80f908f20ffc25480251dfe0a0c25c87310bfa))) (q (q (ReplayFast.packedGroup 6 0x8ec07c8f0f0c3e11e4228825b0e023d045988e9f16811c063e28b7d1d3e2d4a2f9cf0f08a217cc3968f450e6218341078b510e5e1c0430f825b16762cd47a0861916852cee5bf861916c51c0678784510e62183477f85f30e5a080c7a28f170e5e39cc5b18b3b0e02219a739c7310c1a1cb47a2820f0e5e1c047394e838c7e180a739ceff05062cd47568244966b3d0459a45f396a21cbc2fe85f30c3e187413a84769c8b18647224a538c32294a736ceb103f939a632a860694a7294c21e472d9dfe1cb41e983c1054e12943144e6188f218a2729c07b0af638ec2264b2996520f72727c25b03d12d463968629092e2d4271dc45107b938d600887d0972b09d4037825497270774303486590ca091a5c7c85b0ac212ca5c4c4db140b28141ef4b879cda1ed237cc6f90fb12ab655687a4970b18647214b8194ae07a25bacea9087903b63a887f280d31cbc034872f07a60f240ee80ec96df08945aa4b5b80e211ac2254b55804e08225a8ce9300961cc439785fd0bf20f4c1e4860b0c3e1874306843308d608ec14047a184c21e82522ca4503f92d1679383f69643001c001810d02160b140324b1d835a0dcc0984b0f8b420db40d64b038b2a160257ec02107d52bee1d081c8952b195454a4af38812183a578c39b15db0c6417e4ae781c6036c571c2bf02212b863ad87fc8eeb0a2c3ba4adf85e607fa56bc39706952b4e2818acd89b61352565c57d150127be12d89ee95930da41a54ac786e20aec1eb4abf803a07ca55ec1dd1e8d1dd63ba81f304b639123cbc8330c061fe43f887969573325c2078baa956f33442078bb2956b05640984ab385d607fa558c48308792abe0ac8060955b26d41ee4aa9844e0822553c0191ca1294e52987fc949710b45254aa38a42215c20284bf15452a960898d729547101454084210ae52a8618d86ba908b124420e84028f2f120c42247378e6e1e5a422c84507ed2a7e1418200953b20cc30187f9136a10fc54cc55715312a6e28183f89533135c54bc4db07c108162d78204952b15f426b4a9389e2135a548c65509ad2a3e307860b064a1aea546c23d0d752a2e32a8eb68ae715a42b985fe9513151426a4a8780360faa542ce7d14992a0e27984d49503195426c4a799cb60f7253ac60309061d0a539c22f05ea082a536c7f107f129ae20a8eda94d30a4c115820894cf19343034a658d761832531c283041e296e018820894b30f740468a558eb61f9a529c73b0489294600f83e8949b084c0f44a4b802a0fb2524c78f076d291e2ab8440948b38fc1224a4385160802520c01f07d528de4038822945b10642024a199e960fe250bc5470d75285616d81ec94270564505c01100c9282617e831902912806419828b1c9609124f9c2131d0d27c6145824493df083c0f949ed85d627ae107820a937b10241fc49bb80e60d1e0dc836086870d0c1a349b9898a043a1a3c34707ad26de2aa813093230b940fb498d8dc2181a43fc29304420822439c0e7011921c620783f890db083c104486b85460822433c20d04160a0c107824510cb3a3c0f4485f9cd210f242ac73b03d22136122820f05060822425c06d1d05211621e840908a20faa41dc06d0342065241bc70d0d0520b616b81ec9057120c1fd481f8342005c09947db89723cec4114205839a08120cec589033903be2c780ee8f2301ec3c8419f83a2067a1d6c72707591f3618e8ec68d531ca4354419b839e066a388c7250e211c4e39287128e1f1c9438746a78e521a9a07ac1d301e918d639586348c671cac319415383a2054a37ec7270df91dbe3ed876e8f0b1f6c3c2478f90561e3a3e1c7cd0f851d6e3e6875a8ea31f343a84759903e1d623a7c81f0e9d201e42288069003211440047bb908a1eea3b6c85f0ed9205642f88149017217c405411590e604523ffc8730ffd1f2e43987ca903321fc40c4827907621323abc8550ead1d2e433874a904b21944254603906e180a2f1c82d0bc5208e41385e2904320942f147d79046178a3eac8210bc50ede3eb83b68ed71f541db41158ed604523b6c76d02291dbe3b78114836307340d841b3839a06ca0dac1cd036903de0e980f6836f07340db45d38b7e174a1ffc72f07fd17660ed85d88933076c24c485d80420fb20c3c1dd030d12ce0e984b290b71cac791485780663c52421c54b1ded20e60eb8f0a906b07547844831863a3c12417c4c31de1207618e8eca902f0074761411183b60442085c1db021504260ed8108821f076c087410d83b604320d6c1d70359094e0f0825284a3078412848118c3210fa406c72b1c6908260ef82088417077c105420d83be083235dc7310d7507ce0ee81f283e307740f841f783ba07da0e4c1d50391095e0f0825684b3078412c425583c20952390c72d0e411c2e397870a8e8b01bc3a2480986ee3b62402c07d089d1f4e0128f66843b08741db87d30f53217c3d447d9876e178c76f87d88f9f1f3c1db47fb876e1f6c3ec47e58372036a017c4a5005e101a391c0730e451f7626d83de8fa3078472947c59e9a3d6a3dec02305c11e8602781e88ef320bc3014763803e0032075c1e100ea03aa3b0c5571cdd1b7e36f886d0ff51d160f0827504ad1cf673084408d4b00c40a745eb9e520fda1e7c1b91e3d01360078f1a80972a1c39e85fd0e5a18a42f5862b053e12a403e84791c76) (ReplayFast.packedGroup 6 0x1a4e74f81d503ae064c59685ed077e18ac39086931f1628f448b469383aa075c0c98fcd0c0e07540ec86929f9b076c0ea800b03be002458580d905162ba27e4c49f089d3a7e07481d503ae064c59681d503ae064c58b8337164e19041418e9e8d271a4c34a814a8dff19f437f4a6f8c8a39ba512c2b909711f6e15c84bb0fb5280e59583cd03aa075c1df8b0b05fa0bcc5128a6f05aa3f245014fcb80e211ac2264fc98b5e16241c8835f07913f1e2798fc58c9e135a51ec337162d161e32388328acb161c3658564943f08ec0f946ad8d5a182a50dc5bb143d0c3e0ea830f0c12286a43dc5fb079a0754443887b0e2219e435d86570cce28f2533c5fb0bda0f341df868d14ce1aea7e1c1d511da075c1bf8385144e3f0404d4a3f83aa05ac0ed89af06b217ec1ea8aa10b2628fc32b86fd10ee3cec42d4fc18bf617b41df868f14ce2a8251ec6fd147d27ee0ba89fa902b20843bdc8150a15054e3bd8152941f283c0b58a3c8b2705ac2c98a3e9f7f07540eb81d913c605ac4e74fbd83aa075c36a86c314213eee018820a9f7309840f44297852e08227dbc59b0359299e53387209f6b0b0c0884fb388c611327d8c29f04b13ebe17d8f4c9f5b101425f84068c03180439b4fab8bb213043174fa986f23e9e15d82809f4b194437a4f299e520fd27d1c44d097a113a7d0c45d0ef93e7e32687030de53e7613e84730c413e6e27a8f369f33136c0994f1d80063c7214dc5cf0e410a3e14d828f06a53be625e86551d7619545408ef909ad3e5e1ee843907ed3e5627383ec9f2713ac28984d29cab003c72a4f919db216fc2264f8f8e2e18a27c6c2990c5939b61098e6d14993e2e32986069ccf204430c8e6687930f240cd4f8984b607b2070c31d062a082a00cc01904fa07da06fc0df000e03827c3c05f00ca131c2ec4a5988a629627c2c3151ec53e0e032805f0a8a131c1eb4f818a96150c2024f7f84f609dc1a943ff86ea0ffa435c02d10d519de38186ee83eb07d433b4f7d893e112a5b7c03105f208321e9c027002608940348b6f10fe3d8c15083d300953dee263810e9ef30894009802715523d8c0348f7784160e6c18a804a8bf31f242fc43d3804e004c1e9831f1ec50f4e02f849907a53d061d285cf03913b0e260811087cb089c190831b1e823d8a137c26f04aa095c76183e49eeb0e8c1cc872e9ee70e6c1c9872e9ee3172c7b6c39f0e413dae2e583990e413da601083ef089a2bf42a585bf0b2a12fc1eb4f238b7a3c8a7b3c4c502213d8622983dc9eb709c43124f4f8b922bea1f2c01904de0f947a78f5b03ed3d7e14182549ebb001c000825704aa07cc0fb8f5706d23d727adc3691eb53d761ca8f5b857a0d4a7acc74b0fbe0f7a7abc1f7063a07ca3aece7b0eb93d4e00982371ec53d3e137801907ca0c740fb4f4d805a0a8c1064f498b3a0f5a7a3c1f306e23d8a7a2c52b02993d06000820a9e7f01f42254f3d881e0f7279ac323028d3c862df85c509b103ae03a8297005a3c840754f338af22a02797c25906d60952796c29904a93c961188b549e4715142704f21841209541c983171e1d3c5e14c8f211e2e0e5c41a82550062083410482f51e1d3c5e14c8f211dfe09641ce8f169e4317342e786309e2f01e40e44f1588f2039406e4f0f85820dac1a943fd87fa12a2785c1db03b2009c009822500bd3c260ed81d5052e0362782c40900cd2a16542879e9e07187c31083751e03168c3854eff85320964003820c9dfb009478d4ef98a863bde2e283d69de31c5c34c4eef8af2113259ac11102160afc59a4eed8c52032c3154ee980ee1132772c69115413b7e291865309a93b6e15984b88d2f171c1cf86970e4107be0f081ee9db3118c2254ed78a8a154c0a64ed5802e04aa765c5c910692a462bc8a909d8f0a645ca4a8788e62a1a761c06f04aa0e5412b4ec18c5a0e8c3144ebb8b2e167426b4eb18156029c161810e958f11d4310404b80962b1a551c04b154515ce02585728687012c1a144e1809613821d3c04b074d105e02584169d5f012c77747cd80961f322ffc04b1df10f5e02585fe86a7012c1eb435186a20ee41a94ead84d60952754c04b04aa0824106826b062e0f5a74fc6171c993a762288479089503e607c86609d370ca412c4a11942228fa39bc73703d93a6612d8e8a909f26d44274e979e9e0f7a749c47907ed287e1c88712943b195474a487d90fa1c4a4fac57d032105ce4fa8a1f02e62872747c6050dda06343774e8d81f601823c0c34904ad1d9e3b387809ce70c4c2a086a916ff12e479d886096fb0cec1244b638972158407b4b53866e39323f2c0730fc929fe3228602942329fc0b58a1096a3157c19d8eaa968718542af86411ced2d0602781ea9677114c7214b3580ea0952598c035041525264da83de8f8b01b40d080aa8efb01ec2bd844c8e6301f412b472f80fa0962396c07108ca112a380c4f709a9177624185dc8bfb120c5ba45f3806a10121f2c26f003207ca1e9c027002608940324069802601a21e4c77d07830d6c0d941558066100a07cc8250ef1035628083ec81a30cdc1244069844a07ca025c04b08122522025ceff0e621cbc1e983c9078217cc0aa860b009601a430f861d08e60f941408f45054e03e406a80d1001917e63f683f68be73bfc14187310e5e17f42fc860d0c16083c2f987c50866)) (q (ReplayFast.packedGroup 6 0x120c39e882a9ddf140c4154ee9853e2e52772c80b09c53b2e3ac879a8c9711e43254e8d80be126403248499e722122595c2db1655333e2078cce9cc3378c69e83351bfd38e6112886a846f08dc17181f0999f2d1479e4b358c8e19246ca4b2d881e0fda595c79b03d92c9e15f8352964b0a64106447588ea0f5a58fc5bf16052c6e0d0812c909f213c33149b9814a26e40554b1785d20dcc096483f907e33cc30b8cca95770dcc1b88abb078a0dcc1b8810f01492c4e0f580450e9e1e6a585c20f03d52c1e18f812c95fb06ac0964ae98f2a1e6c73e87eb136a3e5c3bc4ad19e9621c255dc0ab098a0292234c39306a5117e22f8468955b107c0304aab8dd60dbc3854a838abe39da53ec44f1f463bda53dc03105ea3cd41054a73873e18c2537c0270415299e116820a947f009c0264a3b814e0ddc05445f3857e043a210c50f084217ca51cc7e707c128d613f827906a528ce66a8619198928c614c820893d727ac0f547618a061d8426c4a2f881e0f7a515c0330842145c2024a278b2a16742264a258c321102511c5c10c5128862898a1189d61352507c071091a117c2254a0d826205440224a078a261352501c113196d27ee2078f2a93f3084c52681fd04b63d7a4c6c5791dde3be4227487b8a9a135243cc4f107ad108e0148423080921de0198404907f185430c8cce9007209c3cc47ff8c2e1f6e19b82468f8b2a6c26a47b9881e084c74b446988d20f5a134c269052209523d1c6190ee90c1618282528f031cac3ed40f586fe03d21e9cf0b07a51dae7b4844a8dd3193c54146e1862e3e12349c4631f2119460078efc8bf73ed459a45f5801e3a3214bc02d052d035600f80d48baf10a47ca45d184e23d722c9c0170f8903ae0758f4c8b2301d4784453f83aa3c5a29dc6511de114d630c843c84cb00c4132429b874a0a6a242cf0b1ef111662a38ee487ab01e43c043d1806229ca1d6c5570a061362199c4c102190cc603e844c861f162c22c430584aa01d400381590fa63b2c0a3426585f608320edc53d0d51064e2cc870a82e70aec153417186de1ba438540f586ae0c043b5409b857a0e6c10182a68107064c041817b0106064c0b88193010607540eb817713f1020e0eb8083140e064c0ea89fa8107064c3d1816b03aa076c4d7830f07aa0c1419980830b261a4c1d688771e76216c370408383261e8c7df816b061e0f541828fc307a215040ea81d7070a026c1c08a210662076c4d7835903961b8425d808302e6186c51880850b2209944238509100620a407a8459090a189c519426583b6075442d89ae810712ec04182650f7220fc25c43d583261e8c39586e0861f076c0ea81930f4605ac4d782b90dc10c160ea81930f4605ac47683591f7e072c0eb83c70bea0c142e885d70a6a14ec2a0853f147228d41e88a2f14ce0c3c04d87fb10f61af47de86670e150c160ea81930f4605ac4768fbf03ae263418283130616289c1e88a231f82026c1ea86930b263ef41d688790bf616cc51c8691147e1b822fdc1db03aa064c3d1816b135e072c3ff882887ab17ec1e385f507aa19a47d2870a931b072c3d18359131a1dac79d81db03aa064c0b589af144a1b824c6c1db03aa064c3d1816b135e1ffe25d86e08f47064c0ea816914551cc63eb87ff08b11b860ea81d7141a05ac51d43d183260f4453e4693832607540eb8a108bdb09c412943d183aa075c50741938bda19540ea81d703260f4456886f309ae136c37b874516263f2c59286190d263e7c59381d9002e04ac16b8779104a199236cc1d503b200040a446d580e2113235fc1df0c0d0f461e885ed0caa1bcc37a81df13190f462f681d503ae064c35f83d11626201403e872f0e62113430d86270de10f4635f81d503ae064c2f682410db22c6c7cf83d1077e1b5422886e10c5a113c03b82a68dc3090458585fb079a0f441df849f15d20a9c315828b0e2e1aec306860b041e102455681fc8dab17b412083d1077e1134774800b0da91b661e883bf1f66118c00580770dab0a9c36c46bf83aa075c0c98b250d7e2c4c30c86d50dc21a4c72146e183aa075c0c98b250d7e2c4c58585ed0f46096c1308b0708f218a430f86e1172527c623c862c8f4707540eb819308f218643498e4703b607544f8824515d20a0c06f46d583aa075c0c98b250d7e1b5458546d98c0e18ac370861c8dab07540eb819308a62c6c2288b130c32020434981db078e0f4434f86590e761fac368825b050227c41228afd15d20a0c20480df08f212941fb8b1e8da3114431046bf943a17b2349c1d503ae064c2f68f9f164e190c58b45ed83aa075c0c985ed0d7e2c2a2f6c1d503ae064c3498b130bda0efc7e787211c711b1e03a8fb08d7f07540eb81931f9e17b41df87210d262c4c35f86c71d2a2cac0fc8b2d0c8a17b41df8721079a0f1c2fa864f0e162c5c17e82f304021e8c3df8a030daa1b2c53d46c7850618aa35fcfcf0bda0efc3908e6103aa075c0c98b2d0d7e2c9430a8fcf14de2caa35fc1d503ae064c7e78b2b165a19142f683bf0e421a4c589880500fa1cbc398844d08f20a0c138861b092e2c1c58f8abb0d8e1afc36486d315551b1e36c86d10d8d3f3e0ea81d703261a4c7828b129f9b38f416782009e0b07847c54abb83b6076432c8e870fd6083c10983f71e0a2aea74fc6530a46136251ec7210c55) (ReplayFast.packedGroup 6 0x48400282d7127a232427d89b6927b2ad47a481df05ae200c5a48005001624f4270844b097e0f5c7578a27026524f67a488030af62ad47a481df15d2366449e8da31b2e0b5c40181211692181468583510672252c27b867512a216641ed83d708ba253255acf4903be24f46d188031b2e00242f385bd0b7e2ad42bb84071a160d446cd833912a6252c1f9894e9e933d5409084f703be24f46d18d9d0c2a2ba46cc8d970c920b5c40185570242181433a85991e9216027aac8030c0a16f449b84d49e9320cc40f87f9189a2d2e229843e956b002440185bd0b7e101c2f48ae9024210cc27b82d7000a2ad2574c1df05ae200c0908b490c0a001406a85010ce60fbc2a884e10b7e288a49ec2d7024218147e0893789ee048235cc6b90aaa05340a48931873a0bf2464c1210c0a0b5c27d867290f30d44427c34d072e0642401c0e90241147e7918461074e113a1b3c5c70de904860ef851f1b320d9c0908b490c0a001427a866387de3c8c26b451f82420d9c2a2880303be2d240ee8605000a147c26d84d70b7a3c8c1eb859b0b3204b4099831f05d20dc4312451f83be07746a98d971b3e048420483670a8a200c16d864316920f7c3f387e30f3a209c0f686650a3e147443c451f8dee096c1b3812103be2d2430284d71e4618921b3c1df1006365c5a4860509aa136427884eb07ae15d4155c1131a15067630284d48243200c0ef81dd1aa6367c6cb82db169218140048005024224bc1558bdf033a10146cd8f55081e36641f683eb0b3a147a0cec1211006077c3028009000a198c6cd8403033a135c2878eaf026506760ef82ab17be365c0ee8d531b3e0b6c090892f000a2d2440180090cc6366c20185c515d2366420a84131696002c2a183d70b42167c2ce8a270b2a232449e89311b3a24dc1b38453189a067475880a70192237a331c1df03ba354c1558bdf1b2e367c16d8121125e200c5a48005081e213c6cc42ab83be200c5a4800505563664331884f95d21c562e385c50c51198e00281df055636641f683eb0b3a048440181dd1aa6367c6cb82db1692181400484051b363d5428fc4d90bae16fc1eb42ab83be365c0ee8d531b3e0b6c1558643001200140ac8065041e07ac3cc88270cc61a8c30542ab83be365c0ee8d531b3e0b6c090892f10062d24302800509b60f6c49884d509ae04c475d85bd0e2904860ef88031692002400281211b36101420185c515d2366480b81df03ba00240908d9b080a406417483c51dce18442a3851f0d7504860ef80051e92077c80c82ab03ba0ba41e28ee70c221a8c6a98bdf06e6367c6cb82db0c8600142078121025a136c42783dea0330c74190861082430774302831f02420ba41e28ee70c2213542a38edf0d750aae0ef82ab1b32405e0ac81dd03be365c6a98d9f05b600240028065041e207411e82e906e60dd409684db1fb63d42155c00505553d56497893307e624d27a4c2ab1b312ba61f683eb0a863d22506c48d0895200e0ef81dd1aa6367c6cb82db0c86002c4018409083a12fc26184251b36112c6cc8d9d0c42096c57481ec9007200c2fb8a8e9007200c305880303be367c7aa845103ba354c6cb82db000a1024212842f0c1a36645ef820f03d63a5c3ca84db0c421d2c40e8a0c90073d5422881df03ba354c6cf8d9705b6190c35186210c3a096c37b81ed0cc3200c3304f5583be367c0048f550d6640646cd841d080612f480b501983be367c7aa86b31b2e07746a982db202e130c26284bd0c1e4064497893307e624d43468628a0330774004800505d20f145578ee6a02f077c6cb81dd1aa6367c16d893105d20dc43104f5583be07746a98d9705b6182c3068409084a083c7aa8d98a02b063c2e181948eef077c3bb5013866e2f3a7efc2e71ec53de60d089b8955b01ec03e8cfa8f03074c3c04aa380662a8a014c0291559033e39380ce8f0b00943c240998c2e02625bec01d1ef108de00e8236947f077c51f45f58c2e2df2134c06f04d1164601185f481d701e47ef402d81d600b42c85011801e03ec0118062a01f01ec03e8d0aa01b06bc0c7500b8342063a804c31f05d1401e2bb844e9edf07847b7500585220d4a801c1e1049d400638186ec9fff00740088bd69ffb09c455e4ffb85ae05440984a6f846229ba137c06f04dd3fe614189f09fef08ec0098f629feb01d412b4ff385e6290a7f8c7eb1c7a0fdc7e981fc9fdf1bdc12d86248e2b05941eb433f8e2a0cfa7f6c22704153fae2a1869c9fd31c9439386da9fcf127c3164fe5854618b27f1cfe31c4a18646f54fe38c2e18546f24fe18e0618727efc2731fbb0d0412b4fdb88a218927ecc2c5021d3f5e386862a9fab0dbc30f4fd3841e2bca7e8c31705f93f3e3268e949f8709d423586209f831c0c33a4fbf850618b27dec20f03fd3cb61388f2c958f09d45634fb18b3218727d2c45304c2399a7cfc6f70c493e56233856f06613e4678181f69f0b36a43238dc49ef309b44c84f779d7a3da60db80d381a6221a522c2e7157a3d8c12d820f14893d7e19b8d1895532aa41138f631eee07ca7aecdd70c8a376279cccdb0c82335a070c0e100953c5e2048e3a9e170cd419c8d6e9e1335e43228d7a9df336bc3228dac94cf34c4407c6451a651e1617a8a6688eb11bc23a44a38f0a203a249c4a309260f5a77bc39b054d3bc619c8dea8e7b)))) (q (q (q (ReplayFast.packedGroup 6 0x177c10f8105008e049c0e881d306da18bc44483b5019a1eaa317c025043e0414023812703a2031c05f85e1802215922efc21f020a01a4093824103a2074c0f883c506da0dec77b83b5021a131431141f1808e177c012821f020a01a41ce812703a2072c80e85d506a605f4008818303e20afc15e805e8bbf00940828069008e0f2c1e183170bb6004474645db8372175600885a08acb060c0f8c1f100190ed64cc89970486266a10fc10500d2011c1ce81270482072c1bb821f00220ece012865a843f0f2c14080130dc1041609b804680d3011c09b8025001e07440e9806901f601ac444800c80d3011c1ce81cb00d20274082809f043e267c1a9421f824e0904023806915c2024404e8025001e07440c1800d1c6e07c645882431165060e45c800c80d300940078047073a049c12081d10396074c80f805f132e026c4cc8243133605fc7a081c90b9a18ba023c127048207440e581d3039a01a40ac89950306003c0d3809d01f604144ea821f004e3bdc4eb824313b611a402381cd03a227644ea89d303e2268210fc1d102b207340c1806900da003c456800c830707440e68159043e004c37081d3132a060c4ea82c303960ddc1a9839f075e22b40348a711f55060e10f801303a607340e88159132a22b4034812704820ecc023818313b60ed441743b384b6087c00981270dc2074c0e681d102b226544568069039607c41b983af13ae090c1d989da843f01a40d1821e876b011c2b2809a843f049c0348159039a074412083b509ca275400881d3132a22b40e585d50bfe11a40c1831713b201244e981e5043e27722eac12700d205640e681d104820ed427289d50022074c4ca88ad0396276c12189d7075e0c5418b89d913a6079410f89dd009212642b2c0c31e3d087e0e681d113a600dc10f89e489cb0ddc14043b583a607340e88159132a049c16182bf13aa275c12189db002201a40e681d102b222b41d9c0250305087e1da83b3101a212410f43af87362c9a10dc2c30501030e0c2800c80d305640618069039a074445687bc818701a409381d10396074c0e6806b018605644ca80ff0182275c12189db06da11a480d40c380d201ac09381d103a607340618995134a0ddc404821b1355030e034807700d6000c093824103a2072c0e680ff01860ebc1bb8809050220e40d686e10b4e17fc1a9839f0de213944f089df13c627a44ed86cb2041139602b81191ec50ebe0e681d102b22752034c15900d10b7e470800c843709040e981cd1f6e06b408c811b135e169c4d389ad1362086c76289a88437197c2ef85db07660ebc2ea81d30d961bf4437887510321f1c40582df09ca0cd41ed8acf14b21592034c1d103a607344ca806906ee02744ce85f1035901a60e981cd03a2265409382410bc20ed41d981cb006e27544d189db0486275c04d839b057e0a9c4e981f900d20d4c1b989d903ca086c3d488411db62792034c1cd03a22754093831500d227640f28b05066a2cda4d1c127048227424d0c1e515de0a2c597499d813a1762417c24313ad049e0938159203201e40378075204620bc0e681d103a626540038003133a2c842f884c5035a0ddc4cfc37b0c4526760e681d103a6265402d84991f0e0f140d685a50b4e188a417d023024e406403a806f00f201f4003800302b207440e9839d1e8207242f285e90b86173458e81ad161e0f141bd810d13461bc403089a1133e266c365882f172210dc4ce5023824e406403a806f00f205640e881cf03a607344df8993073a3d040e485e90b9a043415f862ea04310dc5c8501f80be0c5c32d501d82fe406e587801102614066093901783c21eaa779c2bf04a908ce133823303e52db61ce8fd08cb70ddc1a982c10cb52b860bf89d186da3b1232dc2c300bd10fe21f8ae10115049e01289d1024e2d740088159026204ac27884f716da0b6c59981dd0246405c32d839d203206b472a8091012e072402f823704663bca80cc01106ee07da32dc12b026207440e981cd132a052404884590b420dec32d501783a207340c1817d0596276a4e8c12716ba07440e6801102262c440ac88b5025627640be87aa824f07440e781cd006e27fc0ac9019024e22ac4df9017028a06240c58acb138a273c5b983ff0d96274280cc9ff02b2004418a8a95025a2dcc1b98011025a2a540e881cd1dbe009480c81df126222b280cc1a1034a07440e6800d030605f441c89db13c603a4365870b13d127fe5ae89fd82262c424fbc0710f55279e0ac812a8cb7073c0e689e7023627dc4ff865b13f9279e0e881cd13ce2762277c4ef1f89405e3d58ac088d30c5423442a185422dba802c74f136a01141ef815109b604c27aac025002205647c34f4985f63eea2d0c12b026216840d64eb3884a183a758c2131d65368614e9004944f147426c4803944e200a5a4c597088616023e7c3570f9d2ba62d381ac8f9f0c243e7425180f2094249ec64f09aa000433140c5814e13040628eb0926f188430e83790b3e1c2a401c54314f9048649b8120855716542a185bd07ad04860ef8d97100604842bd82aa8243077c5a48803033a07746a98121127a07b40f5825b041e183c7918620927b077c6ce880315d2342c2be8da30c2a24f40274ae983be2ad60898d96927b077c6cb86471dbe3682464c4c10805198e33183ec8d73151c35786b88243) (ReplayFast.packedGroup 6 0x107620e83d6959f05741eb4ac98b4e0024202851709252aa61cf82fc9547144c1eb4a898b4e29f61eb8a118c0a284253dc2bd054d29ce27c83ec949f151c3054a358dc6187250fc54b151128762d38009080a100c2e289e989220f5a4f2c1df0292053c4f1831914e60bf24f1c00903be0524578814e93c3181426a85bd09ad277e30280090a36101c2df84d8807700ec01c892f0c1223d24eeca4f03d9276e261860a93b30b0477341cb839607224ebc36f06992756291829a93a707740f08d7b1e163422383c55f067625522d3c7070b4a169c30e49d183ba07841b58280939f001409549cd895a10dc24449cb877a0a024e4c2470f5e39f450a47078e0e0014278813290f3002c0f0836910f127164698c73066a30fa469c33b066e30ca383c6051d76234c31289c5000a07741ba85a70e0e2c1c174498580ba3b9a469c9850e0e234a4c2c371138a00140ee81e11d920f2c18f8afd0501234e4e288d30c0a155c26b48d3930a18742d2859711a5261632b89c9130a165c30e49c9819e0dc40f0808103ba0a041e582e90e0e18743028eba90433b9441049c7806e106a4e2c5950c0a2a4a4e1c3971591270600281308d530c4435449bf857203da4cbc01f09ea020a29fc299005a14fc12c825504122dbc53d8996936f103c50243b18062077c32982fb0a463b7c0a6814f09b2047c1d849b18b7e101a2eac5bf07ad024e003800302b23d54049805e812f000c0ac812b012e0ddc2ea49af805606e40a449ad84c228524d5c26103d926a60c8836d0699269e01988571c9214844c98a2b0b7e13fc7d6856b07ad23260ac8148845b0bcc1008e7f05a908a6114822d06a513fe26a8b1f09b1107e32784f3010506ae1e1831d0b4100a62e680c9098207241dc83bb077a0e74087810d0fa600a40388521095100a6260810f004a04340d58123005106ae260810d021e056400884a9083e0aac09685131d5d00a60ac8011005206ac095812d09fe0ba220fc803089a027c096402982b20044012851707ae107c46480288107020c26a46639d4a07f22b6ca0f0ada0f5a041c0830cc5038604180e0875f020c1d749a58106368227cc08309f107c604181f09007020c40149a3810629f249ec08312790aae04182aa88d3020c234451f8106147a23ac08308e926860418aa884df020c13744938106124a4c6c0831319117e041845e933f020c51a499d81063dfa2e8c0830ba1266e0418f82851f020c147499981063c8a4cbc0831e1d1dae041876a932b020c754404b8106012a4c9c083154515ce04185728687020c1a144e1810613821d3c083074d105e04184169173020c78647cd81061f321ebc08307ad0d4e0418352916301dc7e448ab81423ed243ac07303822b9a2ecc10d0bb23bca437c39b01bd212628e857509b121060f688359d9621ca417c00700c120b60098a1e82e305c430f481980ee3df2408c26110592036008812c8f4f114c40846e582d2022236cc4790f21196e2bd807b032118be13881f28c27084c300cea303fd177e10981ea879b01f480b43c78f4e08021dfc2610c250766130860083af1b9475a41d59c8e0262041c08303aa1b6426880050c0d075604181d503ae076432d808303aa075c0ec83c7006200241e683bf1f160bf21e3c62f0295020e1e383bf010620342ef834a901b07640ea81d70322001c0a48079101a13340058606901b0f1c1df808309ae19541a6480b89ea3b7a3e3c46307d51ea62a0858d8626163435346fd88320fb2378c61904891b9671f8a428dc305cc31646cb970e091232dc1490c5f132c09645e180221dda2efca1d069d176e14581fc89fb083c30744f989f213f41eb45a380663d1208ec0230239167e2a689b68acb114c72f448b8a9a1aea200c55115410ed603b80e2876715242a784d486670b1408842e18676087e19b8cfc83e3150c2cf83d683970e740a6418986ea1c2a093c1c900560532082c69d0e4103fe372829a819b00940a34069897a015623b85a30c3d014e1f9848a808f05640238069039e07440e689bf028a2734029839d1156074c4c98025001a01544e082c30126043419984990bd213144e58401138e07244e483f300f6062c5c18437139d015601281d1039e011c45581cd137e049c0348053001a074c4c9824100aa131c066810d078a0afc4e18243138a062476240cd839e07440e980471326009445581cd137e01a4029800d073a194404a8071039227242e185cd139e272c21b8b2302262dda02ac02503a2073c02388ab039a26fc0938069028a2734029800d03a6264c12089c700ca0b1404d89c30486271441a85e90b86173408689cf1396100404a807107e6272421b8b8280a7073c0e881d31326014c02a860e80d3073c0e880471156074c4c981cd137e02fc3d54047808e0e7403480cd06e6072c18a835303e203fc10f817d075e0b0c093824115c204140e880250bc1087e0e485e5035907c60088105008e0dcc0e881d3024e0904570839d03960c541a981f1057a009402f41f187660ed2066c105008e049c0e881d3043e00942ed81df03e20db42b285df076a033417045df8aca07c41b6862e8acb07c41b683c5043e176c0ef8025020a01a4023839d024e09040e881d30bbe026c1da810d00a617a42b2817d0391177e08280691d1a000c17045db820a01a402385df0bb6)) (q (ReplayFast.packedGroup 6 0x2da44ff857b09a6140c3c884791d7d411e0898b5c8ebb073c0e981cd08a6120c045875d01713bf627a9047002a3bf456c904d15ea0fbc22883ed085610240e781d301161d543f583f907ee140c24184d316d215c4270504da08e13d400a83ef08a2008c041863d0c0a1954788811d16e62c441038b689dfb411c27a8b5d002a044c0418b110c0a3bf2823d04715b2412e27a9049803611cc1f75047958207440e781d3208a1024020874d0eae022c2288f9aa08b13d400f83ec81db07440e983f901da010275fc1d3039a02e475f83faa04f011c3e947b780561eda4f4c4a113d13d667ac80408413130481340e184163d8c10480e103e5410e55d82e8a08316f42c0503f87260e740c7503d85ca0d4a81dc46b04fa1882325c7230c961d0281cc23503e53b462fb8ed0875308c41d450378b862bea81ac4d91f0313542038fad0b7e16547c083d6876f0ac41ae83b6a067154c2a785f70bde0fb423b4da180b23682234c36908d13fae2df84bd07ad2d8e2a886ba8eef15347f543a996aa009c21680150752018c2628777018202545b1503188e60ea2817c3b9078a0a9a816c48307ed40ae32984d709aa159c28883d68a3f000400384f5089a147c1f650298b9a1e4228fc3e30a3e134a813c0cb0be5409626083d6a0470af411f83bb054d408613086f095070c5417e83b905d1081e30a8a8281c3081c0704fdf803a3f7a7abc0790a3709c4317825704aa07dc7ab82bd0a35407e30b8e8aa03b3d5c4d28254a0370b441668a569f0719643bc8e3d1cfa3e0c0ff42f780760bdc34e501988a6217a80bc5cd02913f260988315162d3ef6231881896a719245a94fb58a463cca7d5c2eb1f793ea632386431a993e2e28e83d69f0f056426c88c9017e170c0e54a13804a284a7c1c2c903d53dfe1078a569ef7084c7bd4f7d80fa263258bcb1702613dee1798a569e8b09843ed4f238c92190c71749f5828627d2719c6490c8638ca210c0790841295e52b81ea9e3f155c72f4f0f80f200c42104f0d959a0f7a779c6151be53b960a181969db701e454a857d069204940ca4ecb84c23a2a764c3c507960ba20bec01102b204b409881a302fa0ba418a80cc9d3b1fc44da83f71d3a0f72210c0eb0841031600080c49d7719243218e1c9d6701cc3d54ea989ea2a52751c6490c8e387a711c5230a42388a73fc4f715292c7658e812c9ca3200c26b4e478a9204b2722c1fd0166010a062c1a10189040608080da9c7f00042e983ee9b430afc7bd49478b66251a5c8c36907260d3a0c4c19303120dec0994b8797260a02257c7170c5501262638049021d014e257805297070c8c11f4b6f871216e40db4b63857e043259cc3a30e41234e61888d3187d2cde2768f36965f18747d48620964f15141eb46e786de0d4a10fc21f19f5158642d85610dcd2c861928352961f0d441a7839517291c063278700960b10a41f6419f8df6067a57ec383036926fe01580171ca1265629084d2928f19ec38849438cce1aea49ec5c303910c3629c830c927316ac40a492f9e3a29c2495c59d122b130c1eb48ab898a22aa193c555064e1aea45ac4b50971014e2d88052912b07442a0882890a31a3450b46e7897626fa341c6070dce064a28dc369072a0d4a210c29904b22c941c9899481c30e6c0704417806a211421083d70a361284203431b9db23ecc20b87c685bb0004273855307d90b1e279893c856b01d40e281b901ae0964797834e80770c6c1938905007503d62a884bf07ad00ee01d85a7064a2c9c44783d6807f1c74314403b960a03d41908327056a0b1c45a803b007e2254263892e856b0c94307832706420c9416e8683063624ac25580f5098e225449c82b510a22254499800903be002c48a80dd03f602cc5d748519c6e02b45b142dd8012001402f84c700c90b1e07a8b0f0012002c0ee832506360c9c428862d050638dc4a184c70986036c22586290d66251c1098215058e0b746c682f31ae90b760ee81e1059235e46b18d770c3218fc72642c783ba0b1c59b8b3905b9251e005844b03be07740f08121128e0b1c6d58dad1aaa36a431f81e51c89251e4a3803915f9251e0058009000a251c0c14afd9132251e07f861c92870c943074851916e250c01c84c7112d1a0e004831b064e05345878321064e001409884db0bee0c9435185030c521c34346894717fe300431f8a8f1d661a0c204885117f1251e1908327000a17dc587800903c20c6c1e183bb0d1a18b45478e37028e06e426380ad069616840408947058e255c5c78898928f251c5c7889691eb23d45f048f78372051a47acbe705b62f4207acb0f064a0c8418d832711ea1acc59388f701ea2c12482cafd15e123de593832506360c9c590888f897e183a07ac8af03a223dc00481e107860eec3168905151e38dc0a3872b098e06e4447834b0572216c47c8f3b01e92c16193831b00120534593832706362c12593c32700120c6c591c54702992c862d3800907ae17340a34b1f86720cd45fb48fb91fe23ec1f98900961f0014190832709ee04c2583c5c70dd9250e47b803f12852c162d383d715fb00242e4814695e300240a643c98012051a1acc35902d60f22554c1df062e2aa2577c1df1fa12bb60d980d30e2119762da85bb12fd0c3632e830d0d4d2b9e1c98aec95c3002c0f08351072a26a250fc605143d) (ReplayFast.packedGroup 6 0x24844bf83910cba169c35e8563016a02bc4b388a109820f5c50d85bf110a25dc3c781770365158e4bf83910cba1af47b48a1a867b00240a7817903c2158c6eb81df1b5a0c3400486bd13c6052418c86eb05fa0df419e81750ef50cf60ef800902920c6417e837d0dd619740058d310fba06cc0c7895d0f1204643e5893f06ae0cf21c7c009071d158e302856309a90e3e2028553071d158e004814f0c0a158c377830d02f200240ef86bd02920c642a782fd12860df408987108ef7257448b828b0e1d1c4632e87dd036625fc4c7878b0a661dea2b1c1790ac517562b98a80871f169c0048fad0baa101a186c30d11d223cc47585b302f2181400486bd13c6053c0a488dd0632153c1c786eb0dde250c478867b0a66251c3bd8882861b05e430280090e220c341c286f48e2305e430285630ddd1bae0ef8e808ac700241c2c1df06ea2b9c0a7437580120522186c8eb11e60024002800b0d7a1bac16f83850ac623c433d894711063b7418688df02920dd40ee831f0e060ba22b1c00902f20524185c703064d05e63028009000a002c35e86790d423b844458f8f115223ac47985b30e4a05e4474852f06161bac16f83850e22221445b85bf0b4e3fac1eb88e5095613042c58ac111190c2e29788f30b6618140f086bd0dea23b41b783930696160c0b385630ef6206a0bcc8a911e623ac2d98f8f11163b8430286a10cf2002400581e102f21bd41b783930696064408d814882f3153439281dd0cd2237c2d38009000a002c35e86eb0b7e3fac16f83d711ca0e141ab84c10e2223bc4468881110e0ae40e98eb90ff605e418588c3023622b2454cf8f1dc2169c25788a90b7e03d4004803b0c1e232415e8ee6915319e430286a1111612bc004839b0292233c00581e10d7a1bd41b7834b02ce06443ee88a8919f181456648b78aaa0522454c11b12e9222e77086050dda00240a485550c3a169c7f58f8e8fbb19741c88aec8f9b12541eb471b8012053a35cc72b0e52262235ac6b907ad06363898a1b0b6623aa067c3a3072a1bba050c5c3072e06340e4404b8e061874326866f0d6a3abc3ee88b716e60284190860f09860f5c051804b0c59028e37985c10ddd028635a87030c3a0c8432686570f9a3f3c3038ecf0102028423a80a30e361bbc02588a9019e231c44588cf1d7e2352454c96d131622a44938ebf81662e3a757c64d0b4e181a3eec4bd1fd622e43ee4e8187260bf2025c39500951c3e2dd8f690e1d39c62cb85bd07ad2ed62de814e96e71c0c30f4a6d94da29fa5b8c57507ad2da62b584f109a529062bc84488f8f118c77a87c68d27118c76c869314812d8632984d894833cdc52084bf09f12d761738e8091570a7c03a8255115603724d0c03113412d1e11d842d0c1d2cce0d08ee296230564417441f8006107a57ace7b1cb6023c1f081991f3120be001882e95b3031c7a74ac183a620a2334c3750cd129560e58148949f32a41098bb481f3190c16d80f890fb1c941c2887d0f9d28b639285b30d023bea334c3210cd20ba24ffc021134127f62a28a4e9363195426a48cb88b60f5a45bc64d1f81225e2df85c301c51f7632690008a5714ac329875c8f93265c00f851f0c0a3cc23cfc1a11da91d3603b898c8bf3193c4cb4591897e131c06d41cf839e011c5b280331f5a164426989b10bf228ac1eb45f9839e16442698b5d0ad627f22c8c74d081216445b085f9158207440e984db1eb11d7601990348e9b011c5b28033039e10122fcc1cf204d16460e7804716ca00cc51644398caa265a0e7c0470a422d92076c5030eb9011e02380ed1d7e2bd2076c7c91582073c20480ed15b205642c840478f922b0402381cf14de2d1c204874d16d203b456c81d308f2120c57a80fb1ce24044141820f047607f4599879f1cfa39540f5889705922d720e7c7c91582011c0e787df0fd60fe428187d2839f073c3f583f7039e1fac3e48ac10e9a2da40768ad91dfa2d842418af507f2140c72a86051e19073e21c87c9158203b456c8efd16c2073c0e985f915ea03ec72a889b113e222c3ee84bf143e3aba2fcc1d3039a17e405c47dd8c0a1f7426b44398f922b04023874d16d203b456c8efd16c2074c2418af501f6395444b8b5d07ba0b4421c86588f933bf45b0874d16d207440e9840f00821d2c3ef87490fd23e5c1ef83f909b6140c26a863d0cb10fd62078f9707ea1104281855707be1d7626d84d28e9b03b456c8efd16c207440e981cd0eba2b0420780410e9a1f2445b8479093e02e457a48b783a23bf45b081d3081e01043a587df00e2112c2288f3c8ebb03b456c8071008e003c012843f001a2d7430285a702262c442bd89a309b110fe2898161029903b64ff8a5501da148c5b840ed94aa10fc281875d15ea3bf45b080ed1582008c023807303a2073c00885e1001a2d1c5ae82f3116e046c46547bd82b2033221fc75d15ea01cc52a85031dfa2d8454a8b73087e135c30280ed0f7a2b02076c40f01d9295677e8b6114aa136c8238b11152a134c21f8b7294ab2d744fe8efd16c22b2c5b9864914aa2da422986150ec910fe0e781d30aae15ec5b484530c2a10fa3aec75d13fd3afe77e8b6103a6073405c87c90fda0fec5968503204e2b023aecebf09b63bf45b0875d14aa2da2826c80309b129560e781d30efa11440458a5507c13afe77e8b610eba))) (q (q (ReplayFast.packedGroup 6 0x2a60bc80850272002c2d385c90a8a0f5c2618605000a029c054837706b214e431981570a77132c37a4359800a002c04285c90b4e15141eb84c301521874040853b0d7204e43e784ab074e0e94371865d039202b433a86e1171e2624460896b06b2258a370c7cf114e222444f889d06b315042d683588ceb228c5c789808cbb0e940ef81e103721b8229dc0850b4e0e9c314853b007602142d383a70b9215141eb88510c5a040c73f8afa8a7700ec0bc80850c0a14ec1d2885106a61c1427b86748a7702142d383a70c5105e604285c90b4e15141eb84c302f20774334861c82c70774334803b010a3a3c0b1885082f302142e485a70a8a0f5c2618fe10c4220743064163800a07743358669056604b2042c5a7000a077c0ee8179010a058c32e83d70a7615542a68af1073a1abc17e453b810a169c32e83d702c605e429d86ea907b153c0a64813800a07841a5836d06d204aa285c98312e6160c4bd85ab0a16138c769881290370e942aa868f024d1fee2a686af8d5e2c5a3eec00502591f3e0e981d111111f2e2c189388f13153409646eb8cee00240ae814c8cef077c498465d82f218140f085c30b9e19dc376839706de06f41a541638dd6197404281790b4e058c3bdc1bd07ad197632e86eb82f20f0c3198677010a2a2233dc49f16b519b6002867a8cbb002432e866d010a05e42d38005037a0f5c33dc54b026119b601d866d0c2119de30285c30b9e1bd2336c009062e053232ec315029918ce0f08ad68b1f19a409545398c0a06040bf86f4810b02140bc84b983be07843158629092a0e841cfc4bd06f9021638b808485ef12f431042b38c0a060432e40ff83be07741628057047d021e30282f6810b05e404280ad073d02162c7803b010a262415983c3079618140f0808712262e1c0408b8e810f163c01d808513120acc04389db12c9021e0438b8e810b163c15984b9108e142407f866d015a14e419e849508a2074c01d86b907860f2c25580850cee0204259896b0c6616c41ac467788a207740f08b2e8a730f0c1e581dd03c225e42598081010e0a04488408583ba078429985410a7225e445e897109660204042808702360a04462466d873e05e207fc2b30b1e05e41e183cb0c0a07843368677121a258c5c3861d010203fc3718b8f015a20ec7a046778076276a336c58f0076276c1c7465d82fe1bca25cc2b30b1e12e442d803b13b6258a25cc2b30972114442d8633946a260225cc6050aae13621c7c25b0c410ace2c78179074a17a41c783c3079617dc255860503c2228445282b311222e1c23a861d113a1b8c45185ab0b0a12e44238632897300ec45386b90956225444483230c190ace45284ab04b60acc31084b9097a130c41e862d113e226c72c8e37015a014a2c7c5e902f20e940ef82fd0ac6163c7a0812702060d4c382861d03be0774261860f02b208fa2c7c179074a077c0f0858f097a130c316860f057a06e4153458f82f2158c1d2862105760d4c382861c85770aec160888f0c590f0630683c10c15158e2fb86bb151e183408083c1897e0af4316438f89820e3c063862c873f2b2c7a0438f83be078426082850c590df60b9862086b327342c28a3686af00dc2b0433d892a18b2081c4950012002c14a810301b904060ef81dd0c1a182c217823e816b00240ef800b03ba078415e823f02020a9a058c0b111ba02cc44640b1816a02c4449430d8012002c06c84c101c50c2e25e861c850b0afc153417982f200240a781df073e052418c871705f905e619e830d061625fc1c882850cba05e400486bd029e052418c86eb0ac6254a19ec30d061625fc1c8833d050a19740bc86050012078409082f3128a052418c86eb0dde254c1ab82cb12690d5e0ef83190dd6254c0ee8a83023219b446889710b1e0d6219fc95d0cf62562185c70102f2077c38d89e3067a19dc33d89290012052418c86eb12ba1ca430284d50dde0ecc4a182fd077a0df41e0830d039a077435e8a83071e0c2c11f811b06ae242419f88d88cef05e430284d50e3600240ef814906321bac37783b312860bf41de837d13c60cf41e0830d039a077435e8959131e2494392870115060e3c185823f02360d5c48388d7067f0ab43e7816b067d0f060bc86050012053c0a483190dd61bbc38183c08ac70cd40d9878f110a1c4a1e0c1df02f200240a7814906320bf41de837d0dd6278c142833d061a19740e681dd064e2a0c185838f047e158c392867b12b2249448383350781158e0e6895d1252263c48483350e520f0615683c10f9d0e3e00488c8861724fc33d893a850b1dec0048179061a0cf42b1838f029e077c0ee86771506052418c82fd0c0a1bac0e6865d13c60ef418586bd15963ccc26a84db1192265c08d823f0f12355467e828512ba05ac46c478983be1e246d48dab17c2369430c8e83081e25223c4c1cd050a257446c890902d6084c5e242858cf62564492890712760a1443e477b83be05e4004833d0ac6053c0a4831905fa1bac1de830b03ba07840908d63119208fc5f58213121219ec483467782f200240a4814f06321bac30286768617181418586ee871f158c19e81790c0a00244f1814f02920c6437586ef0dea0e3c3bd89290cf60c2c492477b83be369c0f08dd10b4e0a2c6698631094e125456745638012158c388c15d0291158e0bc89e3061a) (ReplayFast.packedGroup 6 0xa7c4ce8b2e915b3b7c29184db1e3e2d8234ac6951ed922a639082a70c61125e24b88568acf15c42b348a588ce11741eb48a39cc22286450833b066e34a2450cad51a39227e6e78cd10516369244ecbeb17660a2c5f0489ba0720d4a44acdcf0a4f044c68e415582aa3c4c2938914912711444394223847a1832110c22104460d4a42ac2610f3a215220dc7b50f5e1d644da8e7d011a0f7401e81e886270c4c20d48918d760c9c591488f864e052a446c2c11641222e00981f2910f172c39048838812284a406c1591019220632286150d3d21f6756835290a3080423c885090eb190430b877890a30a0c391449989b63caa060c0070006019402f80c1057e1262409c6170c2a31823b9c6170ee51f2e30b82f3066e075a102c58504091f2628189bc8f5301ec4c64719803e1e5a38bc6e91f8e1c3e28185570e791c1632387788e07012c76646f589ba10341ef46f38f361e944fc46e584c2039c526828b0f2a1e6c3af87590dca02da377c20f1d191bb600b8f788dcf15247384395872a1b9a375c5470dc7131473846e18a6228b236ac02b01c51b2e03980e28a730c5c29c46618c5a188423c8660845308a45aa40c5818a0ada352ce89148519d6036900a8cd73e8c226846707ad127624e83d68cc3114429a465d89360f5a30dc6430c8e389a2ccc6170c3238622b3c56707ad15fe2e681ca8adb084c52b4563938a234c62d833918cd0ff62e283fc8a7716fc15d859708863baa29cc2bd040608fa17dc2fb0d4914561138b30831316640c4422d8c8e08b2272c52f0f9513261c8870e876f0c241db40c580da0312257c61716a50f062f4887482030f0408043d39c720f4a0abc39102ad10fe012843e892b15ec3e4446f802e2cca1e4c6471c650e962a68942874317447b74367804a23221acc5bf169108ce009823285ef165c7f542bb8a9624aa054c5991555011e0238b6480b7131c02d8fd88147151c1eb40858c32371a02bc3a10736051a025c05700962dca02bc05705ee021405480a30e2a0aea054c9fd0109015e17b80a900121c5c5548f35010a1c5c17b8aa90b8e02a400480570b4e158c1eb42bb8b4e0f5c1a5862b03be078415d434b892a18a215dc39514f5028e05185a705760f5a17bc0850e2a021430785450b4e012c1eb82c58986188215dc04b05ee18a2104c0690c41079e302899682af16ec0db410f8226324a083c545098e0f5a051c0850c0a16f41b340578a92051a025c0a9010a169c30280090016078402580a30586027402b83a70a8a131c1eb85bd0b8e0b1437a819106f20d2c762839501c6043c02c83c880af012c0518157020e001404e80850b4e0774307860b00ae151c1eb858f0589055e0f380a30412055c02580a301fa027404285a7000a3bb42e382ba83cf028c0f3804b0146027405480850b4e0024002800b061a038c2e282bb87ae150c72341e78586043c260862c814702144fe80a282af077c0f081730e3218a2051c04b04b602a404285030b4e181400481df0016078405186f7019e079c141817307463b041ca870308f20e9c2e286f5143a183c30585570ada083c35182bb06b2198c1d282b31ba2055c6f343a59c42055c700435983be078409082b31b86055c6d442bb83be07740f082bb0cc604841598d5a857707740f08d851ace0ace30c86ca83cf02142d3862d0c5612bc1d388b9151e12f47f041578c860b6c33081e6819f036c25387cc81470b1402584750c39012e05485a70c0a00240ef800b03c20acc30d82c50146012c1eb830b01b618b40678172809707840ee80850a86152402581570fba3b242724157800a055c04240a383ba0784161821b014613941b882ba863b14541eb42c5810a18142de8b0681470acc30d85a70c0a0b0c26289d101460f5a15dc085000a150c09942b383c207740428b2f056602c62e2862c815f02c4473889f015e2472159c1e10c0a077430e8379170e0f2c7f080850b4e001415983d703e2152458b42b383c2181430e837905762e1a081c8e1113202bc48b40a9858a02a40428103063a15f4159431d95b23d0431842c5815200a42d380850b9202a408184c107ae0acc2bf82c4856702a404285c90b4e001415984c107ae150c2a4812d000a00242d380850b9202a408182b309820a141eb809f0daa0b1628b8ed0850b0f5c2a4828485670acc08180a9074a058c31642b38c0a1bd40548103072e058c3184285821a042c162899a82c7077c0f0828482070214289810282af15242a18130820702a406380850b92169c19e83d68153021409c80850b92169c30281dd063a02a41b983590076151c0b1866907ae197437783a51e82040c1a940a9863a055c29c80a9010a0acc305803b10a10ace38182b282af0c74159837b010a18142378ae902ae13241d2853a899302142e482b3063a0dec574815703e2150c05481c908ea12542644633915e1ea448342b3863a0acc4e0446f872e204a159c0850566181426586ed0de60e94409431d8016001418e80a7010a17242d387dd0a8611bc1eb431d810a169c30280050c66273c32e8b1d063a132c379431d800a18cc0ee89cf01520024030831d0cd2184232ec1e113850c762d3800503be077418e860b047e3b243358b1c8c6700141ac816302550d6630580a9810a02a42e485a70a8a0f5c1d384c303ba07840bccb2f0c59)) (q (ReplayFast.packedGroup 6 0x18a42e383d70c5a171c0258e3716720e8c34680b50c190e9602581e106a2255430287131d7a1b0433c867d12b625641d284d687b7181426c42bb849a0aec14243b5993e120c6a442bb8c0a04e426c428583ce18a2126c04b0b4e170c2c041e7809600247a0816b82921a5c0a340ef8226020a04fc04b0b4e4102041c0830506027c31640af91c20f5a04fc09f083a079c025800b0b7e0d64474409f813e169c0f380af1422123a057c09f083a169c0418283015e079c004800b089603742628a7c815f00240058896813f079c20e809f08863efc041409f83ce10742d385bd1546002c5064083815e002c0f3808308960ccc28980ae8107012c0f08351013e107405785a70b7a132c4a88605000a020c281891703ce077c23c83590c4e0e9c246894d12ba252c1eb865d07b6143c2a38da51bee37f437f8958815f10740f385a70c0a02bc07785bf091a21ec1eb40ef8c521074057804b03c20d4404f891703ce181400585c10c4e112c26a854d114902be02581e106a2027c48b841d03ce181400580af0b82189c22584d50576182a057c04b03c20d4404f8953083a079c37185a70c0a1a6419f8d311bae17d43d887b51c7a26d405785bf091a0f5c50f860a815f077c6d681dd1af2254c004800b0896101c4a784511c0a0fcc0fe894b07ba084c6fe8c0107c6292a04fc09f0c5202bc20e81e70b7e169c2468a7c815f10740f385a70b7a02bc2468aa2815f18a404fc41d03ce1b8c0258605000a002c0f085c1049a132c04188a10c6e112c04f8b390a22229204fc00b03ce107412681e10dc618142d3804b0b8200142658083114218dc22589d500120ed446e80ef1a3633140b580af118e131404f828481df07843718605083a169c02585c1000a093426580831142002431b800b03ce112c4cc84031192246420789d5076a247c19d832d192a02bc26282850dd6027c3738925118e03bc45946378b4e012c26583590c4e0e9c48d891f07b62462126c41d0b82079c302800b0c6e112c12683750766235231bc1e71422229220ec1f103cd07960f28732849b127c7a041f18c0a002c72884d883cf1b8c02581e106a218140f3824d03e20fac27f841d1a561c1c6e8441d8c0a135c2a185a713d10fae02585a70b7e16020f8c24d0096169c70089df0b0207c2126c1e708f2012c2d386050012001427f85030b8a0e9c2c084d709b6150c1eb84bd09820fac1268df91e52103c5578bfc849b079c2d38605009613fc1d380050b8a160426b854307ae12f41f584c109b6140c23c86e30c6e07841a886ad07f61fb472587f90e8e346c6948a250a6a0934229889912ae3ad45c741e78dc6012c0f083510c0a002447684d703ce07c420e894f12aa157c21b8d2b129a277c15d8402883b181426c84d70a86012c2d3800903c223244ef841d08051ab6371804b03c20d440ef8d0d0e0e04820f8c6051c9238020f3c60511da136426b854309b6140c0f386e3009607841a885a70012002c0f8824d12d21b1424186cd0c821914367898713aa171c1eb86d70e0e325469786ad1a611b5e0258009001607846628f5d1baa1ab62c886ac8d9b23b40f3860509b2140c26b84db03e2093436286e30c6e136c0258e5f08a228142048ec1126e18a438a86ad0e411b1637181e11a5a0cec6e9424d8dc618dc36b86030eca1fc41fd843702f634b20f8c60511da135c26d81e70dc618dc02581e106a2253c4aa81f1049918de0f086170c2a374a126c8ef0b5a1b8c0f0873f10661d9450287831c9612b421b8585081a3fa45bb8dd30faa3ad412641f1809607841a889550c0a135c26d84d90a061b8c00480050016190436686c512ba256c4ea86970b8e07c416f894109560e24795840d0c6e03a47044637839a16b424185590abe2c6431b48ef8dc6077c6d4855f1a1923b602585a711c9079e0f386e3009607841a885a71a5237e46e7870711cb288c2c047e180b20522371c04b0b4e18143f086e30bce160426b854309b11b8e3f0804b0dc631cc2d3860511da11d42c088e509ad23b63f0804b0c0a147426c84ff144523a646a88e18c0a00241d9851314a91f8602586e318e63f2c2b885a7141e0f5c3028a208dc7012c37181e71bfd1b8e474845103ba012c6bd88e103be36bc00286e309b60f845bd87e10fce0b5c3ab879d011e29340cc89e718051b8e302804b1a66288404081e11bb2077c6d781dd1af6169c00480050016135426b8b1d0dc60d6409c815901b6300c3728cda91d3012c2d386050016288447484d713c223542c048e98096239627b89369007194c26b880316c123860f081dd1bb209846bd46958b961a5246cc1df14ed1ba6015807502451976329902b0ae2135a224c44909e7123432e43e789e61ba41d383e6893b3a147d988d90c41123e247849c91bf188430e88d986f2064a46bc01b00e20c6a46ac44b089a12342b348d3809639a22cbc8cb09ea165c2df8eea91a300847ab47e580561f922cec5970b3a134a467c0a1100a0d422f9c4c50be523264648dd11de2347a464c8cf11920cec70348cf9a560cdc6a248cb89ea134a094c12909b1232619c83351bd5019601280648a4b0c8450b431d8a4a0c72462c42707ad230e23088ca8667119c22e8e711345044608883330796299245bc2831e49145e28b83d68ae719541eb8573144d22be310862d1d82) (q (ReplayFast.packedGroup 6 0x2264056815711f2169c40d83d703ba216c2b08847007a14244a584b30986110a0abc3571dcd014e02581e106a203c4313894f028a254c2d880390e3a181402b871f020a250401480ad0b4e0024002800b05be0e240db878d100e014c4a585510b220f5a0a2c04b03c20d440788627129e255c258872b00721c7402b89410cf200a405685a700120014005868d12b20c1c0a282df01b607342dc8389020e252c0ed853d10b2218c72c835b105212240da84350ab616044aa414580962754078c04b03c20d44014895d02ae245c078804b03c20d444ae8157122e015c30280390d361a842a38941071619e401480ad0b4e0024002800b05be033c2dd80cb1d7a253c442878f16dd015e01c8679005202b402581e106a20024002800b00ae0eac0cf895903061a5c0a2895d05be16ec7bb419f8072012c0f083510d1e06cc4ae418380ae00e402581e106a2181435186990306189c48b82af12ad060e02581e106a2253c01c86050d461a6438e89530a66015c33c8029015a169c004800b0192252c3168183029216442a983d6830700a402581e106a2031c4ab82b91131015e01c8679009607841a88009000a002c0f3895d0d2e1a3c4a98959033e04dc0c181f10a6600e438e8679005202b402581e106a2169c19e83d700ae253c0648a1f129503262d883f300a61e4c286405783a21ca401c86790052012c0f08351093e03241f589571132255425d805709ca252c2a58950833f012c0f083510072079c4ae868f12b21a5c4a9853300521c742d38009033e0524102833d159d081601c86790052012c0f083510012002c313894f01b6255c07f84b111f22dfc354419f8016012c0f08351000a002416f803903ce257434789590d2e254c33c8029015a0bfc18c8183033e0e3448b81f18c4e253c4ab84b11ce5067e2da81b7033e1e2a0f3c0390cf200a4056804b03c20d443028009000a002c38681b30d32051416f85bb03cd06ce014804b03c20d4401c8679015a0024002800b0d22254c2d981b3038e0b7c0f3c3911eed06ce38680290096169c30284d909aa16042a6848f0c51055e38680390052169c00281dd05060cf431884a707ae055c01d85550ff5055e01485a7094e0f5c01c86050a221a6201cc04b00720a6c315804b00720a6c01480f181ae18a206cc1c7005100e602581e106a200e44ae80d91672171c4f140d9809607841a8803912ba002c002800905be00a42d3891701c60364186849f094e22e41f58f6d0e42255c296895507760ef415785af009607841a88941122e0e3401480ad01060024002800b03ba06dc3c5878d0df61eec14682ed03f623e407f8f07138e060a01cc00b009607841a880090052169c38681b30072038c18684a707ae03c44a981490aaa0cfa078c5a70052129c55140398016012c0f08351000a002416f8029015a077c0d981e71282055c3c586fb0f1e0e4439281cd03ba0e6c4f1829505fa2bbc09f83c300760c5447c818312b224b42a08313076e03c401c890b119a226404e828083cf002c02581e106a2001400482df072216ec3868029015a169c340867d02ae254c4ac878f0a8e00ec442834b07ae16f41d241b38016012c0f08351000a002416f83910b7600a40568f7681df00240ef8a08815f19243b94057896e39ca014c0ef050a00240f882850b4e00a41d3860e80530a142e2800901de02bc0a381c9077a0eec2d383a700ae00140ee8f0700520182057c2850b4e0e9c0778009000a02bc26080610a46183c18b8ee7077a2bba057c2850b8a169c05741039d4a07fa02bc10301de0a142d3800903be38dc2468057093607241eb8149028e146417e410381de0a1408181b30012077c0f08057073d06ce14285a703ce0a140778009202e0a14081862701de00240d981cb13c507c62bf814883cf171428b84a88367169c302800909520c7434c80f50809040e07781e70c5503be14280ef0b9a3d0457d862a81df03bc142848d057607c2077c0ef050a012c0f083510b4e1814004800500160fac0d9820505be255448b81cd0b5e0e340818c9b194206d4575855906b60f8c27f8491083a0e9c64c84ab0982252c3ea889912ae10442b041038366012c0f08351040a0a1408183e309821072102c28507d603bc23c804b0c0a078427f8503040a348469386151c92148c4648d250e8629fa102c285009603bc0d9850f083a12f425a83eb01060cdc19784a112462374102891a8a1f0f8c14244a1866e0a2c65041b381de0a1423c804b03c20a0c0d98491119212d4250841d0b8a1c6c175809b15e61da2250c4a1096b020c02581df03c23d7c09044a183c2012c14284bf11920a0c23c80090942053c28184fd0cc5128614284bf03c2026c30744918942124420e444381022cba0d9c04b03c20d44142800b000a002416f81b3129a12f41f1841c8367012c0f08351050a189c4ae8391039a255c1f589550b0a12d422181b31131110e313895d03c2077c71b902f098236841d7841d129625042e286e112a506ce02581e106a20a144ab862712ba0e4407782b9009607841a8828507d625542d781b30f1a3cec45a441d8b4e00241eb84a90a92154c20242bb8b7e0aea1f1c6051e410f6e2918b388577169c30283b307ad0a1600582bb089e112c14286290c0a17041d988a48577012c2d388e505760a142d383db0a92) (ReplayFast.packedGroup 6 0x18c0418879038602d2031c0290016405202dc00509d604b201fc0290096169c002800b007e016c06b80d901a60f5c3908063031e03c409583ff025903c63028549026e1a72031c5a700b6036406983d702ba169c02d80d901a60f5c025837b0e1613ec01f85a700b6036406983d700961c841bd870b0a5a181433985190cf200e4014860500121a7418a89af029218b40b1806281a7173c2e080d281b300e431440d7809607844eb40d38052012c00581e10322065c1bd834c80b700a42d3800b00b6034c06b83d706ea16f40cb83931209035e069805b007e182c00485450291034e0dd802880b700a40dd85a700960ee4385803f0b4e2b3c1de80290c0a002400580570ce6046c0c781910b7a0e4c0a74057805200240058119031e06442348bb4807f00e42d3803b00b6015c2a883d7007e3b04067c029037a012c00481df001607841a682fd176a065a01fc5a700ae15441eb8039007d015e067815900ae199c2d380cf0aaa0f5c025800507da016c0ee8669007600a40ef800b03c206f440f860f170627641de8621069a11dc2bb8196819f015c33381dd0cd22702065c0390052002400581c101b502d62de837480b7015c01485a70012077c005837b06de063c0ca85c30d69015e0ee86690052012c2d3800500161c2c1bd836f031e06542e1859f07ad00e601c805b000a02d402b81dd0b1e0c2c05a80cb0072016c02b85a7000a031e3c483d6816b169c05a85c500ae151c1eb80c70072016c00285a7016a171402b854707ae07740988669061502d601c805b00ae00ec01485a70012001400581dd029205340de81810cee02d47d187fb07ad02d602b803b0072016c01480090292053433b868f037a26bc20284b9095100e602b85a7074e00e407a405b80ae1554014804b0b4e001400581e1019e171409c83d7097a130405a80a7031e0c2c310836f00b502d601481a300ae169c2aa80cf0b8a0f5c25e81dd03c2188405a82810582183a05ac1a1005100e601c80b506da032a067c0cf0339032e014800b0195033e02b85550052169c005811b018e0f5c065c1bd0b7e0642063c4bd00ae012c1858667126d02d6014804b001207840de8039029e0e4c1a640af9352065a02bc0570c15027e1de83c50699016e4e883bd0699015e01485a70c0a00241d384bf00ae22e41eb8699037a0e1401c40578b4e0e9c01480090a5a154c2a58ed7135e05240dd8057062e2bbc02d867900c71ae43e78029000a07740968b170302195c04f858d117a230445f88bb00c6222204fc6b912f625cc4c48983114e018e25d84e480af00a42d383a70012154c0a481bb1dae152c296800503be0774031831505fa19e402b835305d20aa40968657030218cc28583110d4e163443088c11e7618d2041c04b03c20da41a640638aa619b2029c337015d00e6014800b0b7e17340cb402981e200a404180d708f20a0c02980390096169c00481e100c610241d3814f02920bac2a9876909262322031c02901e2020c065847902020a0c02980390096002400281e11592232404f85030cc6083c1098063018d027e01480f10106032c06b86270b4e1814004800b0292278c34c8555019d020e07881df016a020c04f839b01a614a457782fd00761842069c009001600a405a81c701b6027c0f080390096020c20188c90202014c0a4831901fe23ec1098a13018d027e00480b50052071c28e814e810702d40808053007200a402580090016078420480830426031c21688a3013e0bac0e3890500b2036a04fc05301e20a0c10087a5136a0f7c26d89e0810702d407880290012002c0ee8083013e14e40e38738813f020c07882bd013e241405a409f86462612041c0b500a600e401480ad0106002447f80d911b60e0c04f82eb05e62dbc3c7814f110a171c2db8908813f00240058029016a036406d80e5013e10242f3810101e20a0c02980390096169c0f0815511920f1c30985030fc2031a04fc09f11fa002c22588ff016a00e404181e101a60ce469084371446240a069c083009607840898d26813f23f4005844b11fe02d42d48039005202b4041804b065e0cd419b8d4b086e240c04f824d0b82236c4848afd01a60632080c0390106012c0ee81e11e16087c4e940c78072020c02581e1163e404c5e140b581e200a415282950506014c01c804b0b4e00240f080c7041e041c1eb8629108a1c8446481fd0f4a1fc4080803b0d1e1a3405a8ee702b2049a080c04b0c0a0404305831708122a6c0824107818e03c401482a5020e012c314860b0d621c82083c04b0c0a07742a884310a8a18a429c8104818f031c01d860c818f03c401482a5052a169c002800b03ba07841a98107018e04841eb860f098628ec597412181e200a415281df024218442a386b10aaa0bf409341218aa21832083c0f100520a942d3800903be002c06d812107ae041c17e85190d6205242a986108243131c307410781e2041c2a386b113c5041e2d38611020e1c6a078c62d0052012c2d3860507c603c401485a7091e181450380290b4e13ac24740f187d613fc26b85430f99015e1b987dc80a700e404181e102420cd425a403d829a1abc33b40398072181402b85a701e21c74014803d067a0f5c3bb862d093e0fac26b403d83c2012c1a8805700520a5401c80f10e3e1c743028145020a00ec4ab8053018e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c0638063012b0f447928231004e00442f081591426017c0608b17085e10c404a85d5126d035e0318d03005e34fc6a48d2d0c8e2f2404f80c71a8e103c16d80d705d6036426d82f907a226c46a580db041e08ac10181eb06a61e6473e87bf10ea0b54690832904e6094a06dc0631a0600bc69f8d491a5a191c5e4809f018e351c20782db01ae0bac06c84db09a60be406d80e3864e183206dc031029221ac49e40d9800a0b6c0178d3f081e28bc50287e70fc61f0c4138e6905aa19943648d4a81af00c4105814d041e054458940d382b21f4c27a80ce813f340c6968d491a26027c17980c71a8e0b6c0318a57041e0246002802500220d9c0ac87ab0fa60e7402f8a8305fa02fc09583cb01223a32065c5c306cd031e0318700813f2f2404f8d2d00c61c046a382db0ad9027e1798d2c80c7148c04f80c71a6e00844d08062818f027c0318485013e00bc69f8d490196018c2818bc910e21fbc3c38d2d0c8e1a1c3518f42813f148c681809f00c6031c118808708b21832063cd03013e2f2409f8087018e34dc4cb84cd019f007c7e440c7810e351c69682db1a92191c01780cf1a7d027e04f8063018e083c7dd40c781a634dc0178d3f010e351c69682db0a06031a069c02f1a7e021c6a38d2d05b6190c0318a6f1792033e0658503015621c406486550fde352c3df878705aa1b4c34440cb8196018c17580311fd9032e68180cb1a6e018c0178d3f019e351c1758d2d05b6140c018820b041e031e0f587950fd6031c1fc40cf819617e469b40cb9a060bac69680630a0600bc69f8a6f1792021c6a382db05d621c43f480311cfa27aa064c64715a102ae002860680c7344c0318d37015634b2063c409208902ae0438d470156031c68180210bae13d479b847108da3e2a063c2db0ada2f2405ac4f5149502ae05a8d2c80c7344c0558523000a34b405a80870a0600bc69f8d491cd2352c0318bc91fee08ec292860c80c7103c0b68a6d041e185c0318d20816b0bcc04f40ab813e00146898e75010e351c6818d2d05e60b6c52b820f1ef62f2433c80110c1a0c9c292813081470b9c7fb409f8a46352204ec42f07ad021e0028a768067193c0198f8101e5020e278899a80b314843ae402f9a5a016468189a71456194c327802f1a26089c28a8aa10c1900be29084231792269c3298d491326352c43b840905e600bc64d87cb1a4209bc61c80e70c02083c031c01d0c5d016629080590a56352202cc05908462f2416d8f7b1a26105c2ce84f100c33ec44ca405b8832411202ccd470c9e269a02bca0b00970c9c308403f85c63d4a01ec60b0c521a8c41b403b8856231201cc005049d00a6683863f1a09002e002800c80130cdc7454005807200a40ef81e10c5218b41d1803d000a06e41be4005807200ec316800b0052002400281df03ba078426184c50fca0184811860e807b002c025800902d5002e005803b0bd200e4025862907b618b2005c03d0012053c01c80290c0a077c00581e10c5a00fc77b8083031e046c26a403f807218b401d802903ba07843f284c501fa2cba01ec029037206ec0ac803b0072077c0ee81e10c5a408c0b982c50c1d00ee01c80290b4e002c01d803d07ae02d45118196807b057401e403b807a169c5678083007600fc02c8087007a002400280b5029e015c2ff8132807700fc01c8009007600f401485a703be002c0f0854f07ae046c05a80630322053c04185c11dee18c202cc03d0b4e01641de83c50796033c5674059807e00ec01c800913ca00e4014804b03be07840de81bb115100fe01e80390052012c2d3800b0a920f5c2e485bd0b8e065c5708630807700f401c80290096169c004800b007615241eb85c90b7a1b2c5708196807700f401c80290b4e0024002800b080e00ec2a983d70382032c3658059057e0f043a089e3010e0ebc02b8675034204cc1b58843015500ee01e803f007200a42d380090016016c04f803b0aaa0f5c2d480630382032c0cb86cb01fe17044f18009007200a4365809d015a181433c86a1075e0d541b980c70e4e035c06480a311c625844a586c30991027e02d803d007200a42d386050016027c34e869906320f3c0dc87230fca17040c783af07ae069c0b080d2813f00e401480090016036404f81bf01c5027e06c839b013d036601e809f063219dc077405b80b600e401e80290096169c30281b90e46278c57086990b822b3a02dc03d0b4e155402d83d6819300e4014816712de239c49988ff0192243a06bc02902ce23ac4bf893512222404064c1cd03620e4418482b11491031e01c896d12be25f4051c5310191027e3a080288107012c0f0809e807b020c01e405b807200a402580090016070406d86cb15c21704776403d8052002c05181970b4e1dec051805b0a8e00242a680290016065c01d800503ba00f2051c05b0052169c00280a30302170c06340a38b4e016c1ba85bd014502d60de8028813b07740f08377013a086a02dc03f00521814004800503ba016c05a818101ae19bc0988b17062a051a06bc02900b602d40c082ab06e9034e01c80290012042c57186ca816b00e401480830016065c02580d90536173c2d383d70a3218140ee803f00b619c40028087162e068422784f908ee1872041c02900b6068c025800903c205fc1a68393028d016e014804b0b4e0014095805b07ae) (ReplayFast.packedGroup 6 0xd453483d1054214841a9859d0e12187210dc8d9001d081630a86df144907d600b800a830311e4241818083e301d40e641e5994207945e741e79a46190c68d41df83ce077c6a741e78c82190c69941e5834e30fa0f0c6490c86353a0efc6491a5d003e017800e823339344198e8b05061fe408c41dd85ae3e247814005800a1eda0edc0051ec9031600280c483a300143b141cd800a395a0e1c0051d65070600289be837f00144fb41b7800a1a0a0dac005125d0136002804c823b001408e40c3800a030a0d9c0051e6106c60028aa6834f001472a419f800a19420cec0051e210656002884a831f0014538418d800a1dfa09bc0051e35011600282b6801f01140078d17001a234c68c81371a22191430a801f208a13d41f7840908a204e65368e770a06155c465413780b6003a022c00f11a601146838d311aa2192400686150bf2353416d8137016a2f3209bc2131681011609c88d3001e17e4082800d008a063430a88810cb23a9c4299045085a04dc5e2418d816a2f3a022c213003e411427a8409031a22043a8879d008a3fec0f5418d842634cc6a7818385e60b6c52b4139801a234c0078d090c2a04e467d84f5003e411479b86fd081211446808b750bfa11e40c0c029191d04e667e8d090f96323c01584f5003e411479b85d7084a11c41eb851d038e04e40a7417f8c1e2a34305417385b63dea0b5c4fd15bd003e00788d3001a343c69d8d3d1a52191430a865910a62204753813682af18b47b8862a80530a7c316400f91a600340078d511a2e185468380291a4a341c74a863d0c9e1a7c3bc8d4d1a621e7472d82db03d607b407cc20f04b6058a014c0050c0e185431e864f0d3e3534698879d0f8612bc16d833703d607ec16a400f91a604e400788d319f200a468c8645001a18545868b091d2a193c68a8d0d05b6055c6888a7f0e0a22047328e7d0f8607b412d80f905aa0ca47fa8745192230bc2298ab081f30b6c30a87051cfa07b40f582b10c8a1cfc3c182ef05e205ac10e8365065603e433e86da82d70bc417782db0c2a1c1473e81ed03d60ac453f89b50dea1fc44388a2f165a141c33f84df08f61be407c41638c1e3c5c310415790ae3a840ab85cd15f605ca007c00f11a604e20aac06f0251003e01488d3001d040623c8b3a80b309d4310400f800a04040068105001e1854303864f1a9e34cc16d82f31ef6295c5e7820f0c1a183c1938b6307760f0c1a78025029a1b1c066851d0391003e0808059001a0014303864f0c0639943bc8e5b0cb2214c71e87eb02aa058c09b800e825300143d5400f8cb21fac6958bc5090620ac0128b3b1cde140c619855700de003c094416384262b7c695848307e9055634f879d0cb238f40aa816305e605ac64e8bab04020b6c14181ed04b60c120b5c00505e61f0c03a87ab1796080416d82831d360b520b1c005192a2f1403a87aa82ab084c4fc8adf00ea325202cc005001a01640b1861502aa181a0b1c6591c7a00340b180ad02d6080414181739d420a6c315416b85e6215c75084790b9a2cec57d8b951865058e74a864f02ae325464e82db1ef62eac290842282af215c15a8ea082ab193c6998d4f05b63dec2908423179d04de17981568203003468481010c2a04da0a2c2d72009016631e80588053234c0148139800a181c06c864f07363f4403141378c8a220432c8ea710a6055a014c00d0052342c68c8645021629fc34f8e650e763434093c337024d00a60068087005204e408581370cb238f4429814502aa055e10081ff0506083c315860d0e1a1a8c34241558272180c732869f0e761e7432c82f31a56055414181fb1c9e19820aac00520423fc44f98c3309062f1472a8c94828b04e46918d271a36347c17982db0e663dec1078bc3004a1f4c02b8503081229b209bc1390216342467d8d051d0604dc34f4029821604e401481450c06399442b852108f221dc51284090aae281426d8994828b348c68d82db1ef614843e98bc2827318fc3228d4e8053042c6848cfb0052220430181378e76399467e812b85c2049e0688121848e046e141811984b61982085c6150c32349a083c1e505a90416323880e80671484019410185e633f207fc453153903f63238d0c81e7083c03140f188a20e3a077c2130e65036e14c80d98c561a5431640d7828e3d3c0a640d385ce2af428081f4813b083c30640978dee1b6a031c60f08021832006c00d005f194c055400d813a00bc2428005013a00bc0098025001a018c3e98367073a0bf41718097046d031e01089a0805f00bc04e802100c6175c7cd88cb208a14ec51184e0805f00bc04e809f803a2682017cd37018e34b46a48d13179200bc69f840f013a027c26d84eb07be1f7c71e8adf041e034a04fc09d003a34dc0638d13179200bc69f840f1a5a352403184d31362062404f80d3041e2b7c3d289b5200a0f744188fda81a7061c1718a64813f17bc2f38eea813b018c04f8b6101a6194c00284d509d6165401287ab06ce05647c385c3013a20ba069c09f1792194c03184d509b6027c69686531a06018c0178d3f0e02265c6a38d3705b6103c3dc8e971a26083c7a4409f81ae34dc2fc809f00c6034a04fcbc9013e0f4406b8d371a0634b42fc8d4705b613d400f8439208a2c5c6a5840902a203641078b1281b300c452d8283095e28c469040d781ae)) (q (ReplayFast.packedGroup 6 0x13042fd45398af6200a286c40f0a1914de3d983fa817306bc05c4533881e13a632c87eb07f22b4c5024125824a073217dc64f09d2281a0e5c159004a148c74f83670ae2072a132c52304ca3a7c81b82fa8933140c24c445f8af601c40d08f93032240a422f877c834b044c683412580ee15ec0928f1d1f26134c0d289a2831b19ac0de851d031a134a062c46b018914c67a58b2c8a5b363c3e58d8c8a572c6c18f90428a53007c82285d7084a0ebc1eb8567083f147446543e788c6107c1d783e6849b01e412644e789ce1752292c7010ae2144c28b452182522f5228cc9a510f9145e45288d48a2b00940d9451180f604a2054c0a90c45073603b81cc8a1f01f427a801f03a2147c1d78e3f0ae21cb479f8b1d05ba230a1f3c3e71db1143674e86028a172b8c3f24509914a112a280c1af016d015602a862083af0b4c16881d689ff114c61844fd831e338a27dc261048d13c66f686171c5d13be14585f4803300640fb827100fd0c5e43782fc80cf0c5c03344e58c8a38721c7c645071d021630b808489c7204c63344c98c5a2ce431444c78c32185c70644bd8c32185c71844bb884635a225ccef31bd912de2ab8b4a896b2cbc259cf010c3d12c61188bdc8957114c10344a58c8e18fc6ea44a382260032250c6470941127624e800c894318fc704449d822636a2249cd0b008a3132248c61707f9123e0898ca08707185c1c1448996c6183223bc1131a7911a603c837a88b3044c6ba44439c36190470f418785c6061a216c6190c2a378a211c6190c2a35ba20ec6151be9106613c8048882f37543208dd8882335dc3208d7a879319243218cf685270f241e3422986a60a4c114440788a2081a202cd610c8a357a201d03d03ed10066fe83ff8c8a37fa1fec3371d950fd630c86151b450c4e1898dfc87d7191c3218cf487c7186430a8dd887b718645fb43c7878e190431f8e12878f383c3228e108127024c44543c18c8e190c6e440618c92190c6e540339326148442b8a2b006627a42ce893700c10efe2298a78876f191c3248dcc876b118c24e432380da1bb20d5c32303550e6e35e839a81a3185c06843af88c22cda1d5c4bf07f90e9e00e8a44874b01e40e843a3822636ba1cfc1131bfd0e6e3248f5c8723390c229804518850e3e31f8d92871b0cdc13089c8871724dc2694389808a322a1c2c56b09dd08162af833b16a208141418fd68707215434f437d894a00a21bdc113001d0dd663581a717f50dbe03981d0849f01cc12741b58afa2a54092c18f024a06d21b6c21306d7406c7c143698a060bac3a043658cb23f34726435b9c7a39f44fc422b80ea08aa111c32104450d5e74187f116590d5616b90050f490d2e316834988f22cb20fac47908a218b40fa8620866b140c204833485b3186434f86030eb61e744da8e6505b10cfe2048b8902610cf6036801703422b2c4fa813686730b6c3b88ff2863b0d2403c857d063a2b2a19aca131f561f4a197c453106a07a216cc26108a61e9c0f6808f07c20f742c182db05b2066c29b84a309c50c7676d831c81e3120c14586191fe21ec43fb824501e214d2195c7f11d05015e1078056863b3b94005409b8136018a18ac11317f90c4e31f8dfa8623396c54b430d88a628e2185c3c51d921682090c65502410c2603f812882f726d471d4175851605ec3af80bd02ea05dc755417b8c321ec43fb8eb502f62892183c60f111a182a17fcf331482144c28e88a485e3125c68f42ef803e063a176c21317010b1601582c485d309841098a850bb50b7e24b8d2a858b127c4558818849b005412642c182522f5a15fc40f1d390af60948bba857715e454542b9962204a215bc40f1d3a1bca15acf331522140c26d89fa8563084c596840f1c890abe0898cc48553058452a4297802e076a146c09302c50a16011801100150a0603a829f04a9094e69e86491a51041653381050c923542127c01503990936012800a81fb191c17986a4806b03f468b400f91a6003c06d80348457007c0e6409585320364316862b1ed63bfa01ac02f049a34c469288d31aa20cdc01a8d431a0e0254007800d09ea3cdc2288473187a08ac1df424d812a007c00688d30216041427a90450bae3cdc21284511cee155c465851d08e20f5a11bc031083e0742117c4db162d07d612d82830de1025601780948257135c3fc8a46824315a4549409591a6003c006809501b634ec69e86450c2a347445188d91a7204660908e82812b00d4469812b001e07d40068d510c2a350c08c8e950c7a193c6988d4d05b6003c00686590d3e1fac3ce81eb041e0a5c64f83b510562cb42818095179904660068d510c2a34946988649066e0462115c4791fca0ed210fc79b0f8207ac4f682d482431a7c7268e650e7604820fac1f501b73a5401880da83eb003401881f48407120c59641f5840623640fa80aa8407042c101821f041629bc433822f04b6236431088910c16130c76b8432843f22043ce8d1b11b2348c16d81eb043b083c10dc0630415080e0858d27020a34cc301869f136a1e74101803110a9080e1e88c3f11b20a846a7899f05b62c2c0b141f580c6080c06c418180d607d2095c00f001a33fc68388d31a121854322821b1a0a00d46808e830d3e1fc4732873b19fa04ac67d829903023c945968bbe8257185409540db81b62c9201ac00f082e) (ReplayFast.packedGroup 6 0x1fe08480cf048201fa084c0cf0112009c0a88cd70a522adc668803104ca0a5c66c8c270c7e042413081d519b505460c680270112033c29481dd11a607bc20780ab0c7a194c0bd815118e6271480f415181ce00c41e881510f3608740f4417b84b609846378c7318e2188430b817b1d05075630b81d483df09044518dff18d2032430b8eca83bb2ffc0188265052e30045d0863f070608a2067c089019e346c2db800e819f02240ee8cc511b2022466b85b719aa033c6688031005e07bc66c8c270c7e114c10388d319b5033e2db80ce83bb23640ee80270112171c6e98beb090608c46e7802f1bae129459687eb0cb20aee46983e2846307742e3807f8062074427a904900fd08be6ff804f0c2a00bc7328e831bf908a64698c02843f399453f41e79e4e3d820eec8d9011216dc5f580270a52373c207803104ca0a5c62d80e702f21d4410e804282f3103c3f987e7165a0f7423c845102f1042654884991e65032613283c68113022401380c90226324c043800f193a0b6c0848ca10c2e14fc60f846b1f96188430e827f0325042664e82db0caa15e415d8fcb192e2ae460f82610b2103261bd88d90212044c013808903ce08a416d864311a60d440558653045e185c19b853f046203240188071057e087a064c64305b6103c61e8e8301921c141e88a050a0a141c73e815103ba298426f8780846306345cc422f979e00c414b8c3f01ce09840f6879b07a20542114c03104ca0a5c7d48c3b11a60e0c6a741e78a5234e416d8031052e30d413081ed1cfa234c43a8d3c8213236408980891786009c69181e705b614a468e803104ca0a5c61880e707a2234c534810902a21e6c10f81eb03ba0b3c107806313650546207874f136a0afc0208a2f0006054411740f38c2e3d12044c031011102de70e8b2d1839022608985b5001d013e2418746804f009c118804e804f00c4027802711a600cc6b980891ace2f5c65583b1008a02dc0798d7d11b2362430b8649035e180a106c0d9041906be6238d8508a6039c3ac88730116096c0cc85cc81e702dc02780450762007c0e884f507de0fb407988cb0aea06140b4c4e1206604b2079c8d3054214741d587210c5102de2df804e81133c3c027c02700662a9468040278066013c46985c7004e022409780b68173005c07940b79c0e374430b88c910ca083c018826504162364031408991a600cc0278027031a38040978e0711b2380c320825b1a561b441038e06804f234c019804f1c0e171c6e8861719a631ac0448e01016e2fec01383a91bee0c3442a88811c0902de13080e7016e37dc52c8fd3065d02de13084f51e6e114443987591cf61ed43fa90211ff214d2044c04f0066171c6e88c6b04c2234c703808917f6009c2f0801100f634ac04c87af02b20a843c28e7d0451022602780330b8e3744635826111a6381c30b8cd301ce02242bd849500f61df43c88df708a211e420d887309f61d54194875f0172065a044c033009e31ac66980e70b8e374413088d31c0e34ac04c87b10f6a00c4132875f0eb2022414181570419022604480b7033206bc0b4865b1a5508a611483c50dde07a22e3c8d301b504fe2048306819f00c459282990bf213d4067813f1e6e165c31640f39636402440f404f8066234c0278ced0c92044c64c8031008a30a40798491199103ce0898f0f1931013e02780f3022608c400745a191b2167e01785a08463004451f802702b20a843c28229078a08c4746404f91b2013a097c0310089013e46980330b8e03cc7f18113001e1724027812f0b3e00c419b80450b9e0b6c1d882a107a229a41a981a30b9a096c39b45cf808a19241fe8c7e8b3f19247f18031008a317c2cf864f0bf203fc6ed459f8062011462f83b11bce0b6c15083d114d20d4c0d185cd04b60de40f6859f0c3917363108f031cf2015403485e9099104be5f78031008a16e45d1404f9bd600c41d880451c56320c32382610542219c17a804f03da0b5c16d8a691c520d4c27b8701034604ba2e4cfe31c4a37943248031008a0ff463e453f9e8a098474842c7808a01b4163452b806214fa163c1a1002e0b1c29545c781e6171601885c382261084007438d8c9e41347e240f381e60636018829681e7021c089803301e630dc03d857b00623e4c0c640f3806616dc46981130b8603cc03d8d1f071a3502079c0330b6e234c08985c30156194c01885c50c2e0cdc130886501e6219a2e2cd1f0b7715ec2dd8790871b185c1c645c3990635147148deb04c201ec2bd85e105b607b47c98c150f36039c3ac808d08a223522dfc57b00f6113c2ddcf930936145a2dcc6170c920ff22dbc0310b6b01f429f45b3812a3a522d4c0331ae5169e01881368b4308c40318a6e8b3f114441a459d822634022cac3c50b41150e05b8543011112de18e8f7d001d0c3630c8653061a215426d87fd096e135a2c8c1ed13ba1e5426d87eb0f89163e2298af48b1b126426b457f9f5e0a8a2bbce070c8a3812151c8d3054515a66368261109a1e82151c2a302ae3d322b0c8131911156e0898c308a9f2b2c24c8a9487370e6c3238df487ff3a8c1ff4065841e0192186c8550619151e1f184c71ba51516130809889131224307454383324032285c50b0e4514ae27a852b1cf115062298b7486231de418884d28823104432186491b2514f603c85388a77))) (q (q (ReplayFast.packedGroup 6 0x2f520bccd7709060d5c0178d7882d316842db8169004e01fc04a80db11b2234c6bb841117aa103c6b188d31af614cc2868875000e01c472d820d07b905a604a807f11a635ec30b85b71ac5036e03f8095194e009c0b48d751ae2036c6b1861911a605e438b841082f335d46b186190e3235d206dcd710872036a0b4c07f012a08c46b840958062168403f8095046e32b40b48ca50c320a5c0138bad081e234c65981dd008a30842298178852f00c403f8095195208dc656802702d2329430c88d31966007c27a8f3707da11442048179843e2dd20b4c2370b850256018807f11a605a411b821d012a009c089800f02f2192414b82b5058e22dc25742c78c920ad41d882c709062f646c68045081e31240738a7f095e1d3c141886d00850b1e32482c7008a14c45ec845317350b1e2988e4317b10ad66b4848307210a5e089800f02f2192410e8d7f090601140558e43041b1144597820c82f308746c18d8f09060a5c01b8a3f09623c940bc85e0852f2f7420780450a82312a11bc5bf03bb00c403f88d302d2044c67d8d09095e1afc141820c82d316dc2e2409591a601fc11b8411012a006c11885a706f5025611888d3004e01fc14b80ab005e025410e88d9006205a446c81dc82d3007c27a8f9b07da102415a83f90a06232c2ba80c302d10ad66c5802f0656363214bc37b0463234c11b822f88c602ac1da80030f8e0fbc27684cf0891087621184bb0c2e363a0fac64f09d101fe2d0807e83cf120c59d418d80f204a20bcc15901810456637864118e5042621a86190971022603d831a80ff01fc0b380270112045457c8af7176604240fa8ab719a2153c66d861511b2335c79c802f19b20d5c5368a05090211ec3b7852f09be178a084c027011204545d9807f19aa1e4423c8495156e042466841158112009c0c681150906079c46981790256103c30a83e3165a3b1c3f483bf18e505e646c848318062ffc30a8641015600bc04a817917d5079e46c84831bf6234c6ff86150c8202ac01780951b9e05e65c28a75034639ba095c40f165a17ac29887ed09b618f40954115831a009c044807f043a05e401788d902f638245bc8b7702ce382c31f88d31c1a16cc2a3811482f323646fc8dfb00f61ea42bd85390efa37fc7e5845103ce31a46e780e704c205e443a421d97f22ff403d87a90af61afc29c87910efa300c31e849b08a2079c4528beb0c2e27f418840c5818a2d6a10dcc730c2e316a084cb450211065670486411c1906362fc808900fe009c0c68483032a3e6c4cb880b08a218f40f383e31c85079e03c829904b218ac7c68345110d077624181d59cde390c53a81a38aae1144281838a832b3aa403f418d80fe0224754818d1c1238343208f0f1ba6151c4198e4b006206542b4418d80f60ed20bcce7b011902de241876114e9022646c808903ba01fc05b81790c860b6c469818d0ef239f40f5820f00620ec410d418d9e1e20fa0bccf0f199a18640b38031076201141f58c2d05b20ff46708ea919ed02de67782db0c86234c67980b70c2e1de473e84af14c607aa05bcf0f199502260138089034602dc16d86430c32120c3bc8e431cde29d473e882508a2155c28181ed09a6096c26d8f9f0cc902de03f88d302f2009c03f80890346234c24181e70c32196472187eb08a202dc19b8e8b04b6164c0c68b2d03a9079e30c8719004d068e0138089090601fc0ee81a30c86234c10e8031076207d40f38045045e378459d8c64845f120c7418e6f0fe2155c81683d11f261024114c6bb0c15079e30a842d17ee103c0228b2d03ce138a0fac07f1f36007c27a847108da0fb421481ef87ae15d420f41a3804e0224241807f03ba234c0bc81a31e1e12e45f98ddf081e00c480c804518c5068e00f8031074a12e43cb417987620a4a044c02700fe07740f782db034607d4469808900620ec402281790c2e033c63b8c8706ae087e7fc84ae82f309046448e1904c207b43ce81788113090416d801f101613d479b83ed08a2130c2048089058e32244098c8714da140c23885d7040b2dc446541f5806201145d280cf11a6306a0d1c02700fe07740f782db03ea081410e821f1bba007c27a83ed054200c402283b114d20f441a98b630346183473c881d0b99087e1508031008a0ec40bc8a6907a21e741a981ed0346096c2e6421d9e1e01fa102c167096e1954565857d152a3adc28184db13f637720facf0f17e107be01883b1008a38b46428647084237b44698e2f09e20ff20eec5bf00fd05ee08487df0fd605ea0eacba70b7230720c6ce1d1d76124463c417b86921e42084c40f1ca5033e30b853e81130984420407f91b2009c03f800f0112325458a8b19178a033c69781091a520ad469981df0c2e045469881518ca614ca08ac40f14da0d5c502852f0a0e045423f84df0fad042603f8529001d0326380870f01d101fe46c80cf04820224013810900fe335c66a8a33005e336431f8e8310661fc44da8e4b01922adc66883f703ea0f72064c4f508723cdc2038cda80ff04240678089004e01fc0a8817b0c32120c469818d045e03241ab802f09060814709418d9c2200bc027821f1c1d05ee1208b7716f238246fc840f006200bc70584a111a6151c1ab8e83140a1a7c243847f136a137c26e88550e620f720a8cbfd17fe1864241802f180218fc737855f0451) (ReplayFast.packedGroup 6 0x34d214ac283054a0a547438353041e3d1a18dc82d04760c6a1e4c99d20720a9a1e3c62b078b049c00e82a5052a267420143b5831e347a18fc61909450c5e1078f18859f3d540f941c7933a226a099c1130eea326205acf9b003e07dc4048e7880773e6c01d851d076902c605881c10169044620b86490c8637ca05ac0b501623ef42fc801f03f241142eb8425101604440ee83d7031e13d400f81330056071c28e814f059e0c5a0d6c4651f3504ce1e18b1d035a0c7c09943b5803e13d41da9045119610ac2b343b5884e116c1f441959e4606521d5c01f03e202c6822842503ba02c427a8f3700661c5446585d31445099e1338235157d0ea631685cb0c550e4603980ae871f40bc7d384b48717044c1bd4383998a070462d437b833e003206ac2830c9502c600f80b081a703547ef860901a50d4630b8774865f114404c8fef0db90cae0e3802b0e2a129c0a78ec105f90c6e0df8f548077007c230845b007629ca188c4971ba50c364d28079203a0964170c267068a0d4a16cc1f3046a0c8a00cc00300310b3e2cb8f9a858319e41ff42a3821213c211cc39b1eb908c61db8ef8841b0f2479c41ef80f614e20c3c017163505a62bf802682730a8c01341278472061a04bc8d3010e025c0138139024e32946568ca7194600bc65882f3056a0a0c10087a500fa025c0198cab02d207ba09cc097024e32946598caf0c8218546538139012e32a432c86031c7a26d4013809719463c1405582371962308456f8fd31ec104e604b8cb3006632ac65786411f3613d400f802f08a20fb465884090c2a04e2093c0971966049c6568ca7012e185c65786410cb238f404b8027194600bc6588adf0226083c647879100f603d2093c097196632bc32086170d3e1cec3018e65024e329a0f7c129012e32a415f8bac808b01145438473034201b405384190b2507762388b36835f03d40d741d5890639ba07ac49b0c1a183c2a880f5114a3ec433541af900a288c26441798c063a1c7e98e9c816313e458283d6812f02c404b80331ae6007c7cd846d08e2044c68085d703dd05a601984950a1d046624d8804816302c429480968163025c21c8027012e00bc0bc81190162356c6c682f30bf2007c27a8f9b07da41242368471081231241bd83a5004a2f6407386010bae083c1eb860d00c606f428e888e8163025c0178179004e06bc0b486151b2a0bcc241801f09ea3e6c1f6845108da11c4204902d0ed21fb414187f90876155c46580b1164d06be04b802f03ba05e604b84391aea05e430a8d7a82f300bc241871702f2075208cc097004e046440581af087208740ee852d1ad1077659a8718835f354c6ad8d5f0c32191c38c4119804e35546ba80f11ac5025e08c80970b5200cc2df859c812f025c01981191ace06bc6b98033063a16720d7c1af0066046404b8f051acd06be08c8033012e359c6be8d73035e01e42ce41af8066361c6c486451b0a18540558087046e180c0d782c08233234c08c41a589d62c7208cc02f023105a66b086151ab5046604b811902d235c46c18d650c2a07720b4c119012e05a46b68d951af218546c681a5056a0a74043807d1f2a03ac3c8877d0e1611e424d84510c3e145c667830708622f6a0b4c119041a025c0b480ab0c9e08c41798237059e01f415a8283053a08043d28e9d0812182c30783250a3209cc7ea8256859f0bcc01982cf1892044c007807902522f6420780e70c02083c306860f0aa210cc2f484bf09910b3e24186151896114c6678bdd058f044c0c6800e846302ac3278097041a04640b480331af618546ba807d04620ad414182c70f4a08040fe82eb041e183430783270aa2035c28b80250bd210ca163c2bf0a410ad6316862b09363dd439042318af61e443be84790936114428b8ccf0a262f5426984310a9a182a0b4cd630976044c67d8aad0b75046608c8d71004e025c106823102d207766bf811319fe05ae2bd87911f423e5424d8f9307ad05a608c8d81041a35c4055864f004e025c118803302d10466055864f004e025c106823103ba04640b58d8d1af201f4301850d1d3a044c5ed84091a0e05fc14bc57b1f2505ae327816b05e6196439987eb1c7a083c100860f05061024749862c82d735d46bb807d1d06196471e850d1d3a2f54204860f02fe083c559843e8233077408c4169886a05ac22886210c3a09cc0b4416b956217f43fb84091c7a05aa11bc74504ea2b1c0b8423183ba358c6b28d6d05e602ac3278d6b1d061ccc3f8820f046235a40898cfb0f2211e429883f711062f4a118c48314ea14c4281809117a508360138d61080a355410686151ab6009c08985bf19f1083601380971aa6355c08c8d5b00fa009c286812917a10466241808703a9025e013802f0066025c6c3811911a6362208cc0331ab21f2c6b9409791a6090408c80970c2e08746bd81130b7e342204bc1dd1066196472580970516083475a8ff11af635d436c82e0812f20cc4348e4b1ac2355419b84af048e0a0c12d862b0c3e1c3404b420d851603f42578d948233077430c80f1010e35846aa8d5f1aba0cdc08c41dd966a3c220bcc38f1b2a19046c841698e1617942f884a90991036e30c8c88813712f420e8dee812b025430a83da812b306c30b8bf080ff026c0ab402780fe02540b48d7501b6329c01388d31af6236430a81790b3e)) (q (ReplayFast.packedGroup 6 0x3a7c29180cb03160d9a060c04104ce0b9c0e188d3019604a432c87eb0181055e2f781a48183056411d80c102ad019602080650693069c195c129062f08ec049410b81860822032c2670082234c18b81c304120444032811302160032032c8d30386032c0ac801d0d3e180c75389b5022600346188d251ec22b7c204806481973a7c76f852301962c0a18bc04105cf0074170c23b059d0b6611d848884cf0074020811d0635076e08987330eea0bcc64f4041808200741f4826703b60104469841d0a8d0a5630b8c0284f7103c7ed83dc84cf076c02088d3003a02c40e681c1031e099c6ff8d291bf208240d5802f0526157c1038e6f08a211e44574267808200740e681c1031e076c01988d3041209ec1338e0718d638042558d2a84f70a4c08a84070329099e0178041003a063c0e081ab11a6196414a87eb02af00ac1e3862d02ae0a6c23c853683b7010400e81f104ce076a136c42d0b323772133c0410066234c00e81cd0382063c7f1802f0412026c179801d031e07040d5802f0056234c0fc832b078a0f1c0ab848909920a6c107847904d9076e00e804103e2076c02088d3003a02c40e681c1031e228c133426d8f66040a133c0b111a6082475d869f0c061cec732826702263934123811b0019099e058852683b701040e081da84132af4074840304f63eda0edc209008200740e6803311a600bc17181db11920ed4089821f83ae350a0edc603136a234c00e821f02260d941418267179e076c5e6426793e214c210fc2d9081e044c1ee84ff0019082600e818f0081076e19b81d682a709b41704041824e01045be826706a602c413783a104e20824760410f801a18545e740418082234c00e80b103f2043c6e78dff19a2227c30b83a706c637ea087c04111a602c408781530b32185c0a1847682a702c402088d302663aec087801d02a6339419b802f19c6075e179873313de3a2a0a9c0b10082234c0998ebb07c6043e4698133008202c4087842d1bba050c29341338186087a087c0b10082149c0588041198e02c44698de30c92049c34f8ea7021e37840a98ade821f00cc6ed86531d3e02dc2bd8ddc8083043c020803311a60074099821f03ae380c7038cd30c820d420ebc8d30082087c099810f03ae2ecc64a8cdb0676076a10fcabd01d21c0420183770b7a3edc2cd903b0b01076e66d8617041a087c72641d78266049c08788d30516075c2638617005e40ec6018c73010e0c5a0ebc133003a0b8c3ba4133824e043c020803311a637445f58cc5081e04cc2a3802f2076316c04380e70912083c78c804305061d2431687e9069104ce66280331ba204cc55e80e9080603241bb8fb72076374a099c0331ba2103c09388d302221a7c29985310ea23a9c32981531c89043e02088d3003a043c27b82e7157a03a4380840302620ddc2de8fb70b3604f40ed8580821f010401988d3003a075c0878619077e04cc469801d0f46044c30c8ca1175612bc10fcff90a61043e02081d70066234c088821f021e0fba10fc8d30226042a087c10f0906087c2ee840f0ea62fda10fc12b1785075e020803311a6075c1df821f084a185c0898d44884b00cc00e8132877f044c0ef421f824e234c10f802f077e185c24786170516044c61f8bcf062f039c20783170911087e469801d022619643ba87eb19422eac10f8b2c83af01040eb83bf822640ec00641d7808200cc202810f05b2075c2ad42d982262f0a0ebc02f024e103c0738489041e180408982f31a49054e1078488808f190c3248e2880830074020827d05b1010606181670286234c0208547006600740eb8153008e380c7038cd306c719043ba415391a602c40a9836319ae309c66d8ab7077e21d21b1c8d3003a120c095877503cf2ffc3208c0282a7054c5f541d791a6151c0ca8dd307c63352020c03311a601047f181e7008e00cc46981d7041a33b42128c28808f011c0888cc918be2d9c6f58bef08a6039c73b8e430d3e180c2ac855d08fa1d6c4da887301163d841b18a6b0335079e6f28e2500a6339a020c04111a6079c41f80950c32120c271834b88a6333a0f3c8d30696079c46981d7041a2e5c5de842588a612bc7fc8b8483af00740eb877483cf04445d881e7173d0d2e0a9812b08f2120c1068fbf06c9054e088840f0256180c24189b51ec23092020c12711a6010441f8095081e00bc04d82f30912083c30080e70ac101064698f230066010400e86590eea0d943f58bb705060d2a020c0471bda332c5b58bf118c2103c073869f0a6228143a8848708fe137c26e80430082178c10b81528847190c3248c1c85c718f405540c3803a13dc17380e90e02100c098813d0185050e00e807b036615ec7c9844f11aa13cc5b485a502860642170c07905c106ae00e82e303563d8a136c07904da3f72170c9a505c10e5e1a7839706c301d436a853b06c10b8612c82e104a90c461888dd0883f384466b84ef1a5d10761e28fe688370684036884f1075106619d855f1ccd105e0588df8880f114c45642ff84fa2af2090c579131a2a4427581210892111417f440587de3742201c4f716b90ffe2298a990f4d0ff63d184fc87df044c68f43eb816222521dac11307690fa603a851a87c700743ba43a1803a0e8219ac6591c7a180c3f88a75066a40b2119cb7d046600fc1a943db837200ac0a343d18226) (ReplayFast.packedGroup 6 0x44c12e800f012601e430a80b102523034109856d0de62e0416d87f104b6387414087011dde02c4672425d816209b2108c49b00f6401a0cdcdaf1b2e17d4686418b822634420bcc6151b5d05d64698e16820f185c08d869f05e60cdc39d87c3020e1f6a0b7c8d31bd505160948bfa8237185c052410b82522fa207cc2db0bf2370a078c5f90e3232fa052c03300d5024e0588d8280d701ac0498c6b014a1a7c39d80f111a6090407c8cd308be232475a40f98cf631aa049c0a501261a7c39d80f100d6234c70382611402026416f812519a503c60358e01021601ac07880a50c0626d408d8cd30516280407c8e86823701ac04980a50d3e1e743018e6506ea293408d89f2821701ac700809311a6381c078804104c2114c20c800f01260984052806b0f4228041098cd303862fea052c06b11a6381c3228e050c8200e4701409380d601046b9406b810e01aa047c7f1136a0fe407683de80d703c408588d303f201ac171860310661de47258e7d011e01c400b80f70cf605140528092828b06fc5d94093837e090444e8c030bea2f12047c08f028a20cc72588d30482024c0c582611402336c1538c94828b1de473e807b0a1a05141308a0103da2ecc16b80110efa114457a4145984e0a2c0bc408f80ee02b430188d307b20a142868c0317fe2e8413082a705b23a72035c0f10216234c17186030ef239f40478017028a38340b78cd500d60a1407b8bfc82df20cc72584ef001a01b4052414585c620cc4348e4b11a609040208175001e05140b7809319b62d0c2af833b065d05d6078810b05c61de473e8603011e005c07b806d014a05bc0cf8bb282df03c408582e30382023e3bc8e7d1066392c469808f1c1a31b41308a01149a026466a8bfd03860032047c83310d2392c469824102de023c6398c2702ea30cc2b1855f065e081a0bac1c3061a2e820b7c6591c7a20cc72586031cca1eb43f8828b1402120c0ea902d15623ad452185db2042097c12e80bd0b0a16bc206840b06fe0c0c56e8adb0fb1051624181748217021c1718041012e196471e810b11a60272085c041012e07040208d7505c603c43018e65136a025c6228f610812103c1ff8bd50ca600440e1810b02fd02960d080171066392c30187ad0516280475a825b0652029433a80e50a0103de109840f028a177a047c7791cfa20cc72586031cca1d6413087a11676114c046808f169613ec52681ed042211ec07b816f0b120d7c3b3819a81e3090402081f90612025c0588cd1113e03c416088d30482280472682611146117c63442c191a60b02078c309016233446fb80f11bf10b0605f82c105fd0c36109865901de3a1c3f580d48613021c01780b106261a7c3ce873b061207046344309808235c4469824104c213ec52688a303862fe206ac2eb01a90676221819d09c90c16600864518050bfe01c8dfc834b1fac0d2836910e10b9e0dc836085c3185466d41198ae204620f7c57b1195077e14981ef03bd0b665e28125156d06c601581b0859f19545c942b9846a12220cec65703390a9e30b833b0c823a2a0cec63f0885008e011819c84df3a64416426788f218b476083c907960a9a0b2c49f02c90276055849f11623f9c31482830b822ce4345809d03f908ce231876a843f2fac3248bf6841318f42c684d881b7185c06d41db8436044c61f41d78c9e14ca0b2c07b02ca112a0e6c49f099106963f58e3d10a22cb20b2c45d0a1501960df80ca8083234c09980b100ca010405fcebb1bfe19046fd404180ca010401980b1017e37dc0b280b1006604a403c83d082cb02c40198ddb11a602c40198e170226014c69a81c319b902fe46980b100ca05946ff8041003a06946fc8615017e1f44668851b00f234a4731804e817f02c403281651b9e02c40b28065034a37e44698dff0c2a010401f801d0eea02fc66841a580820f34058806502ca0074020811d19a2234c6ff83511b9d059602081a5039a234c7fe8b7d003a1f4401f830d02c9073605888d300ca06941368041007e07340eb80bf817e0a120ebc01d0162234c1368cc719ca337c08983370196325c0eb83fc839b02c4469826d003a1dd419a8ddc834b01041e6804100ca069405888d3003a14540e6861708ed073600e80b10a2a149a0d2c01d0082047403280b1034a1dd40898515192d069600e804100ca00940d983ea831731cc61384ef18650196020834900c9024e20f8dd480cb0194020823304e20a7404985ec818331cc30a8c6c80cb019401988d3003a0304104818b1c0e31ac6e88e031a56185c320877519a607342558e0083170304104804111a600740c5811d034a032c14941a583160194469801d008204742a38285007e02fe06581f90cb21fac05f82eb05fa1ccc0e2820f06ce1f2450940bf8fa61ef428180bf07f2102415c418b81820104184831b0081030602081c305cd0196032826f01810596138851b1e060062060c04101820192085c16502ad030600e87d105c1024e1c9830480cb234c06082ff0082069c0328267003a04a40cf80cb01260a4c107831f03b50306469803304ce03047f1804100ca032c019810b0c360104469801d0226062c0e188c9043d062e34f8ea7003a1dd401982cf19d6083c56f40c1808200fc0328267018218640178113001a030c16c40c184ce010446980cb02160a4c06040cb8252)))) (q (q (q (ReplayFast.packedGroup 6 0x2020bcd003054d05b604a8275003200dc14f82e6810b023c0cb8085063a05ca0a9c8d3010102560478153032e16fc04a81790306234c040826d0032084c0198fe3081e076c26d8edf01360bcc7bd81c702d9076e00c80331fc6103c1098e9713f6071e16d85030e020a8a0cbc3b10271060e469821c82f33aa41ec85bf012a023c0b4825d010105863498d9882a7023c0a98165012e125c04a87a900f610d400c816902c2084c0bc81970c2e060c66d821b0bb6235c3d282bf1bfd065e21a849702f20064058817b1b9d060e00c861705d2336a0bcc3110c2e381a0b2c019006e19ec0b241619b2e185c6d74153812a043e469854681c737fc30a8df881c30b8466a409587aa03ac04382de811f027c04780410032025411980e1092e038c6cc817b1b35038e047809500321ea424b80410466185c6dc817b1b8103862e88122812b049c0a980410102023c09380e104ee26741a1809481c300740208081011e049c0fb81f3046a0d0c17281c7012b06ec2be8196811f010403d8079011e0b3c040408f811e000c09382a105b1023e003800301c102166d486191b2d02061fa80851b39019e3918ec3068d018e65e8615198500fe0f78513118500b612b825904e6269200cc0190252019c0318bfd0226019c469810f005a019c0318bfd007e01040408097005e306417980eb11a6021c60b82df05b6096c52b81ed041e1e542448e3d07762a7c0714063805a234c01f8241011d0066469803f048200640168063011f18540498c0280c70064033803f00f2025418a800e803300fc04a80191e0a02ac327805d00c61334047415f8066320a0a4c0d91b5d025601f804100f2006446980950c2a05e406cc1131a3102560338041007e01e400c849c805b006403388d301b22f9200cc06711a600fc04a85d1005a0a647968b25084217b45c8801880cf019c7e1803e80cf00fc03e852b02be00fc08c807d0a2e019c5f08113052e2f02033c03f023201f428b85f7010217640a48161087e144c29e857b1ee6134c17e854b00cd057e01f807d025201040408497012e00fc03e88d302be046478280ab1826132432780f517f63044107818282bf0104040809703f200fc03e88d302323c1404382b509920a0c148847901ea3fc4107823f0f2a07a41e1825b05bd05260128513055103ee1cc82a681c7183435982a6810300fc1408075053e3cbc363814911a600ac0ed8345068e06e4161835301020d840af89af11ee1a5c3154081810203ec07141db807e01d414f8f2f0d8e0524469834f038a076c071808106c1076e01f86c711a601d414f8f2f069e07141c987bc82e736bc30a8da882930524162803e829338d401f40e391a600fc0718615172a2ea2071c03f172a2e9206cc61517d10256016802680bb058402e817e80c700940a4814d073a018c11e82fc80bb0174071408f80222c5c1118130807f234c01f80d9011e0254020821d010e00bc151809b0a8e0b6c04982f314ae37c4107860d00c6122419383bb07860c84066834d14ba0a6c3698a5e811f00fc02081f9010e036c0b9802f00fe023c0ed81cd805e06fc21f88a50c422cbc30e82a706f2272a047c03f03f201040438173005e132424680db00fe073411380d9011e00fc0fc8041010e05cc01784c9044e03645fa8bc3044a2fcc03d82f305b63dfc07a408f805e10fc28b817f114a159c03d84090c42348c1788d1b011e096c595422781b6025a0edc1130449073601f825d01b200fc0e680b117d907360588511112905ce06d857107523f2c1c740db805e22c42b881cc81b3185c06c80951806044c2df8bce81b3186401f80d901b60034089854681b700fc06c819f01b605cc0e1883e82e7010410e82610c32185c055802f0c9e026c2a383391c5d036630b80b10022145406c839f1a7903660208011023a025c28a8159037e009430b81db060604a405581730506036431587d313aa1ef20b9c7950f3638f44da81fd041e0a3201fc17302d200fc0b982270466001c4ff422782e600fc14a849720760f4c35f82270c1e18341f2855116c610cc345848d0c510a5646c8172844b0a545f5403f82e600fc537822485b308844ce8990807f00fc112c095059e05a201fc169002208940f9803f05f226720b9c17305b20c1a184c65509ce1352183c8d301090b660b9861705b2234c5f485111a310c0e130808100223ee40f6820f05ae165474642ff8022183c305817f047608f42a68555162d0b660b988d30c2e0e8a14ec1131b4d05ce5ef8173156a403c094425f956a342a0b9cd9d11a60fd206ec07301b9042602080b11aca024c4698d6f0c92196404b84350226003c0e181a517a5024e4698615012610d4020821d03f200bc04380ab1bea042417982db0ada295c5fb820f002218342448327064204c426680908127024c16c8041086a1854089800f00f2097c14e84510c4209d4017808702523234645817317510a7602084350c2a044c00780eb053a097a16cc041086a1854089800f01d6097c229829d85b20a0c14e808705be096c183840907ba2ca43ef82c90e690b7e30f8f010c410b6602084350226003c160c07904b20d1401782a7875228f212fc041012e097c007829f00ea020414282e684bf025c7748c4a812700cc30a80930162385a049c615012600bc0588e1e8127185421a804105e6) (ReplayFast.packedGroup 6 0x2ee2016c019005a33bc0138cbf0c0626d404b802502aa30b47b080ff06d610243298056805b006403e850d02522ee200dc019003600cc65d802f198202ac3278cb7197e044c648807b0af61e447d9847919720d5c0948bae8037280c648802d1972015400d804480ab006465b8c23006632ec65e802d197200bc66088d31986191402a8cb50922025c01084f51e6e2174228840904ce2dd202ac019196e00b465c8087197e280c648802f1982234c661864501d6234404b82db0ef239f40f684f51e6e096c259402d8032021c5018c91197a00cc65d802f1982234c66186450c0626d40168c2308a63d841f08409081e136c5d78129142608ec0be402d803200cc65d802f1982234c6618645010e180c3f88a031922067c5d7840f10e228a4502850308a2136c46f84d2803300b4031801901420104062800e80330204016806300320284034800d0112234c049805504b629343ca81130fd61d2c71e80e319aa0ac40198e008127234c06b8063003200dc070408980c600b4034800d0142010422c40698142010412080d70102024c0348097005601d41be8281053e096c04b80191ae635c4622840f08a6296478a8cce80d30284469805504b60224141803313e2028412080930c2a035c040802d00320304071834b1c0d0156050804101ae026c040802d003200dc310805500d2130c316860f0c160a44192823e81c30a04363829f04e60e5a050c8d3005a026c05080e081af006406b874504ea01bc00b8063006e234c1348281137206a458740d78136035c016815281af035c30c80930575035e031802d001a0316089810e8137026c00b89a10382009a04dc06302d206ac00e809a81033e6c238846d010215cc2898308810302c404a802d0102035c06240e1805a018c00686151a31035e13880d3018f2df416f40c5805a0254031800f0143044c0b94095818e05a2016c121005a08bc1f3802d892e025403b8003005a2684013409b8542010e03382d91e8d00b6050809500e20314021802d00c6048403b8097112a006430b8ce505d231ea021c09500ee025c09080710006018c021809b0c2e0064109840f01ae0a2c2ed83551d61035e650811319b5010e0168063080a02540388077005a018c06b8043055e324a06bcc310226316a021c019081e00b40e7821301ce184c78c8043050e0e1c3a587490f2a1f7c3f48a4d03d628bc1ee8b2d10e20d7418082c908aa115c243852f16be1f62062c02d00c6097c090806301890286090806300820284062c61702910286020802d00c6097a04ac12100c6028445880951031028603180a108ce117423580c50ae202142b340c5814211ac2338063089e126c04284f2812b0d6404a40a18242113404388de810b144c275815d010a2c7204dc097004e006430b8ced02be35143728dc0812b18a476085c1005e1c82044ce6d003100b60168f73003200dc1628063011201f408c85170392144c388408980fa022408c8516811300b409d80011f86018c0ab402d9f8601f4031802d0002046428b815d02ad00b600c8037058a01f403180890e5e00b40ad80d68113022400c8037058a023c2468095066202840a3814f0a92159a04ac49b0242018c1ac8f931149023e125862c8113006401b82c500fa0484031825504ae0a4406b815b02ba0e543118467066613cc467814e810b000452a4067806221fc150835305ea0a84110820a80c7018c3d4806302d6018c03d821100ce083c307860d01ea1544284406780c6125c00c806700f6023c0cb809504b607a43ca879b1c7a021430b80890bb6370415f86931b71022604a825b0032019c0f487951c7a1e6c0318497013601ec047819719da330c15f81ff19ca0bac0444085812a096c00c806703d21e6c0318497013601ec0478197018a32d46648085057e0bac0448cc6818b025412d801900ce07a43cd8063092e01ec0478197018a366c15f8160818b00640318037018a018c04d809504b6019c04282eb011200640f487951c7a07f43cd87590e961fac24b808f032e0384228887318be0ac462e40e18efa018a044c07b1db2118c7d98089091a15bc00084f31dae2944155883c81370594031408585da0062033c063011e059404b4063811e018c04b8067036a0872031c06711a6151c03180190426025412d8b8100ce234c179802f0135019e00c8063012a096c01b824100f203ac13a826b010a234c1098a4d0de62e043ca87f10e9e0bac71e81fd05060964033834506a60384060809305e630ac64380b102b6168c63b82b118f9038604a826b00f2018c00c80850426096c52687951c7a07f41418275006e019c5c08241027e234c00c80e701c2024c179802f19e104fe04a801900f2018c042821304b629343ca8e3d03fa0a0c12c83450de61d3c075813f00850216047816d012d018e047819700c6025c6ad861902da354a031c019011e065c04a825b010a234c040807904ea05b403181830c2a31640e38259068a05e40f6879b0eb221cc22884531f3636e20bcc08105b605e46e541c7803209d462c80e701d601e412d8283134a092c0e381e903da083c16d860d0d6e372a0c1c01911a6023c0cb808102da018c04a827501d601e4042825b18aa039c0c18283134a092c0e381e903da083c16d860d0d6e370a0e3c7950f361d7c3ac85428307023c0cb88d30582)) (q (ReplayFast.packedGroup 6 0x5c03040dd80663562035c04100d6358a059c45307c239740804027803a009a057c45300ad023623c808d01c20394059828301ba006a013c18f004d016e229815e8043140c2ab816c803310e47cd84510bf200646d786410042016c0c782071a19016e21c85f9003236bc32080331b4e008402d40a7814a374a036c213039d019607080990eda0192025c0a51b4d01261f08d7d1c2a26b46fb4017838201b4094812f026a005c09b833d09ee13ac0d0806d015e09d413e827f04f2106c2ba84cf099611d4053804902820eec0dd903f047e19d40a583990d42012a0a0c27d012e09e413f827504b60d341a9867502b605043cf82d706421a74149811a815f0cf4036846f0b260c8c2f98475077a2e542ba81bd015d04d60c38017026e0684036822f08de164c09a84c5032215d42b58ace845f207c1b88187002e04dc09e870104fa02e20bdc6430c92002c73f8da28183063c02d4061853a3442005c0c100c235740bd8be70026008c0128317001505ee0308d5d02f6006c00e818e82f700cc6de80191b6a08bc0bd80a0845f00cc6de80191b6a0316241812a80330b8c00c405b8442006a00cc0611aba016c6de8439045e02840108dab0226006468a406180c200cc6de40619b56044c68a802f078201846da80c5003e028400cc18f0031018601783c1022634540308d9f00c61fc405586551b96124462b819f08be07045f380a10406006a078c40f0412087200cc01901e1029600c80a480d7006403541d580320752112c0190669032600c80c882570064095422380320d5a110c0190f2d087600c850c8437006453a40b7803202da106c01909f5082e00c84e883fb00642b241f5803239aa0f7c01910bd076e00c836481fb006407e41d78032281207fc01901fd073e00c836a81df006407741c9803222b20e3c0190f4106de00c8ab08357006438241a980322d2a0c6c0191675062600c8a7e83070064741417980323a2a0b9c0191c9905b600c873c82cb00645ba41618032161a0afc0190ec9054e00c8e6e82a3006473b414f803217f20a3c0191c8504fe00c869e8277006439f413180321de2090c0191065040600c843c81f3006422040e380321b72070c0190489035e00c824880c3006406b80a100c2006c6d580331b7a120c0898d15005e01e41e0812917ce03c40698db480c3006414f8ee918ae035c050822b1b6a36ac03081010c590186469806081af01f406b812917cd035e00c80331b7a01f46d58f7d1b961924062850d1b69034e00c8530818b1254060cd15022636aa050c0331b76031431e86550c9e371c6d480d3018231540048d5b014212446d98d9d049a1272060c0c101a600cc6dd80c50c9e02848188db281a700cc6dd80c50c7a038c6d9904b003200cc6dd80c50c7a038c6d9864f0caa371c6d48c550012356c07c84911b3a1a7c3ce81ed0226096c00680eb05bd031606289971b65031607080c18012356a051c0191b3a03040048d5b1d963152004c0a3018a36740048db300423d5c24e40a39f3a36cc004c0091b8604cc0198dbb01a636cc05180d68013078c0198dbb1b52002409880c502423672098c38b1b510486089813a818b36a40198dbb024236cc062813104763f7c6e14121887217e4090413191a600640198dbb0c86195c6e38337024236cc13780c4824300646e3833718aa00845a38f9117ca096c0898247001a1ed40c787591f36224c00d40e1806636ec6d480e101421c0407484f70a46371432380e300220564094880d02620dcc41c40e19b52028438085231b8a191c1c580e2814336a4050812118aa09846ce811301c204ee0c6800c824336a4089837b01c102866e180a1003204843ce81e9041e07b416b80e30022056419f8a12824300646e180a10d3d046e00c863881c700645f2840f16b22d5c08d8a050c0614c451484db0fe2162c25683f90a0616c42978823100213543298dc501c60c3a08dc01917ca00240eb8dc281c3038426d80c5002e36a4089800d026e0704036881f030e2aec09e87011b8602e40f1800881c336a4089800d00322f94062833d1b8e19244db40c5803231545f2840f018a371407180e10012371c6e1864503e9038e5f280e30c9e043c3238da8821f006429940e380322f942078dc31d0618fc3f889b50a661a7c50283f90caa1e7439d84db0a06371c6d480f309a60b6c0898d9d03da0034075825b036e09ea062c0391b86006432980c481c3035c0048dc281af2f943818f8500321934299400981ae006432b8be5081e356c6e38641003a03846e28e8314da281451489b50a06136c2288da909a6062413d8f5b04b600246ce40e1803219040a88be481af006432a80c597ca36a4321853281830cdc6d440a18c8636a204dc7d316da0d9a049c0191431022600c873281030064743406980321aaa032c381055a18ea031c0190c05010e00e88170085009e04f802680af0064514405580321962016c02d00aa008402089a1197d01560168027016232fa016c02d006633a2016c04519c200b40208cbf00aa121400c88d319ee33d453f87f1008a2c0457f8bb9081e14c44388a05145216c425685050b16208202ac3b104c90116469820c805b00640138cbf012e234c67b8ce10d3e1cec0168ccd0236041c0798cf5185a194c0328533177100b666b8019004e32fc04b802d06da) (ReplayFast.packedGroup 6 0x15c21a804108d2022a049c03300fa038c4698087008e04c473e808505b607b412d81eb041e018c4da8162811f023c01b4085806601f401b88d3010e011c02b8435008238547148085182205540948c7f00f212ac007408580fa00dc03680e280fb3c1401b80e311a6015c21a8041006615dc70383ab1bee01f463584ab001e01e4030814480fb01bc0aa806117f501ee0588d7c80af00dc020805701b201f402b803711a63c1403d82b5041e0a0c040407d80ae01f401b88d3010a024c29e80e1016202fc15b80b9050a072a070c0390127024c02b807d006e234c04280e1056e0f3418240e1806e234c07080b10339038646985f901c1024e469809301da03d414985f91d4503d60768093006e234c07a80b1017d03d602b853d01da024c46985f90226094a076c0370162024c02b807d006e03b40308113039e2f1c10780f50f2103b61e68056812700dc04280570126073c107807d00c62bcc74e40eb80aa1fac3c8877d0af611e422883fb01da057a049c08700ae234c08981de80af021c01b80e311a60214020819501f6040402b8409081e024c16d80a90226073c12d800f041e01e412a825705060ca41168f0514263062049c08501f6015c2078409182e3c1417f4057810a038c469819501f6040402a87eb03ae015c04983f709b614bc2c584510a0616c425684d301d62e345c5882081d700dc46980410152044c12d800f0c4a03ac0c94101810a038c01b88d3032a03ec09f879d008207e4782810100ae024c22885030c42024412d8a4d17f90406204840f05fe2ff207dc037082e00dc07188d3032a02c401b80410226003c03c80610252301a071c0370082025c063c6c7053e031a047c04108d1021604280331c0200dc0208469010a00cc0478129181d023e01980851c0200dc020806d1b0901860308036811700cc0948c04810b05ac047811900fa3f0c042851680cf120c3f987fd027e20ac07c863d07590186098835b00a9010e28e814c806f00dc03080670772010a033c067006d01860b4803680b7005c5ce404d802e314201bc033006e038c02680370066369c0898d111016093427a801f074a07c46df8be31e6e0fb400d80e708a2130c0ee805b05ba04f4102405b803e13d40198da7025a0664045875702c1013601980371b4e062c01b80331b6201846298da701f6002c321804d09b60402026c04d00b60282080c11b0aae3a7c18e8033006e36c402680a100c2314c22984d30a3a054408084790991054601980371b4e03ec00586430ff2048208dc033006e369c07d800b0c8636c40308c53009a0284229815081f700cc01b8db100c2314c02680a10c9e044c688831d0052192407f4061806e00cc03040e380c2314a063c8d31e0a03ec3154037806e021c46980c6806f021c0058153023600dc0718033009a02847828db70c7e05b400d80b703aa086c32a85570a0604bc269416d810e002c0a980e31e0a36dc31f813f0f3a355c140825b142a36920a9c04d014208ac0a5c0210035038e02680a102a6006c36382810652096c08d840f0296048409f80d3021e015c0eb88690f3a10dc32a864f08a605b40f680290016197c071411b82a6006c03a8285010e002c0b88bd10236190c5f0417182a61ba400d411b810e054c00d8075050a0a0412d81e311ea046a0b6c27504e231020a3c147016d054e02680a10156051e06484830c7a19540a381d50346086a0a5c63d1d2905262ab8152826f04cc005410b9a220afc5e0404d809a01f4292838c81b3025c047c281093e023c36340a985b6046a026c02f009a16dc03e898d0052002c320813f0f3a0e8411381e9041e01ee03e898d035d01362db800b009a01f44c680290c82096c03d845108ba057c26d80a909aa135c2898e708153096c03d807d08ce05c412b407b866201f40548256809b16dc00585290742355c03e898d0052190409f879d1b4a0b6c08981ed1a1e096c3be80eb096500fe108803e807b345c1118d0e805303c46dc80290066370403d80a1004a36bc06c863d0ca637340d5813b1cb61e1c0268c59031a3d8423c840907e600f2026c04d005103666d78029004a042c62c804d809a0362085c0f11b7201ec0508453039208c407f40f1805200cc6e0807b0142008400a801b00460522014c07b014200cc6e08be9005236e4010801b05de052203dc07b1b720e8c24a8d1880f7052409b807b0af603c40854141803e07441d7851f09ea12542b88b1d05ba230c7cd41378066370209ac453039102162f78084820f191408340fd8082293a070cea3080102f61e582b88173108c0f3405380a6029204dc0fd0149019e033816880130104004409181360242056c1db0149016611d860e805300a462c8453081e07d42ab820900ad00a60148da3081e0fc421a81c10036120c0564029881e016462c8453029e059400d84790051016602c84831dd2006a02cc16508a20162056c0ad03dd008600f84f5044218f426a802109ad02b60508dc1015a11442298c5901720a0c310862d0752021c13f861d095217c438540b98142120c09a825b01c2294c15987b108a2114c3af8c59017a09f413f8177010e24dc05c8d18826b120c31080ab010e1144329800b020237347328182821301046b481091ac5031e13880c6825f24dc421860b0c1e0c9424540e584c239f4408858e80c3))) (q (q (ReplayFast.packedGroup 6 0x4c46c28fff004e36240448e4b0ff226d473e83ff08a606a47b08413082a085414482170ffe193c5c280490b5a160c13187d8806f04e400b802d003e00cc01b8c531902234c0838c82806f04e4016801f006601b43fe87e7007e2a5402180370066193c074870107fe15ec71181071c49010e01480f30f5e39f4025403f806613dc01bc61b027d00b600f80030066359c00b8c5f005a376c0cb8d9b02de192401b8de905e6073c077820f17de009403c8159002201340944037800600cc76f8e9f09b6155c2bd81fd1bc900b600180330162202c09c8d9a803f05a4016801f006e025a00fc02d003e234c0e78213007e000c058804517da070c0128011198e06cc1128ddc807f00b400188d3007e15ec74f839b01d500fe00f8043039e084c107802d0006234c1418169008a00fc5f88025025201e40ac801101960136048817d0a3a020a022c003022201e410f403f839e084c01f89f1031900fe00b8003173e070c1128c24803f00b4021828302d2044c001804502f6005c626801f1b3201bc5ef812900f2403c0be800b0142136c16d80af08a63f4c7a8402d82d2010c141802d008a01442bd88d31d3e00a41db85b90efa00fc075804c80a3010c0b4802d05060114028801b014201a402d806700db1e7439d89ab0596083202dc01b00b603140a5804c80d300b40b480a100860a0c0228051003601e4030c00b0c86051a028c723005601a423c800b036a190c16d8029019e0dbc02680d30386016a022c09700da01cc09287230056005c0e880a108f231041a58d56805b010c141816900c200b403981b5024a1c8c4dd818f08f213040228411094e018c3f8864b07f6140c4d78319022e2da481f83d705fa194c1d9404585061c8c23c818f005626ec0e7821303f60114028864905a60b340ec838880a306e403980630fe20fec28189af00a2045c60b81490321011632182db00ea04fa016c28b012e011401681cf027e0b6c0fd80758f3a1f0c0f6824305a90186021828300c201a61c2864f05f61c8c4dd884920490186021828b012e234c0e7821300f22ef400b85b9172d010e03a807d008601d4030800311a6087c00b80b1173e2fb403482f317ea194c74f80ff0af62fc203ec0ad05a60b4472080d6808701d400888d3008601e428a80cb052602b2021c07900ea234c001811100d20204175820f002200940ac81290fa6010c041817c80eb01840b48113000601d45ef80250252070c249900f00360284241807902fa136c27a80b31b3101e609484f701d20614406407591a612bc014406d812e070c5e8406180c205a4089800300da005c0bd8c4d00de366400fc495003e0304050406f881e02bc050900f043901b6469802680c301b40b4809700c200de092803680c3025c0da8027895e009a025c649000600cc6ac801718a626b400585f90c9e03a46d883ff0af6028a013c0270096035c3d88e3d02d200a410082d102e5009e02580610082009c0144061822604cc0f0817280970cdc025802900af027c0b4404b85a602b2023c0030066012c6e84037800600cc6a981091acd000e023805700c2032403783ab00ae011c0308483000600dc07188d3006601d403c8c09042600bc70d82f315be040c3d28503025e3994269855701f101e601b804100ae234c023800300c2120c0378075086a04ac0898423001e063400b8ba680eb01bc01b8057086a0104163406f806e02c4037805700c2000c02380c91bf501be0558057008e018424180030c7a193c0c6823718dd01860638003010e00b2001c0370082015c21a8079001e01f4071804711a60184001806f00ea023c03181311cca39f4058809301ee02141128cdb0956309a030c08b011e038c0318e6500aa1fac01b804100ae10d403c800f00fa011c46980b10252024c0308cdb0406300a030c0631cca013c0308bb2812700dc0208057086a01e4007807d008e234c6ff804f19a1023e02b8037086a195c02388d3052601140658483016202e409580be811701f432b88d300ae022c1498edf1d3e202c0e084db0aae02fc0fe81148117015c01b8041086a01e4007807d01c6234c058812903820184042cbf9180612ac5d04079802e021403e865711a6015c03c8293026a045203cc0790252005c071808502ce01f402388d300ae018c4da8e650dea01845618c03158a2e840c681a90ede120423d85590bc5021603c807d01c6195c01b88d3016202140ce812900c22fe2042c037016201f402380570ca6023c0428055016e1fac71e8cd10116020406a81fe810b195c46980be80fb038c0238057086a00dc020864305b604c473e807d010a194c05b8113001e023c071808b03d5023e4698057086a032a045c037016203f476f852303e2047c4d7408580ae10d4071864305b6021403e8037016204c473e80410226003c03c81290bbe302a042c1311cfa04ec3df803700820bcc0f6806902260b5412d8283001e0ca4128407d8c86038c054825b006e04c473e82db0bbe011c02b8435011e018c4da86f50082095412b811305060ca4007822d068200bc01b804700aa38f4141820105d6005c02b807d057a0a3c0ad83da80fb018c73280550ebe1fac24181d5105640b40db80bb031a16ac205858503a62b9440a4047806e02c403e803701c6234c0198087008e04c473e808505b6177c049807d006e) (ReplayFast.packedGroup 5 0x78c0b48029000a001c6d282e300c61fc4732800b0142003c00d80011a1a157c00640019b4a04fc39d875b0262005c627826101ca114c0c680010119003e0b4804f036e080c686845317c2067c627400b810e00140f181690012001c6d282e3027e1cec4698029000600bc0758d0d03360264141825b054e0ee416f400983c605a40018008800b000c04a80b1000a00260038d96800b025446980b101e217e400586410032001401d80a1005600540f18007044204fc00d873b034e093c6278545001d00160038005012a011c05885290036008405040058a52025400188d30bf2006400380b101422f845a78b4d1b2e03c40048005101636b462782611102071c0bc873b04320cb4032402b812a009a00cc095016214a400c4027800e011a00cc0a1000e00646aa402597c2043c023401f8382313a008c575036a00bc05584c909a2237c4d7815d05ed003601480a10056000c6cb8da506763e940c08c4e8013044405280290c82002a003c00d0022009c004801f000e00740c780410036030c030401f800e004400e818f018600340198127003e0a0c31683a9005e3b4425484bf0451007e01980110082001c00b801d1342314c0c7832b17c6006c07380031b36234c01480d10f621d7c13380ba801b001c0a18010800f004400e800d000e3e6c0d683af09ea050458e885d088e154c465851d1185001e0128011003a044c003801e804b004400e800d0226192402089a11a323ed401a401f8082268468740078022003400f8041022600b40038031004a08745e0402d82260044006801f024601dc00e80410006268418d8bc104ce034a006c113001a004400f80410226000c0138d0b11a634640998649066e01040058127005a3e6c05a880b09ea411422882e51496102405e8165029e0d4c23c801b054a06c40e28f6701bd00b609380410006342c00e8b930ca605e412d882d03ee07cc5e082e5046a00f41a984791d81009e04f8010803f004402081130066027c68840118226007c0078011012e1d3406d4011805e05a4089801f001e000c0138d251a160bcc32381cf01de083c5e1802502b2004450981bf02ae017c08e842f0ace0434074830a804f234c0b4801f0226041401380291aa20bcc09f809b01de01b40f24027803e044c0828169001e00cc01385291a1e018c2dc8c2f037e01c40854027803e044c082800f020e014c09f8c9f1d4e027200fc02f0272005c016801f0066009c01b803f18a636c40368ea90ffa1f9c021403f816205d42dc8c74806f00cc03d80dc804f0f6409c8017005a007c0198037012e037459e8b3f188e361c092818f036a0bcc323812100c6)) (q (ReplayFast.packedGroup 3 0x102402c400b800200cc001806b00ae355446980290c8204da004c003000200cc0358d97013e358a000c0070002029400180ab0ca6193c0028dcf0012018c3f8813f1d4e1d44469800b1a3603ac053800d00fe3314158902d17d6102421f817e801b000c0038001014a002c68d88d30156194c0028dcf0c9e002402a81b9002206941c883cf17d60e4c02e80cc8017000c0038001014a234c6ec80051b9e00240318e650016029c02784ab0705002e00181e302d2001c00080a511a602ac32980051b9e193c00480630fe204fc753875101b601fc66282b117d6073428e80908013234c001823900720442000c00911a6) (q (ReplayFast.packedGroup 2 0x3e42007c8d3000200cc001806b00ae00a40178dad031226d400580051b4a3554008801b001e2f842078f61003d003e009800e8023003432788d3000200cc001806b00ae00a40178dad0312399400581d50436068c0db400f834e008c62784ab1a1900360008033000601ac02b8d55000a369400580250416) (ReplayFast.packedGroup 1 0x402b80268003001c000800511a6000c019806b0012015c0148d551b4a002c09f873b001a193c00780a101d6343404c825b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30723 : (runProg 6 (evenMask 217) (s30723,get4 s30723 0) p30723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h74 h75 h89 h105 h116 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30723 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5072,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1813 u97 97),(R Z6837 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2499 49),(R Z7697 u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1142,Z5746,Z1142,Z1142⟩,⟨Z1988,Z7007,Z1988,Z1988⟩,Z3018⟩,⟨⟨Z386,Z4290,Z386,Z386⟩,⟨(R u32 Z1414 32),Z6159,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2182 74),Z7402,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3184 u54 54)⟩,⟨⟨Z648,(R Z4694 u120 120),Z648,Z648⟩,⟨(R u32 Z1574 32),Z6560,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,Z7529,Z2345,Z2345⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5230,Z1016,Z1016⟩,⟨(R u116 Z1852 116),Z6887,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z7773,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,⟨(R u119 Z1192 119),(R Z5859 u120 120),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2020 119),Z7081,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3051 u115 115)⟩,⟨⟨(R u74 Z501 74),Z4398,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z6316,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z7426,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3260⟩,⟨⟨(R u74 Z702 74),Z4746,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),(R Z6720 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7576,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3828,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1042,Z5306,Z1042,Z1042⟩,⟨(R (R Z1897 u5 5) u33 33),Z6946,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2898 49)⟩,⟨⟨Z329,(R Z4106 u120 120),Z329,Z329⟩,⟨(R u96 Z1238 96),Z5981,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z7105,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3108⟩,⟨⟨(R u75 Z555 75),Z4470,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1500,Z6368,Z1500,Z1500⟩,⟨(R u48 Z2261 48),Z7458,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3335⟩,⟨⟨Z765,Z4906,Z765,Z765⟩,⟨(R u96 Z1647 96),Z6780,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z7604,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3560⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,⟨Z1101,(R Z5604 u120 120),Z1101,Z1101⟩,⟨Z1955,Z6974,Z1955,Z1955⟩,(R Z2968 u50 50)⟩,⟨⟨Z351,Z4210,Z351,Z351⟩,⟨(R Z1333 u10 10),Z6068,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2158 u10 10) u41 41),Z7134,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3132⟩,⟨⟨(R u75 Z600 75),Z4586,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z6453,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2317 u41 41),Z7500,(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4929,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6807 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z7650,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u115 115),Z5147,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨Z1818,Z6845,Z1818,Z1818⟩,⟨(R u116 Z2674 116),(R Z7709 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3974,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,(R Z5785 u120 120),Z1159,Z1159⟩,⟨(R Z2001 u55 55),Z7015,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z3025 u51 51)⟩,⟨⟨Z400,Z4310,Z400,Z400⟩,⟨(R u32 Z1424 32),Z6297,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2211 u11 11) u41 41),Z7410,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,(R u118 Z3204 118)⟩,⟨⟨Z658,(R Z4710 u120 120),Z658,Z658⟩,⟨(R u32 Z1578 32),Z6600,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z7538,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z5257,Z1021,Z1021⟩,⟨(R u116 Z1858 116),Z6892,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z7795,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨Z296,Z4042,Z296,Z296⟩,⟨Z1201,Z5867,Z1201,Z1201⟩,⟨Z2025,Z7085,Z2025,Z2025⟩,(R Z3077 u52 52)⟩,⟨⟨(R u74 Z505 74),Z4418,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1466,Z6340,Z1466,Z1466⟩,⟨(R u75 Z2234 75),(R Z7434 u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z714 74),Z4773,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1628 32),Z6730,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R Z7580 u89 89),Z2401,Z2401⟩,Z3510⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,⟨(R (R Z1068 u5 5) u17 17),Z5362,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6951,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u49 Z2911 49)⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,⟨(R u9 Z1257 9),Z6020,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2079 u120 120),Z7109,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3114⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4510,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1512,Z6402,Z1512,Z1512⟩,⟨(R u112 Z2275 112),Z7466,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3351⟩,⟨⟨Z774,Z4912,Z774,Z774⟩,⟨(R u96 Z1651 96),Z6785,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z7630,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3589⟩⟩,⟨⟨⟨Z193,Z3869,Z193,Z193⟩,⟨Z1124,Z5652,Z1124,Z1124⟩,⟨Z1959,(R Z6982 u89 89),Z1959,Z1959⟩,Z2985⟩,⟨⟨Z356,Z4226,Z356,Z356⟩,⟨(R Z1355 u89 89),Z6110,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2165 105),Z7142,(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3138⟩,⟨⟨(R u9 Z619 9),Z4630,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1546 96),Z6461,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2327 105),Z7504,(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3397⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4935,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z6817,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2474 112),Z7658,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3716,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z990,Z5185,Z990,Z990⟩,⟨Z1827,Z6853,Z1827,Z1827⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7731 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z275,Z3990,Z275,Z275⟩,⟨(R u119 Z1178 119),(R Z5834 u120 120),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2009 119),Z7069,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3035⟩,⟨⟨Z405,Z4346,Z405,Z405⟩,⟨(R u32 Z1431 32),Z6301,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2218 105),Z7414,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3234⟩,⟨⟨(R Z666 u73 73),Z4730,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z6625,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7564,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3767,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u116 Z1025 116),Z5280,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1864 116),Z6934,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7817,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z309,Z4062,Z309,Z309⟩,⟨(R u32 Z1212 32),Z5872,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z7093,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4434,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1480,Z6352,Z1480,Z1480⟩,⟨(R u48 Z2247 48),(R Z7442 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z746 u11 11),Z4782,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1636 32),Z6736,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z7588,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3519⟩⟩,⟨⟨⟨Z178,Z3850,Z178,Z178⟩,⟨Z1089,(R Z5505 u120 120),Z1089,Z1089⟩,⟨Z1924,Z6961,Z1924,Z1924⟩,(R u113 Z2930 113)⟩,⟨⟨Z342,Z4166,Z342,Z342⟩,⟨(R u9 Z1270 9),Z6042,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u105 Z2121 105),(R Z7118 u89 89),(R u105 Z2121 105),(R u105 Z2121 105)⟩,Z3119⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R Z1517 u89 89),(R Z6408 u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2285 112),Z7488,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4919,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z6793,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7634 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1128 118),Z5671,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1967 118),(R Z6990 u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z2994 u114 114)⟩,⟨⟨Z372,Z4242,Z372,Z372⟩,⟨Z1373,Z6116,Z1373,Z1373⟩,⟨(R u105 (R u74 Z2169 74) 105),Z7150,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u9 Z625 9),Z4650,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1556 96),Z6485,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2332 105),(R Z7512 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3432⟩,⟨⟨Z930,Z5055,Z930,Z930⟩,⟨Z1765,Z6821,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z7666,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z5192,Z1003,Z1003⟩,⟨(R u116 Z1847 116),Z6861,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2700 49),Z7747,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z282,Z4006,Z282,Z282⟩,⟨(R u119 Z1187 119),Z5846,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2016,Z7073,Z2016,Z2016⟩,(R Z3046 u115 115)⟩,⟨⟨(R u74 Z497 74),Z4382,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),(R Z6307 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2225 75),Z7422,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,Z4737,Z671,Z671⟩,⟨(R u96 Z1602 96),Z6716,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z7568,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3493⟩⟩,⟨⟨⟨Z158,Z3774,Z158,Z158⟩,⟨(R u116 Z1030 116),Z5298,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1874,Z6938,Z1874,Z1874⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4078,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5960,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z7097,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3094⟩,⟨⟨(R u75 Z545 75),(R Z4454 u120 120),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1485,(R Z6359 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z7450,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326⟩,⟨⟨(R u75 Z761 75),(R Z4900 u120 120),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1643 96),Z6745,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z7596,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3528⟩⟩,⟨⟨⟨Z185,Z3858,Z185,Z185⟩,⟨(R Z1094 u117 117),(R Z5583 u120 120),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨(R Z1948 u54 54),Z6970,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2958⟩,⟨⟨Z347,Z4186,Z347,Z347⟩,⟨Z1312,Z6053,Z1312,Z1312⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),(R Z7126 u89 89),(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,Z3125⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4542,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1522 32),Z6419,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2303,Z7492,Z2303,Z2303⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4924,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z6798,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z7642 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1137 118),Z5706,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1977,Z6998,Z1977,Z1977⟩,Z2999⟩,⟨⟨Z379,Z4270,Z379,Z379⟩,⟨(R u75 Z1403 75),(R Z6127 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2177 74),Z7398,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3165⟩,⟨⟨Z634,(R Z4678 u120 120),Z634,Z634⟩,⟨(R u96 Z1560 96),(R Z6503 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2338 105),(R Z7520 u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3437⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6829 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z7689 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5127,Z967,Z967⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6838 u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7702 u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1148,(R Z5749 u120 120),Z1148,Z1148⟩,⟨Z1990,Z7008,Z1990,Z1990⟩,(R Z3020 u51 51)⟩,⟨⟨Z389,Z4294,Z389,Z389⟩,⟨(R u32 Z1418 32),Z6160,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z7403,Z2189,Z2189⟩,(R u118 Z3189 118)⟩,⟨⟨Z652,Z4698,Z652,Z652⟩,⟨(R u32 Z1575 32),Z6569,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z7530,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1017,Z5242,Z1017,Z1017⟩,⟨(R u116 Z1854 116),Z6888,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u118 (R Z2784 u117 117) 118) u120 120),Z7774,(R (R u118 (R Z2784 u117 117) 118) u120 120),(R (R u118 (R Z2784 u117 117) 118) u120 120)⟩⟩,⟨⟨Z293,Z4030,Z293,Z293⟩,⟨(R u119 Z1193 119),Z5861,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2021,Z7082,Z2021,Z2021⟩,Z3052⟩,⟨⟨(R u74 Z502 74),Z4402,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1456 96),Z6317,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z7431,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,Z3264⟩,⟨⟨(R u74 Z703 74),Z4749,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z6722,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z7577,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3829,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1044,(R Z5309 u120 120),Z1044,Z1044⟩,⟨Z1899,Z6947,Z1899,Z1899⟩,(R u49 Z2902 49)⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,⟨(R u96 Z1241 96),(R Z5985 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z7106,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3109⟩,⟨⟨(R u75 Z556 75),Z4474,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1502,Z6372,Z1502,Z1502⟩,⟨(R u112 Z2269 112),Z7459,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3337⟩,⟨⟨Z766,Z4907,Z766,Z766⟩,⟨(R u96 Z1648 96),Z6781,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z7609,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3561⟩⟩,⟨⟨⟨Z190,Z3863,Z190,Z190⟩,⟨Z1103,Z5637,Z1103,Z1103⟩,⟨(R u118 Z1956 118),Z6979,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z2970 u50 50)⟩,⟨⟨Z352,Z4214,Z352,Z352⟩,⟨(R u74 Z1347 74),Z6092,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7135,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3134⟩,⟨⟨(R u75 Z601 75),(R Z4606 u120 120),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1533 32),Z6456,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u41 41),(R Z7501 u89 89),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3388⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨Z1749,Z6809,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z7651,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u115 115),Z5177,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1819,Z6846,Z1819,Z1819⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R Z7710 u89 89),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3978,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,Z5787,Z1160,Z1160⟩,⟨(R Z2002 u55 55),Z7035,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3026⟩,⟨⟨Z401,Z4326,Z401,Z401⟩,⟨(R u32 Z1425 32),Z6298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2212 u11 11) u41 41),Z7411,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3207⟩,⟨⟨Z659,(R Z4714 u120 120),Z659,Z659⟩,⟨(R u32 Z1579 32),Z6617,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z7543,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3763,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u116 Z1022 116),Z5263,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1859,Z6893,Z1859,Z1859⟩,⟨(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z7796,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨Z298,Z4050,Z298,Z298⟩,⟨(R u32 Z1203 32),Z5868,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,Z7086,Z2030,Z2030⟩,(R Z3078 u52 52)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4422,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1473,Z6342,Z1473,Z1473⟩,⟨(R u75 Z2235 75),(R Z7435 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z715 74),Z4775,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1629 32),Z6733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z7585 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3512⟩⟩,⟨⟨⟨Z175,Z3842,Z175,Z175⟩,⟨Z1070,(R Z5414 u120 120),Z1070,Z1070⟩,⟨(R (R Z1920 u97 97) u117 117),Z6958,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u113 Z2921 113)⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,⟨(R u9 Z1260 9),Z6024,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u105 Z2110 105),Z7110,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3115⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4514,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1513 u89 89),Z6403,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2279 112),Z7467,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3352⟩,⟨⟨Z777,Z4913,Z777,Z777⟩,⟨(R u96 Z1652 96),Z6790,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z7631,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3870,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1125 118),Z5658,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1960 118),(R Z6983 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2988⟩,⟨⟨Z357,Z4230,Z357,Z357⟩,⟨Z1360,Z6111,Z1360,Z1360⟩,⟨(R u105 (R u74 Z2166 74) 105),Z7143,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,Z3141⟩,⟨⟨Z621,(R Z4634 u120 120),Z621,Z621⟩,⟨(R u96 Z1547 96),Z6463,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2328 105),Z7509,(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3403⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5001,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6818 u89 89),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),Z7659,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5186,Z992,Z992⟩,⟨Z1831,Z6854,Z1831,Z1831⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u120 120),(R Z7732 u89 89),(R (R u116 (R Z2680 u114 114) 116) u120 120),(R (R u116 (R Z2680 u114 114) 116) u120 120)⟩⟩,⟨⟨Z276,Z3994,Z276,Z276⟩,⟨(R u119 Z1181 119),Z5836,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2010,Z7070,Z2010,Z2010⟩,Z3037⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4358,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1432 32),Z6302,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z7415,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z667 u73 73),Z4733,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z6704,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7565,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3769,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1027,Z5287,Z1027,Z1027⟩,⟨Z1866,(R Z6935 u89 89),Z1866,Z1866⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),Z7852,(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨Z310,Z4066,Z310,Z310⟩,⟨(R u32 Z1216 32),Z5882,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z7094,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4438,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1482,Z6353,Z1482,Z1482⟩,⟨(R u48 Z2248 48),(R Z7443 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3318⟩,⟨⟨(R Z747 u11 11),Z4826,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1637 32),(R Z6737 u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2407 48),Z7589,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3521⟩⟩,⟨⟨⟨Z179,Z3852,Z179,Z179⟩,⟨(R Z1090 u117 117),Z5507,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨Z1931,Z6962,Z1931,Z1931⟩,(R u113 (R u105 Z2933 105) 113)⟩,⟨⟨Z344,Z4170,Z344,Z344⟩,⟨(R u9 Z1273 9),Z6046,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7119 u89 89),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3120⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4530,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R Z1518 u89 89),Z6412,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2286 112),Z7489,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4921,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z6794,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7635 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1130 118),Z5679,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1969 118),(R Z6991 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2996 u114 114)⟩,⟨⟨Z374,Z4250,Z374,Z374⟩,⟨Z1375,Z6120,Z1375,Z1375⟩,⟨(R u105 Z2170 105),Z7151,(R u105 Z2170 105),(R u105 Z2170 105)⟩,(R Z3156 u117 117)⟩,⟨⟨Z628,Z4662,Z628,Z628⟩,⟨(R u96 Z1557 96),Z6489,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2333 105),(R Z7513 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3433⟩,⟨⟨(R Z932 u114 114),Z5056,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1770,Z6826,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z7686,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,Z5203,Z1010,Z1010⟩,⟨Z1848,Z6862,Z1848,Z1848⟩,⟨(R u118 Z2780 118),Z7766,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z283,Z4010,Z283,Z283⟩,⟨Z1188,(R Z5849 u120 120),Z1188,Z1188⟩,⟨(R u119 Z2017 119),Z7074,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3047 u115 115)⟩,⟨⟨(R u74 Z498 74),Z4386,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z6310,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2226 105),(R Z7423 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3253⟩,⟨⟨(R Z694 u10 10),Z4740,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1603 96),Z6717,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7569,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3495⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨(R u116 Z1031 116),(R Z5303 u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6943,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4094,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5970,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z7098,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3101⟩,⟨⟨(R u75 Z546 75),Z4458,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1486,Z6364,Z1486,Z1486⟩,⟨(R u48 Z2255 48),Z7451,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3328⟩,⟨⟨(R u75 Z762 75),Z4902,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1644 96),Z6746,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z7597,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3540⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨Z1951,(R Z6971 u89 89),Z1951,Z1951⟩,Z2959⟩,⟨⟨Z348,Z4190,Z348,Z348⟩,⟨Z1316,(R Z6057 u89 89),Z1316,Z1316⟩,⟨Z2136,(R Z7127 u89 89),Z2136,Z2136⟩,Z3127⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4546,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1523 32),Z6440,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,Z7493,Z2304,Z2304⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4926,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z6804,Z1723,Z1723⟩,⟨(R u48 Z2464 48),Z7643,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u118 Z1139 118),Z5707,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1978,Z7000,Z1978,Z1978⟩,Z3005⟩,⟨⟨Z380,Z4274,Z380,Z380⟩,⟨(R u75 Z1406 75),Z6132,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u74 Z2178 74),Z7399,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u9 Z637 9),Z4682,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1561 96),(R Z6524 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2339 105),(R Z7521 u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3439⟩,⟨⟨Z941,Z5068,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6830 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7694 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z5137,Z968,Z968⟩,⟨(R (R Z1815 u97 97) u115 115),Z6839,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u113 Z2519 113),(R Z7703 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1149,Z5751,Z1149,Z1149⟩,⟨Z1992,Z7013,Z1992,Z1992⟩,(R Z3021 u51 51)⟩,⟨⟨Z391,(R Z4298 u120 120),Z391,Z391⟩,⟨(R u32 Z1419 32),Z6293,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,Z7408,Z2197,Z2197⟩,Z3191⟩,⟨⟨Z653,Z4702,Z653,Z653⟩,⟨(R u32 Z1576 32),Z6592,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),Z7531,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3760,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1018,Z5247,Z1018,Z1018⟩,⟨(R u116 Z1856 116),Z6889,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7775,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z294,(R Z4034 u120 120),Z294,Z294⟩,⟨(R u119 Z1194 119),Z5862,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2022 119),Z7083,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3068⟩,⟨⟨(R u74 Z503 74),Z4410,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z6318,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z7432,Z2232,Z2232⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z704 74),Z4769,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1608 96),Z6723,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R Z7578 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3830,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5311,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1901,(R Z6948 u89 89),Z1901,Z1901⟩,(R u49 Z2904 49)⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,⟨(R u96 Z1244 96),(R Z5987 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z7107 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3111⟩,⟨⟨(R u75 Z557 75),Z4490,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1506,Z6392,Z1506,Z1506⟩,⟨(R u112 Z2273 112),Z7460,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3339⟩,⟨⟨(R u75 Z767 75),Z4910,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),(R Z6782 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z7610,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3564⟩⟩,⟨⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R Z1119 u54 54),(R Z5649 u120 120),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1957,Z6980,Z1957,Z1957⟩,(R Z2971 u50 50)⟩,⟨⟨Z353,Z4218,Z353,Z353⟩,⟨(R u74 Z1350 74),Z6095,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),Z7136,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3135⟩,⟨⟨(R u74 Z606 74),Z4610,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1534 32),Z6457,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z7502,Z2319,Z2319⟩,Z3394⟩,⟨⟨Z894,(R Z4933 u120 120),Z894,Z894⟩,⟨Z1751,Z6810,Z1751,Z1751⟩,⟨(R u112 Z2472 112),Z7652,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z3712,(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R Z988 u115 115),(R Z5183 u120 120),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1820,Z6847,Z1820,Z1820⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R Z7711 u89 89),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3982,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z5788,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2006 119),Z7036,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3031⟩,⟨⟨Z403,Z4334,Z403,Z403⟩,⟨(R u32 Z1426 32),Z6299,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2214 u11 11),(R Z7412 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3211⟩,⟨⟨Z660,(R Z4718 u120 120),Z660,Z660⟩,⟨(R u32 Z1580 32),Z6619,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z7544,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5267,Z1023,Z1023⟩,⟨(R u116 Z1860 116),Z6898,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z7815,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120)⟩⟩,⟨⟨Z300,Z4054,Z300,Z300⟩,⟨(R u32 Z1206 32),(R Z5870 u120 120),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z7087,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u116 Z3080 116)⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4426,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1475,Z6346,Z1475,Z1475⟩,⟨Z2242,(R Z7436 u89 89),Z2242,Z2242⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z721,Z4777,Z721,Z721⟩,⟨(R u32 Z1632 32),Z6734,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z7586 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3515⟩⟩,⟨⟨⟨Z176,Z3847,Z176,Z176⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R (R Z1922 u97 97) u117 117),Z6959,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u113 Z2924 113)⟩,⟨⟨Z340,Z4146,Z340,Z340⟩,⟨(R u9 Z1264 9),Z6032,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u105 Z2112 105),Z7115,(R u105 Z2112 105),(R u105 Z2112 105)⟩,Z3117⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4518,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R Z1514 u89 89),(R Z6405 u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2280 112),Z7486,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3353⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4915,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z6791,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z7632,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3871,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1126,Z5661,Z1126,Z1126⟩,⟨(R u118 Z1962 118),(R Z6984 u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2991⟩,⟨⟨Z359,Z4234,Z359,Z359⟩,⟨Z1362,Z6112,Z1362,Z1362⟩,⟨(R u105 Z2167 105),Z7144,(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3152 u117 117)⟩,⟨⟨Z622,Z4642,Z622,Z622⟩,⟨(R u96 Z1548 96),Z6481,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z7510,Z2329,Z2329⟩,Z3405⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5041,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6819,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z7664,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R Z5189 u120 120),Z995,Z995⟩,⟨Z1833,Z6855,Z1833,Z1833⟩,⟨(R u49 Z2698 49),Z7738,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z277,Z3998,Z277,Z277⟩,⟨(R u119 Z1184 119),Z5837,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2013 119),(R Z7071 u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3038⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z4370,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u96 Z1440 96),(R Z6305 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z7420,Z2223,Z2223⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z669 u73 73),Z4734,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z6708,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7566,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1028 116),Z5293,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1871,Z6936,Z1871,Z1871⟩,(R (R (R Z2862 u52 52) u54 54) u55 55)⟩,⟨⟨Z320,Z4070,Z320,Z320⟩,⟨(R u32 Z1218 32),Z5942,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z7095,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u75 Z543 75),Z4446,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1483,Z6356,Z1483,Z1483⟩,⟨(R u48 Z2249 48),Z7444,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3320⟩,⟨⟨Z748,Z4848,Z748,Z748⟩,⟨(R u32 Z1639 32),Z6738,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),Z7594,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3524⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨(R Z1091 u117 117),Z5508,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1937,Z6963,Z1937,Z1937⟩,(R u113 (R u105 Z2936 105) 113)⟩,⟨⟨Z345,(R Z4174 u120 120),Z345,Z345⟩,⟨(R Z1276 u17 17),Z6048,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),(R Z7120 u89 89),(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,Z3121⟩,⟨⟨(R Z590 u11 11),Z4534,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1519,Z6416,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R Z7490 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3373⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4922,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6795 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2460 48),(R Z7640 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1131 118),Z5700,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1970 118),Z6992,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2997 u114 114)⟩,⟨⟨Z377,Z4262,Z377,Z377⟩,⟨(R u75 Z1394 75),Z6121,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z7170,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u9 Z630 9),Z4670,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1558 96),(R Z6500 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2334 105),(R Z7514 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3434⟩,⟨⟨(R Z933 u114 114),Z5058,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6827,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),Z7687,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3741,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1014 u52 52),Z5211,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1850 116),Z6882,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z7767,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,⟨(R u119 Z1189 119),Z5851,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2018,Z7079,Z2018,Z2018⟩,(R Z3049 u115 115)⟩,⟨⟨(R u74 Z499 74),Z4390,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1450 96),Z6312,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z7424,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,(R u119 Z3254 119)⟩,⟨⟨Z695,Z4742,Z695,Z695⟩,⟨(R u96 Z1604 96),Z6718,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7570,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3496⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨(R u116 Z1035 116),Z5304,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6944,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2893⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4098,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5972,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z7099,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3105⟩,⟨⟨(R u75 Z547 75),Z4462,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1489,Z6365,Z1489,Z1489⟩,⟨(R u48 Z2259 48),Z7452,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3331⟩,⟨⟨(R u75 Z763 75),Z4903,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1645 96),Z6747,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z7602,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1096,Z5587,Z1096,Z1096⟩,⟨(R u118 Z1953 118),Z6972,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2962⟩,⟨⟨Z349,Z4198,Z349,Z349⟩,⟨(R Z1328 u10 10),(R Z6059 u89 89),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2150,Z7128,Z2150,Z2150⟩,Z3130⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4550,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1530 32),(R Z6449 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2309,Z7498,Z2309,Z2309⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6805,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z7644,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1140 118),Z5744,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1981,Z7001,Z1981,Z1981⟩,Z3006⟩,⟨⟨Z383,Z4278,Z383,Z383⟩,⟨(R Z1408 u89 89),Z6136,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2180 74),(R Z7400 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3181⟩,⟨⟨Z646,Z4686,Z646,Z646⟩,⟨Z1572,Z6536,Z1572,Z1572⟩,⟨(R u105 Z2340 105),Z7522,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3451⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5070,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,(R Z6831 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2484 112),(R Z7695 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5143,Z979,Z979⟩,⟨(R (R Z1817 u97 97) u115 115),Z6840,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7704 u89 89),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,⟨Z1154,Z5752,Z1154,Z1154⟩,⟨Z1995,Z7014,Z1995,Z1995⟩,(R Z3023 u51 51)⟩,⟨⟨Z392,Z4302,Z392,Z392⟩,⟨(R u32 Z1420 32),Z6294,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z7409,Z2206,Z2206⟩,(R u118 Z3201 118)⟩,⟨⟨Z654,Z4706,Z654,Z654⟩,⟨(R u32 Z1577 32),Z6596,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z7537,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1019 116),Z5253,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1857,(R Z6890 u89 89),Z1857,Z1857⟩,⟨(R u119 Z2833 119),Z7794,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z295,Z4038,Z295,Z295⟩,⟨Z1195,(R Z5865 u120 120),Z1195,Z1195⟩,⟨(R u119 Z2023 119),(R Z7084 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3075⟩,⟨⟨(R u74 Z504 74),Z4414,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z6338,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2233 75),Z7433,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z705,Z4771,Z705,Z705⟩,⟨(R u32 Z1627 32),Z6728,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R Z7579 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3506⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,⟨(R (R Z1067 u5 5) u17 17),Z5312,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1906,Z6950,Z1906,Z1906⟩,(R u49 Z2908 49)⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨Z1255,Z5996,Z1255,Z1255⟩,⟨(R u112 Z2074 112),Z7108,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3113⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R Z4498 u120 120),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1508,Z6401,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z7465,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3341⟩,⟨⟨(R u75 Z768 75),Z4911,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1650 96),Z6783,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z7611,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3566⟩⟩,⟨⟨⟨Z192,Z3868,Z192,Z192⟩,⟨Z1122,Z5651,Z1122,Z1122⟩,⟨(R u118 Z1958 118),Z6981,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2984⟩,⟨⟨Z354,Z4222,Z354,Z354⟩,⟨(R u74 Z1353 74),Z6096,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u105 Z2164 105),Z7137,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3137⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨(R u32 Z1535 32),Z6459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2326 105),Z7503,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3395⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4934,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6815,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),Z7657,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5184,Z989,Z989⟩,⟨Z1822,Z6848,Z1822,Z1822⟩,⟨(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R Z7730 u89 89),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3986,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1177,Z5816,Z1177,Z1177⟩,⟨Z2007,Z7068,Z2007,Z2007⟩,Z3032⟩,⟨⟨Z404,Z4338,Z404,Z404⟩,⟨(R u32 Z1430 32),Z6300,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2217 105),Z7413,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z665 u73 73),Z4726,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z6620,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z7545,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1024 116),Z5272,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1863 116),Z6933,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u120 120),Z7816,(R (R u119 (R Z2837 u117 117) 119) u120 120),(R (R u119 (R Z2837 u117 117) 119) u120 120)⟩⟩,⟨⟨Z308,Z4058,Z308,Z308⟩,⟨(R u32 Z1210 32),(R Z5871 u120 120),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z7092,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3081⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4430,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1477,Z6349,Z1477,Z1477⟩,⟨(R u48 Z2243 48),(R Z7441 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R u32 Z1634 32),Z6735,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2405 48),(R Z7587 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3517⟩⟩,⟨⟨⟨Z177,Z3848,Z177,Z177⟩,⟨Z1082,Z5453,Z1082,Z1082⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6960 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u113 (R u105 Z2927 105) 113)⟩,⟨⟨Z341,Z4158,Z341,Z341⟩,⟨(R u9 Z1266 9),Z6041,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u105 Z2115 105),Z7117,(R u105 Z2115 105),(R u105 Z2115 105)⟩,Z3118⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4522,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R Z1515 u89 89),(R Z6407 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),Z7487,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3357⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4916,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z6792,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R Z7633 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z5662,Z1127,Z1127⟩,⟨(R u118 Z1966 118),(R Z6989 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z2993 u114 114)⟩,⟨⟨Z360,(R Z4238 u120 120),Z360,Z360⟩,⟨Z1364,Z6113,Z1364,Z1364⟩,⟨(R u105 Z2168 105),Z7149,(R u105 Z2168 105),(R u105 Z2168 105)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u9 Z624 9),Z4646,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1549 96),Z6484,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z7511,Z2330,Z2330⟩,Z3410⟩,⟨⟨Z920,(R Z5053 u120 120),Z920,Z920⟩,⟨(R (R Z1763 u97 97) u114 114),Z6820,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7665,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3721,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z997,Z5191,Z997,Z997⟩,⟨Z1846,Z6860,Z1846,Z1846⟩,⟨(R u49 Z2699 49),Z7740,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z281,Z4002,Z281,Z281⟩,⟨Z1186,Z5842,Z1186,Z1186⟩,⟨(R u119 Z2015 119),Z7072,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3044⟩,⟨⟨(R u74 Z496 74),Z4378,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1444 96),(R Z6306 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),Z7421,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z670 u73 73),Z4736,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z6713,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R Z7567 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1029,Z5297,Z1029,Z1029⟩,⟨Z1873,Z6937,Z1873,Z1873⟩,(R (R Z2864 u54 54) u55 55)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4074,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5956,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z7096 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u75 Z544 75),Z4450,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1484,(R Z6357 u89 89),Z1484,Z1484⟩,⟨(R u48 Z2253 48),Z7445,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3322⟩,⟨⟨(R Z749 u11 11),Z4888,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),Z6740,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z7595,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3525⟩⟩,⟨⟨⟨Z184,Z3855,Z184,Z184⟩,⟨(R Z1093 u117 117),Z5531,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1942,Z6968,Z1942,Z1942⟩,Z2946⟩,⟨⟨Z346,Z4178,Z346,Z346⟩,⟨Z1307,Z6052,Z1307,Z1307⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),(R Z7125 u89 89),(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,Z3124⟩,⟨⟨(R Z591 u10 10),(R Z4538 u120 120),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1520 32),Z6417,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z7491,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4923,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z6797,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R Z7641 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3877,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1134 118),Z5701,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1972,Z6993,Z1972,Z1972⟩,(R Z2998 u114 114)⟩,⟨⟨Z378,Z4266,Z378,Z378⟩,⟨(R u75 Z1396 75),(R Z6125 u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z7171,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,Z3158⟩,⟨⟨(R u9 Z631 9),Z4674,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1559 96),(R Z6501 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,(R Z7519 u89 89),Z2336,Z2336⟩,Z3436⟩,⟨⟨(R Z934 u114 114),Z5060,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6828,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7688 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3756,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1015 u52 52),Z5217,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1851,Z6886,Z1851,Z1851⟩,⟨(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z7768,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120)⟩⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,⟨(R u119 Z1190 119),Z5852,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2019 119),Z7080,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3050 u115 115)⟩,⟨⟨(R u74 Z500 74),Z4394,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1451 96),Z6314,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2229 105),Z7425,(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z697 u10 10),Z4743,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z6719,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z7575,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3498⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨Z1036,Z5305,Z1036,Z1036⟩,⟨(R (R Z1896 u5 5) u33 33),Z6945,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2895 49)⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,⟨(R u96 Z1235 96),Z5980,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z7104,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3107⟩,⟨⟨(R u75 Z548 75),Z4466,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1490,Z6367,Z1490,Z1490⟩,⟨(R u48 Z2260 48),Z7453,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3333⟩,⟨⟨Z764,Z4904,Z764,Z764⟩,⟨(R u96 Z1646 96),Z6779,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z7603,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3559⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,⟨Z1100,Z5597,Z1100,Z1100⟩,⟨Z1954,Z6973,Z1954,Z1954⟩,Z2965⟩,⟨⟨Z350,Z4202,Z350,Z350⟩,⟨(R Z1330 u10 10),Z6064,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2153,Z7129,Z2153,Z2153⟩,Z3131⟩,⟨⟨(R u75 Z599 75),Z4582,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1531 32),(R Z6451 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z7499,Z2315,Z2315⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6806,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z7649,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3633⟩⟩,⟨⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u118 Z1141 118),Z5745,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1984,Z7006,Z1984,Z1984⟩,Z3009⟩,⟨⟨Z385,Z4282,Z385,Z385⟩,⟨Z1413,Z6157,Z1413,Z1413⟩,⟨(R u74 Z2181 74),Z7401,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3182 u54 54)⟩,⟨⟨Z647,Z4690,Z647,Z647⟩,⟨(R u32 Z1573 32),Z6540,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,Z7523,Z2341,Z2341⟩,Z3452⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5071,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R Z6836 u89 89),Z1798,Z1798⟩,⟨(R u112 Z2487 112),(R Z7696 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30723 ok30723)
