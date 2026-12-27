import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056895) (lf 57349) (lf 57349)) (node (lf 15944730714125) (lf 7600761203478323494936) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 693629114908885000) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 909809593067388950) (lf 14564384921) (lf 14564384921))) (node (node (lf 92919001325703) (lf 3195173) (lf 92919001325703) (lf 92919001325703)) (node (lf 1324087980348203014) (lf 8855401035659521736776) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8486466157489772093634) (lf 6051225687487578062860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 778273) (lf 882795691481907236) (lf 778273) (lf 778273))) (node (node (lf 96216999387271) (lf 3342675) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906218149) (lf 1125988427461771284) (lf 15906218149) (lf 15906218149)) (node (lf 59929625468997) (lf 8707538820807587446798) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 111058593857586) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777031044749778950) (lf 927848735823216664) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 34638307680295) (lf 909835981346619425) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 693635711978651668) (lf 7583965201) (lf 7583965201)) (node (lf 1007735) (lf 129750291808338) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 1409392645) (lf 1409392645)) (node (lf 8117414157133615939724) (lf 8043492068447412797464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516129) (lf 1071931485487251464) (lf 516129) (lf 516129)) (node (lf 104576584825608357357895706) (lf 909809596020375574) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7379454317793767399558) (lf 3359023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26940786647049) (lf 88519813808136) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 1044912086343630860) (lf 57730333745161) (lf 57730333745161)) (node (lf 9445732885817342951584) (lf 909817292601770020) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82208726765350394861289480) (lf 3539297) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702695) (lf 1071945232335880218) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629901) (lf 882783596854001678) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 137447141720114) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026205551489900690) (lf 5829855753602429288464) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639543) (lf 127554154201170) (lf 8120639543) (lf 8120639543)) (node (lf 1522266157846528083) (lf 891794094777843732) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 8121147447))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 6641539521041959993372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 1062924286098554888) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 747682206042079258) (lf 6241869853) (lf 6241869853))) (node (node (lf 80999653353768227677749252) (lf 3506497) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289445) (lf 141296640081932) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 8781559983183671934988) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876133) (lf 8560172046994641551398) (lf 1876133) (lf 1876133))) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (node (lf 7583703081) (lf 891803996489564198) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 891790797048430606) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 1062957272118689860) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 101715094446217) (lf 6198817656675055681552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 5239505895649074839560) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 909808494092828692) (lf 1761367) (lf 1761367)) (lf 69827377979483))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 1315079681179164676) (lf 7379454321087469649950) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8412670170696942895236) (lf 639588118403596300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087639) (lf 891797394118197274) (lf 6376087639) (lf 6376087639))) (node (node (lf 918828892453707908) (lf 3457353) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344124076) (lf 1125977980355747854) (lf 128655344124076) (lf 128655344124076)) (node (lf 1486237360156401674) (lf 7305577264003856629774) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1621361843598065704) (lf 1044942872669356082) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (node (lf 1378133375436881971) (lf 17247649842) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 1125977980356444174) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 1044946171204354122) (lf 1974385) (lf 1974385))) (node (node (lf 10404369013426501148682) (lf 7379535378184181071888) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 6124985639985762959368) (lf 8389107765) (lf 8389107765)) (node (lf 122060287959190) (lf 693636811490279446) (lf 122060287959190) (lf 122060287959190)) (lf 14020102025498287898684)))) (node (node (node (node (lf 1106053) (lf 2105599) (lf 1106053) (lf 1106053)) (node (lf 85835946946058649289785356) (lf 9150287705672744402968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325103) (lf 7231862342004387381256) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1071939182068645910) (lf 16711885001) (lf 16711885001))) (node (node (lf 110510650499205) (lf 3326245) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005338427527) (lf 725157614459142152) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466157489704943750) (lf 738667308058443788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 663585) (lf 1044925280483164196) (lf 663585) (lf 663585))) (node (node (lf 113811198713999) (lf 3424599) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390243469) (lf 909815645481811990) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 693632411296284686) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925323) (lf 130849266352178) (lf 1925323) (lf 1925323))) (node (node (lf 100615582834835) (lf 878288799225069596) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 108860308865094) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448465) (lf 738671706104954900) (lf 14027448465) (lf 14027448465)) (node (lf 1007667) (lf 137447141720146) (lf 1007667) (lf 1007667)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 34636696870927) (lf 9371657641756916432920) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 882780299258789896) (lf 1056825) (lf 1056825)) (node (lf 122610245001371) (lf 82471291600918) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 5033271307) (lf 3309875) (lf 5033271307) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 725162012774154252) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 1125976880844259340) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 90167872995364) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015053) (lf 3309929) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226791) (lf 882795691481792545) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1044913185855258638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 891820486278299716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 6862873421732043227152) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 130849266352161) (lf 8120639513) (lf 8120639513)) (node (lf 46734814781461) (lf 1062930883168059412) (lf 46734814781461) (lf 46734814781461)) (lf 8523800631))) (node (node (node (lf 2617319431) (lf 3440913) (lf 2617319431) (lf 2617319431)) (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 8707908112678497615880) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 891797393312727066) (lf 8389369933) (lf 8389369933))) (node (node (lf 95117487743109) (lf 3195205) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160329) (lf 1071945231396356108) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 1062926485121810444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 909818392113397798) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702673) (lf 91268122820646) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 8560199055398266290190) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058031) (lf 8560199086184591867974) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7969822190145161576596) (lf 7526983229984559317008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845873339) (lf 630578720125583368) (lf 16845873339) (lf 16845873339)) (node (lf 65426781003847) (lf 1044916484390404116) (lf 65426781003847) (lf 65426781003847)) (lf 140204713140443))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 7600959365160463040542) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 639588120819515404) (lf 47834057990151) (lf 47834057990151)) (node (lf 6376054815) (lf 1044919782925287450) (lf 6376054815) (lf 6376054815))) (node (node (lf 43431850270731) (lf 3244363) (lf 43431850270731) (lf 43431850270731)) (node (lf 1417261) (lf 1157515274120101908) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 8707529813608332689422) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835670185) (lf 1126007667169984562) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 7919255585) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 7231799298206673846292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 1126010965704982602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102814874558611) (lf 8043681215233716191248) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 8559955857719852957704) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 738672805616582678) (lf 5973401685) (lf 5973401685)) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 85837127663781805736230924) (lf 6346391613663047041048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 7231871349203642138632) (lf 12819292319) (lf 12819292319)) (node (lf 51133398212635) (lf 7453367393773962166294) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 92919001391241) (lf 3260711) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981128999046) (lf 725164211529007112) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 738667312621846540) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 1125990074983792676) (lf 1827025) (lf 1827025))) (node (node (lf 927828394321764486) (lf 3473755) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739076749) (lf 738678859909857306) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 693632415859687438) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1071984262045827122) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 963877533110681628) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 111056177938465) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948553) (lf 8781388850795878055956) (lf 16174948553) (lf 16174948553)) (node (lf 16711852213) (lf 1126027458379694184) (lf 16711852213) (lf 16711852213)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 86441664369572614550798350) (lf 7379535382582227583000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 882780301674709000) (lf 1564857) (lf 1564857)) (node (lf 999920078253801626) (lf 6125057707475405668378) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 9814001127880497659915) (lf 3391803) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 92919941079177) (lf 747686058225090572) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 7453376395475658784780) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 891803990382493734) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040583343) (lf 90165456699425) (lf 16040583343) (lf 16040583343)) (node (lf 44535523139655) (lf 1125977980355887118) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 9224281871739832057924) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210760) (lf 7895891089861657165840) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 8658010194) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 7305793440084505690132) (lf 14564368581) (lf 14564368581)) (lf 13872528070710259286072))) (node (node (node (lf 4764852231) (lf 3178773) (lf 4764852231) (lf 4764852231)) (node (lf 1319071) (lf 7379508363183486566428) (lf 1319071) (lf 1319071)) (node (lf 1459208065542299652) (lf 1125974681821560840) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853197) (lf 1062934181702942746) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118005452542083208) (lf 675618011645919246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 8781695091172493295628) (lf 1663051) (lf 1663051)) (node (lf 1071984270166769830) (lf 91267384623142) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10182981046451145187332) (lf 3375481) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16174686381) (lf 107760797122610) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 1062927584633438222) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 1044943972181098566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044376608779) (lf 9150296708473952649232) (lf 17044376608779) (lf 17044376608779)) (node (lf 138001528610971) (lf 7231763262812585050120) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426780905495) (lf 1125981278891032596) (lf 65426780905495) (lf 65426780905495)) (lf 1144052860663447738))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026919682362613892) (lf 7600878305864728363048) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762355195910) (lf 7453151215494289850380) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17114587355) (lf 1125984577425915930) (lf 17114587355) (lf 17114587355))) (node (node (lf 43432789794827) (lf 3490125) (lf 43432789794827) (lf 43432789794827)) (node (lf 59927477723149) (lf 882794047583322132) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053962173398212802) (lf 5682272792713718054926) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9150634525732254580904) (lf 1062958370958917682) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622741) (lf 137449758998578) (lf 12416622741) (lf 12416622741)) (node (lf 8781650092016033906830) (lf 8559964871516177481748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 1062960570653573194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120407194820755) (lf 5829873772398985314328) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058221) (lf 6051207670890045292552) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 738672807764066326) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 7379409281792660979736) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 909801896485994504) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 891795195094941718) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 891801246032773128) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 882782497342373900) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 882795694837497892) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 61027123585063) (lf 891801247240732698) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323589) (lf 738668409717555214) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639371844329504812) (lf 129750291808306) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118209782145171) (lf 963886881576763476) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168982) (lf 111061479899210) (lf 104465954168982) (lf 104465954168982)) (node (lf 50033618231379) (lf 747678907507195924) (lf 50033618231379) (lf 50033618231379)) (lf 138555109834932))) (node (node (node (lf 13221601413) (lf 3178765) (lf 13221601413) (lf 13221601413)) (node (lf 122608365592731) (lf 9371846792941266337816) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548465) (lf 8560199052099731406856) (lf 1548465) (lf 1548465)) (node (lf 1126021967331803290) (lf 8560027925209495666714) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 42332338626571) (lf 3350935) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716168335497) (lf 909815644810723340) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 8781541968785162420236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 1071947978161668134) (lf 1941733) (lf 1941733))) (node (node (lf 7674638256168252850312) (lf 3211631) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288703017) (lf 1071946878649925665) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534087) (lf 8707745986390446866446) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438094895) (lf 107760059039812) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119307280507029) (lf 9297843639466133225488) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416524441) (lf 137447611514962) (lf 12416524441) (lf 12416524441)) (node (lf 121510330671253) (lf 7453376399873705295892) (lf 121510330671253) (lf 121510330671253)) (lf 16711884985))) (node (node (node (lf 79187223900077411688054791) (lf 3211543) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 639588116256112652) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 7453367395972985421850) (lf 14832803997) (lf 14832803997))) (node (node (lf 774704907479523460) (lf 3260743) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15772016813) (lf 882783596853862414) (lf 15772016813) (lf 15772016813)) (node (lf 50033081278475) (lf 5682263785514463297550) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500509225) (lf 1071947978699030566) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439284441139) (lf 111059332055090) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 1044913186795225102) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1126008766681727046) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738740763) (lf 7379481334988652527632) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 639585921796259848) (lf 4094124085) (lf 4094124085)) (node (lf 119311441649815) (lf 9224443974938138624020) (lf 119311441649815) (lf 119311441649815)) (lf 2072701))) (node (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546759) (lf 8855392010868080934952) (lf 30239321546759) (lf 30239321546759)) (node (lf 113812943986823) (lf 666609718583787532) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 747687701452734500) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3195219) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686285) (lf 81369363652628) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710789) (lf 7305586271203111387150) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 111056177938482) (lf 16846266603) (lf 16846266603))) (node (node (lf 30238650343447) (lf 878288798419763216) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148056213) (lf 1044942872669356065) (lf 12148056213) (lf 12148056213)) (node (lf 5436448841) (lf 9224047658170929299476) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014896) (lf 1071984262045827154) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 981886983952629915) (lf 6641530511643681980440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091053) (lf 675614716399370248) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 8560036930209727168534) (lf 8120901657) (lf 8120901657)) (lf 1153061709118554302))))) (node (node (node (node (node (lf 90117) (lf 1056893) (lf 90117) (lf 90117)) (node (lf 51129237069845) (lf 7895909108658213191704) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 8707556831907562078216) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 82468875419670) (lf 14564368585) (lf 14564368585))) (node (node (lf 110511187370119) (lf 3227941) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 88519813898248) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 693631311784656908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 891802890870865956) (lf 761937) (lf 761937))) (node (node (lf 113809185431687) (lf 3391829) (lf 113809185431687) (lf 113809185431687)) (node (lf 12684992653) (lf 725164212468531222) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 675618017350172686) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 1126010965704917042) (lf 1958123) (lf 1958123))) (node (node (lf 10256777044238889312262) (lf 963877532842246168) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 30239992635415) (lf 909835987185123398) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 693635714394570772) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 1126029657402867794) (lf 974931) (lf 974931)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 8117414157133615890572) (lf 8855148807692109463576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 499769) (lf 74774709944328) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 1044917583902031894) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 7379454317793767399556) (lf 3457327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 1125988426656464904) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877768) (lf 1062926485121548300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 1044925280483426340) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702671) (lf 90163309215777) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132676) (lf 891790796242960398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7453376426261984362564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 6198790635077291409424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 127552006717522) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 909808493555761172) (lf 1744981) (lf 1744981)) (lf 69827109511255))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 8191210140627843104910) (lf 7379409283991684235292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 1071931485487513608) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 8781397861293667696666) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 1044923633632083980) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 909804098462236684) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 882796794349125670) (lf 15369543845) (lf 15369543845))) (node (node (lf 84672462880915) (lf 3375473) (lf 84672462880915) (lf 84672462880915)) (node (lf 7583703057) (lf 909818394999078950) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330887) (lf 8707754993589701623822) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192090799) (lf 9224444001326417690692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119307280490633) (lf 6346391609265000529936) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751533025091634) (lf 6051162634893771505672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 48934106587207) (lf 8560199058696801173524) (lf 48934106587207) (lf 48934106587207)) (lf 69827377979451))) (node (node (node (lf 10134610055) (lf 3408153) (lf 10134610055) (lf 10134610055)) (node (lf 1315079681447600132) (lf 7379481342685233922078) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8412670172895966150788) (lf 8559928838321111941132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087631) (lf 909811792627712026) (lf 6376087631) (lf 6376087631))) (node (node (lf 1171471) (lf 3490121) (lf 1171471) (lf 1171471)) (node (lf 15704899756) (lf 725162013311025172) (lf 15704899756) (lf 15704899756)) (node (lf 1486237360290619402) (lf 7453151216593801478158) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 136905372803303) (lf 1062957271447273522) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 127550328553505) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 5682272796012252938260) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 1062960569982271562) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421711769747) (lf 9297996761853464100880) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 666607514997129224) (lf 4094009373) (lf 4094009373)) (node (lf 118761685827734) (lf 8559982887014198624278) (lf 118761685827734) (lf 118761685827734)) (lf 16980599021)))) (node (node (node (node (lf 1204357) (lf 2105597) (lf 1204357) (lf 1204357)) (node (lf 85837127537679366701088780) (lf 9297861658262689251352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325087) (lf 738665111182671880) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 82471291338774) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001325701) (lf 3162407) (lf 92919001325701) (lf 92919001325701)) (node (lf 819750800968704134) (lf 725160912994074632) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1062939679261081636) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96217938911367) (lf 3490135) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577765) (lf 88520753037334) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 7231817309306648477710) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7919517746) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 900827138327379996) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1044943972181000225) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 7453223277486374420500) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 8781713156148537688168) (lf 679987) (lf 679987)))) (node (node (node (lf 4630814725) (lf 3358983) (lf 4630814725) (lf 4630814725)) (node (lf 52228882915343) (lf 7379454317788934766616) (lf 52228882915343) (lf 52228882915343)) (node (lf 401441) (lf 8560172030501967134728) (lf 401441) (lf 401441)) (node (lf 138003676356763) (lf 1125982378402660374) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 1812062219) (lf 3326259) (lf 1812062219) (lf 1812062219)) (node (lf 89464347826477860678565896) (lf 725164211797442572) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 882782498282045452) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 1125990074984054820) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 11745419407) (lf 891802896977936420) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 1062927584633176078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 909834882371895364) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 130850541650002) (lf 12416639157) (lf 12416639157)) (node (lf 48933972254741) (lf 1071938082557018132) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575))) (node (node (node (lf 4764803079) (lf 3457297) (lf 4764803079) (lf 4764803079)) (node (lf 270365) (lf 9150296715071022415900) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 1062924286769856520) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 909811792090644506) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3227973) (lf 112709673787525) (lf 112709673787525)) (node (lf 6789194545579406164104) (lf 88520082243596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 1071933684510769164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1044926379995054118) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 1125991177113255974) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967755) (lf 909805197973864462) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 8707773038774536716358) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7969822190145161576584) (lf 7822131135164449013776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 630578722541502472) (lf 138001394393243) (lf 138001394393243)) (node (lf 47834326425623) (lf 1062930883168321556) (lf 47834326425623) (lf 47834326425623)) (lf 139105067032763))) (node (node (node (lf 13355901063) (lf 3244315) (lf 13355901063) (lf 13355901063)) (node (lf 810742502202318980) (lf 8043681222930297585694) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1468220762757857351) (lf 9224011624975863758860) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1062934181703204890) (lf 8523603999) (lf 8523603999))) (node (node (lf 17043571204103) (lf 3260747) (lf 17043571204103) (lf 17043571204103)) (node (lf 33538124849165) (lf 747686058761961492) (lf 33538124849165) (lf 33538124849165)) (node (lf 981897982156300482) (lf 8781316789903305113614) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9150666052579048063176) (lf 909835981346619442) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661720085) (lf 10805493810) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781587041621250719886) (lf 7305586274501646270484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 8781695125257353756746) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603027) (lf 9298059812248247402512) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 666607519560531976) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 7231862349700968775702) (lf 5973401673) (lf 5973401673)) (lf 2089087)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 86322065875085) (lf 6420178589958019465240) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325175) (lf 747672310437429256) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905947) (lf 882787995840184342) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 110511187435657) (lf 3309863) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981531652230) (lf 738678858701897736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 747674507313201164) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 882795692421578788) (lf 1826977) (lf 1826977))) (node (node (lf 927837190414786694) (lf 3490139) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8707709976289488437388) (lf 747686059164614682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629963) (lf 9224065669270903930894) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 127551268519986) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 1135014318951071772) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 111061479604298) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027399313) (lf 738671710668357652) (lf 14027399313) (lf 14027399313)) (node (lf 16980287669) (lf 1126030756914577518) (lf 16980287669) (lf 16980287669)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 86441664369572614550765582) (lf 7822320290746845429784) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 891787498513547272) (lf 1564849) (lf 1564849)) (node (lf 1126021967399051418) (lf 738675004639838234) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 128104447402149) (lf 88520081686540) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 891789697536802828) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 909818389160411174) (lf 1908965) (lf 1908965))) (node (node (lf 114908697043081) (lf 3309933) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040452239) (lf 90170758676516) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806795) (lf 7453367389375915655182) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 1044942872669470788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252200188107194376) (lf 8043465042451602014224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 17247944786) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 882786896328556564) (lf 119311307415701) (lf 119311307415701)) (lf 13872528070709319761976))) (node (node (node (lf 2617434119) (lf 3277077) (lf 2617434119) (lf 2617434119)) (node (lf 1319069) (lf 7379517370382741323804) (lf 1319069) (lf 1319069)) (node (lf 1459212463588810756) (lf 5460875833932270125068) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853149) (lf 1071941381091901466) (lf 14832853149) (lf 14832853149))) (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118009301034123400) (lf 738668406630522894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033081294923) (lf 8781713105571002810380) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 1125991174495682598) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645284720644) (lf 3408249) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879653521) (lf 108862456250418) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967695) (lf 1071934784022396942) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 1062958370959016006) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437673631771) (lf 9297870661063897497616) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856923) (lf 7305550239107557474312) (lf 16845856923) (lf 16845856923)) (node (lf 103367511432038939215151126) (lf 1044916485330108436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144052860663316666))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682631049348) (lf 8855256902879259574312) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762757849094) (lf 666609716167868428) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 14967070879) (lf 1044919783864991770) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863536651) (lf 3539277) (lf 43433863536651) (lf 43433863536651)) (node (lf 11068532865974057410596) (lf 891794094777704468) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1679437) (lf 6124994650483552600078) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1071965570347876402) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7822230220957885309060) (lf 3473791) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 891820483057057825) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 8707538824106122330132) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1071967769908330570) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120409073901723) (lf 6198808653873847435288) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 675614714251886600) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 738672810179985430) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1409359877) (lf 3260675) (lf 1409359877) (lf 1409359877)) (node (lf 6936696433977169445004) (lf 7526983234382605828120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9371806279240076607646) (lf 74772294025224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694811) (lf 8560181045397803286550) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 7379382255801213173892) (lf 3440941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 909815644542287880) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 891789696731332620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777873) (lf 891802891676336164) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 909815645750247450) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 747675606824828942) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 1126029657402867762) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782210711) (lf 1135023667417153620) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352037526) (lf 1126010965704917025) (lf 101167352037526) (lf 101167352037526)) (node (lf 5839167571) (lf 8560036929110215540756) (lf 5839167571) (lf 5839167571)) (lf 136354744402100))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 122606218043535) (lf 7822347312344609701912) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 909801899438981128) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 738675009203240986) (lf 6241869909) (lf 6241869909))) (node (node (lf 42333143932939) (lf 3408193) (lf 42333143932939) (lf 42333143932939)) (node (lf 128105521160359) (lf 76971317141516) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 891789699952721932) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 91267384360998) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638256168252833928) (lf 3244399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 1125990077601628196) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 8781532962685419290638) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253582) (lf 1126007667170099268) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 101715094462601) (lf 9371630615761105649680) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622825) (lf 1071986461069115425) (lf 16711622825) (lf 16711622825)) (node (lf 14832803989) (lf 891794095583313940) (lf 14832803989) (lf 14832803989)) (lf 1153058409375531192))) (node (node (node (lf 9597689991) (lf 3277079) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 8855392004271011168284) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 7231763265011608305676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 882790194863439898) (lf 16980353229) (lf 16980353229))) (node (node (lf 918820095555379332) (lf 3293511) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15772115117) (lf 78070828769294) (lf 15772115117) (lf 15772115117)) (node (lf 1486237360290627659) (lf 6051198666989325418510) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 891820483057057842) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 5503336481) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491851) (lf 9224416950041839468558) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 1044943973120802886) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404224882845128286218) (lf 7379508356586416799760) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 9224011622776840503304) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 1125981278891327508) (lf 122609976533143) (lf 122609976533143)) (lf 68727732019293))) (node (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1324087980348211239) (lf 7379508373079091216430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007083520135) (lf 5682272791614206427148) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587343) (lf 7231871364596804927524) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370651179753903570950) (lf 3227987) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15906250925) (lf 88520618819604) (lf 15906250925) (lf 15906250925)) (node (lf 42336231399437) (lf 7453160223793056235534) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1044946171204288562) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 878287699444989976) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 1062957271447273505) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7583965261) (lf 6051225691885624573972) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 127551268520018) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 981886983818403986) (lf 6862891440528599253016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091037) (lf 675614718815289352) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 747680009434742806) (lf 14564384981) (lf 14564384981)) (lf 1153061709118423230))))) (node (node (node (node (node (lf 90119) (lf 1056889) (lf 90119) (lf 90119)) (node (lf 33537051025421) (lf 8043483061248158040088) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 693629117324804104) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 1044917583901769750) (lf 16711885013) (lf 16711885013))) (node (node (lf 84122371432581) (lf 3260709) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875314855) (lf 88520619204628) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 7453178237092054122508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 761889) (lf 909817289648783396) (lf 761889) (lf 761889))) (node (node (lf 96217938927759) (lf 3424597) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906349229) (lf 738678859641421846) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947084) (lf 6051225688587089690638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 127550328815666) (lf 16846250187) (lf 16846250187))) (node (node (lf 10256777044239291965446) (lf 981891931351760920) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633258023) (lf 108857154650145) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 9224065672569438814228) (lf 14027448521) (lf 14027448521)) (node (lf 974899) (lf 130849803452498) (lf 974899) (lf 974899)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 9150296712871999160344) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 1125974681821003784) (lf 499745) (lf 499745)) (node (lf 138003542139035) (lf 1062931982679949334) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 1006739467) (lf 3506479) (lf 1006739467) (lf 1006739467)) (node (lf 57727112224777) (lf 725157614727577612) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 1071933684510507020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925349) (lf 1062939679261343780) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429036952849055752) (lf 3211625) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16040468655) (lf 90170758414372) (lf 16040468655) (lf 16040468655)) (node (lf 8117504253868195217548) (lf 909805195020877838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 891820483862380612) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551489900678) (lf 6346364587667236257808) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825541145) (lf 129749620506657) (lf 3825541145) (lf 3825541145)) (node (lf 48933972369477) (lf 81369363791892) (lf 48933972369477) (lf 48933972369477)) (lf 66528440148023))) (node (node (node (lf 1006706695) (lf 3293455) (lf 1006706695) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 7526983236581629083676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 74774710206472) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 747682208457998362) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 1062926485121409036) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 9224281840953506480140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 891803991187963942) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 91264968343585) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 891790799464349710) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 1126007667170394180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428007049) (lf 6641539514444890226704) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104751533025091610) (lf 630578717978099720) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106488855) (lf 8707773011286746021908) (lf 48934106488855) (lf 48934106488855)) (lf 68727731871803))) (node (node (node (lf 11208351879) (lf 3424537) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 7379508364282998194206) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8707502790911056789516) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 8560199061995336056858) (lf 6376054863) (lf 6376054863))) (node (node (lf 17043571204107) (lf 3162443) (lf 17043571204107) (lf 17043571204107)) (node (lf 15704998060) (lf 725164212334313492) (lf 15704998060) (lf 15704998060)) (node (lf 120410416455883) (lf 666610815679496206) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1071964470836232242) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 127554154201138) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491791) (lf 6051207677487115059220) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856913457) (lf 1071967769371230282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 9371783738148436525072) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107757) (lf 7231790284410349322248) (lf 8389107757) (lf 8389107757)) (node (lf 122060220711062) (lf 8707556839604143472662) (lf 122060220711062) (lf 122060220711062)) (lf 16980599005)))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 1597573) (lf 1597573)) (node (lf 85837127663781805736280084) (lf 9371648634557661675544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 738665113598590984) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1125982378402398230) (lf 16711884953) (lf 16711884953))) (node (node (lf 110511187370117) (lf 3211559) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981531660455) (lf 666607520298729480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 7453223273088327909388) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 1071946878650040356) (lf 1827037) (lf 1827037))) (node (node (lf 113811198828687) (lf 3359067) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915460010125) (lf 1125988427595989014) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 7453178238191565750286) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 137447141425202) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301511) (lf 927848736091652124) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 1062958370958917665) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 738671708252438548) (lf 16174948557) (lf 16174948557)) (node (lf 1666398940255895602) (lf 1062977063327989864) (lf 1666398940255895602) (lf 1666398940255895602)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 9463472261) (lf 9463472261)) (node (lf 34636696838159) (lf 7527028270378879615000) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 8707745983091911983112) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407790235) (lf 1044917584841736214) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 5033287691) (lf 3359031) (lf 5033287691) (lf 5033287691)) (node (lf 97318121824421) (lf 738678858970333196) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 8707745985290935238668) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 1062939679932645412) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015049) (lf 3178861) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040452263) (lf 909817289648668705) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 1071934784022134798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 8560199085085080240196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301641) (lf 7526956208386795044880) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639145) (lf 7919517729) (lf 12416639145) (lf 12416639145)) (node (lf 51132995510293) (lf 81371779710996) (lf 51132995510293) (lf 51132995510293)) (lf 13798732086666477617206))) (node (node (node (lf 1543626759) (lf 3490065) (lf 1543626759) (lf 1543626759)) (node (lf 270361) (lf 7379454319987958022172) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 1071931486024613896) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 84667898675226) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293082253) (lf 3260741) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123428) (lf 1125988426924900364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 76973733462028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1062940778772971558) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3211639) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 107756703334433) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 9224281842053018107918) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 8781560015069509140550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7969822190145161560200) (lf 7895918111459421437968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325083) (lf 5534662808028219293704) (lf 12819325083) (lf 12819325083)) (node (lf 65426781003799) (lf 1071938082557280276) (lf 65426781003799) (lf 65426781003799)) (lf 140204578660539))) (node (node (node (lf 13356032135) (lf 3277083) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682631073957) (lf 8855392005370522796062) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027664488512367419398) (lf 666609714020384780) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967070935) (lf 1071941381092163610) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603766799) (lf 3293515) (lf 25840603766799) (lf 25840603766799)) (node (lf 59927477723173) (lf 1157516373631746068) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576194228418) (lf 666610818095415310) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9150666052579048063144) (lf 108857154650162) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7822230220957885309074) (lf 3359103) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 8658010162) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125297806) (lf 7453160227091591118868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 1044946172144058442) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073885339) (lf 9371846788543219826704) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 9224038644374604775432) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 7305649325995941199894) (lf 8120901719) (lf 8120901719)) (lf 69827243729007)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (node (lf 121506572230805) (lf 6641539518842936737816) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819226783) (lf 882780298319118344) (lf 12819226783) (lf 12819226783)) (node (lf 52232909840411) (lf 8707745990788493377558) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 110512261177481) (lf 3326247) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 747686057956655112) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 747674509460684812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810649) (lf 8560172045895129923620) (lf 1810649) (lf 1810649))) (node (node (lf 927837191354318991) (lf 3318163) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1433647) (lf 88521021210650) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 738668407570071566) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 1126027458379579442) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615985488019) (lf 1135017070347386952) (lf 100615985488019) (lf 100615985488019)) (node (lf 855785096552431766) (lf 111059332120650) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948497) (lf 747678905359712276) (lf 16174948497) (lf 16174948497)) (lf 138555109966036))) (node (node (node (lf 10000375941) (lf 3358987) (lf 10000375941) (lf 10000375941)) (node (lf 87421577519247) (lf 8043681219631762702360) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564833) (lf 891787500929466376) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 7453223280784909303834) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 15944059559947) (lf 3506491) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318121824393) (lf 891789696731193356) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 8560181039900245147660) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 91264968441894) (lf 15638241477) (lf 15638241477))) (node (node (lf 6493974569610265067656) (lf 3342701) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 131403384938639) (lf 1044925280483049505) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 882783597793673230) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574767) (lf 1062957271447388228) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122774184073) (lf 8855121781696298680336) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 137447141425185) (lf 12416622745) (lf 12416622745)) (node (lf 14564368533) (lf 8707745989688981749780) (lf 14564368533) (lf 14564368533)) (lf 16712016089))) (node (node (node (lf 4764917767) (lf 3293461) (lf 4764917767) (lf 4764917767)) (node (lf 1319065) (lf 7896026204447548293148) (lf 1319065) (lf 1319065)) (node (lf 1459212463857246212) (lf 5534662810227242549260) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832804045) (lf 84670314594330) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3211591) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560118009301034107016) (lf 738678859104550926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 43435877294091) (lf 1062926485793112076) (lf 43435877294091) (lf 43435877294091)) (node (lf 66528037642281) (lf 1044926380934758438) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645553156100) (lf 3424633) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16174686377) (lf 111055640870945) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 78073245089806) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017742) (lf 1071965570347974726) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50029859676187) (lf 7379454313390888255504) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 639585919380340744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103367511405016791359471638) (lf 1062930883839623188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1135045110511911098))) (node (node (node (lf 40133852274697) (lf 3473693) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 9371765736944066543656) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8559955859918876213260) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 1062934182374506522) (lf 14967038159) (lf 14967038159))) (node (node (lf 25840603750407) (lf 3490127) (lf 25840603750407) (lf 25840603750407)) (node (lf 11068532865974057410572) (lf 891794098737430548) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388921925) (lf 675618012786769934) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052578913616040) (lf 108859570569266) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 12685058213) (lf 107757643005985) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 8781325800401094754324) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856689) (lf 1126010965705277514) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 837756402579759250) (lf 6346382606463792283672) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091061) (lf 7231799291609604079624) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 747680004871340054) (lf 5973385241) (lf 5973385241)) (lf 140204578824383)))) (node (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (node (lf 8117288054694580748428) (lf 7600770210677578252312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516157) (lf 1044909887320375304) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 909809593604456470) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 7379454313395251101828) (lf 3457325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 88519813513224) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 909804095509250060) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 891802894092255268) (lf 1777825) (lf 1777825))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 61027123585039) (lf 88521021472794) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793800333) (lf 747675608972312590) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 130849803452466) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6715326495144419672198) (lf 1135024766928781398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465886920854) (lf 1126010968322555978) (lf 104465886920854) (lf 104465886920854)) (node (lf 6107603027) (lf 747678909923115028) (lf 6107603027) (lf 6107603027)) (lf 138553767657652))) (node (node (node (lf 13221666949) (lf 3293453) (lf 13221666949) (lf 13221666949)) (node (lf 7010483411371519295630) (lf 6198817663272125448220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 9224281838754483224584) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 747682203894595610) (lf 6241869901) (lf 6241869901))) (node (node (lf 42334217674763) (lf 3440961) (lf 42334217674763) (lf 42334217674763)) (node (lf 128104447402121) (lf 88520081948684) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 909804096046317580) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 1125991174495420454) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 91270270042150) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 882783600209592334) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 8781695121958818873412) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 119307280507017) (lf 5829873768000938803216) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622809) (lf 1126029657402867745) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 8707754996888236507156) (lf 14295802005) (lf 14295802005)) (lf 2056315))) (node (node (node (lf 10134560903) (lf 3293463) (lf 10134560903) (lf 10134560903)) (node (lf 1315079681447624741) (lf 8855401011470265925660) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7822338331541218279556) (lf 7305550241306580729868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832738461) (lf 882790197279359002) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15772115119) (lf 88520216166414) (lf 15772115119) (lf 15772115119)) (node (lf 12175256455500821782538) (lf 666610813532012558) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1621361844068098088) (lf 909834881834975282) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 10805198898) (lf 3959857203) (lf 3959857203)) (node (lf 122609439694991) (lf 1062927585304739854) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 8781713137456840015942) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10404368998033204142090) (lf 7379517363785671557136) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074925) (lf 5534689829625983565832) (lf 4094074925) (lf 4094074925)) (node (lf 122060287959238) (lf 6125012669280108625942) (lf 122060287959238) (lf 122060287959238)) (lf 14020102025499227553884))) (node (node (node (lf 84122371432583) (lf 3440927) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324083581899038726) (lf 8855355989767643299894) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 127008023109831) (lf 675616913275142156) (lf 127008023109831) (lf 127008023109831)) (node (lf 14966972575) (lf 7453232293481722200100) (lf 14966972575) (lf 14966972575))) (node (node (lf 81605370723237347941498886) (lf 3277139) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12684992677) (lf 1044916484390002708) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 675618014934253582) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941739) (lf 1062960569982206002) (lf 1941739) (lf 1941739))) (node (node (lf 47832447049751) (lf 878288798956634136) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1071964470836232225) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 6125012668180596998164) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 1126027458379579474) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952621714) (lf 7379400274593406222360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 693629112761401352) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 882787994900512790) (lf 14564384969) (lf 14564384969)) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 141837671120900) (lf 1056881) (lf 141837671120900) (lf 141837671120900)) (node (lf 51129237069837) (lf 8855139800492854706200) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325111) (lf 738665109035188232) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 1062931982679687190) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454789) (lf 3309861) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875364007) (lf 725156514947497992) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 693631313932140556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 729121) (lf 90165456814116) (lf 729121) (lf 729121))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906218125) (lf 88520752775190) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 6125012664882062114830) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056427) (lf 129749620506674) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 1135014318682636312) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258007) (lf 108862456348742) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 6125057704176870785044) (lf 16174948559) (lf 16174948559)) (node (lf 1007699) (lf 1126030756914511954) (lf 1007699) (lf 1007699)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 17044242358287) (lf 9297870665461944008728) (lf 17044242358287) (lf 17044242358287)) (node (lf 466977) (lf 7453367386077380771848) (lf 466977) (lf 466977)) (node (lf 138003676356811) (lf 1071939182068908054) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 1812045835) (lf 3277107) (lf 1812045835) (lf 1812045835)) (node (lf 89462576903014139050622984) (lf 725160913262510092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455614661) (lf 76973733199884) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 1071946878650302500) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 90168610930724) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 78070828908558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 8707755023276515573828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551422750854) (lf 6641512492847125954576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639529) (lf 129751030005842) (lf 8120639529) (lf 8120639529)) (node (lf 51132995625029) (lf 1044916484390141972) (lf 51132995625029) (lf 51132995625029)) (lf 8523800663))) (node (node (node (lf 1543577607) (lf 3375377) (lf 1543577607) (lf 1543577607)) (node (lf 1318945) (lf 7822131141761518780444) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1125974681821265928) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 882790193923768346) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447385737) (lf 1071933684510367756) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 1044912086343893004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 909818389697478694) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702697) (lf 91270270304294) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 909805195557945358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 909835981883523142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6789122479188201341064) (lf 7379409277394614468624) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107355) (lf 7231754255613330292744) (lf 12685107355) (lf 12685107355)) (node (lf 52232641470535) (lf 909808496508747796) (lf 52232641470535) (lf 52232641470535)) (lf 69827243499579))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 8855247890182446678046) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 8781289767206029213708) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 8781559990880253329434) (lf 8523604055) (lf 8523604055))) (node (node (lf 25839664226315) (lf 3195211) (lf 25839664226315) (lf 25839664226315)) (node (lf 15704998062) (lf 738678859507204116) (lf 15704998062) (lf 15704998062)) (node (lf 129207314800843) (lf 8559955861018387841038) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 107760058925106) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525670533) (lf 3441021) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661834789) (lf 130852689133618) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 675621311321653268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 111058593923146) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120407194837147) (lf 7822320286348798918672) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107741) (lf 666607517144612872) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 693636813906198550) (lf 1777753) (lf 1777753)) (lf 16980598973)))) (node (node (node (node (lf 1204359) (lf 2105585) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 6198817661073102192664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 747672308289945608) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 7305793441184017317910) (lf 1794139) (lf 1794139))) (node (node (lf 110512261111941) (lf 3227943) (lf 110512261111941) (lf 110512261111941)) (node (lf 1035923583082487942) (lf 725162012505718792) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964805) (lf 738667310205927436) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827033) (lf 90167872733220) (lf 1827033) (lf 1827033))) (node (node (lf 783713206245908614) (lf 3440987) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304812884133) (lf 738675003700289562) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 693632413443768334) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1062977062656868402) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 1126008766681628705) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432081) (lf 8560027921910960783380) (lf 14027432081) (lf 14027432081)) (node (lf 16980582581) (lf 1071984262582747240) (lf 16980582581) (lf 16980582581)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572614550798358) (lf 7379508360984463310872) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 8781532959386884407304) (lf 1564861) (lf 1564861)) (node (lf 1126021967399051466) (lf 1071939182606008342) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 5033385995) (lf 3359035) (lf 5033385995) (lf 5033385995)) (node (lf 101716168335525) (lf 1157515273583230988) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 882782500697964556) (lf 128107132035271) (lf 128107132035271)) (node (lf 128658297356482) (lf 882796790993535014) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 114908697059465) (lf 3195245) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819226767) (lf 909817295487451172) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 78073244827662) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 8707773037675025088580) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107210772) (lf 7600743184681767469072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 10805493842) (lf 12416639129) (lf 12416639129)) (node (lf 12544200349672429731860) (lf 1125981278890770452) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2039929))) (node (node (node (lf 2617368583) (lf 3522833) (lf 2617368583) (lf 2617368583)) (node (lf 270353) (lf 7379481341585722294300) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 9224443968341068857352) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 1044919782925025306) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479126669) (lf 3293509) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560081976655523119240) (lf 725160913396727822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 1125976880844521484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1071947978161930278) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836931263069331460) (lf 3252619) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879686289) (lf 107762944606258) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 1044913185855520782) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 909835984299442246) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269787) (lf 8043492064049366286352) (lf 1269787) (lf 1269787)) (node (lf 16845889723) (lf 639585917232857096) (lf 16845889723) (lf 16845889723)) (node (lf 52232641372183) (lf 81371779973140) (lf 52232641372183) (lf 52232641372183)) (lf 1144052860663447770))) (node (node (node (lf 1122313) (lf 3293467) (lf 1122313) (lf 1122313)) (node (lf 1026915284316102788) (lf 7379508369780556333096) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468216364308684806) (lf 7305577262904345001996) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 14967070927) (lf 84670314856474) (lf 14967070927) (lf 14967070927))) (node (node (lf 25840603750411) (lf 3342667) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403915789) (lf 882786895388745748) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173263995074) (lf 9224038647673139658766) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8855486620552901755048) (lf 1044943972181000242) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622757) (lf 17247944754) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125265038) (lf 675621313469136916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 8781713139655863271498) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008776339) (lf 9372080975723843518480) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091067) (lf 5682272789415183171592) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 7453223278585886048278) (lf 5973401625) (lf 5973401625)) (lf 69826975227967)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 6862900447727854010392) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 891787497708077064) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 882787998256103446) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 88519813251080) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 747674511876603916) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 8707745998485074772004) (lf 1810641) (lf 1810641))) (node (node (lf 927837191354310790) (lf 3375457) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026184060943) (lf 882794047985975322) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 7453223274187839537166) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 1071986461069115442) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118208171532435) (lf 1135020368882270286) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465954168998) (lf 1062960569982205985) (lf 104465954168998) (lf 104465954168998)) (node (lf 8855378520966094717072) (lf 7453232284685629177876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 138555109966004))) (node (node (node (lf 11074117765) (lf 3522827) (lf 11074117765) (lf 11074117765)) (node (lf 122606218076303) (lf 9298059816646293913624) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548473) (lf 909801897023062024) (lf 1548473) (lf 1548473)) (node (lf 1126020867820175514) (lf 738675006787321882) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 24740152582155) (lf 3522875) (lf 24740152582155) (lf 24740152582155)) (node (lf 128104984289447) (lf 891789700690919436) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 8707754992490189996044) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1044926379994791974) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850316) (lf 3162479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715618958) (lf 1062939679260966945) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 8560172033800502018062) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 1071964470836346948) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 101715094462613) (lf 9150269686876188377104) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 137449758998610) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 882786898744475668) (lf 14832804037) (lf 14832804037)) (lf 16712016057))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 1319057) (lf 7822320292945868685340) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 5682236762817187397644) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 1125984577425653786) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550791341) (lf 88520215904270) (lf 12550791341) (lf 12550791341)) (node (lf 50032947060747) (lf 1071933685047869452) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129453998121) (lf 1062940779444273190) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686353) (lf 111061479538738) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717255) (lf 1125977980356149262) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017710) (lf 108859570667590) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 50029725442059) (lf 7527028265980833103888) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548349) (lf 8559928836122088685576) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 1071938083094380564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144052309766652090))) (node (node (node (lf 40134926016521) (lf 3490077) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 8855337967672552390696) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 8707529812508821061644) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587351) (lf 1125984577426210842) (lf 17114587351) (lf 17114587351))) (node (node (lf 43432789794823) (lf 3162451) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879686309) (lf 909815645347594260) (lf 11879686309) (lf 11879686309)) (node (lf 51132458688581) (lf 7231799294908138962958) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 1126008766681628722) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140551) (lf 878285499884830736) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058197) (lf 107762944720964) (lf 12685058197) (lf 12685058197)) (node (lf 7583965263) (lf 675621315885056020) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 1062977062656868434) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981871590655615122) (lf 6420169582758764707864) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12684992669) (lf 7305586267904576503816) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 747680007018823702) (lf 5973286937) (lf 5973286937)) (lf 140204578693311)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 8117414157133615939732) (lf 7822131139562495524888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516153) (lf 1062924286098292744) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 8560199059796312801302) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 7379454317793297612932) (lf 3506477) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 1071945231127920648) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 76971317280780) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 909817290185850916) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567662002190) (lf 1062938033081122842) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886822541) (lf 747675611388231694) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1126030756914511922) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7895918115861830975622) (lf 5756068777307456864272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 127550328815649) (lf 3825655833) (lf 3825655833)) (node (lf 6107619411) (lf 882786895388885012) (lf 6107619411) (lf 6107619411)) (lf 8523817079))) (node (node (node (lf 13221798021) (lf 3326221) (lf 13221798021) (lf 13221798021)) (node (lf 8191075032088930599054) (lf 6420178592157042720796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515681) (lf 1044909887320637448) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 7453232287984164061210) (lf 8389369947) (lf 8389369947))) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121808009) (lf 76974471659532) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 8560199054298754662412) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 882796791933206566) (lf 1876165) (lf 1876165))) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 882796790993436705) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330891) (lf 7453376396575170412558) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648379043718479918) (lf 1044942873609175108) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 119309428007063) (lf 7379400270195359711248) (lf 119309428007063) (lf 119309428007063)) (node (lf 9150418326558640242840) (lf 1126030756914511905) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 990910679573102740) (lf 891794097999233044) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523849851))) (node (node (node (lf 11208302727) (lf 3326231) (lf 11208302727) (lf 11208302727)) (node (lf 1315075283132653572) (lf 8855419025868775440412) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412634141899923931268) (lf 7453124193896525578252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353181) (lf 9224254827052323602458) (lf 16980353181) (lf 16980353181))) (node (node (lf 918828892453732493) (lf 3424585) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12483674284) (lf 78073983287310) (lf 12483674284) (lf 12483674284)) (node (lf 1486230763086635018) (lf 7231790287708884205582) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1621357445551554600) (lf 107757643006002) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 8657715250) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 9224443971639603740686) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 1126008766682021958) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426366930954) (lf 7896026197850478526480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074909) (lf 6051198663690790535176) (lf 4094074909) (lf 4094074909)) (node (lf 999917878962077846) (lf 693636809342795798) (lf 999917878962077846) (lf 999917878962077846)) (lf 14020102025499227422780))) (node (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (node (lf 1324087979945549830) (lf 8855392028460266979400) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 127007486173319) (lf 675616915422625804) (lf 127007486173319) (lf 127007486173319)) (node (lf 17114587295) (lf 747687703600218148) (lf 17114587295) (lf 17114587295))) (node (node (lf 81605370723245044522893318) (lf 3293523) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611185293) (lf 1044923634168954900) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 8559964868217642598414) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 1071967769371164722) (lf 16846282987) (lf 16846282987))) (node (node (lf 10256632915856673923078) (lf 918841536568459288) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 31339772698647) (lf 107762945015876) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 693635709831168020) (lf 5436416017) (lf 5436416017)) (node (lf 9445818463007429755056) (lf 1071986461069115474) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 7231817306008113594376) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 891795194289471510) (lf 16711885015) (lf 16711885015)) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p36064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235a49dc94f1275441e7cb88c8a20b02bc30e84e281830804060510385022076003881d11254406011825ea1db015c87650ff91ae1fb487ec94f12761d0287dc5cb00aa43ca87cc14121ef08d40fe50f580aa1744879c47311ab001c46a895f102543c60318235022d43be47387411273257c49c50ed9fde0a02875c6ab0d4600e422f4fc789221142421c227009a03fc051c0071f8e210a050c0a3001202820b3c16707ee088a874c34f026d439e39f84df21cb23b449f50e38ce21ffa870c6770bb9072e04081ca899716541ab81388993132434d84caa1bf0fec3f450dd805a00bc10e50db8b16194435050d984aa064412250d78b2604da111c2530445435643c8860a12319fc20c87fe82e700cc35a909082db05cc005816ca18f064c1d790c6a1a71aec22f50d18d76118a867c68d0d2214a2866c5fd0cea161435050cb887a10c436786cb066d4326031810ea0cf00ec8334ff5800e3fd40ed50c78c02072244ac89504fd431619582e690e721cc22950c3806a0052860c51101b5427e0a48647213d213648f884ca17f0d0c2c0812282cb05640b24fff8d823ffa85ec447006612b422f50bb92d621de48f8876a1731c2435750b7895a027285ac061002942ce256809aa1630f9c32687df21021ec2857c07f0029118636184609133252444c509f849a427a432c95710c942b601a90ab827e005245ec8bd085941ae835842ca15309340d9812510ca255c42448ad92de22b2853c3a90f6206cc433c95b123e219a852c0650029428e1f3821090971ae43934827904e212a43cc96f10f121a64348904a14300f42315049807a412284fc1b30e5e08424a6c95f12994276158908ca13700bc00a5099836a04f40d1416582ca005284bc6c10f2d42564398454a12741dc2285091897e117a847c45520ef41dc130484f86560a3a414c829109d42363608270928f1144439d07704bd218e35c87968e5f21cc4b288628e57209c4a346f58e5e1a9439546f38dea1a8c37948e192922382845c037002942260a08014a10f114c842c8c711a5420e1a185810ed51f861f087e0a103254c4b1c96512c541fe1b18796a0fb234483dc88904c541e67fc827ea0ef221c467c915119d21a64ab89668ebb20a4434475b8eba1aa43ad5075815a137a839c6cb091141c6003807b105a20427f6c88b105b25744164895912a3fb4238506f80d61222836c8090cf61a82835c825117912262238488a097412c10841e983d200524b6c68b0fe225b448b506184a6194c830506984a60fb4203844292ab103c4aa50678d6e09c2832cc6d20c71e2c63950618cde1a82827c4450b0a19bc82d904f0d42139430184628eff203c2c8877ea0bf115c32a8524a0bb203c3bf505b8c9e19442314ae995d22b9c2215059827e05a282bc7630e7d41563c58d80a0a71e2c6bf504f8b0a413c3505051888a1182827c4a90ad111e6223847900294136414892092ab0a0c1ca4825904a2552825c68b10e6259448c50498d66118a823c7010d5d4116129865d01ae0882481c965120523c648f88f092db25bc4b6504389ca18c242cc95f10b1410630487baa07f101c204901f80da407a435c94f10d540f618180d8a0771a5426750398d6a118281bc6cf0d5d40d637c872ca0671c1c557c3cf05cd2ab65578aad088540c638386aea05f1b24357502d8d621aba815c3f1069a110a0e3c255038d08f6128823ca053180c2c58457099d409e37c86ae95db14f42374aeb95d62bb422150258ce618c2811c36d055e09c2810c6ff2025407e3678292a03b1afc357501b84aa182c0e5501984aa072a80bc53d1e492106420895f11cd40567cb88e6a0271b2c35748bb87ce22ea808c88f201f253c421500d88921c2427848af92de22ba805c6ff0d5d20664218819111e09f2240c447090122ee401864d085a084445d900992ca21ca803c803100e1c5a802c68b121a25bc48b500385fe0362800c6c10d5d241e4b78906925b25744964fff86f209ca448c89110b724f442d4fe99fd211ba46dc91511b53f267e484e2902f205c0034ffd84fa3fee1308ff990fe222a7fbc0211fb73f6c0038ff59f8e21aa7f9c22503c1207e003881d903e20727f8cfb508dd208e41188949fdf22542398fed904623727f5c95f10813fa646d891511253f9e01980149fcb23544af88f891d3253c4744fe38056098a444c82311113f8622480390a22118a7efc8c711ed2ece100802101892d865d98b609f4b0ba45b7c0071f4a098a5b0cb6f16c121464ae885096df1e0c5b74fdd814e3f6e10081de9fb3017400a48ff922a23fa47ec93d11f93f5e02b827e9fab04f400a4fd3809e0c6c1404bb38f0a1e2c5d94fd1892211ba7e7c03900293f36100802102a921fe4ae887e9073257441c48a7927a229a7e5c4e11f93001c4748fc7929e205a7e2c12700b6044a7e1c02b04bd3f067d8845091db24544764fbf89f213827dec0af09c522360338014902b2054446827a9f7714ec7dcc4e31f6f11cc7dacf9911cd3ece27084551f632394463c95d118d3ebe01484549f5b014c1c5827e9f57018c00a4fa984c23e9e0038fa590fe25744084fa3804e02bc17784fd1f4308040624f9f80b600527cec4f908a93e6e40a888d05013e664af88d49f2f257c4464f958a7611ca3b4c057050115f62e085a0868315f41a086d70ed1) (ReplayFast.packedGroup 6 0x37f28bec5cd22f9471e2c38484a2a301248a851c585660a3a89fc49f227d470e47484e0a3830ecc16951bf86ae044a8dec02922c63eba8ddc2c523730dbc84651b78d6e0b1c25a86eea36b122c2e08486a3671ebc3ca51b18d8e12128d7c06d00ce34728d6c02d002945be25f916ea35700b409b51a9902e4644474904a8a9f153c8b951a79f4e097a4b2c02d013d0e7629e896487370e74218839a92cb259423751a5805236228d1c315050107660ec80fea3431f643f587cea33f14d441b519da2c61152825c48b2095466e245845ea3331afc22f519790fe44e28cac12901b1464e1b8879aa31f1b248c75191a2c611428c7c2bb07220a428c6c0470036206a8c5c58d0ef546262c3877aa30f1bfc80e51858ec61b7a8c1c01d185d4606019809ca2ff12fc811517d8716014c0c2517b907e23428bcc489090e14bc2458fc109bd45de1c58053050145d601984ad20a145ce2538484a2e31b1c2558484a2730a6c89c516f8066408a8b4c6c722d143a600e90e8a2db14bc1128116a2d7015c23851698956121a8b3c4450d6a1aba8b2c02f013d3ec67d884dea2c7231c00351618fb21c528afc29504dd45761be915b852a0a427dbc0510a7a3edc26f509da13a0ac41ba828f0522103c22151598356006c023818310b6206a8abc1b501314556022881ea2a71f6438d5151803620828a7c235219145361d68398a28b0f2c8a2514b86de0abc84651498d8640aa8a3c58f027145161e88442a28718340b7437386e609ca4a9c9532283258c3ef451d8a3a118a89fc4f9003e114289ec11b018537ae02a847097e32fc400f8dea9bdb17242e68deca097412c2424faf89f216a47d7513b854a44e600e825ea26f0df414951118b8214bc24450e9808e207a871c335051d437e24590dd8a5e121285bc7e50fa942c6022811b0032205c41d80c2a14f0c54147501d888a4072851c36305d209ca800c6ff088e1b2c800509f8d86118a848c6c3007e118a4a7c06b088e253a825c52f09bd40ae01f827292df05047d5496589be122c279845e92bf204c7cc8470929301444a4495d827e084c0fd494b888e252a4abc4ad00c2026a4aac4fd09bd253e01b9088929701ac84449498a7a11ca49ec72b118124c62de86bf20bd2496125904a9247200c8584805900a429a490c3ad12a9247e02a9110923b17d484f48099012424245dc24b1175072e1dc81ca922b00cc85b47e1900a1f82489c24b214523161d9902a8f6720143d9420f8496083a106c24b0419082612582088417092c1054211849608423f8c8010fe11fce40087f28243093c09047b1900a1ec2092c24f0249048e12781228ed7201c3b541b3849a06ca0d7c24d035d06c612681b08fbf200c3ef47dd90061f72408c8c5102122de46288b69217247c48948f5923e242a471c91f11e922e648f88e2904322e441048ab917222aa42fc8b910bd215e45c8856907f22e441f4833917220ca437c91510dd217648a885c90ab245442a483d922a20f2418c9151061228e4a488a2913b252444e478d92ae1e32484c957121124164ab890491bf255c46f48b192ca22c2058c96f016101664b78058921b25bc486486d927a21b2429c93d10a5246e4a789309077253c41d491992be2492417c95f105d245e4ae89228f1b252c3c6468b92421a2a460c91d0d1522fe48d868a906f24643454835922e1a2a216c8c1085920ae45f842c816320d40584811906e02c202cc82b00b1001e40880069043208400348139026001a7e7c4451f9d08be124822e846309241184233849208ca86cc67921b1435e12990dc82cf034c0b350419012438a406c80d2081202e40590dea1a7095c87450d184ae435a860c0392181118601f8460a18f111486950bf888a43427ffc03b1ffd428612790bea107201c841509d8062427282fc445214141262229048a0b7111482d50398b16417a801c0372005408e2229038901f00ec811413b84ae04ea09ac257026904e612b8138843f094c10f445f888a117a09bc257026d0876129821c8437094c10d422184a60882276c44909d90916128824484830944120477d901e1df23bdc80f0ef51de640787788eef203c3bb445d888a1172231c44508c50d06403834088b7111422d4487888e121a241c44709051216223848489d3112427444f1889213c20e6c2550399072612a81c889d7112427544ef889213ba3ffc8090ffd1eee40687ba847f094411f424384a2090a3fec8090ff91fee40487fa8ff320243fc47e990161fa2265c257099505ce2228172a1330954863504587ee4112826c05d2131225e4ab8896918710b4345904d118544d621688c5118544ce365856300ce1222898c12701b944be093810ea25b15c48968f210f163e22896c7870f123c2a2b8c7830f0a1e04786456b8ae21a442b5512b81aa0052421c0ab108522864b788a0a2533e64440489580ae2252893c03d002944961b18798a2470cac0328116a243112427881f3022d3ee60288fb8a23f1bf418382e4a23b3ed4271481b9036001a88dc32b00ca0a4a12ec29d04b944661e982e6a10f421c23751178056114a85cc4492171445635986ae908b2454422511380a202ac87951118ba211ca7f3c05f1fcd443e14f827ea21b00ac22a510b80663f62064c0c90625442616b87269fd3015c7f48768a1ff43fc23950fda1fa)) (q (ReplayFast.packedGroup 6 0x4c4e17383eb05c54c46190835105c54c3e19682e2a4230af4908530d8e061b343af530b8bfa436a984c54109c54c1e1e987d6a60b1c1c1969118a60714943945301860a4bfe1e482e4a5fb232c4749074a5f71c0c2b652f9860e447c06f80dd07da07b401a821ea5ef143425486a0a5eb1c24979c6cf00da0b9c978c28f25df0b8c20392ed875a4b8a975c2e725c60b8a974c41103364b9e33c82449083138c42080fea5cb1c2417252e3869a0fac22152e185661b2437852df851e0a2c35492dd880e0b9a96dc2ad05ee0a3c35482e2a5b30f3422152d780ca02ea91ec25704aa017c01882b10131177e12b825101770cac08740b984a2094c05c8ad7015a02ac5ab8b1501760b5c2ef4b538f0e2dc205dc0ad16ae1c240558b15223202ea05cc25704a2094c05c810f25ae003c8018ab3014e2c540fa83d3017502e612b825104a60b5c16c80b902224b6c00784f303ea48f458a9003014e2aca05cc2d704ae094412980b9247a400c55980a701522c545ab85df83f218b405dcb710f0e2d7205cc32b167a0b5c18a80050d3a1a4c21f825704a2094c21a825509e64b745ab855916a64b6455980a7017602e458a899f137a07d45ae8141160e0e542ef85cb02f2295296cc2e904ae094c17f80db164a00b496c52dd84ae094412980a9015e2acc58a80db001607d296dc25704a2094c08884ed00122d5c06d80a915654b5e174825704a2045429792d6a47b0ba4592800504ae094491e852f224604540888b3d062a016c96cca97232f0a6c13e9197111548f61748b25000a095c12a92d7062a0cac16b8b3d247a22047cc8f9704fa492414a829b16ca2a5c050848b096a11bc5a9523d967a0ba412b825104a61a7c34c8255247a2d4c03381110ab22d5c05480af15662c5418381f50016036c89c852321662a5a91ecb3d000a095c12a923d052a0a7414d8b65152e028424584bf08de2d3c46988c724d94b5e5928005087e095c1288441021e4324033805b00ca2c1c5a98a9705962cf40bec29b02f6220489c417b84a209547cc8f9708e6472c0bd817d141d4b561e981f4a5a7161c3a7834b0ef94b4624886df08de4b3e46d8928a59b1b3c24252cb8d521a8c39692c98e4e4b1e2c6877c90bf0614239885f11b94b1602e9088a587102c33981f3048103261a780c88f4b3e5c7cc805722d61e9413f4873805621ca90cc38324314b06093802d2262036c95fc3f7043d4af609d92bb86920b8a95cc70509dd4ade2ff87baa56b17ec2f052b38dfe1b1488a52b1831e0722957c67708261fea956c70905ce0b8c1f5834f0625481e2879206a5570fe439187e8a55317f430581a2a54f18340e452a5805e00b411152a3806a05a2397c72f035d069635b826c8343068400781a4a543070c25e809aa53f0cb4911529d85c61024172529b81c2036c1a78138a3af01347f5885901fe44440c2502d8df240b25b0cb6123ad42765b0909ca28b2d848a250db96c2436a866cb612199413e5b0904ea0c32d8483048c596c22312834cb6120d11a865b086a088872d842215299805a018c0de9280a52f172423552958efa1ddc1a5929385f60b8a948c05108dd4a3e307928d8a5e13c2945c4f3251314bc27652878ab2183c8065077a0ee114a8afc6df22be1c62942c55909e125b6335840512d9249e49d8926a507216c0bf5281824e026a93fc70707a60b9293ec82710e9083e1f3864d041e21dc4b587dea4f700fc137527990a2055293bc5d10716225293ac8cf08a549ce3839118922b018408c8914a26300b4898527191da221a937c2e90e3149b60158450a4d701b41485269806a3f56353806b1fa9499e14e827ea4cb00d4109813f02e1498e48d8718a4c301a4147525f908a03fa92ec05f0029496e0559190a4b3144427652578a7a01447f89074a4ab01b4243525385fe00dc1375141a28220da927c05f249d494601e845ea49f00c4158809ea48f00c4923524da1ba136a925c0611229492614e827ca48f0ac413749478056251a922cff904f9490e411892aa4830f4c88f523f8dee1aba91ec00304bd48ee03091aca4730ba412f52378dfa1aba91ac22701fd48ce83e8450a4630b5c3e8522f853a472a916c31b009e09f2915c0ab103d48a60308486a137018484d52278dfa4882912c87f1f85488e37e830705c5488635c86aea43f065412045778aee48764b18836a4370a5436f513d814a44f2858c0a52161486640e827ea42f0ac490852158df24072909c6fb0a2e13b2908c05f051d483e02591f0a41b1244228920ba10a11ba904c6bd0d5d481e37d84eca40b1d4c3ff520387621eea900c21d04420fcc0b751ff8cb247f61f68220a3f700fc22f51f986961dea8fbc415048547d630185fb090147ce35f85b1095200e482851f191aa11ba8f7c48b0ddd47b61a4813aa26f0c5489b51eb8a76137a8f4c1a9013d479e15991c5052209c41d5840f0731479641f88eea3c70804062883b102d46de35b82c7096a46dc137848506a24622374c6e90f35478636286aea3bf1b748afc2e922bd477602691a8a3b7206c43681dca3b3090408b51d787e20d142214ac18d96121255ecac1157a110a8eac6990d3e094c12b852301b5474e27e84f9193147461a8877aa39f0b1c13851c58d9247128e6c8250f654016802861e873b01441ce51cb80a609fa8e4ce050922) (q (ReplayFast.packedGroup 6 0x191c105887712d61fbc075862e90930b5c27280de8fdf1ef43e58a370f5b0f9c3ef40eb80b2094c515803515f6002c1288ae503ee18b43c38b0080b301643a18a2b006e00d4075433f8fda28ca0a6c82d000d052e003887f04ae094c8c8826309e6048617480de81d7095412989fd087e10ec3f68a33029a0dec51740598e8601645a7878516fd0166004800b145600dc01a802d1472005c128825513b601cc5288149028e114c46488d11f323e5c4a6888904c60f8c53d8a8f033a0df402c814b14de2a1c1408a9480b30024005825504a201cc515802d151e06741be819f006a00dc21f843b00b203ac53240598b8201cc541833f074a095c1288247151204840888847109221342978865085a06c42fc805900ae2a642b18aa1153e1fbc3d6405988d6016253dca2b0012002c01b8035005a28e45288147002e276c039843f04a210ec53d8a95150e052c0bb8a64950f095c1288a8701762a22543c43f04a210ec5434a7b94a200240058a2b006e00d40168a39028e005c0a4845311a2222413183e311923e5c4ed833f00e60e9421f82510876014c0a58a6f14f62a1e0728a6586f6299253dc0531506091c090884d085a0e241404a6f84ae094418a80e7021e2a22528c0170012002c5158037006a00b44ed8073147210fc129843b14de2a5a0a5c25704a62084003919111a221fc279845301be052c174826293b728e421f825104a610ec220825513b6290c52682cb14f60a0c0ce8a5302f20dec1298a5106d22c1a53dc25304a2290c51c843f04ae10ec0878a4f01da2b5c537c37b06d2294251cc43f04ae0944129844104aa2a4c0d58073160a067451c8a43149a0b2c141810f150e293a51cc25504a22a4c0d58b05033a01cc21f82570882051c51c8a6f14ca0b2c141810f14f62a1e0768ad4947310fc21d837a94572acc3c28aca93b705240a390768fdb1a7434c85be8e87002c004843f04ae0944129844104aa00fc0198039007a2a9c5438743137e290c4fe81ab00e62aa4526819d05960a0c8648a2b149d1d0e0198039150e10d4220843f087600fc55687ed052a0a6c3a18ab08fdb00cc01c8a87007a2a9c01f800b001210fc12b82510876110412a87ed0356051c554819d06f6276c5328a6f05960a0c8648a7b145703b455247ed807200f401f93a88e8700e421a8441087e10ec01f8aad007a003400486930d3e095451582a515861b2435a86ef051e4e9c56586af0e862b243bd87ff0df228e43f68acca7532a9c21a8441087e10ec556825506f62acc1b48a2ea74f2a9c21f82570876051c039837b13b528ae553843f08760954515814706f629ba9d2c05f057202841d78290a6c716249b153a3985230fc2488c32a7430ecc1d58290a73f00dc1888272a73b193c3368630a73708d487c8141273307d49cbc65304454e5625a806109094e4e04c809f0b26434a6bdccdb044e35ea9c8c0511fa314f4879474b8a8a3f422f2c44708921d2c2c385668bc7179434785e2a71f111422386910d1e13129c6c4f509ee22fa9c5c3a90f614e2633f8244a70f01740d350eb8a2243aa8e3c6030bf6121a187c6530c650c36187830b08850c26184830d088543362ac84ec88eb111c23a90cd23f61954230477f8efe471c82e50e380ca1b348715385a65a1df42ca809ca7071b24377538189fa13829bfc7010abe13b29bec06907260a4a9bdc85711a14de6337856ea4bf0a4420783ab16c1493e92f893e8a57017c018924f076a0ebc2958270a6ef0bfc172524f813243449275375899e121a991d32326e74dcc2a085451dd54dce77f853d1de54dc620c867f04854dbe7288e530ec6393a9b6c58902754dae0048267051d40ee2c5903b0a590a3617b828c834b0c8416b81a4a69f0b9417382fd05ee0ca422153239a5a348c29d8d24a6431b2415986b7076e0ec49908270851b0bf436482b30d6e0b5c8e2828d0012101c13883ab0885069615986b705c60b9499181a506520eac9a7536585fe4d929b4c58725a60b8c17b830120b94d9e18086bd0e514d9617182e5253a4d029b1c349021204da9b0c2ff060214b29afc68d0a591fee33887cd0ff54d76384935b882e103417352dd8e12103c96e5205882e48129acc03f0d861c2499d827304de0b941f49344a13f1c2484f84ec8eab1d543af834b20b94336866867508c217ec350509f807e1b0c84f84ef23f6180c337864f0b0a1a829abc70909da40349aac48509124c2e336930aa6a71d8c38c535186021af43965341806e0bfc9299333268209ca9a7c3e908854d3618a82e2a69700249a1c2e505c609bc139933b07d24d0a9a0c3e926814d2638182e29f6313ec7d88454a68f0f4c0fd53458e124b94171934388124d061a38442a67f1974111533d91a2215c0aa533b84e60ecc137533980620b0c137483f907e24d299bc031058609c299ac49f08a14cce17f803724a60ecc13952cd80da4b32998c82f00f14cbe08d8078a65b16443be532580620ac4992532b80ca1b3419a8292a6533bbc2498ee0a64f1954350532584de0fc4138532385661b24137932180120a4298fc06d091114ae35182908a4f14ac34b8526906720cc468531d89261142902c67b24094c6e3f587d6a6330ee40ce531780be0ae41455315835601ea142c6a9050a0b8c98992df069e110a978c32b00ca1c0c36692f12189) (ReplayFast.packedGroup 6 0x39612b825101bf019c2ac811081ab2ebc34e869304ae0944129825508ca17740d08b0b0ba2277c05a8a5480e3018434e82570d3e095426280710141016605c805915ba02ac072405980b202e205dcff904bd016612b8253218202cc384869d0d3e2ddc05d80db219a00b42638b8700b22a7205dc25704a643045bb9003166602ec1958b4701ce037c174844904a213cc27280d502223e7c0338a9d170e124c075c29b128d039e12b825104a6002c00780e701b5039658e862d01c9037e12b825104a6036406f800901cf139408840b981722e4c0568adc8173095c128825301da03ac3818333021e0b8c00480db01ce02a40578aab223202e456640e785c6095c128810f00ce016c032800905ce43240739119173a02e63c480b881d703b4349825704a2094c34f81210ace04540888009001e036c5c9825104a602a40578aab01d607d2090c0ed087e095c128843b088210d4033810f0bbe2e4c05480af157a10fc12b825104a61a6422082552006037c06d92f905d20b5c005802d007207d454882cb162e2c4c5888b1f053613e44eb8a2d00ea251a02cc49300b103b612b825101da0444297810f0d261a7c2ef83330ace2e4c057812104ae094c80184f30d261a7c34c82550c1e2c743178b4716660f4c93f911f05d2035426d852311ca42cc43f91391539048605480ef887e10ec2208435157903b6279869304ae094c34c80050006183c004806500b6019c03180ed0c6a03bc38382e505ce0ba418a833302422c6c5a18a9b014e2ae48018b2f0536491412f4121887e095c1298441000a02a40578b0315562c4c5488b191642400c29d82cb1622136c14d817b11cd03be21f825704a2094c220800501ce02a40578b0315562c4c5488b1901b2400c16b82cb1622045414d852f02f6239c26d40e784ae094412980051636029c55c80d920060ba416b81150a5e039a075c3d304ae094c16b80d901d503b6007825304a207d407683d301d602a45ce878916ad03ae56687891565039e21f844105962d0c54d8b8316122cbc07580e681db0194033800f04a609440fa800900b6095c06c82e900c613cc307900301720f4c16b81150a5e03b45c18b2b16822a6489c927109b503b621f8441059603b43c48b4a81db00143c48b0d167605f455140eb853605ec44040e796862a6c89c8b2e81cb2edc3c08bae8177095c1288253021e045400484e501b501ce015923280e310fc22082d500be0b3202cc25704a609543a18a2b006a01644df89ab00e205243f689e680e3095c1288059138e09544d58253137e28ac0168035006e1d0c0058017087e10ec220843515162a145788ae900e61fb403889e70c8e17d405d80e501ce08bc572866b03ea1fec4f640e784ae09444e382551356094c4df8247086a07440e989e10ff627b43358233008a04840a583a505420f7c0d788651179039643d887d201221941088423035d02ee20e841f0e5e0842039c25704a2271c12989bf03ee27a40ea8ae480e3002421f8a2b006a10ec21a8441006e2ba40168a8b002e01643a18af100e20a6c57582a104ae09444e38255135605dc0d68a8504a626fc12387ed13ce191c039814b07be084443b842d045a02ea039c25304ae01644df8743145600d400487ed13ce191c21f843b086a110401b8ae9005a2a2c00b8af100e20a6c5758295054a2bfc364828f04a2271c0e8820b10e221e40398acf066a41044f6866b080a08c2039c00b04a60944515803504ae01644e389bf03a22b940fa802d151610ec21f8037088210d4574801700121d0c5788071054209544d581ad0d3202b41168af711760f4c42687e913d501c612b8251138e09544d5817913ba05dc21d843f088210d457489d502420b2c141810f13b203bc5674059945600b401a80370e86002c0048017087e10ec220843500b22a2c5788ae901d601c403980ed03ae1a0c320864720ee21cc1ef833b01ce048407281d1024649f410440e7951601cc038843b087e110421a8ae915e2094453080e714d5075e004800b145600dc01a802d00b203ac0768a8b00e601c421d843f088210d4574874315e2005c128825307c60cfc0fb8a6b15ca075c09043e38012002c5158037006a00b402c80eb01da2a2c03980710e862bc421d843f088210d4574801704a2094c19f81f70242074457240ed951601cc21f825104a6110412a8a43149a0b2c0768283033a294c0bc8ae281db094c1288a4304ae043c0768a4e867f28ac01a802d00b22a2c075807300e210ec21f8037088210d4574874315e2002c004801704a20cfc53080e78596048412b825101ce0f8c05dc0bb159d0f8e12b825104a602ac05680e915ca2bdc534884903e9039e12b8251021e298c0738ace867f2bc421d843f088210d4574825704a2094c34f8699024203940e88acf15ca082c088810f03ea21d444e833f128e0ba41f1833b01be1394291870b05e90cfe12b825309e60b5c06f412184ae094c003919110fe13cc090825e81d728ac01a874304a609544fe833f0c8e0164075825504a2286412989fd03aa074c5188a350fde095412989fd04a2286407581d5146a073c34986990c6503b60768ace909b095c34c851725f11fbe3e58a37122621dc4b587ee867f095419f40eb8016094c1288a2b006a016457281f503ee09544fe87430d3a1a4c34c85bf1466)))) (q (q (ReplayFast.packedGroup 6 0x90298fc30722614c761998fc4a6333fe492451c3a386232a986c6190b422e1c4804a938a5e2a4c8c852e18ec61244352918525a224a429788cf25c213b2980c5a909224bfe01492f988a64bde8428deaa5eb34d4979c7831a794bc6248887f118e245c7e18a6b0e221b7a439c491053a1a945978b7110e54b7e29792de9bd7172c6f552ed918e29aa970c4f314d54b7e278860f0b414b6e1968292a58b172423952bd843e035c95e52bf843e033c95ec65309dd071e0e381c90c16027295ac5fb0b7d4ac606c80dd0cba087a955c2f905c9148629086a0a54f0a7414d8bd6a543084c0b5529f96321a842a484eca5031a9c91d527d89f246a2938c00900c2473292ac5551631451e06c914701c14916007800b096a027a841c5172106484a80cc3b50c024062129c25304ae03628e6c3f307e2473421c83f307e204e406c523380aa207a841c66f253e420c914c6970add48661f883e925c944a6015829d09220984894916aa41b098c38d91fb9236220a81ed12908dd2cee02a8b3a842f00d410b903c8a470b948fd915b0a4603828fdc2e522b64736070858f01b146de00786a50d4642741968b0905260b9c8ccc40708852c662858b18949b124c526518f885e10e421b839905aa0a428adc3ed043d44f6034839126320a4288cc05f0521441e15c8290a18319cc11f50b7882a0912859c2e901b942761969312a10719bc94f92f920ef16242b750378c32138280fd15b04c1402615e809e9fcb155c278884d09d93f66327865509dd3ede27c84da973b070404f4b87815e20825c1c49122d52dfe01a816e96ef152c28584ec96e30ba49a64b4f88aa42142394b4b80c212d42434b438c3202bc7e54b4180d6121a59dc0af12bd2cbe015805709224924883845296570f0418a82e6964313bc279910c963f0c0c5374b198a2a1a8258bc34901b12c4e98584f09623406480d8b0d8c021202584c2f9064a0b8a1cec0ad07390a1612b8284927b201c49e4b05880e0e62581c0ad27212c06029921890bf015442f496d849225b257fc6c7236d2a1602f909c8a5719545424475856214aa150c6c105410b763618474834b0b740d24af788124d02578c4a725ed2bae979901e94f702b47db4805849a2012534c6c514f510062c18a68871f10041c741d58a1e0752118c13d04611d2e028874a95d3006489e4ae5807a4a82571c02d25892b5e19492de95ab22ec95e4acfa5ea407a566c32125b52b2e016928085c31bf417047ad8c9a1eb24f6c60713d9213e032884e90eb1bec43a42d18d7e00f42de9050859f0b4421e82ce81ab1c0c06a42cb86020b2a564c5f927152b0e1d792b0957b4bc49954ab98cda4ad2559c70726012ac635b92e0955b0cb49864aab80ae09f20e5c25503952aa638484ee94ab1af452a419b8822066a45ec3f711792a9e367931e8bcb19ec2f24aa58d8e4e52551c6bd273d2a8620c9388953f1b3c92a43bd877a4a9a3fdc40d0ff52a6e32d92aa95331c241734a978d8647ea54ac069231d059e32c81669017197c40547a58f4a1b82549c4f309d92a4600f849f08a52a3e00a809b027e0504545c3b903912a262c48136950f13e4014920c950b16fc34d852c8caf0fe432b87e89507111c81b4a7b8eda1bb2537c70725fd29ae248926c94d316148cc4643886610f41ca463988a649b432185048c6f18e4346863694cb17442384a6386363f4c3a08a619276223a52ac037062209ba529c43d08720dea528c6a90d46141c22f858509d925168e68944927b160449e9082949f1bdc91042e186020b82526c04b08e1290e262809a94731b148b349ef8dee1db43628756845b157c116438f82f20e7c1c749e58df6145c27749e393c61f143e089e493c7278c3e389ee946f0b1c1374a358ec629da519c95b0f6528c64a987b2945f1c1c3ea4a2d8e0a1aba515c7070fad0e36456838c921322fc48485d29057209c41549ed82b607224f5c5110072496427790cd209e117a4f4c84900ae237423749e1a38e1a824efc3450625277632890b693b7194c95f49d98fda4dd24ebc24b049e09244de80931485275616782d5075a446a4dfc65707f6058c11149ab83ce25ae32982208337066c4b2c6790481253609b89650271244e38484ec917b035c99f48bb869e04ea43dc0ab104121e62d885b70d4121d628784ee90cb1c0c19982e6909b41cc9858ac09093015c41047ef8a820c6c42047ed890e161424447518002089c0bf4747a1a616242ca875a8e8713bc2c184f08e5f1be43f187d48d0700cc22e4635893e0a9489d86df1232220228ec7470b0e1df226bc4ad2451131e00f931c88c323bc271443f8b4605c221dc5a9210d108e0188f9e883f0cbc1918442883b00e428e43e38a2213aa1d2c4d708a90cfe17483c105c90b2e37e86bd26950a86203827325da4232141c4a920a108c60178fd8845b1c04278420b888a1182104c8531109075e0168f9e83ab481c33784ee83a70cbc0938443035b070404c417d8e0e1f8c35c87d50fa240c420b8751208105ee38483cf26ba1f5a077c00501dd05de17791008297098c090cff90ed103be2398fe50b4103b63168b7081ab1b34196875880e3095c12a802d00e2026a05cc06120e5016602c87830f162daa02cc0590172095c12880ef014a2b7407292d7170e2d745d7843f086a2d1c1cb838501a9) (ReplayFast.packedGroup 6 0x49cc1e987530fad20a635284f10026003c4148b67215a379a5b3cd630c5a35e2414c13d0282360a19cc6b308ca01c45b3882908ca01c43598b670a2e13cc028878b0f063a347448b2716463a2c2a2874b0ec6234c46b92d1118e245c496893b089e1b6c38a871920ae16941d387b107ca0ce418e906a96cf13cc028844b0d4a00ac5b384910f163c442a28c1f0156393c09f814127e1307e41090f311a2166c22a4b67805601449369191119202ac7cc8deb08de15143c580e79ca60504704407182464f5c9f593ef00e21e2c0734923801e2d9a073c6b30d4a13c4073802b0a2e13cc0078c1f24da23244178923163219cc31381110232049c3c38c2526963c52491c92327eb1e0c78c4953853a3f5a491c5e724da23247cc8deb11a2215c465891b12321a94278860f0d6600ac3c187871e3a254c7ef89231e264f9e14e918492a749b4465891b119224642d485a712a63814977c13d1b4d254e3b191850db61c5438c82a30f620f944a949238f0e1e0c2f3859b278e248c9778df5027a36529e3c6b31e254a5e704813d1b55307e007848b0926124460e8b67824e3f145658111278e10543398187048101c69f786b30a2e13cc29784e500e24f9c93688c911963e6449c891b08de012c3c587871842307460f9161184901c635993ef0a5e145c279807124da23244658f991272246c94b846f00ae1e2c3c38f1909ca14bc359800f16ce4fcc75b91611d794fce2ef92ee96cf2d9c9778eb880e315742978511001e1a942458acb00e22c6494c81c30f164fc624891c92716369a977c6a50d460cac88d884f25de43129f7c50b2713157c9c453ed9b5204f470353e7892612449efc78b1839482e90584c6a76705046f450a78b9211c2830c78b1d1d27560e188f3852a0262414c49104331e2c744415d90ca0ccc961811682474f5c35284ed0a5e157c09186b30d7e1ae40948e9302ba30a47998f3710523cd20aec6a509da157c35986bf0d7214bc007800b024e057406d92bd0002055c56580991e663cdc79a848b052a4b3a094c6b90d7e1acc479802b02ba04a20afc28f05260eb416a412980561a94276852f001604a4025849308de234c416887f26ea057c15293de82bf1a9435189d51d9504a635284ed0abe14bc00786a31882310c9d18c3f02be015c9d98c13027a4af40848129051e0a4c1c882d482bf003c351846f25c2235c14a829d12763b54609415d8d4a13b42a6852f09de19bc007800b024e44c49e280db257a0ba40ae81570432057c830813d15960264319848b0c120a543cc825f0f96220417390c51f323e5c18a846f15563b6602a8df691e71acc35c86a509da157c297800f0d4623cc76bcea718163a8c752804b09261d8c23792d111ae0a5414f893b1cfe3b56853905691e713b42af852f001e002c09380db257a055c09e80991d4e3a8c7528df1052a1d8c02a92d08247048c3b24829854a012c24c92ce8ecb1afc31cc78b0af71e0c77341238d724f5c35284ed0abe1acc29784d101663b5476b802b0f161e0c76c8f17183e3c3c9f3804b054a4edc23792d111a615ec3b2882d118e18e403c88f31052048a76cc02b0d4a13b429786a31846012c249846f11a620b443f93751db23adc4eac84f065627541a682e29db30a949784ed78d461e2c6038e8d1d163a24025876325a20a5414f884f1cf13b5635c86b30d4a13b42af854d0a5e13bc337800f0016049c89893c501b64af4174815d02ae08640af906115960264319848b0c120a543cc87cb218a0b9c18a93eb1f8622047cc8f9712324a5c5558ed71daa461476c53eb8f164fa63c18e8ea59f11bc9679184a6eb002c14d913926ea01e29f3c4930922307c3588c1ca783012c9e04d459a461e146a253e58f16348a9f1c49f054a251a9f0c09909160a544a346d78e321b5c7e153df80f24dd489d51fba3f61c6295fc00b09de13b495e858902724a6c21c81eb257d4f763c28d3ca7b71e146ac53d985ca0a441e0837d06c14f2e00581332796055c06d53d7a7a24f526b0c7850f1235829eacd2727a71e146aa53d18f064f3e3c58d2ea57b002c9e280dd01b60fdc95e53cd8f0e1e2c69846838b661a0a9e5c00f001604cc2c2809aa79300ac2d48369211d4e2e2d4938aa78f003c27281f102214f1600584ef03d6036a9e1c4e527551a0e25e8682a75b049c00584ef275a4b028e1c4f923863eba97cc4930b524be2545c127001e002c54553c1892611ba9dfc0af277b18645c3846095172b2c545809ca777172c59d53b99eb21e047ab53ab801e4eaa931d26311954ede248920b14d54ed615292e0a767012c02a8bf8a7633cec3c08f3894c31cfc5309248a75f3df43c08f7aa75b194c06d53ab824e4d043398110a7531e0c7944c359b7e4e9c61a51a18ec646829d3c5a900560a9402381ab093e2a44419807aa73f2dc438c4be5803a009c5f25341801e4d029cac7190dae097a491c763230a1c6438a86db0546096c49181549fbf44347ef85a0a2c31d8c39d87eb22c14e4602a802709320a9498a51618d4a13bc3e784f322c111ce2e5805508e54e2e2e5805516414e2635c86b30d4a1a8c1998b0920ba1d629bac2e9023203729a5c04b054a01e2590c02b21e611cc07788d30c1e231c59051a18d4a13bc27984551192232c49c891b0e76468438a5341824e3f14088932b882a)) (q (ReplayFast.packedGroup 6 0x3a1c2328d8d02864bbc014817527ae048c8db84f31cfe3f1c02b88c91f322464238846f0db61b7c3c286650bda0e9c3d885d311ea256a4a8c6b30d8201c47518ea70d723a943b180b309a2119435281cf027e05046c68df1005225442798129257d254602a84911f8e46444648f9912321d2c53284710db61b7c05885ed074e25443d84b4981561a94a06492380ae41aa29bc62d225912569fc80f30d721b0403884651daa038c8db812309e614dc76f8f351e6e3afc3b18057053a1f6c4918b451b6604f47098d630706224c445888f10ba245c496893b27ce1b743c28789093212544028f3b1852060c9e1846722c12d16013836904c1248e352888111063e5c48d939f24911f6e14e813f028236cc709802706d23fec6b145378d82119476a80e3024613cc8db93f901e61ae435980710d4a29ac4678537168a248c278852f0fb63b649db4b45805623cc8358ecf1d9a4ed460948f380ae012c60947db89e629ac46489190922003c005852f0aba4edc02b804b168e3b3c7668c131632461409381bd11e514de53588cb123623247cc88cf092200ac03880b309a21a940e781411db24edc8c8906b08e214bc0588ecf168a2d247668df70b8a199427887630a6e1c5431688350fb63b4a76cc0571db13b569fc80f30d7201c49eb8ed514854f169e5856ea5c31a9410c8843126a4e7a944c62d22253b5602880710d4a1a8c009800f005612449a5928910464f14856813d1cda39ac7268de10e9615149708d6311ae0a54720893b1da94f160158491251201c49e2940fa7fe39329e2c6a500a201c423292bf09e64edc2a2940f1e114afe27784ed257e4f1431481330add503e352852f0a8a13c431687891f0d50365b78b711085248e272850b0a2a13cc00781272786248c088813d098a19cca068b1f0c65482e249920aa81b049c007800b02864ac494c81bd05d24f82a05cf05241b1e147bd5113a4fe0f4c1748a2f0fb24832079c0f322264f5aa04c04b2321501e31693aea80b01548c8540386d22dba079c6c100e203cca00ce8727171e1475452ef9b1a38dc0149288a4573a1c8f4c7891d5503ce35980710026003c07990ad027a47a49c58a439dbe095e3c28f3881e711943528b7704aa4bbc9fc80f31486367c7238eaf004e095a521c4650d4a2ddc12a87851cba3b0c12b80271b6d095e028922a84ab1a9458486b30d821a8c007800b165e0cb412a82570d3a290c0af40f380a21a94015849126964a24411882128022c5459780f31c79500603893ff8f0a39ba9fcc6b300e24fe478253fd852a4fee08c809ca7f301c49fbc78527df1acc7bd52ef8d6601c40a092ef16ce009c9d793ef27614fc63c48f3aa7df014403886a509224d2c411882127662d745978eb501e741ac92488db01e611ba9d9c789176e38ac5978d631da54e2e02880710d4a00ac248934b2512208c7268b1d1bc2358c5978e40a3d301c40288465001e002c7998e6917423c14711802b01562cbc113928910263b2c245849310b20e0c58093a302fe0a548f4538989224a2602886a5015608648c888dd09e64a24237534b8922237446892f788de4a2c5354b678d4a18b427886a50c5a2d9a977c6b302821ae43608d8d1b6635bc6d28dc915f6372c5978d99251f358c14e92f1111501c635f8070a45f151487940718f061e2c0388ee6a45745f483540e180161454277865301c146de00793f2a2fb01449155137903e41aa889c6a516ee4e22835c29d0d4a221c4498d8384be2dc49244d79862a49ca6b1c383245d2cbe351800f236e0cb4414c293075a0a3a0aec15d09e1184e448917c887714bc30940718d8201c21edc12701310866028887a83670bfc93f407188ca01c435281b309da0f6c2978051005210ec24888290d660862590cf9908e50f6e41483db0f1623666c4813d1bd10f6e41486a5036613b429784ef0c1e119403885cb00a202cc009800f08e6235c46c878b10d6216c47e8d890b4242b471980ab044e2cbc42f818103c2077400f839f07b520a635281b309da20a4359846500e214bc028802b087612442d48b210b92307e3c58f12964f02ac8f84829964e1acc01586a5036613b4297846500e2014422588290156204c7cc846f09221e2c97791c890532c9c009800f183e42b409e8828983f2c9c3c58d67028235fa593c6a5036613b4297938b08ca01c435281b309da14bc0158b27165f172c8894b2782ea1a940d984ef0026003c3c587830f0e2c8c8568e549647050c3168dae8ebb172c3ae48298f16377a3b3d2f724d91d76590928f1fbd184e0078feb10b2307a0d9c1b30d661e2c24883398f063c4a0d9c78b06721acc285851709e6119403880510d4a06cc01485a908a2464484388c9015614bc0798f991bd62c2482e80d504ee184c0a08e4f165e38f2309ce05165e37d213bd3b31c6506ce3c586b309e611940388051036600ac936919111921e0c3c380ab1f3237ac237852f105106ce28b84f308ca01c402880b30026003c7448e8b1b1242b409e8e331bd202ac11385cb1bd6464446988d711b2007c463900f10d6216c2278181030a16942d3839f03661d7413b81dd03c20f6e1ed891c84ef172c11380ab16462c9c02886a50d46183c30984f10d1614bc3b38d6301fe4b4413b8e789ac70144007846d11ae2364807885b183f03fc89b818496cf) (q (ReplayFast.packedGroup 6 0x218605880bf14ae0a8e35f8ede817f44044ea8023017e02c4a0c907b014e0804151805100ae1afc35c838f107a1d7417780c50a063afc8db8d34871f0da4011888704c61e141778d55236e3b32151c201014e0da401186a5103e206c5b788871152248c42982e9168a1e147e6814f05ca0a9415185f5078206c41b08ff510c222b41c7507b817e02c48e4910128320da44ea802301621a94a0d81410d7e1ae472d8e6b26960bbc83d541b817e02c40388de1016a1e24715541993aa008c05f80b10d4a505c0539419027a3b6435f88212696384aa0cc0a701621afc35c8db31b9612449c485032322015c9ca5417a82e04fc09e8de0a82f35bc0a08d80a393014402b8ed90282472276cc05119fa46dc76c510181624404028941580ae1acc6a791b71d9544064ea80b1017e504c0a0940d014e4e8c011800710fe1e2488054138d66388a9fecc7f027a31ca4eac0b100e2275401593fc93ab01c405880bf27f24ff463f8141190e4e2463091b7192a015c4ea89228ebb3b348db8d50817f1d7405f86bf01623b7aa08c67d04814b868db8ffb18cd1f6e6b1829d111621fc5a2435d85de2dba05fc07101621d749fe80230fb648cc3c493a31126358c02a88131fd6221c12c86bf0d723afc79d8f35236e3fec05a82ef1a6a3cdc72d82630ec61514113835d25c203ec05f8ff48fb701c405893fd2746029c05286bf1cb634d43ed91b71d7d4ff635f8caaa7471acc35f8f328ebb01543ae8a5794ae00ac05886a513aa4d2c41093a3014a349c49191b71d694e8e0588071193d1d760158055016201c43c4875d274648cc4ea80a7282250329d1c893110e1d743c4802b00aa02c403886a522024d2c6b18821014e02946be91e30d724e541b4826305de02d47c15101816201c4a08940d014e1acc0158007118e205c41d844b08ca003c00586b91eee140c1779191098e030c880848b27fa4e8aa08c6b3016a3df2a06c6b31cd14fee3598dc88ebb00ac02a80b100e21d744ea93f98d66331a3aec789005602c40388ccf0d6602d4663875d190d4f166d2813f1c994e5667291b71b314b7e49189e69afb343c4918d7ca3c704fc8e4cd0f1afb46dc7204cd999b246dc6be51218a060bbc0624a578162215e3598f048ecb029c8f1475da712248c63091b71929170e36086bf1d0102c605887648ae71afc64c446b9a4246dc75743d985de4e520f5c783195d02ee14e80bb249102d635c86c10d4a49fc1e992730c5a277c1fc87d481631acc3c58071016204f405a8c7d004a04fc6ef8145089638148e493890d821ae446c93ed05de140c4a3829d03d502d63c580b1027e02d2101c7831b5902d605a86b3004a015436086b9040612446f588d311ba231c4108fc7014e140c7284203804a0154007800b1d12393c78782ef014e140c40b881f0ece20ec443848b0926030c12f93fd183902d60388c83016a1acc65040b580e212446f588db016a1b0464440b580e200ac491938901d102c6359878b0d4a02c401282030ae616a43ae849108a6232446588d1119a3e64435885711fa02d4002805100ae012c23583d907ff07ac0a089e687b3167c1008fcd1fba05441ec83a307fd11ae96f846a87ff08043c385c30b3e06c40ee8fdd10c20ffc45783c293cf38f48db8d0883d737d48db8cf4816b1e2c05882030ae616a401280710eba124422586a5210e14bc27884ed09e619448ce81eb0d7214ac296858b0b1e295c05a89e683d707ac10e475da2421ae43ae512180a2015c6bfd1211a5129fe28180a723391d760128f0f1c0a140c0a0919d014e393a2b9c6a51b4e1d7436085728ebb014402b8cdd236e36522e3c0a7104115ce0128d891ace4d2c0a08821014e35fa101c78b040616a497f84910d4a1b0435c80551e1e3a24281875c840705d4012878b0d4a369c2488deb11a61e1c4638fc709e62c8c27740b18f1601c46368ca10922080c35c80b08407014402b80e9992646dc62c40b18b5200a422988c91f322344225807109a21a94843882108e214bc2e185c709e213b429586510a5a15cc2c5858f0b1a279c53f824f01d2201c8508847104e02c446081cf0406087452b52ff8b524bfa890d1b71d6d36d610d83ed195b0fdc1724c7798ee00940108db498ef32b40148c769ff71a94351800f1ff538c643283330abe4482682ce31236e34129e1c503014e4642549ca9313d14ed61a8905c9bf337e48db8cfea757122c9fd539f8a063f1a977c0a7103d4afe052881ea34b12443b35161814a46427fdc32d213a0b8c147834d062501c635f80709daf3fac07d4ed5898e306a5a4d3ab09e1275624886a511b6233c4adc46f25163f1a4a8c5d1070e217a47ac4f111af0c5429788428db71a945a480ab044e14bc40b8b6f09e221ac174860f05ca0f040f045ed8a8a0c6c42145d38056469224ac5d10309085e0d4817e8253085c20f4123922e1b82079c62d09e101c635980f30d82125435c807108ca1a94351800f1d263a1c7518ea51d4e1d8c4a881230ba613bc27681290a5e19bc9e28ed68ba701c409e8df100aa38dc3b18b330d4a003c00584f3074e4f5c8db8e7f0706174c2638c0b024e4f0c278852f0aba4b444ea8b188ba71a9446488cb1f2e246c9cf8768874f01543b186a50e96151411380ab11a6235c496900f0e322dc407f41238d661b040388ea30922) (ReplayFast.packedGroup 6 0x2fc3c4817502863e0c93f82e916de098c05688810eba3e5c6b1495b8f1602fc1c74905a2fa2e52479c0bf0f160e3c2488905027e04f44ad8b3b0d722e9c5d28e6b1c4a02bc4794b3b817e1e2c03886b91ec5241605f878b20f523ce5c38b3b232223442e785c509ee114c9c683a7920a16ba1c7c6b90d663dda090c05511aa37aa05fc121074e02bc27c80bf0f161b0400f8025005600041c7849124ae14e4297853b1a32302c6478fc506663a9a29ccff109bd0e3e0159420817f1b0429c8121074e13e45d180af0e161e2c64094151f8e232c46788e909be47ac2978057017e2e541c788f3192a347498e8ece990313e4057919109221e143c593ee9747014443d8c8c8a7304841d380af09f21e2c3c28c81027a256c8ce8821232223bc248848f091a137c27085390c2216bc48286b3173e2e8c45f4c8182420e9c05784f91902341c24893fa9a0f464402b8d9899030e9c27c91b7190212443598dd29a0b2084646c53d11de41d2640d25719c931c647791ea950f140c27fcfcd26f611521d3c6c100e213fc54386b3074d2a1e015802519190e9e27f812100e22a1c24883a718e232349e1805100ae345c8db8e7c98e31244038878b18e232f46408ec698e301c48db8b95119e45f49cf8c5e874f12440908071074e362c646813d0a06029ca028dee874f124409080710f160e9c638813d197a3b1c70e80a72466248a638cc711b2e320628180a728490e9e3858071236e3fec640813d197a351c7b28e1d0a060e9a4a3c83d110d24463c58f6089ff1acc038878b128e2a1c3c2878b0242244403884ff1d413216483883498eb4e44152882f11022d125cac3690d46003c443847122ba2d1227fc369028a12440e78071172a2e440a1817518ea3b1c02b892310e644a446d88cf0b5616b42378fc70cca13fc4844c7580e246dc63a80511a8d24460388e9f024201c4640813d1c3a256c4888c7580e22e4c8db8b2f1a8e31d47b24c8180e2370263ac87b11ba1d2a543c78b00e23d824a3c02b1d3d24469478ec682431b04090490d81522046012890c85db236c6f5412180e2048417688111c6a13e4640802500e238d405486b31c72124492b919100ae3412487c0a923392046038813f0282204427c878b1b1a5064a10895b005202a4486c491232120463c58e9e85db0484176802b102213e448684911f8e495c4884811805601c46428e650a060bbc2488947053a243c028916085db0504015870b05da204427c8a8709223f1c92b878b11a2256c4448821276e2d14054853b053a4b8464a4a87902237e4054878b27f120461b4802b00e220443c58cbd05de41f49cf48118f162582176c141027e00ac17684f9102212447e3925711921e2c7cb8d6f1ac64e52408c13f1bf202a43598c7485db050409f80711b8235b463886b30a0646946e1412182420bb43c28e3a85db0504090807105da12444088029150e13e47e3925711923e5c3c587891be2256c05f8eab0706468c9394a879d3e4bfc6f74811827e1e2ca0e42ed82421e2ca10412185da0484486800500561a94351800f10220da43c58d0d015a13e45438a6b0a7623444678889124611c45a2826306fa0a54174829105c6341c1998e429a1b01c473148118056343405684f914d61e2c4678923102134360388cd98f16398a408d1e319b111c635288871152098c19f836082430bb409082ed000a1e243c58141027e00ac23880ad09f229ac9db88c911a2233c29d8f971112248c9ca836904c60ba493f93b31f0d11c600287890f16124409f802b016601c45ca8dc117222e4c7b4836924fe49cc174831504c622044438f991f2e233c238846f24923f1c22986650bd23b1c28084ff0d162cbc408874b1ec9048601580710f1644044b080ad027e1e2c9fd83690d6604820a5c2e9062a052a58dcff904c504863c593af1a9e49fc93991b705d20c547658263070604824b0c6b31ec10bb60158071283e2434176805100ae243c27c8a6b12231e2c4678d7c921f34348db8e3e85db507c486802b00e2208400382ed11ba4bc458d829d1c7e46dc5978d0d0e96399a486c78b28190bb627c802b1042001c47788d1126a21fc26f91eb09c23e74936878b0f1214e431d861f091e243c488890d120a1cac4b085af06d22d145b7834105da1f7c38a4e658d663992a0fcdf9028204fc015807109221e2c3c4895b232213e46e08f6906d24e267d2927e9bf305046fc813f00561e2c9fd836916de0ba493f86b3275d37e6028805700aa1acc6fc4ed98d66370a74bc6b90d7e3a5a752c6b31d1123d6113881b1fea21b41e081dd05ce183c47a4495844e12524adc0551db102fe73f91b71a3102c60558c8680e302fc0588071016b1b047434071816202fca1080712832256c01280b528460504a0f9389014e124436086b91a323a948db85031cfe509602b9190a8471b046f840b580e202c405f941912b6009405a495b8d821afc74940b5816202fc02a942100e250644ad8821014e507c05880bf00e21b0405a91e8a8431b043598ea2a83f1b0471b541d8d8236324adc4910d4a2374468895aa837503409f93faa8331b0464754139c0604f46d2517ba2f603128e4ce25028239aa880d4130282503283dc6b91b95218635c86b31e1d02fe05880bf13aa218252bce03028239324eac05100ae3ad4456d1b71a4d))))) (q (q (q (ReplayFast.packedGroup 6 0x122c9f34a6d85c60ffc1748635183127865ab870b08961a94351800f1cfa46dc5758eff1a4a0c543b1804d0156089c7458843102624ac29791d7090a0df4245921b052108460158d7b078604fc5b2878b02ea1a8c00786931d560844029906b103e367475586d30e164dbc58a8e531a124d5c18d852f14c1084600786a31af63aac0ba870b16ca1b4c1e1813f0d2600ac3c586a5042238f459e8eb91a364d5c3b1804d0156089c36d88f50a921554409836303fe1ddc11f89e110b205b453681a90b360602108cd7b07861e2c6c88211001e1a8c7558d9d815610ea108c00f0d463aac3c5821108771e0c697421180561e2c352804d0db623d41ef8787042210ea6c8c13f1b171e0c72a4d7b8f1601c466dc7831de92c8e09380da95cf3ee43138623253d136602984d8915f1e0c6e345018f0633b21e1ce3f16ca05d435286a3001e2c8c72183c31b162b9c3498eab26ae364466d8d7b0a5e0134055850110e3493c82b450195ce0c5418d8aeb1b0d0ff646b8aea878700ac7218e3f16ca1e0c1e1805320d6207c0558dc70d46003c7558cec878738fc72187831b8e1e0c351800f1d5633b43c3878300561e2c352804d01561b6c47a83df042210ec6ce4211809a00ac055881710d6089c27985030a0213bc27682110c1e14bc43881e1108622bc1fe83c28877013401580ab1026089c351800f1d124674245859b08761212721d053164738fc3c581750d4a1a8c00781cf1c763aac3c38daf16460f4c93f84ef0fae22f455081f89c7f01c46dfc7831b7d35fe029829d26323f0a5b2c78b16ca13e4721813f1ff63a940158fbf1c7e2d0c0298d7e9d6f1e0c6e94e438f16390a5b2c78b16ca41f2744c04d24b52d960ba86a50d46003c3598da7027e38fc77d8e8916ca1a4c9ab855900563c442978d2910860c5418d8aeb1d6d41f63c58ffaa06f01c402680531a4646dc7584ffb80e21acc7774ff3827e368219ac3d324fe28bc1749152812b158c19a90e3022602542424ff190da07827e8c00f10ca0ccc2b181ef022d3efe351800f015a47727dcc4f124aa13ba7dac4b3090d3ab62ac8b489b5343342ac80e51b513aae2ac80e526ad3a2e026887a9cfb002c59791d51ff538e61c18fd292cb13c471c84ec8eff1a8c0078b2f0aae11043bf80d48d3b003c2b1886522660ccc08b840b12c90576007855f02b909565978ffb0d3e0952349c6a50d46003c2ab8fe509121a4c34e85e093c31a94351800f13c139963b186349c731394966930b154d38d617790b093c33f644f04da9a6aa13c2590d0cd0ab24b345898aa691b337f409e8d9e8b87015424c81ab053e01ea0d9c1b31e1911a614f827c84ef02bc30c8fbe80e31b0403840bf815e40da038c07104ee02fc35c8e8a80e309dc59085c304ee236401586b91b5216a405f80711dfa381c0a08e51015e1864430849108a6232c46888cd11d2208447e85a108d2138a6d4c0bf0d724fb22e1c5c304ee2c8605f89d58d723c1a2e1c5c304ee236605f86bf0d723b8a2e1c8d90b96170c02a8277005612449808b21277637ac46d80bf13aa04fc96f49d58d7236a246cc277017e21822e1c277017e01c435c8efc854713f45a14277854602fc0388e850b8609dc46c80af1d0e186435f91c31d01170e15180bf1d0e01c415180bf1d0a2754719813f1b121acc74493010b85275605786190d663a2435f8e8109f212442708fb51bd51186057853d04321182491ce01027a368a439ce010282392a151c6bf054511ae49d905687ff049c0078fc5021e0b9c33e840b04810a8e05f846b07fe15ec15144d9853a469a1ffc4d909f200ac05f83ff015e21cc42b849113aa4642439c0af005602fc30c8b4309c2014402b88e525da35fa1ffc0bf0d660ffc2b9ce050282393a1ffc02b017e12445359257119e248c1ff44d9805602fc0388e01027a05043598ef91b46392c77d85a90922114c46882191a4a02fc03888731c7111ae26c8e35017e3b7c05f86b31dc201542e58e651c8e02bc30c846b004600742b98c15120a3484733852f0a763f141998ee49ccf447423949058a7a3ee2235c0bf164224142354e658b96015405f813f1b3e009c3c38ee907a649cc18a8b211a4246dc4328eaf1dca14ec731c76314c12c860568fd089b338d427c84d900aa02fc42b849114d623247cc8a651e15136627c802b00aa02fc2e58b430ece124471f813f1c8616a47d791bd1fbe232426c8b209c871acc6d34e3f8d66393a6bfc6b31afd38ee725813f1b4538d605f80711dba38d405f80711df138d671a802b017e01c43598efb092237ac09088db0156248c6928e39a36e3aca71ac0bf00e23b7403880bf1df2392c09f86b31b464c0477d4df99eca2e4c5978ec69bdf384c09e8db29b3337dc09e8d989b2f003c173811707823fca6becd99027e39026b6c78b1e5502fe3c280bf0f161afc79c4d178d4a4c443bc4b2f965e3fea686c78b0d822e92683ce23027a3722647ce69027e3722646c24b049a053a3aec6b90eb932066e0813d1c392e9e6e0813f1cc52e966c6813d1be12cee2488dea8ebb372c09e8e24817f1d7401580bf11e5256e09f8d8c8ebb02fc3ae88f38f0a1ae43608eac8ebb1ae44ad8b3b0f1623cc05f8ba5015e1d74482c057103e248a3aec75d120a3b325d2c78b017e4724479895b00aa0da459d878b028a) (ReplayFast.packedGroup 6 0x1fae3b184f90d4a1a8c0078d1d15ba2bac18a90e70a5e1214245926d1192232c49c88e912361cf427087150f121fac30787d90f9e355a47ac8f5236e1a7476748f59a3a2b745978d52842f0954074821711ea3b1c8db8d4691eb03a436dc87127a5085e01580e90d4a1a8c007804d0156089c40f8813110e085c5c98ec715d60c548eb837d06b6407a12ac0e900e23b1436d8f471d7202bc03880e91de213e435c802b04b2112c026887b11de137c12a85411ea91b6e07480711d72085e01586a5009a02ac113881b10b61b6c53688f506c6168c0ff816d06b6085a5d3c0e927ed2c863598d4e8a6f1acc7a841d38a6e2c84074817500e21a94007800b1cc250340a18b1d1c9a38fc14e8d63028a224c445888f119e21fc49d8fc305d20bbc64382e30f120c547388b1f1bf22e9c27c8e43227e49b46878c0109160c8c0e9841f07722b2a6fccb1d00e23984351800f1bf24d5c29790568a6f2c84029802b01d205d403886a3001e04fc73c853709f23a1477688571c8646a469380a9193e41ac467913f24da306c2458acb090e18045454e8581d22c8473c853709f204fc7428d630fb6222c108878905d249fc6e84e8581d22c84029802b0706506c1b486b3275e49cc93f831505d22c6c1404e79827e0e3c83d87db13a914de07480711cf214dc7768e839df221c46934e799642014c07480710d4a1a8c00785371dda2d7477c88571fca3c2418d876314c214bc9ab4537827e2c8407487891cf2358c3ed888b174e3744496862d0a6e13cc19a4e798d6639e271ec6b31ef12c860748b211afa3a0c71e87851c893a0e01580e900e23b1475a86b30d721e241b48ecb1d9a3b4c7418ec709f2390c68e8fd124fe3bdc7674e8380561a947414b219d4a3a145908ea501d205d40388e610286390c8f14ea581d23a944ea87850d7203a47c04f15919e23b4825926c9de31ae47a94ea5964203a47528e43115a390c27c84d10f1204fc01580e908964e5435983691de21c2c12c91b724fe39f46a78d531def0ba43b191fb04c53bc68db8d569d4b04fc07480711dda36ec7528eb9a36e3502752c02b009a02b440f8b949d0b36743c286b91ce938fe35c8e6a96432c840748e4d16421e140748e6e96431acc7528e8501d21a9471f8b211d721ae475ecf6310e2354275cc78906d200ac35291b71a8e3a0c6ab4e3f9d0a39e475280e91c7e2754755c7851d553ac631689e49d571ae47c04e3f84b203a4352870b0efe38fc5ae8ef912ca2bac6bd912c9c7f1e141b480e300562e544678e3f09e63d9c29bc6a50a6e13ba71fc02b0d46004c007800b24da122c24f8487090a19d4755856d186e1a6c71f4eaba51244b2752c13f01d23a469e28e8d8f0a373a73cc02b01d21a947828961191e0e3c9d7940706d239e2742c13f005603a403886a51dda3d1c6dd83690f121ae47ac8f531d0718b473cc4ef09e6444a721c02b09f23efa6fcc6931cd91dfe398877f1bf12c865ae8ef91642349a71fc589151f2a3c04e4e3b8c5a13ba719c6b91a5506b6007800b057206b26d4c1a90301367635c8e509af748146bd40e98d7203a26c8c7831ce903a60748d7f8f164fd26bdc62d260d34c63c58eea9a371e2c7784c0f8f1621825b3c0a718bd2d963c18eba81db1e0c78040e98d822d9407684f901d23ebc46588e9119a23f448d88cf0f0e16a401481450f1605d40a186a316ce46dc60784db0c1e0cd475e80530d66346a26dc00f09b5346e748906b1e29303e0388eb11d0640dc359906b1ddd2d9e03886a3001e348c69883350c1e136e26d91110b4103b6360878b01d203b43c3814502ea050c7818d251d0a49cc93f86b3236e0c541748efb1afe3aca5abc2ef16ad2d963c180e9009a2d94076878b1e012d9605691bc96af029c5a9c0290a0608048bd84548afb2404468919d08a613cc24584ef090e183c2be4b258c5a4a3459540ed81da05d407488eb828a050a076c78b11d61e1c076878301d216a401493c716a62c92076c6a50d46003c27880ed26ad2d4e2978b2b1e412cf628180a523392cae31691a0964b1e0c3c58f1d0d4a003c7f28b6716a52c56029919c91d705d43c588eb01d129b6352804d0156089c40d919d10da13cc27784ed0c1e14bc0f08b2b108523ae2d48029028a050c03886b31dde23ac77987871dee18b48d089e78a5e4032475c07116ce1e1c77b444f8d46003c27c8619017e239447588c711fa113c8da85a090e31a94351800f1b5103a6360878b01d24fa236bc54121cd0f663c58d8a8423231c936892d10fe1b5a074c6a310e2003c10884f913ce02fc47288c724da122c24284870cea14bc496802b10fe2d941ec88e712722d0c0238053039e3efc268878b0e16112c0ba86a513c203a45368b15236e3ae46079057062a0ffa58acbcf0ada160c9e54a6d9cfa1a7468d49e7842200ac27c88711f7e2d943c586a3001e278409f89e700a641ac46788ed1f3a49b42ce848b249927863c5820290e300ac10884f90f1601c41e1903716850f0e7f98e4884232d943c58175078604fc6bd82111c663a143498e8d164a1a94351800f1d564d5c68a852f009a02ac1138871062a0c6c5758e78842300ac6bd83c3027e2d943c581750d4a1a8c00782111c762784759805320d6207c05380ab193a349434e8eff0ec629b418a8a61249214bc4458485122e)) (q (ReplayFast.packedGroup 6 0xd4c221477f80b2004c8188bb7001e002c72191a9188e014c3bf8ed2919b1e140a286d30e16016422581cf1d9e13e443886a90d9621cc7c28baf0ec64d946da8527042e3332439c77905ee0d2c171487180b2004c42bd03122591dfe566914b15091b6e22888c91196246448d915e8afb14bc2b9c4f31225136e70c813d1b75113e0278b3c80b301c4227805908e3336c776444f80b201c40ccc78b01ef1e147ab40e98f163d1a073c5a90c323eca070c619015e13e47d9405981c203a402c94130016039c7ea820281cf0384074805928261e0c70540b585d249fa02cc05901c203dc05a81411b3902d602c80e101d223aa02cc0e101d203dc02c86b30ae5016607080e901ee295c2d480b500561a940cc887308e215f402c80e70f061e1c22786a51bbe2c94706447181ee03840748a5708e205046c5447181ee0384074819910e621c452b85a9016a00ac352800f1bbe2c1c67a8fe50f0e013c0738e0d1bea11c4595419981c203a407b8a570d4613e47d788cd11fa16a446588e909b6185c307891b0f060664227c1411ca9066627c80e101d2377c19a8e0c81ef038407b80af0156215c74140f7833203dc0708783278d03de4ea80f7033216a422789650db615f4022877f089e1b6c07086a5001e1e0c8968b6b184624dc57549658332113c4b240f781ee27560cc80e10d724fd207bc199089e259405a802b01c203dc5b2496581c2215e36d887108751b6e07080ec8333038442b80e10efe27540708b5d016a00ac352800f033221c47f28d271e12343475a89650db624fc40f804518362bac49b912c833302d401580e11df23a9400786a3016a038477c8b2f127e1c2c5ae82590d4a112c0cc8d27009e3ad45758e7d062a3c242a090568333003c05a802b09f234640cc86a3165e24a4070825122363c2475a93e721be29b268bc5a915224544468457d816a00ac35286a3001e20842be4d0d853a013c1fe4b958f06340a479c201224123ae35c8e068eff073c475475d8f9e0f3c3ff40b5816a1e0c36080e11d1d1b6e2978b5d0d4a21c42ab8d271e12415c18a831b15d63ad2238c52f12c902d605a80e18f1603843c282790f0a03a47144279828239ba128c00f04a10386238802b04b209e407080af09a203a4351800f08961e2c3c2875d0db61c2c5978887112623cc6cc91b71cfa1dfc53685411aa923ce352829d04c2097c1ad82e9269a09ea238c27901d2343213cc6b904f21e2c47a427991e60da401480e1015e1a8c00784f91c7e113c5978d19110e2d1414a8b9503320a44238878504f23b425cac00f01c200a405786a3165e38fc0748887168a0da45ca84710f0a09e46fd48f391e603842278b338d824e2a227c5a9089d24de19083290d4624dc2218a678722441a070c78b01c23aaa49bc6a326ae1a941e487e7240a1f42070c78b01c224da3bfc00b0efd24de074800b0f0a24dc7ea8dce926f1e1471448ab8f164ff23bfce271faa373236dc6b31a0d09462b183332266065c08b40f78156013c89b40e18d82038207ac2fd14dd03863c587851d524fbc1b481cf028a3bc407080290e161a8c00786d31da222b43bf8b951156345c36d80ab103e03dc07a8f8481ef21c435286a3001e09449ab8aeb0aaa47da07ac76314ce03dc07a905691570da435286a3001e24dc4a0887f11562d141318b17852a0ba49ec40e18d8203840278ef110e2074e3c593d281c33bc40148871039e1e2c3c280e101563552070c78b10e209d40a286a5001e002c40f893f03a60da48358b6f05d20bbc17282e327f2102412980e11fca456c58b833683a71a94351800f1666074ca1093571fca14bc7428ea69de31e2c767c7851ecd3b26055804f0636207c75ec93f20ad11ae71c831b08d6223a75cc92d11153a960578e3e9d0b0c6c82b4e79871636b2730c01f1c87127c02391909a331a8c8bc469d88260e620e9ce9f10e23462074c1d301d21b049c580b48a433f4434e451b8a36148271fc6a3001e49f271ec2e926a513fe27d84fe9bf339b409f8dcc99db127c98a4ba7854a2d12597c4f91e292c863c28ec892c329bc09392b080b3003c7f2855700b213c2456d21927420dea349c78519d909563c28dc6842f080452c41d383a600ac074817500e21a8c00782171dda215c35c8f0704aa3ad4029829d0d261fac77c469380e23bb443886931a4e3c2429bc0ab07fb2074916425581d21ae478380711dda095477c8e43115909560748b5d00e23bb401586a510e225941fe8d26842f074c0e781750286051401580e90d46003c10b80530706095414e8d631602224c445888f015e02ac053885d122e24ec35c85371d7a25843b193e70dba122c24f849d090e12142e0852f03061cec3cf880492c32584438869d1ec925866a386931aa514de14e8d63111621fc7e182e9111e24ec48b80e902ea01c43528ef11e8e350465982e302ba0c547aa905727ce14bc24f8b4918650956029802b01d201c4351800f071e14dc12a89610fd702bc93e425580e203a429b805300561a8c0078871164202ac113881b1026475c42d831b030a170424485571c79085e0e981cf02ea050c5d38255042e1ae43f545618ac2154435047eb8fd603a447ac7851f011fae05781cf01d205d4721870b04b223d43f591b70f0a3b42536c76309f21a9487384df062a239417182e90421) (q (ReplayFast.packedGroup 6 0x164007800b174a3a8c73f87eb18162a9425a82bd0f1a0a3c3a786ee8fd7007c02387ea8f1b12d415e828f0dde02742ca91f88eff1c5c3c683030efd056616384b502b22ec4922477fa78a016400987890d5e1c1c3bf48eb92b638da3c6c8eb0e621e320acc2c720ce056492248eb860606cc385800f001634644758d0719022bfc27c80af164a2fe409e8be691d71c2c02c800f00162e8457f8059002623ac6c5801f18361e248188c469743004c782878920623df25c9cb931d3d0c0e3c68717060606cca00940b0016003c02c8d9d0f0a2e826cecb5d14c63ad25d0ced1175e298a181c30303665004a05870b0e62003c0058aff1742012464acc1b176f1e146224ba18052016400788eb09f21fac8d48a57015a02a4009878920622edc73848eb80263672181c3030f1b016400986af11d61e243c64b478f121abc3828ed2959b016456643038366346438b83028caf1e6c32b8796959b004c51693ae8607377c0148059001e002c7158b9309f22b341814b1d963a298c7204acd8e161cc4007800b15fe13e40ba8029028a01640a191e7168e304c02391a9015a02a468e8e5719290c0e02c800f001639a45d08ecb1bea011c8d480ad0152353c6638acd06560bfc999830325b20b7a715cddf0052003c0298e0d09f246a405680a91c56016473b47e58f361e5c3f285be9cef05140ba8143002640c45dbc00b176e1e2464f8b5d1cae349a5dbcbb7199e355c72bd25305fe4ccc160827306ea390e221841f1c7f0f3416f4e2b9cd2331c17f927f275d38367678ef89bbf00a4398870b00b2003c0058ddf17261fac0238df515fe2a7654e8a63182537d65d08ecb165630fa5c9cf611726298c7634ddf80b2004c6c58d9d8d5e1c1c7b487811ecd362e02987ea86070f1c18182de9a333a1c0d98ea323d233b60098c858e0e44525d8c3bd0de11fae00787ea96574c9490b82b1248e0a441388345081e4e842214b25801e007c02491a8960f2f8c3c28bea950b1e143c48f9294fb3c44536c7851f1d1b6e27c80af0db5298e8e282b304e2497c13749d593aa1e143c48e7694bf4e845b04a5d9e061e047804a5b881a1ffa52cc65b0a5925960239314926f4d9417f8252925b011c67647d98e2a1b743ec91b28a430cac575425184a21482494c6910d36178424148738f3a1e541db92b68f7f1c1457347a78e023f9236dd04b08a117569b28ca689370d8c3ce41b38f7e1b2c0d9847d9e120f963c28f8483671efc36786a9036601643b1847d1d0e3ad4a09800b1b4a3c2c1c583791ffe09c417482952396222c48b83e488fb01643c28ea9175e373c7688fff027a04fc1748e291cde014c9b28ccd004a11f20d9c49b0f7e1b2c78481b32259085e71487811c5506ce3df849b0366085c743447d8a06029c38c892d000d085e38586d30d961aa443987630d9e00a402c844b1d6a3c2c10b8c9f0a061b6c245849f183611f452b8e4d02ea0e2c316927f07a60e6c53e874313ba4d8223ecc9f0d520514385800f0016073c10081431b6a29642ea8f0b0d9e3ad4297847d0ab2297469387ab0f4e298a2d6c4f3219913967c387811f09127649486de893700a40d986d30f0a1efc35486cb0d9e3b447548f85225a1d8c49784f30db6122c24f849b093a311427281410c5a38a427883830a5e15646aa8a6307a64c6a272c785225a0514385814302ea39bc5d88baf175a1b2c354814500b2003c005844b10e64d946da8ccd0a56080452d85ad09ca175627884830c46062c296858f01351396232847d09ca297452f8661190a1752497c4ef219a13b43168d550a5e3b2473747bf83661c5e02c90b88367016400581b30f7e504c77c84f91d0e1c5c36586cf1e123ad43b18da51e160e2c1bc8fff04e20a54174892e8e2f016400986af0f1a13e49e280af00b2003c00587171b491efe0d9805900161e1476784f927161efc36586cf1da2373c7c2813d06f23ffc3b18e2904e20ba41c18295125f1c6475c91ca8f7f1e1402c80130d5e1efc89686ff1f0923ae81887031f0d1efe27c878500b2003c0058dcf027e1c5c0578e6e8eff374409f8e708e2f1d8c1bc8fff04e20ba414a8719125e24cc48c88ed209646121f2c92d0dba1c5c3d787d90f2d06ce3bf89370366259210bcb5d26c906ce1f286cb1e120f9436786cb0d521b4c3b184f90e16112c7858eb50f02085c52b8e4d02ea0e2c0d9839b0f7d085e5ae84f90e16016422581cf042d1efe43988ea842f05149b28873193e36d4293821687cb13e4014805900261abc1f280af015202b464f8d270f7e1b6c3b1878c8f7f295c0ba800f0916127c24284870cea17843008acb18350f9602c80130d5e1e3427c802900b2003c005876307ca1b6c24584850a5e137c47388e5123224e4496873b0e321e7c8ef478d8e063c221f2c4f90052003c3b186db0916121429784df11ce239449c88c7125a1cec7ce87190e2a16b41f287bf0fbe1e344b349d59caa1e0472b49658efe3a1a49bcef90eff1dfc9c548cd80a60e0c88146db80b2002c36d477f8f121e14369870b00b2112c4668f6709f21dfc35486cb0d9e21cc737814107363b447148f85175e0e0c3b1936511d7149c53e477f89f200a402c8013206239dc02c80132062003c00581411c562edc3bf80a9015a333c6ab82ff24a64ccc1398375083e0b7c0f483cd2006) (ReplayFast.packedGroup 6 0x1ffa530c01f181924ee0078559219a403428492c3252a442408b417d802605f4173412b8f3a1e5c7ec812a886b1d8439f40e58936039421a492f903a3f4a3aec7e30eba1cba220c7e30f3910d624d8301086a110419b82e2920f0e147e9469f808e06ac0c1425380b2126c129869f252905660ac8b4b058e062c92246998092443a129c0590896002c37e849b0602094a159c2b304dd094e34c869f04a64c0a447c6f706024c3a3cfc0af0156351a39ec0a70156318236ec22703c1126e37e849a8baf1e2462345ad8bf22012291c9070bad126e0058301268506ce0099026817702ec896412b8c0a16fa05dc5230d8e1b2c35481b3005616b405d812b1e16126c029838b125e09fc3bb888b111e0ba448b893b1e123c1417187630dba0c543cf873c925f0a747824777a0f2097a24dc5230d9e02ec75a812b817616b40ba85230d8e1b3c36586a9025606cc01587851bea3e147bd892f053a358c3ed84f31602224c6e78d190156029c467813f1aaa33342288ead093e311205dc5ad02ea148c36386cb0d5204ac0d9802b00b21e2c3c1877700a602ec17482ef093513660558d0c893713640e78f1d1e262dac0a18ca7053a1d8c97282e315ce0c542da8a61249214bc445900d10fe1f2c24d826089b349fc72a40bb8eee014c3c1878b0a461b1c36586a9036600ac53c81cf00a605d40158f1d1e26136405d87630156029c18a86351a5e329c1ff8c2294f33c4c72a8d7901751dde3c1878b0a461b3c75d45ad8a461b1c36786cb0d5204ac0d9802b00b2002c3ec8871039e2c843bb94131e0a05142d682e905de4b941718a6f193e2d74701840925622b9c1a485d9066e110c2ac8105037e1ee480681a10f960eac3cb45ad853a097c4408f971e121d8c9168e770b5a349a3bbc1b3005604ac29186a90d961b1c367887116421f640e782590e16003c0058783176205142d48f1d18ce0ba417781431e262dac653829d0ec60b8c5378ae7253a4ac434d85d906921ddc19b8559024e120c167860314f1319e29186cb036600ac09586a90d8e1b3c4388b210f063c742688f13053a1d8c12f8e770c6a22042818f97245a319a590c7d9039e003c00587850f162ebc7c28f7b191e38a4497829d0ec605142798b451cee220417482ef1f2e24641718a6f199a48b48c292b115ce355424581090bb2120a438cdf51c6d1f6638b8e5714ad1c5e3c58e7c8a471c5c095421196423aca095c1b304221f646cc88710d521b2c36786c71df2073c01584f9015e3ad40958053103e221c4498f0500a6360a095cf05053a504c0a2802b04b21c2c225800b225a3c243b18d0d1a4e39dc17482ef05c629bc64f83232562148c3bc812b024e1a542678c1b059e29de24f8a769cef47ec12f4d998fb208440d9802b0f0621c43678d991e01377e17483150175366627c80e1168616a45d880531d751f6610881b3005601643c2878b10e21b2c36786c71da23d9c7c28f7b09f202bc3b1829d1602323c1b48b45211e220444185a31232246c3ec42118366377c73b8e831df213e443886c71c9a44b46cc8f05111602d41084e839cee377c0d9802b0f0639f402988710d521b1c4ad8f011f5e23244688f971112360c7894e7d8f062e4a73bcddf03661e143c58e7710e21b1c68c87db1ef539de3c58e578f0a09e26efcddf1c5638de5b28eb49c57377c6fac7850f163b426efc6cf10e136763c58b649b070a746c146db91a223bc36d4d9994ae014c7858f050716499a6c5c013201509e613c8e289afb0e0c1c38ed087b7003c00583da9a3339bc09f8dce991f38a409e8dce981702ac0268227163b2c7440d4b53890a2b342444afb815601341138ff1103506ce57d8b5310e21aa40d980590f161e0c60585a9150e1752633d12d1c163c045b58ca71a5e308c57384b32531302e0d987830f162d4c43886c70d9e1b2c35480591e3a3aec5d880530baa009428180a7102e246c6d68f131c7a3ffa5d8cdad027a382a451c97311460c7a5d2c02525dd2e86110816c96a706cc9f581b316a616a401488710d9e1b2c354878b0f063c7475d8ba11e0239540d987830f1616a401488710d8e1aa4789912d0c5a13c4277852f0ab213cc69784550636232449c905697432e4c02c84f9162a02a42eacb6b0ba92e4e72a81411c152d4e59581b2968f36ac09f8e5296571e2c3c1895b92b63952592c7831e392c7642d81849627196494d4b0b8e0a13c21b9c2fd06e52a1e01480590016029c5434affa47a2caa575c32d0e062baa57dd3eb03652a1e54390a316a52b7605380ab18cd2b3607285591626433254ec2ff1ffd256e09f8dac91d71e2c07648338052127c14f8a91106625923f5c02514fd1e360ba81428eff0bfc13943038e0e0b9a0d9c1b306061b1ca05430383660164007800b06061dfc68c87eb0f1a323c6be8b1d14c604fc57d47eb801e002c57f8d068f1b34643c6877f03660164007800b02ea2b340ac8a9d003e23ac3f58eb491d70164007800b089647141598a63062a09bc34c869f01ca2b7442193610a5e244a3f5c05900262d1a3c6c77f060606cc02c800f00162e4c3c69417191e23ac6be817523cd1e363bf830303660164007800b0f1a256c3f58aff9b32298c57d813d16151fae02c800f001605d43f581591539256e02c800f0016341c3f58df48f1b1dfc18181b30e16)))) (q (q (ReplayFast.packedGroup 6 0x394543870500b21752072c0e5225a1e2c345878312b616a477a8029028a016400987050d5e03ac3668f1d0d92073c00781431e26124422988c911a2246410c91851a5e0a54195828b0722065414292d681d70394896878b0d161e0c4ad85a91dea00a40a2805900261c1435781cf0016050c4388b6b1d1e015c3d78a7f1e26329c3628b1f07fe02ac6978a6308a6421c464852f105e13b427884f30a16145431386a11526308c075829b00f20ba408c92b09527130c94c4a6396d6122c2498a6318450ffe02b870507fe467424984f3184613b427792bd275a189c83b4a818f1607424adc78b01de0742345c68b0f061e2c0778bb10b5200a43c5912d00b23c0405786191f6613cc27d8ca71e321d9e38387e30ecd24de78888f9815e14ec9de47af80ae399a3b3c3070e591a2e77b8059225a1c1400986af0f061e2c0778bb10b521a2c3648f191af200a40a2844b1e26329c2d2849104020d8c99e84528d1703bc3c5878317623c642d48783225a1c143c580591af200a40a28059089621c46538057014e08042d2800706c649e22f1cdff027a36822d3c707126d16963828e568a870c043f187268a3b015c7cc8f9708de35f455543ff80ae2a4a1d2c5df0656431442782e3079e0aec97142eb892208260be88db119e4bda090c391262d03be09080ef00522caa0aed325247a0ac492382f71d8d03be89687071dee04841048121165616a402c80130d5e3bdc02a85cb02ba1e0c3c58f011e261b143648f1d1d763e5429d8ed111a603bc46383a484134c04595415d8f061e2c090817512b605142d481431dee44b40798fb902531c1471d40f38e0a03ca091c30124fd048689687071dee073c47c85a30f161e0c090802b003e3a3c0ba805905d6048a090c7830f1623e477b805502423c049dd844d168504863c1878b11f2168c77b81cf02520484747812382ea016400581431e260de424881231675048609480e502ea178c02c80130d5e1e0c3c58ef70b96073c896844b1e26124409087670156029c2798d2f194e0824276815d0a3a3aec2a68f1d1e320cac94a876307fe1324540412980b21e0c3c58ef7039e05d40948e8f1f7a029c090849305d7002c0a18c2306f2473a094c7830f1623e402c80130d5e1b2475d8ef70d8a3c742f6859d0b4a169c02a85cb039e05d4896814307362dac69782eb02421d9c6f580a709e6234c65384ef09da20b443f93750c4e188c2a68c230d4204a43da81c306e20b241df42eb8bda34bc5b581cf02ea003c2458493091a113461182eb014e3d6465342eb8bda34bc5b48b6d00aa073c0ba90f30a5e2d246538055039e05d400780a7174a206c00390f3112621b441c852f0a8613c46cb868b0c4e0c5419782410ed22aac088838906fe0a5c08c913505d6030a091c2710f36234c14a87af02452e661138da891f323e402c878b0f062e640128fbc97333bdc2e58055261a01643c1878b11f23ef402c80a714fe43cc8ce852f09e613b45cc8ea109363dc27dec5d51d1d23e677b88f90f061e2c2e5805500564c3478048f98056172c47c85a10c1e13bc2788fb989e614bc22a908508e523e647c88f71f32231c239928b22190826015805504113df61b18fcc8a3b484c28b87e30e4a1cb41a8851c9eb304a40e08aca9def0394769c78b19b53b4602a85cb104243cc58a890109a61682765c27104e60abc1844ec9849209340bf4ec795ae110a75cc6f106aa1dea751d1631521399e248927502f9298e94c8a629b071c240ae45c7804a171a531c13d001e049c9d68b190aba08ec0884129824e04a41ff493b8d92298a494d08313c90bb61c385cd1815094e05786190a76399a104c49105da05f644388931b0504ae4118d8281cb3a8c36386cf0d961aa43c580bb00b2003c3c180e51656074478e8ebb02ea014c8968f131e32094c0be87e31d1e24a401584f316863c046bc893b194e34bc0538d0c81cb1e0c75186c70d9e1b2c354878b0176016401485a901ca44b47808f1902fa1f8c1e98e55015e18647d984f309f61cb41838ca681cb00a40a280bb00b2112c8968ebb1e263c640728d7902fa1f8c7478ca707a604ac14e8e5506c63f3410482609d673c4c697804f1b0535ee6bd92729d5b224c9164eab8fc61c92753c0ad014a3272752c6fd060a0f1c17249298d8e1b2c354872d0e4a0d44996851d12521df2751c7830f0e2c8405d805900261abc78c86f91e413a1630c8fbc83a31e0c5d8415183a20542715c28f26c60272633c433208130362c984ce964302ec02c80130f162c840a28c0d02ea050c3c28857225a3e0435483d302f930367158b210f1602ec60686a90d961b1c6338785225a1f647c08f851ef60a740be87e3168a0f0444088871f2e20f4437922d1aaa3a7c1838e85199a3d9c9438fdc9d3f1aa4171832325953a16057802905d20c1c66682011d0713ec0624c678f1602ec02c878518cd39f63b686ee9caf1f8c0954d998b463f326bec29523dd24b6014892c96431e2c05d80591642303435486cf0d8e35f43c2912d1bea3e0468c8c671ef6014c0158d63053a1f8c4498b010eee2e9405782e9199a3b3c28b872c9af30c1c88f89e50a2e1f2c396425380b2094a606c78b017601646064c679d522ebc24d8f80981b004c3c2912d0d5e1be47c04b218f162b9e3c28c8e84a703941294a798832) (ReplayFast.packedGroup 6 0x26fc32c89c313a64a9486b871107da3a944e292e50a4e096c4e48713166d020684c824f049202040468085139a271c127824913960e8401982a905c300b4952871107ee0fb41fd81c705c90aa612782490cba194c4e489cf089a16645ba41c78d4a1e72040d099075e44d40e386a30d4e1acc040800f03120aa47da81c88103093c124801500ba020c040807d077a272c4e389d113821b6457e8b790b522e7a154c07100b22dca0e3c24b049e09240e382a9137a262403e801503120ef43cd83f50f290aa60e383f307f61e720e3c1c7226a0b8415485f30446197c3ce45f38496093c12489bd13ae291c5228a41012211348468aef16520da45a642a9848e0aa4125824f0492196c4de89890be5196e1d78247038e1d1c221840f20d2248432d474785f204c406e465b85c2091c154911f049e09243cd879d077a197c405805d043e005493f910112f10b8612382a9038e44d41d7824b049e09241bd82e10cb60afc221911d081e104c4908899137a26244eb8a47148a28fc0488f9f089a09bc3a38ad9167e0c6c5be492185fe0b7a44cc21b272e07f215fc2f7057e09ba32dc3931166110a170c3af06f607241de86950d1e05743218395223a4b7420784130f2a0b843f492730c6228aa154c3af031207241de86950f360dec0ae849b0c860e5488e840f0f2a0c0c3f441c7a26a0ebc343842b084e092c124806f038e450c32d818903920ef434a869b1242024484e89d7147a292c36c87b312b2226415482ab04ea09648a6837b0f3545362178394a13b033c99f821d1d4a14b2490c3af226a071c8a1865b0312072434a83bd0026092c1278249137a027445e879b07e6248484e81e905bd450e1d786870856109c125824f049201bc02e808100fa0ef44e089bd138e274445e86d904de270c3d9895911320aac12d89c507e60dea32dc24b049e092432d80151312033c4bc465b9d8e092c12485270dfa44dc2c785250cba196c4c48f9f21a60d5c3935137849e09244bc8014838f0ebc12782490126025c0418979038d44d61d784450d7e414404980970106071e0e38189002944a60ca80149417013c95f482387ee110c1a6834f01311f063678afe8f6312b416847a1836a05a2388c3f3044517ce03e801487430934125824f049227c404289bc867b09341258a0514161f0450640bd80ae0a740158491276e4b44388846f210e234c46e887f122e208c13086e104fe0f741d085f313d202f419e89590f421ec219ec33d113a0bd2388d3b70e224b4288ec3ab233144663f186f90e5e1f44338864f0c61114e41888cf00f6114c0d485a302dd3fb602e802f036a4e4a496c699053e3fb4496511382d205bc32c8220a223094400a4ff98d8e1aba72fcff915551b7605586dc864b0cc41924e599cb2397c30c861b1e61397e79d861d1e55396672f8e5b0c2e3962887cded0b963a723a7c709269d161e2c3874f23f1442637e9350a20f1c2417151038d7a1c9a543d1030c6d22ce1908a868e571cac4594cad995a07d282dd05b0c65440e3198651122544061a780cd0625438e3af875b0d8a4172543c2ad150d437e0879411022542c618986fd05cd428e032828aa11f202c32f911f04412a1e17b908f0d521a94543509d82c2087a84dc67d020e08fa1abc357026d423e17b832105c54216207834b0885420e06d858902064a6a0a9c1ab0036054a072c6b101c941f624c920ea0f7193c2fd866d0d4141de8a1879aa0e702a427d84e0a0d71ee430681a3033e10441cb50538e8641b4278504b875640de1d88796a06b414422f85fb264d409e288845ea03f1e0c634500b8f063e3a804c78319ad400e052892e9eb30d147ac4ffb8d8e44525b8c29b22722dc413e4d7b9af603ca7f9c37921193fc61b185a58d7216927f2c7430cba14b227fc02109fd057602f815c9af71c1c6bd4ecb806e3b2a2e1c01b0b85241605689049fab00949cf4fd180524be249ec24f12791fbe05687ee92db20044b642858d9e0a123b3c6b90ecd35e637d8d78945b11245164aff80be2bfa0acc6c702b1259600d8964812b1b2c04a4e318e0238c27dfc06724e13ef602f900888eb10f423a44358d6e10d2533c05d14cd06ce35c81b286e700ec1b9449b8d7a126a7dcc6cd25b52dde381909c94d31ac453441d58df60752565c05b1595255e019895696971c045bb4abd8d8e2d2a2efcabd00ca177a7b8c02d024e016c04e488d889222327acc1fd082a0cda586c60b16193bde25890da9da3084c0fa4ec788920052750c447111919e603081272266158c0888fc50cf24caa733c32d0d9a0a3a72bd11b109e4314203914c9c774da43ab4325864a110a715c08702bd36a637c86b91505148603685df0a41365e18a83029afb1aa48624ba58fc61f3a5b6c49f054a4cba5b4c3011ffd2d4e2ab90728b2316448e84a8784da4dac1374a7f80ca4fca531c6b30d922a945a584b5057a19d437885ff0bc1256e22486c912771c1488a468b8d920af488c43a58e0e1b241d245d59f4e44e228ec44721350a1603682848a2b00bc7cf450b858e00c41384435801a004449d43ff8ab2019c5a94285954a12d415e802f1c5503be21a851c81d71f8c81a40e181c203bc38b40e58eda1baa070c7830f1603bc07085a91761038607287830d161e2c4ad802901c23c02072c95b0b5244b43c1868b0f16)) (q (ReplayFast.packedGroup 6 0x1fc2088081223e1bf417382e5060a0d141238443075a0ec4046809112ee0eac02e82310132088c0b380938cbe1e62048c10521a61a5c34882231fda0912046c34508220934125824f133e041486990d10d22023402e824481031bf403f807d049a092c123824f01020c1418382fb223a024c048899e812710440f282211b6a47fc346802f243e05ba048c07f0822020417d8247060a110c1d683b105ae01f421584210d020934125897b13ee28244f980910336031c071805b020e28040498015032a09041ea867f0f7a283439c88a30fe5024e125824d1402280c3448687084e01bc04489fd0db2119c25188b914650246125824d00fe104404082fb048e0c1422183ad00fa27cc1d88a09223a27e44bd8307060207bc0488009005e02244fe86d9011a08d404986b10de21b241cd4093966a2bf41b48b62811b092c1268a0913e627f436c92e9043a2a2450186f31402120c0464091802a3e7c02e90d30d220912040c6fd0e1601fc208807d0856109c212824d0496091c03782e301020244082809312f627d406381ef1d4a447422189f907620eb450489f304b60bcc44d889705561b644fe8089215d031e208823d048601740ca869123560052049c105082207941f69069047a090c1d883ad00ba06541c8868d0d22253419b92a514d24e3c00a40918e1601f4342842b084e1094126824b048e093c037899f134a07941f69069223a0ec41d689a7136e268c12d82f31136227444b896905561f8436a89b9136a197c38f92a501ba0882040c24d0496093c1a4832312ee267c0f2823d048608c4346915a80ff01f4126824f0492268404080910dfa0d5c049870b049a01f4125824913e20fb412789a112fa091c834911d07620eb450a8a25141e031c508807f049a09245128a150e161a1c342842701f2289c3f090810f6503e6385824d04921a24343842b084e1c840b08a2280ff1b6436a8a191446022403f872103d247fc3cc40c7849a092c12489f107da093c4d0897d0d0a10ac213842500de096c179889b113a225c4b482ab0fc21b645138a190cbe022403f81e90441024e385824d00fa092c12489f107da093c4d086890d0a10ac2138425048e0df403780b3024e04c406780cd244641a488e8a1b14220c541d68a1515460bd4507889f1136096c478889715a61414153804f015a0a0480880f88123093403e824b049227c404083ed049e268412380910cbe202c3e583d31442088410f8131019e033454e9069223a2aa450883ad142a283c12d8b0f165a18645984091849a01f4125824913e202041f6824f134225f451380c70122286c2c7865d267e4a941108231027e3e7c92e8643026d024603e80810492093412589f107da093c4d08247012228441a79101223a00c4150409189e601f40408249049a289c0638091049627c41f6824f134225f412382e90e260b8c562834926c641a488e8913075a28545cb8a0f012613ec12d86c11d2d031e126824b049227c41f6824f1342091c0638131019e0334834911d143628441d68a1504d61c4c507825b166d024603e8249049a289c12589f107da093c4d0897d048e1a9438482db1422024450d8713172e024c0989069223a40da049cac509f62dec019845f08c601fc0f491fe8123163c067865d0a51020603e8081049e092412689a1049627c41238a17011602440ab815b1016289c049870305b21ff450886910ce247e45108a230f8a058e3878bbc812701f4124824d02ae092c4f88081049e2684123809282b7055c03e8081049e092412689a1049627c412387070125055e048824f00fa092412689a1048e092c4f8808101160d2450b86870d0a109c212870b0dfa447c17282a907620eac1d68a25141e056c3de8157144e28c436986d90daa2864511808900fe1d349c2415b8492093450a8a25049e26849b1824b13e21a1c342842702b6289c3f08967104a1ecc36a8a230e9a1fe20adc3f70cbe423c54d8223027e07f448986710c5d0246127807d049209344d08247049627c404086890d0e10ac21380910e161bf417282a907620eb45128a0f02b61c8451186d502c325143b5415b87620eac4314157849a092c12489f107ee1c2c344842b084a108432f87210442288c0e786d50ed61cac1e24091849a092403e8a29048e092c4f8824f134202040458a170122024e17282a907ee44041d583ad00624232048c24f049209344d08349049627c4383870305b2202c5088a270f862ef4389870f1436288c2c7877a81170b9c16f86a50dfa0d3c1fb910108860eac99b4081849a092c12489f10866103c203841314260b9c1818a1714521bf4381880b144e1f0c5df87390e6a28748c48a2280fb092c127824901020724045842f08664b74207840705ce0b7c18186a50d5a1bf403e89bd02c2058c405879c80fb00bc125824900fa0244049801502ca09c409f815b02ae0c4c31b8a4720a2275c0688a491cb2113452243a18e1a1f145de4357869e4aea154c2e705ca0d241fb84428117022c04041c98822022e0da83af073102061d780810822063c1cc408588220e62040c3af049609240408607039201740c48085226e022c4c48014843b16541ab408d88ce2e2a045c659011604c4066801520d21ab4172408b843a088c1f680150d5a32b2042c24f049200cc018802d011602141d089c102ce) (q (ReplayFast.packedGroup 6 0x6241d789ec8d0b034445d46818f221bca11fc051047d19f60548fb08cbf04dc86992ba839b067c1d781cc8cb7251c574446d9042237423646598e064072329c6a308ee117a321c6c324f518de35d923e8c5f00cc7cf46218d7641420b1c03302c5187e29e9074848f111412345f38d8e459a2eac2ef227516e628786fb0e4916562de916e8a8f0e2c7eb409180620242285c4f3168514162e590f289a70f046cb442ba22a133a213c2e901d71ae407544258c3a3f2a210c02f02c5107637b901287f7013411391da87eb00bc92e43f3865a4d221e2c051103d0ef622387032025028e05180fc87431ac491b439b8916082a1cac7071ff5022e180808a86b31c1c1abc4471ff50d3e40f817c868302a44aa433d829a01e218fc70314710b6602b881d155507260e482d8860b150474242f58b524672179c01910410b86015826085b71aec39642d996ba1e0c5b542b386d23f32155c6b705650aa628790c6854f1b248b342a1903203f212dc01d05363ea2126c6f92441091e35f9030847f2354948423d88be122c4f44223888e408210dc44703e31b2c37b920883df1be43ae41e5808a3e9c89d41e380a22bb20e4c78b0f0a2eba0e3c0490ba9059e18a88cc82cb0d643b4416388923e7a0b0c15b083a0a0c350415b8b6616e435041578d6e142a083c3bb069a0b4a066c03b0d6e033207cc4fb1f65033683392e304e5031e9b180a081730a441a3829281270d4c09d40918d6e28da046c411034608fa045c6bd04dd021e3f1879681031a8c354872480ff10cc1cc407d80fa1a2421584210d020934125824f00fe0204045897b133e024c063808d01c6049c0828107025a04bc2118f9f012249cc4fb92ad140200cc0448087255e149c4fe89f3141a27fc39c831f114a228447189430a8e0d042698a07140a1dec0f98864811b031c049824b049a093c03e808b133e25ec040807f08224ba450180b9048a01745718015006600c404489fd01f203342c7858913fe244c5008483011903e6125824d049e267c0f983c7019203e42c49363255a4bec17140f9849609344fe8a031402403424184670a4e2ad45c68b8109fa27fa05cc24d04961a34339867f0cfa07ec500900d07a60f1c3f4833d15c22e6c2a0853d177e02e45c740c78126073c045808100fe104403e8685084a1084340824d049607bc0ca81f113f6281406392e9048a2a84501867d141a28043e383c5116a22c448589710c42187c3f987f10b9a150456840cd826e434c1a482de818f093412581f1140a07bc4fd824f133e0414083812d025e08dc432927314021dec3fe8a07141a1ccc3e38bbe8127092c126824f00fa022c4cf897b010201fc20886890856108434080c70126065484d823d0482280407181050ce619fc4fb8a05201a283439c90cf063e27fc45284d311c6151a063c1270262031a049c07f0336092c126824f00fa022c4cf897b01021044048823d26e2090c10e80c700ba283433e8a07069e0d2400a8a010e6627d43ad803117762b1c1778b388123092c1268a03049e267c4bd805b020a041c2118f9f255a280401980890a4e27f424189ff011b119c55a8b8d09fa2e02045c07f0822091c046809101f206540668093005e055c10d810507da022a07cc411047a090409381050d1a47f404540938122023403f841100fa091c066809307da086c11091130d1a44740968242819b01fc048819b011a104403e824d024e04c40678243018e19cc33e844912fe260c4c2898109a6167c5c84091811a01fc208807d048e07940f1808b020a0d240488093019a0b94356870324ba0cda049c41101160d24082813721a21a44122805d002a027c35683ad0551024603f808d048e10440f2808b020a0d24019802f005a04dc34b869b0b7e0b82046c08100fe104403e824d049e25dc04680910126056c4d9816103c63e7c0eb803301f105860b0802f005a435c10d8db50cb2197c1f981c682c301f4126824f00fe25dc208808d0122056c4d98093134a02041238099002a0eb40ca82410d2219fc33e8113083e0c8c19983ed14de0fec3bd89b913c6058c4da415b8822079c33986530482435c894409380fa01fc208808d0122093412789770102024c0ca8015006600b40ab81e701f226ca0abc2430d1a435a07cc24d049e269493f81e5101626a497289b90a4e1f144d687131779024e126824f047a0914550927f03ca079c33e89bb05ca26a497289b3135e1f1c3818ae1173615045df4091849a093c030805d00b608f41228aa124fe07940f3867d13760b944d492e5136626bc3e38703171e2e6c29d8bbe811b01fc208807d049a091c12783f7012200b417c80930886017402d83b1047a26dc0f3808d136502461fb808100fe104403e824713560244049805f00b60174126824f1366104404689b707620e52049c099075a208a048c24d049e0fdc4d589b3006200bc95289df0626086c45e865f24e60d440f289ad137226d41d089a8811b104421284210d02093412792e9047a2a844d881cf03ca26ec4d487c70f460f140ab87f0810301fc208807d084a1084340824d048e093c37e8081223e0b9c1728345060a110c1d883ab075a02344d58091135226cc07c8093005e0264007805f00b6444c19b8aa1039e1cc44dd87c7078a1fcc0abc8b712e9024e1118659012503e603e824d049e) (ReplayFast.packedGroup 6 0x56c4eb872b08c512ae25588a48d0f1f8c35f845f01d61a1c3924ae58f0e32a2425c7e310950ad6088932b022504de02f84bd15ca070c09b82b522c9115600e9154887f20e446380c508aa07fc21f4ae1882a4b9a56cc29b054a366a121cd6b15b235da0d0c1a1034605041214ad98b9235ba569cdcf15a31e2c6d64acf8f1630a2563c78b1e652b161aa82cc92cf25546b347f198123a5414f8e7a8ccf2fa44b38bde8807200420186671185101620287f0956b1c3c31390ce9557232c47488c91f323e5400291ea953b154403384a709052a6e28386a091f71c1492c90271fc2161447d44418d721102544c6f917491a362a4868c94d307543e3854d240d041e1bc8fff13ee041c3cd4a6580aa299205cc0b905264e844c449db84264a8a06ec0a71fed036e06d89db01b9297e38086cb0902267c2764a5394a6208a525c6a30f35164e2c28593022129260128b3c88c318642304a478a9a13b2452c6b5090e121445286b510f1060642d8180948b122c168407180e20052520c0631f9d28fe3c58c22947b007c51e8c1b003e2eda51ec01f146f1e2c519c783184528c63c58c2094532f54513c78b179d1ca63c18bca82030bfc38385a705c61a9c02c8101002904e626581390b1e1ca2512c029003e2c1a080d27f163e4ac40808349228e288e09c8697043d0b06160826e94432884614801b1b652886014801f17cd0fee05283fa943b43bc50d4825815a236c47683c5002e0e72244c48922e6209250dc0ad26112866052804502363b5c4094a17814e015c7ed4a1589265022509d0a3051601a412248698fbe21a42d74a118dfa4a4a411c3e91045283e33785830d41283617b935b088528261a3843d08661c1c3d148798cea21e22fdc6b500662af48b790bd154a17ec32a8675114a1a8221ac6b7086a40ba503c4471ff128162ed8555090523ee38287c708ae189c27743af888a12fc019916f075e4972271c8fb120223a441084e3008643724b2c7b90b6a464a1cdc03f0d8640ac1378363052a054c4b285a30735280e8b49171095619d44eb4a0183fa07dc1f6933e93ff140c26349fd8a8213ec83a49fb80760dcc1388273069a110a4fcc6cf24d527de01d8ff293e71ab435389f293eb1bf4180808b13e70b94171827326760d1c4c449f1a6760c949a449ed893240f489d49eb8a1e384a4f1d27f1bbe49ca4ebc03d08be41442c1815a85bb4b3454f858305b9274e32e816a91631c1454144cf80d62d04458819f0372133a4e8c29d070a41e417049cf85ca0b8c1e683c713712736249829b2125272e035848493930f4c43249c78bb212cc5a049c5893e0a9484949c3853a0b824e0c3210722110a4dfc8db119e11bc9458450937b18b49a349bb8922127c61949b98642110a4dbc789136b1e147a249b3a40205aa4d8d0171a6926be5bf8ba087c7002402183e30a2214bc277846f0d4a466a4d6d2831035268620c89a0831f063c122490b8e0a242a4d5c24515c6090a4d4c13d1f55269e34d85ff153e15ba3b5c3d508120b8a2fec541015a01347e445f78bfa1a821d1c4070ed5051e1f7844280eb15fc2fb80750746051c854490f804a243a4d2c3bb0885268e4ef927287d70fac406c3cf08851b9e1aa86e726591b96372880c873f12ec81141b18ce6090a0bcc179073e06c22ccc5990cc224224d0c67f0481020e041901a830f061c4f6499f8caa162c35046858b1e1a124c4c3e90812110a4c2c02305de13f44c1c7631ced0aa690386bb10ea1c3415447af80561eba4c0c7090c5a0f4c3ea48259fc220941f1497f801213b44bec70d09dd060e1c585d10305024e2c4809292f7007c0128bc292f310e421782e505be1c0c19b49778d8a1ac473e49759bfe172470149719b0e0a7c6c7496998461e0c60d4967853a2f824acd3290932127c76d495587060e146bb494d85362c024a3c78b1c15251614d801d05b103a60748eea928736243c58d8c811b0234121420da1760832485c62309dd23c60158f9c917f014c0bf48779dc613ec77e442d885a21dc10643a78cc216642f483a7117d238e3c58c9c87f7008410083fa91ab018c11a819e918b01c435748b98cfe10642ef87fe916f0f1c65648b589363b1a458c13d036a067a15cc2b50572110a452c583096e117a451c4b500c20272450c4370766444a44fc70507fd22767f78aaa9137003435748999696188c350489787d2110a0e4c1c914bd0c960e4832490f3072481a415b8392056a431c1c9210905860e48160909b0724829474f83921d3a412c1c920f5208e0e4911c819b072406648198392208a405c1c91ded10d60e484348ffb0724765451b8392146a3fcc1c915d5126e0e4849a8fe7072472147e983924d922b0c1c90ac11efe0e487be8fc3072458c47a783921e9a3e3c1c910f11f160e4884c8f8707244f5430983920c223d9c1c9269d0c360e4830c85970724165441f8392107a16ec1c905b90a360e4828c834b07240d247a383924baa3bdc1c926891dae0e492e28e8f072457b473983924d6239ac1c9213d1cae0e48af08e4307249ab471f83922b3a389c1c916c11c460e491448e1f072486d470d8392413a36cc1c920d91b560e488c48d43072435044438392110a346c50709d91a260e48067090641ec27844798a1e1aec004800f240e11e422f468786a24cb21d7c68b1f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb631388988cfb009433e4795809e1fba335c13f13b501c63538070880b19ac202437f806a0dfa0c7c411031d1df60358a048eeb1af44fa476f8d6a280a3aec02b12f51d3601887c08e4f050446a46f780262312165c2cb116916e635d85b88a9f1b2c2a740e58d8a0392373c039204d0afe01882be874b01941d245a7806e169a372c03115fd056635b8158812b019404a45e78d9a179a1d1c3ad07451b662b1882a8d3b180c4cf467f8d924842338c7031611199628f83110cca2a8a333c32114211996321803f0d8642fc54b87930dea1cb437b86e68c9b1114893464980c200c47634389807e0e2454b4645801e002c255c6c7095518ee14a81768c1b003c19981168bf31c2492c45e7801e3ee419683f30e060a3c41483a305cd17963c58d9e88d30124234459985de44e22c1c4fd0152185c7e5434986924a7419b4565882a103c0ce45538f0a325a17dc7e305f514961f38c1c8a47015c44e437b822215941bd451b8f0a2f621d4c78b1b5506be2fc83a9035e2b22265c78b1b99110631d859888531e1479444198f8e0e7a20bc53d23e10f9e3c58c3e841b0f9c10644139dea172c785420d8f5a193410643f1870a0e2c4ba43e99c520e1470143d78f1639ba1dbc66f0fad0e9e2918834872f18ac350437b8aa61a821bbc78b1dc90bee20b84090fa10ade33b8a5a84871f5433887d0843b160c50786d91511083e313900c83e736346e482a517cd079e62c8065192506ce69980e11a8d06863338ad912e1052631d83a682731a5434d8524810b0d443be407d8fc6110435c8795076e021403e40b9900615e4324883712c61f72042c3f10df20bec22183cf0fa20c0c20b871280fb1ae43f1879508820edc37c870b0f7a03ac393858d06ee11240068447088a004c008821d017202140d985e50cfe10640f987d513ba149435086310166179c3068609039e23540f381a1208203643b78139088601bc03e83d70486083c4ca899b132e26744c3891d0c8e19942ba814908522492121c98f132626444c5898d100619143ee86650aea48720f9c0b901d60ddc22481b3083219fc37c86b90fc61c9c3ca8441076e0fa4221876f14f106ce37c87e30fa22a24328867303e618c2042c0b90df21f8c04287d125862a22042c0b906ee004437c86b90fc61c9c3ca8441076e17944d08aa1010a1c441a591be810b02e44d081cf0d721f8c3ca80eb0df21c9c2c68377088e087422284490f7a1f544ee81e70a4a02cc042899d041e2642042c4410172106435c87e30f2a0edc55080eb0df21c9c2c68377089211144ee8525001a26843ea81e7232a110c1ba86ab0022021406c81050526004c33f86a10c1a05ac09387b5088e13cc1b18243036502161db808481731ae43f1879501d61be4393858d06ee111c10e801100261aac22083b7056e02e4582869d0fa10ade2c686f90fc6069c0cf860d056e1f441cb8822856f0edc20986e524060adc3b687fe843b17fc06790e11511033e328866d0d4102e622086b90fc61e541db80eb0df21c9c1bb80b9088e11242c686f90fc6087406787d106f619bc58785670ede1c421bdc011022e04441a48988819f163422484450ca2149400880130bca19c43e681110c62033c0fa421d80222a2439785e507d2103408b81110692110a05cc0eb0df21ae43f187270b1a1e543ba80b90eda1ed43ae86510d4102e61bb80110d5603ac37c86b90fc61c9c2c6879508820edc10e83550a361df405c82930e9a1f4210ec6b90fc61e5407586f90e4e16341bb8447088a132c008800d04de08741bd451b801a1be435c87e30e4e27cc56244cb8c12131210ec09d013e0874306851a86f70ddc222800d089203ac37c86b90fc61c9c2c6879508820edc26587f70ca2149431891cd06fe0dea3fbc0eb0df21ae43f187270b1a1e5422083b715121cbc1f4840d08861dbc94a47758d721f8c3ca8441076e1dd434787ba8eeb1be435c87e30e4e1e5422083b70eea1fdc33887d113120b8a3fbca890e5e1fdc44b43778df21ae43f187270f2a0ddc371902c8fb735946b88d69138a2f723a4cbeb1b6e374c4e28d9286ef093407586f90d721f8c393858d252a1d2417142438486172c2e6910f1e5230d47ad424384860ddc2e48ded17ee386c6ff8e0f054a4f221bbcbfb1be638b470b801f138906ce2e081b30df21ae444d80eb0fc61c9c2c684f30f2a11041db83630ce21a843da860d0c122b1404f9051090e41ac58c87f50ede110c1bb8a21139a1f6c2e88c451d523dec4e28f38939b37c46fb8e191c2627345fc47db9dda3a6c7a88dbb0fb63b1258ccc670ef92c3e328866f20852c1e3c28eec90d3191443442b78df21ae43f18691056e19c43e8882305f61c9c1cbc76f0eea4a5215bc3b70d721a3c544872f0826208c90183970eea0adc3774afd8fe230ac14e8c1090cf19bc31185490d4106be43381ae95ef01ac3f64af1892645aa577c02d1d4107662a081d91435056e35d850f240e07540ad4aed80ce1e9a0add05f24a216140ad4aeb8096124c29d91f08e8f1af488f874724452ba619282e293af0ccc1718685022520ae0338ac087bb016c09390de87131bf404586e726cd0dfe10980d886770e1413f4079803a0a7c24c804b0b9637ac44a88d307120dfc416887f122e01e489d82610dbe0cec85083dd105522962aa8549007a) (ReplayFast.packedGroup 6 0x1b40218221020206842e084810916202c39581810f0628841708de119fa496c70942e188ae0b8469a8d1d17aa0fdc6a744579c8230047348e5b07ef0e2c49642e181563a246148ebf1e6606ac1fb4181830239bc6aa8e2914423a2479c418185c206046028bd9186228947444181803606ac22b85e11a3e06046ac88331a79115e72284571ce620cc72e45e19d1202ac79f8ec307ef0a7c1fb42e19bf6340c6f38bfb1c5a385c0558d168343155c38087a709da2c2c311862700d60fb421586a102021b2c586860f01e62bb4860867700c201b4021822103420b844a380f189e603cc0788c0517b202ac1fd8bcb0a2230c40a8ca2505e903c60d580f11a3e34440c08151143d06062d491871a79054600d85a111ee2404428815122a103c60d581811c8a115c2d08a1f14762404078915088af16a48c38e5c85c331147378d55030238a20d0c5570e021e9c27684f307da01840358043044203cc576844903420b8451287831bc233f45fc80ab2322127c9598e2285c306842ab87a71616188c313806b0e0213b421586a109e619dc03084e915da1e0c67e8e1317f2496414186c318fe38d46f841a182021b2c2ab87a701e62bb403080430892276c95981a10f06396c69a8181185106861f687a700c201b402182210aae03cc5768a250f0606843c282e1071624b478241a198260e2c0d042e1a35e060472041a197aa302c600410187da0884365810113b617946d941018e16155c3d38b0b0c46189c03583ed0e0213b421586a109e619dc030806d04421b2c224810105c212042ff92b3034109861c58c0a83430964512844b0eaa06843e4879906c609843ed87491102221c7cb88cf1f5a11445f0849f1b350b8612c8a2509e61b2c245880b0c1211443aa81a111a21f24444912505c1040622585570f4e2c2c311870109da1c2c03583ed0c4e10ac2968061044204044a1442b8d961a6c2c585e109010fb600787a68443155c1108912876b0ed4011801918110ed6645801d178d088611083710aae03cc365822107da10ac1da84e908ae3b1c33b816b208a3efc3808ae8906f0a6c3f847c5853e1b7a22bc6cb0aae08841f6842b076a03cc27484570cee2c2c31189b2876b0ed4588445788560fb4110855701e613a45a984572032274c4d9442b87da155c36587010892272c83785db0bb2162c395842a85830b0422143f7808a41c21f6c0610f4d088627482210f8a05c41fb83ed25c91f1633b87a68d3b262c32ec78b04ad115e365848508ae197233bc6cb0aae47d433b422189d2155c365822123ea1e9c33bc06b1616189c2f088368cbb1b2c242858b0f8a1a7432a8677151214b2274c0090f4d08862ab80f30e0205bc0b88b0d0f7e08844b5865d09d12cc625886a0965b1ac4224841c881f103c2038433085e42c416f4b29855a0abc22147fd855a0abc36087fd06ea110a589c6cf088e29fc91b47df89f21c6a2bbc5770fbd26961a689a493470fdc06b89a32089138e30c84e30b4125262e48948961f0ddc79b4b099dfa1e2c7b1432f86460cbc389898905c92c1605780ad18ad2bfe221841f00b62b6609690de9593016428e442180b21082562c0ad103d105e02880ad082d1a9e02c86a700624972551c78519a909fe1ad827e9543166c5c14a798d7233543c28ca294bf013c02b8c5c833b06a40ce49cd863638e4125d01113990926353805b21550776124824b03b9296e24991f0943b01649404a19800e204c43f8f9716e1285e443889316e110260168ec6871f303c1c741478812051a067c58f019d285603181168e470fe439189de941f1c242fc854d14052836116937f0abe219419992c326921a1408a4a0585fe0fca38ec49f265d0d4635282e326261c741a893b516960c4a329ca99201a0f0430786dc89d7151448f44e78a76247a244c059001e002c2888fe10dce122427590bd0ca6471c25385590aaa2c4c350448980b2003c3e186a909ce1222501c0591fc21b9c92c89f59fb2180c4eec55d0d41276e382901c8303089c05581ab0302463202cc6bf00b1275e2ad86a0939b02ac02692348c3700740118bc485270a4c786861d1df10a4e30c861b1e0501fe149882900fe057a4e2c8650666261a4c6c29d004e3e9c5a2405980b226324d3c021103501663c5805904ad268618d8e62933f150418290e520ad26760138d0c93371e1c3c18f44932b1e0c7a0499389fa00845a14991803a2fd24c6c0590af626324c7c3151cc504ae444812a931b016476f498b8af63b7a4c3c00f024e0f74205810e82a74634429815292f71e2c77049758f0a3b820b6c16f02da04fc822476b853e48b2375ceb90dd510f621e843706261dac17249718b4601f24b1c50322c124663658447149d1e763cb879d0c0a480a36bc0ad06361b5a3d2c499053e24643d249258822487a48ec5270a52417432a917e91ab0c0c58f841e90f301b4367803309af135c25688d510f2121246ac40122e517a6152801d04c111062f484408543013c15048c5a23201f224ac055092922d62da9076913b01145b64899809e400a44bc70313ad20de2ab8a5e826f1a6c09b48358c12269a415c021142d208e00f8a148fef006450c47ef85fa2832080c03702011f762a08a1c8f9b012c905418380a6060a344c5590d111f06033911082c300d40b047b580ae482a2a1c6f90a85)) (q (ReplayFast.packedGroup 6 0x2dcc6a084531966075c6198049025624ac23c831524463d4c9f389bb0d7e3c9223cc6bf049a3c943e48f5288a71c1402c8eed16e22dcc6a0829d0892029c1a780491866058c2108f251b762d14441891b049a3d4c177850326a50ff638284490d5e227c382805907fa353c693847918c228745ea801d009205f4229831524460b8c40582e90c6a276c69a4453809201642348b7511160da443f8ce50d7e00d42298d3488f3227c693829d0e0a008c0538b01069e33f402180491d8e1c845ea8555005e271c67285e1168a13cc08088831aa2246c235c2ef26a50ff602c82750e0a1124055804f06362cd450e83fd2492224c5b9899d08aa005c0158be7002a30a4934847924b214bc23543fd809e02ac61f801d05360ff259ac31b009e02ac02c8b7b2492224c59a8c9f131a1154639851d17912dee0558cc700463c144978b79870a3dea5bac01d05363ff20b0c705089244540b04b6d80ba10220b0c70516da2c1c078889f1aa62dd4007805916e61c840158023004e15242aa8f37199605846e64b75809e02ac07887051e1226345b98dcd003a14746214b738156013c1a74b718056276c7924b07960e3d5a5b6cf5101e23de25b5c33326912d8e29d90f30b3e3f225b0c5bd00f92d7668c84e7282d2d4e279848b11f51e963d28812881f1eac3d484bc875b02b47e4407f80ca213c88d832b075a01fc1cc8411225e103a48fc91f0b9237823d1c5c916050e4e4278e5722360cac1c883930f45147e28f91308a731afc2de82d120be122c2798538968317448ac445789f2115a377c8ef20e5161e15e867f096a2a9435985870ddd2cfe1ec940e967b13e46824b39a5ae0cac42783531c56005259bc01d054a01147d44b358046282a598ce510ec6394a3a4c7490b622a2a596c6bf09ad2c4617781c6961b14ec9674b0b80b63f3a57ec04904b52bb609e864c95d3236c7ca4acd909231c205ec29d00ae124429d846f017a48944694a9b8b36257a526c0351d4128ee1648098940713e4501427f853a207c7d4889304fd03be49c80ee945f16f48244637888a18da26bc03300c2135a512c20d0fbd288627c861e88a700ac24f85e9054a0d8c2294a1f893e01248c8490d89f62432501c84908ad109e279842693d7013c56249dd903a45da16ec2dd152d1a7e15e84b512ed05b62e48a4c812f0de47ff82d1012e00fc2de816d212117362e6838b0d3e22447d646e58d821b924ebc493222d1bae28c8a968bff17fc375492f809e24ba4e9ccd91c9526e636087e892cf0db499b47c9893e1f2225ecf950a7643f225cc4bd09712556277874314b1181e30386030135065e08882b5032e00522fbc66d0bed18764aa8e7912cd185e02b8fef1fad067e30b861d1c990236046819e8cf7038405d8b211e0d07be544867b03dd26b602892c492d74e743279025034d0b6e37d82da920b1afc2d88fe08e5b129c2a4868d120a25aa37ac72d135a1bd206dc03901b5152e2a589d6935b1ac4969496b8d4a117a4a1c54d13b924b65018fce920b002427686a9090923ee005805908bd23de489870d155107360e681a6906f019c24147c98ec61f22419c0670225202e6a887631a9d182e30589b288d731046098bf908d6306a3f8c4330625122624487db80723b1a067d285019e037a3e4c46924861f123d3c707056f28bc15b87ce8efb1c143468067250a15641ff90cd159a1a24336862d24b21a8c274917502751d567c08f850ec63dea25cc4b90d411d26005805920a11c064ef83028cef1afc01c88fa82770ad409d91ed08664762304c50d1535178648988671551155e28c84b90066431a289d0cd0ca24a12274c06b0ab21df428384830bb21a8222cc3012291115e47788d109c216747ce442ba4e61c1c45b89b887f71b1c3f68b31090d0fb62e58904838f00740e341ab83562bf2110c7871dd106ae3f88837054a3b020a8c50302a1060647a8f0682a3498c22840f181e244b2080c5130a121a82078c3ed0aae1c0457680f304421e9c021806d00d6018458584ed0c1e04040788181034206ac6e58c41003605420d5d2130a1e32ac6d98e5b07f634d20d0c9eb1c49060607881010f4e01ac0c089191c49060607881010aae1e9c585860f07da018411080f315da06045ea8c0118822f9c1fd9213179106063d3806107da088451280f10202155c0798aed00da010c48c81519cd635447c08dcb1d9a02ac113838b035626b2078c1010d96155c3d38b0b0c46189c03583ed0e0213b421586a1161a13cc0798aed218219dc0308043044206040d080f1123205441fbc7831ab905462d483f70356054460143f7943e089c6c8415181560542078c919020226542ab87010f4e13b458586230c4e01ac1f6842b0d4206840c086cb161a183c0798aed218219dc030806d00860884274828308b212042e0878301e106861f6822102021e0c48c8dd483030fb411087a700d604040c089191ae506062ab80f30f4e01ac080870109da01840368aed03422f346808cf319e2484c596850f18aa33fc0c082e1814e345a0d0c55701e61e9c03581010e0213b4030806d034237746f28bef24262cb42878c7b1bc606040528d168343155c1f682210f4e040438084ed09e6018402186cb015605448c3818180d6246470a41018d96155c3d38b0b0c4e01ac1f6870109da13cc0798aed00c2) (q (ReplayFast.packedGroup 6 0xe428884a908ba4a6c2d9821e827702ac1fe813b002e009c3c58c1512ea2f8a09dc90512f5037e06880cf0646033c41980d1011a145c34680f10e0a037c3c58d2d00562f3c6958d29093e04ac49593e681bf00ac078870501562dcc0c8900a81a3023428b868d0f7e03c4067827500c200b42298a1d0966122406f81c50e0a09d409d80d1122614bc08c80e125e602ac0d5831b06ed06ae150829d127504ee1a482e281bf12cc34d86c70bfe2af2046c68d01e2033c13a8705011a0b341ff8067219a1564942872b0d461b1c279860f027606ac06f858b0a12163c2418113062a06e41c78049185630bc5e3880b18590e3e2e0827d10e6224c2d188ff0b41037e38283ff0d8e1cac94285130ab2433403380f115aa14b406f8113101206e49188e9e82771a3438282cd250a183c86684f307fe1b1c351872b0a261564033808d0aaa033c0e780e1111a010409d81010d422ad42c78483022617047ef85a310e606e639187cb25c904ee033869b15aa14b409d8113156617640dc841f0906068c1d58603135d0b3604680cf059a0c8e024804f144d0b36346808d019e27d4382881506460b3415a432381e21c145b980ab0a4a0ff453e42cd814e407a15ac34f103e285c5eb41bd871e40c20c8c3fd27bd0236346855504ea1c1422481cf00c202341ff90cd0ab2144c942872b0d8e0b3408086a1156a163c24180df032e044c15a8191005e0c8c05085bf03790b36382872b0a26433434d84b3125e14b20dec2cd07660eec525408d8d1a155406781bd011a178430486f5009e4bca37ac1bd0e0a205437a8c5b1a6e008c4e846f58dea25ee5b9897a8c0300bc451408d819e1a3413a81bd00c2155438281cf0d3612cc32f8815038a005c0058033011a1804029804f19ed180634d865f0c02316c4e88d368c0303c45b986011e79071604d809d038a2824166460196e614dc14a924b12f506f62aa80f10e0a038428e8815037a178427981010c02013c53889e519d529c62d4878b18b22d5c69549e598a6339c674829d10151806300802b14e216a44f2910d014e23440958c6294e3314c67389d1814e0d3a300c02b16e611e42d48eb6837b038401580f1039e02340de860115ba0d3c80541bd80a6013c5ca408d80c217640de808c8c031a6c32f80e10a3a00ac3008a7113ca029c62c8c6918c60da44e849e580560d3c4f24a718d263372300c4b300c202ac5b9831b103e224c13e8295014218040de84830a5e1e2c4218e0492eb144425485b308b924ee4ba8f3e819729c42ac90cd1276032a539c049144d24ee14e829b27bd20ce34688158d8e24ea065c4f300ce1a3c0708ea1019620cc15a83150bb2120c24592a908a20df440a88c894e31564347845309662cd23bec02f01391cae38292850c4e144c2ac90cd00ce1df4395848293eb008c00e872893cb1e0c6ac46f5804607aa28bc70513ca145c909911f24460c1c3e586f4937701245e949838e0a00e428886b5130524ee224893a933b00e4288925909de1ad4386845e8973058c25c88fa9307291c554890b08be189c25d86a092fb1e2c64d48a58b520aca41bc03305511f2605380ab18b91a3676980ce8ce319c43464733807219c2387c7851eb51a3635190eb007214444be92588d13348c60b80ab07f919c635190eb1fc2496452889f489d32d2c338855f045a2194199905d0ff61d6a0b0c78b1de5033e0b080cf160d11fe0158ede88ef1e1466640cf8d8e1b2c351870508ee11fc06790cd09d248345b993d289d33c1478484d91a4d11fe224802b0046009c00e8cab18e62f248ba84ad114a08c40308483157213c2067c47f07ca155423f8705039e48345b986890e66019c2ac80cf0a261c3c346872b09d204ea387ccab0e1e30a2067c55900ce09d416785550e0a112c59080cf0a122acc0808ad5111a044c0208965083d1cce5b98c6117aa1c3e0538049069d033e225829d09e61f0c81d80670ab2144c41b852d0d36163c2c680cf022620240cd83150e1e0e1462287c91f011c3e5398a710e6629d2344c705241a2dcc14e855509e6073c38782570d1a143c39591750d121f0a387c5550e0a112c590851d0e1e142408084b327a624be344807c92372bfc20f90328aab1554107470f80c20a7427987050f86156428992850a5a189c2c78113056a1a6c19187050a2614b42c780df250a189c2ac82750e1e20dc0c880a1059a0ecc1dd87e48f8731844058d5088ff13cc7828f09193e0a7401180a710163c1c2878edf09e61c14497850f1dbe1c143e1851d1b4a267423f480b80460bbc4c147c38e0a19ec686847f869e349c0298559250a380c31381010966176441b44778d8e1b2c35187050f7e1f0c48d90cd09da14bc23f89bb08ee005c01580271d8e3cdc69a89cd1bdd11de36586c70e0a1a8c3e187bf123613b423b87050f861efc34d891b219a26ec13a8d79252a2dc4167920d053a2dcc69a8d53101629dc5ea49bb9e0a3c2476f8d270056136248dc9bb12362dee0158256923726ec28b84f316e2483412b891b176d2dc634781cf08a612cc33d8f3316e634d42ac8b35a5324d024ddc51709e63c1476f802b0cf6114c497cc1b1237012499a88cf02f9227e055892e88f302ac027919c88a7018420443fd85361154756416188921c1488a870508921abc0b083fd1ea21c14224805916e2) (ReplayFast.packedGroup 6 0x2db404f8545064506ae672898d1a9d060e0c38111011a015c38285170306349c78381ab1e0a0bac76f851124b213bc29782cd003a306c34187ad13423c220d5c7050892267476f802b0542306c1188e03256606aa0c1c1870e0a060c78282cd004e3692166cb731a4d060e1668187022202340e7878d0e0a26740c18edf1a4e1c1415080570156380c1e28887163e112460d8131013e1514292409f90263fac11f848b013d04c614a82c904be0ba43bd409f801e002c58f809f013a06ec08c8131088603f41e78d96859b04440c3808d00ae1c146d28d27004e02ac1e28813142e216460d8b6d059906ae69385ed1e11061e088808d035612ec3c58186843f11bc0c8c8db142d061e01a8705039e087c239801d03221c142848517163e13a401a84491352015c3718ee31dca305448d8187086214bc4c783dc88e71c142848035089226a428981910a1200d422489a901c602cc02b86e316a22d340be807911b63054239852f030d144e38281911bf9142622582eb0dc5087e4c18705043e15ea25dc78b0356044401a870509761e0c0c88ee68977023438282eb0f063c4c04681ab0f06112428482311c164acc25d45098e0a0a8451b44bb811a00ac3c18d2f0bda3c720d5c78b011a04440d584bb039e1c1406d857a89a70a6c72f913889771c1410fc44901c20a840eb8a328357044438281ab0f16087c01580270bc9087e10f857a88b73b845b98d20843f0234088821f0f06116c7458d2e88b7237446884730a5e244c279910d0b522b4a0c1c02b004e060a10fc57b0e0a038415087831c162db451b40db8072144492c840109de24b408180da83ab00ac2bd41ab80720646338901c830f11245a481d683072f9446c8b6d1ad10446088818308ee044464f81838f160e3c088c191011a029c0c381830356056c01180570e0a0d3c40f8817110e20ec08887850a123dea088c02302223c120d5c08d0322060c0c3805703561e1401180a71036214c0ea8dcf0c063e020d5c057014e008c40b883b103e221c382834f1b4a3c140d581119e0e044428941ab8e0a008c02b80a7069e3c14287887502e6183c60d882b09a625120c1c187032202340d58057014e008c0c187850e0a205c41d881f110e2084468821f00463ce47c082a10a060bbc0bb8c4524da030c14a805b005e4eaa10fc7051e7201f42d18fd90b6a46744a185728307015c4098859103e224c41088dd028a1c142248edf0542306c02d851528263c2c0c1854714ca06a414a848b22c906ae0468057030e06ac3c2821f014e008c40b883b014e008c7c08dcf11e63ce210fc0a70046206c42981d59b9e01f41b48d988357008c053881b10a6205c41d8edf1b4a087c0d58da4830f0644046845b0046029c02b87050f060d3c60f8023014e015c40b883b0f06207c443878b030d04461778110830f008c0c38f1905de16640888c22830f1c1435a850f03aa242c52386a10976061a22dc68d08b51b8e2248ee101c20a8428a8c1c8d1b1e0c3c5870508923b9c07082a10a2a308a22dc9e108b61e2c02b87831dce16a43f58f1888b71e2c4f08023014e015c40d88530f063b9c2d48ff11f99061e534845a822300cc0b9916f097e016c0b184f30a1a030c08c91810c0e026c1648943030e0442301c36906b9162e9598f36835716944b88f7c832302340c8858b0356180c3c5868d002e009c00e8cc70dc61bd463046e38dc62f2237ac29d00ae089c1c18d631126222c42e8917092a05fc63985ad05a2122c37046e3a7fa3b1c02e8c7e8d1b31843828b73198d180e2c585ff871e327a2c5c0a7004606ac02b8705069e502c0d5878b0e0a015c053802306ef1e0c1a78f12835706ac1bb848988ee327a1bbc3ff035706ac9ea93d10357029c011844900ae206c42981ab09121e1495985091f0a06e41fe8369188a0ddc7e644898046015c053881310b2112416684890a4b4acc784448980ae008c0538817201e151418d83fd0a6e47c407e84891835144e7838599183506ae3c581aa8a13056c01e85bd145e0b441cf848b156a279c8f841ab8f0611240d580570046029c40b900f0a8a0c6c1fe85ed0a6e47c407e8c230912382a0c8c1910d3912a614e817689130a5402e848b023246021ffc78b071f1e0c65343778b4645ba0c8c705011a0a840c88a370e0a3254150c02b00ae124c4df8a1683230234382819105410d26015881b10a60da45b78fcd05de168c03e8f7685430bac1a482a128150d2605380ab18c50bae015805705d50a860158057103e1e0c44388930f163aca130c5d104c106460c8808c819f033c5b7419183221cf40c893d50056015c4098859103e224c22482a104620b343c28e291c720c8e9598f84859b3c2c701838b09290a860158705089206e4150878506d233345b782ef01a23e02150c02b102e20ec64f80d1043f23cc78341b99d1a36920c8c191014e02ac80f41918e0a11243c193cf0056015c0c88ad10462251c3c585ed03574acc78e4191805616a43c5919d194e140c0688f188277233406fd1771e15034688a86a3005601f43f185a308f213cc075808105d21b8c83f8b6e819f0d8c21f40cb92e24672046c705039e033c346808d0f7e03441ff87330c720ffc363802b019503460e7868d011a1efc58f80d10322037c41980cf0e0a4bcc078813b230625ea0c8c69b0d2a)))) (q (q (ReplayFast.packedGroup 6 0xf847bb851d01b631021f0c4fb232217c417787df16de0f8443443a789f62d0c02793d086d713ec1a493d509f625c423c434980e6144c30c89711f650bae0278b4281cf037406580730a26039c6a382eb1ec61be4027844701a224647b08d0d1ec90bae02780071072282c44382ef0b32140c4b18177018630dc2458295023201843be4205888e0baa073c073040a037406580730a26039c69282078f0a352a073c0071072207c443844701ce0bbc2cc844f224205dc5b785a303fe0a741b18171005e0e5461c40e7961225c423c84f301031be422381cf01a201f435c80810fc624642dd80eb0e4a039c31840dd80e60374027820719ca31846a3834909fe0da469343498b460d2403e8d511f46479483943498c22185427d8adb15be1ef42d185ab00fa35447d182ef107620f441c88831266239413187190fbe0d041b58576840f013c0398513203e013c102861909f614242804205809e128a06ec0cb088e01cc289882101ba08146398c9f197a0da44c6825b198e2f2436380610db60934664420580e6144c41088ef000e20e440f89330f7a0e9c27d919d232217c41a483411f460bbc89084e1200e15d43318af90fbe081c1029140869301cc1d384fb233a168c22383ff00fa0d2478343ff80fa372a1d3c4471df237041a4c98d072a0d22115ccc914f21be41118a071996136466340dd80e6144c065822b01ba0e9c1ff40dd8a26037447144a38f16349206ec00710a220e440f888701ba128c177850302ee3e8414e8ed91b861c1c50344a39b8a229477e40dd839e23141e080dd115d0e9e41086ee845701cc289861911c618643078007118e2144223859d221a1fac279822b0df202047fd8d2519c626346a4422b9b8a0acc43b4081888e1be4068824d12322a2439787e301d6020420687ff01cf1a4404240cb8196039c0278d4481cf01cc289882111de0e9c0738cb320e63d1a0eec25b1386128a073c513103621b40ee882111de23f400388c7039e13c46588ab718ba09dc65b88c500fa0f042d18afb03c2077c88691170b4208ac325878301cd13c6289882111de41cc69843a780e6144c41088ef028a0e9c6598d411e8e13ec30a8611233a46442f885a3170a2e2403e85af1ea6240c8cf8340874f186469840e78af217ac1d340cb80e6144c065804f14be34fc6a08ce109f6039a065c0730a26001c41c885109e215642d98cb31e8e3e8c27d80cb1ea516ce30c85a919623f341b48eea8ab336e430c8dba89e3144c41088ef000e2144278855906d22dbc2b9878b196515ce7e682ef0b4616a403e8f528ab336e46dd8c6f04ee13ec6de8971121d144e05780ab16cd13c63e484f1009e297c69f8d4119c213ec284c5a91f6513c67758c9b1dda368404fc4fb0b52243a039c09f00e64e2c039809f1d0d12e602d81c4894b013c00c811b09320a7c19e4073894a01cc06bc62d025203cc06b821e88e7012414d8b7506b61dda039c09f00e612e413a847327fe09d42398e4c89d30bbc32d859889773c2c2e8838b21d912e610f84a5894a01cc04f93fe894b01cc04f8e4c859f3fec776409f859e027c09485110972129425d863881af0f4c939927f021a035c0fc44bb889204a427980f30a5e03843da81d7146d12e6167809f0252144407984b90ab24ea4070845c89730b3c04f84a584ea11ce31680f30e0a0f4c939817b25561f5c3a9833688bb04a44de80d724fd10be01c870d0dcd108672480f11ca508be11784a511be21f20e2ca0d00c6071205bca1f119202dc998409f813e0f621eec14122150bae363902c859f027c10f83d8854318b44aa8980843f04a4939927f0e4626020e2c55f112e4dfa0e1cab30886107c5084187919e4cd204fc78b013d044618182e5068a0cdc217870082073a640128c9080eb155403a40db809e0a7c38e409f80e602369f48e8680eb18242f040738206044403a809f0d36061c046805704ea1c140e7851700e600d406d81c509d24a540e182cf05420a6c175851124b216cc297845d0916087a175c4651e6a3ccc79b84c9093228d2150c9051851070e224803513522c7c0e1809e838b260c12b40db889200d44d48b1f013e1c1417582a101b630fc0e1c42112ca246a06dc7050542027c0e18bb680e71c1406d8257163e027c34a82750e0a0bac15083dd187e3724016805b024e4b041b481c5256213cc24582e900e50f7638282a107ba2eda166c1270c0d040e0888075030e023404f868f0d361a5402b870508e60b3401a8edf0a2249644c1892d097214bc0818f05183642cc4f642cd859a11ce04f870505d60a842398c1b03863c12239cf05039e306c1eec09f0892075c5498142859b073c38280db1dbd070e26181c31595060e1c585d10c2d027e382809f09da13c431387e0813f15744a187e1121501d60c181870222023404f8075006a1c143c283dd00563ce203ac0350e0a01d41668d4f05d60f7469a40758e0a26749e9878500ea3ce204fc18702221c1404f80170056009c6d983dd8ce2276a04fc183030e4f4c04f8183030e0b36382878502632dcc7bd409f8306061c0888705133a095c0c18187022202349e980758e0a0a8458f80b300ae02ac3c283c51026205c44388a91fd621644358c450262027c7148383044e2c0446688bf052e0c541818653078214bc1b081db13d201d407d409f8892) (ReplayFast.packedGroup 6 0x122c24a87510b5a1b821cac59506d50e36113895086d711146e0853d221635bc11389511b9d0616013802301ce0dac3d88023004e0dac222801d00023d4414e910b1c32089c1c18d631126222c168885d122e122c0c287510dc217bc3c2880486d736ec1028c7281cf17ec25f80e684530584040801d1836020401381611b4a01cc77c802b1dbe111400b82291dda14f42ca8f05053a442c78581831c0508a622290b482c3020400e816104520cfc30c87830f16308c1f68e0b088a442a1a4cd631122125219fc78b00e603b2115c325155e110a0b0c16101023b4c3659187045105be22386ff1ff50586040801d02de04cc0b0822b040a28c2115c023201105be0398d31003a08ac102816e8457008c47141338f1604ca114c02b0c7104ce30c801d0046000c0008305063615043ca88e7044e08a47f58f97127203f49168fd30e7e160414c8297024a1e0c1c68846810304cc04093d48263105c58185eb00ae204c7f58849128223bc29e8edf1e120c6c5668a1b0e7e03f427b84f90c2a24f2040c08100e604cc706879f00ae204c5818f9704560bac37f81310f0a3c143d5895285d7105c245879f10921c1c4778a3901ca0bac7c08a211e710bae477861f0f0a3c1c27c8ede81cb25dc0728a0907762acc22183250fea27ba115c05710263e5c7f58b030a7a1ef415a822b06361e1478442b59606105c2f5805710263fac424894111de14f47c2831b159a286c07f87410af218444b6422b8b82015c23289450ed203fc1be838507e208949c38c1a826704cc9e841bd82fa3bea099c073010211844754081826602049ea4133810204cc3838b73281504ce1ac8b06817f00b45528abd114619d4099856c8103020403980bf037a128c9f2820514e61c1c05782b4837b02fc1ac93e4817f0204039804f0156206c43680bf05660bac223870716e6081411583490c3206f401c801500d61e2c0558c1d1c0a071c19f86dc837b02ac027870716e6208447781bd04ee1e2c22d41bd888e3e2c36581bc86931e2c77d42eb8e0e2dcc3878eee85670d647694205888e48ea06ec6cb0c6d02fe0398081017e03743b384f305d5037637c8b7312223bea05fc2051da5020603985130102037405f82b31a82351c6a88c6109fa0d245ea8061095a17ec6a7829d0f8605dc6a98887158223b4297834086932c4463042b3817e037404080730a26013c1a482b306d60e5464f827f198d0e56027839509fa13a41d38c3f04fe306a1d3c2ef103e001c443883902ee030c14a8914872b3d8414e8fa702ed0dae7bb84d906d63dfa1a4c04f19663d4c1a48f5104fe3bb21a4c0731e8e13f42748c3305de013c25f8eed16de0da4073c2d11b7502fe06e808100e6039c1a4901f056601cc289839507ee0bbc27e80bf11ca20e443f80c304be046414a924b254d0e5603984a28693144c69f8c5d1a8613f417782a3038e010c02980bf17a633e44728033107221fc7d180c302ee338408c829522ad039e06e808100e6144c027881f1042224c47780e705660d241ca830506d6334413f8ca4872b07741b58cc08693013c40f8893110e0d241b5804f0546208447783050f163c5a1a4c1dd06920dae365918686933dbc2548f6a85671c1c2f9422b809e2084477830507fa05be3c58c1881cf013c06e808100e6144c073816f193609fc65a416f809e207c443816f0546346a0b7cf4b09523d22073c04f088a4acc073816f1971039e289804f104223bc073416f9e9a0a8c7ae40e7860a227c7a783851dd5037606e93d501ba0204039851301ce122403985130df2111448c8ffb08fa343444c8b791e09039e0278cb31dda001c428807d0b4616f41598dba81bb0204039851301ba407c35d8445009e2084477897d01ce0c1420e8ca50f0a335a073ccc30f0a327206ed3d1010201cc289804f1036208443688ef01ba039c1828619039e01f446289190b7a0f047ee83a881cf282c449816f01cd07ae14e833a81cf246407381dd9a1a3bec4838f6c82df1be42f940e79dfe1e147b940dd8a26013c40d886d01d218640e7807d118a16f41e08fdd1b7d02060398513010203740738f2519563cac69a8f3509fa13a461482ef009e27ac0038887107205dc7d180c3052a0a746d981190c023cca073c51303d6039c6998d3909fa0bbc15180bf038e014c4728bd119ee20e443f8fa3018a098c66f81ff06c600bc3d040e7809e208447780e702de0a8c4ca416f888e282c4438f2f02ee0a741ca8f2c81cf3c8c79386192701037604080730a2603747928d35009e111c37c8ffb1e6609fc76f40dd81024bcc04080730a26013c41088ef2752036c1828919161d036e6b68edc81a327f480a922c819725dc4d280e48103032c039851301ba036c04080d118c22aec65e8abf1992013c4f584f91036208444384792322216c47785a3091617c427090750c2a184429785350a82230466588e10d962b040ee89cb090200241b18c7f0b822e640b740d180e6144c0688c5f18ca13e45a180490a3a2f02068c447009e208447788e304ee0c1453c902119a50206385808104563182040c07301a2144c1a484f3203e013c04040d18df2111c2898c5f009e034448c8cbf1a1a330206dc0dd0196039c1b583a701b64f52067c0cf000d036e03983a709f6144c23c8707009e001c4168a0b1266051422387bd1ff6)) (q (ReplayFast.packedGroup 6 0x309c28e8f2305b2233414a8fed1c2106161748fc3052a233461d8fed1c4102ee05d90630009047693f82e9038d02ee002807304aa00140408b3f0176013c3c289e31ba502ee002808101762cfa072c48b01c902ee052804f10263fac1ac80bb0a7a1c1c1e99273062a03fc1128111916e030e9cc81fc8177029402780071072282c449882111a236c45798af524e649fc27d831505d20314061910d04fa0a045b783df0c8e047414c838108590016130807301022cfc0028111088a00740138023000202ec0c281bd0355032e4ae80cb1da106f622283d324e62574768862b082a26ac4b441b389e6172c53d41ab888a008c30d92730a3a08c418a8c9b18fa14f42ca8ca1053a148c2e58c9e830b327460c816187a649cc4ae8ed10c5610544d540bb888a368c6368be324e62b8c10283151ace368429e81610176369a0b0c6b5104a224c30e82808223007401380230056000c0008d211dba305464c8d9f040a3b6c29e83d324e6257476883150c1e089442040cb8c5642da002c07301022cfc13a80cb02c206146948d251a560a7438383d324fe278c17480050086015c024805304be348c5e78cf5110e111c10283dd0222474c69086cb1e2906160408b3f009e278c0658f0501960ce20c1c29b183905860b0826082df1be4075884b09e61d84873416182c21be4065804f015a05bc1a78f0482df0584056804f0df2032c1bb4161819601cc0408b3f1a4a3bec02786f9248205f45058c9c8197020459f813101960584939927f062a05bc130805705d21bfc0c18f0b1e0e28e476f84f90c3e29ec47387ab1f35060e29e80ad00ae14140c2818309a61e0c7738c231c1611141ee41858f463c620b7c18502de3bb20c2c16f1da5060e0568a0282c304c40398081167e09d40b084652646060c130860f00ae0eb20b0c13100e6020459f82750e0e060c30783571a464c8c02783ac819701cc0408b3f0d6205843b6927324fe4904752833101961be403e87e320721c920c1c3d324e63d6493f41338fc61be41e9927304861f4409987fe82c309d4939927f068a0cdc099c6f905f504c603980e781da3be205dc29d030636b2040c0bb010201cc07381310266074c0b0801d004e04cc02b80af001e002c29e878b030a2b9c1c182271ac60e3444988db108a21740f180fb0ea2122c08c81a9013631120c2c53d1a0e0e347bd41618266015c057816104fe4f6a0b0c13308c206ca099c13304520982099c1331a4e02bc02b878303d63562099c13302c23c12099c417091614f4057884911de237407086191292137427988fb1dcd04c603980810176039c0578131000200ac00e8133030a350469381ab1a6a1ec45ea4185a7a204ce098801d004e00ac03980810176039c02c81cf02661e2c573817506d6050c07b81dd18861ec479b41338262009c03980810176039c02c81331e0a504c14e81851e12088c77641858a820c6c125922c826704c40138073010202ec0738133030a0a7415a8227037a3bd402c82231e390ad602c85e304464a5a0c2c13100e6020405d80e702661e0c0c2413182624f5a130c43b1a4d07ae383834e826302ec098878b036705849064131810202ec039813101cd061605d808100b206141118f5a830b02ec7c741318262058402c8eef03ba3c42098c0af009e208447783051a1a3c12073c13101ce009c0f58d47036635246928ce3053a04f467d83830b9606120f5c02703d609847b08dc1027a38747b3838306910986013878b03d5039e09880e7040e015c0558261027a0cea098c131004e0ad40158027003a1e2c175cdc11e8e3cac3d88c36856b34940f5cefb1df2248c14e82271e0206f63098fac8263039c1038059009e02ac40f8893026206f40f581dd8d96362a0dec1611ed504c602780ab103e224c0ee40e7837a349205dc08100e602ec07393d681d314ec74240e78026039c01380e90a7a04c41148ae706d60e341914229826214f40139413044e08a47854131804e18641f68a8081d3039c00e8027005623ac6e08f2b0b2a30da073c6d300b2002c06d846105d603a405587bd01cd03a602b80ab104223bc46e839d0261039e3c282b481b723ac70640bb810202ec06d8d450c8a4bd205dc08101b602ec07386450d39039e037819900264acc1c240bb810201cc05d80db002603a401380e70c8a0ff43c58def06d6162a1fecedf026605bc77240e781d2009c1fb84290f16039c61943f7982e3b6c2ca8da081d3013c057882111de03a4322865d182a3b7c552852f1d0903a6027819901d10fc62a0907481d3305c76d8eed0a1605ca06dc0e100262c1c363902d0cf502ee05d800f0016036c25580e88177004c0708f4701761b1c8168f6287c3014c1d3c81d1f590e567028fad1e2506f6055804f103e06f21c2c6891de50dae2a089cc84c302ac02788131f2e0dac1308d631ed90dae70f8e21070a254a19dc8131f2e244414e833b131a371a0f5cf4f03d63d22114c5d10716217a0dec707037905863838b72810302040b093d4830b291444a4161a7a20206040801d004e008c0158003000201cc0b08707030a30dc5f38c29179211148618229075230ca114d01d08f60b420c2c22902c202040138003000201cc5bd818506d60e541d383a98a7a14e21d3c445003a009c7b0829d221638741c18d631126222c168885d122e) (q (ReplayFast.packedGroup 6 0x2bbc64f418f993a2bbc7754167800a059c0c7801d004e008c01580170372069c64a41b9995636cc0408c28836730cc0eb8cb2831f00140c781a702ce01cc59f81b300ae111470680af103e224c0dc803d135207743c28c45129a38a20eecc1b1e16380c14d85468373015c0dc81dd0f0a0da412d8c4483bb015c40f8707142e306a0d9c18f02ce1c1c2f98b06831f059c52181b302ce01cc59f8e0d015e063c0e3c70700ae207c50b8c94831f01cc0b381b31c1a01cc59f80af000a1c1c02b8167031e06f43c281c70e0e2084468881f12661ef47c2833305c60ba45b7836706d23e0427c88f10fbe46442478868838f1e1456684f91f0106f602b882111de3c1c27c84df159a14bc78486c506660b8c98987591f8a1dcc189418f80ae063a072c057036a2b348c880e51e1106d627984fb263e327a0c7c18f00fa0d8c2d181b516dd06de02d812727c22b2a0dac427233906ce383835702ce2c1a0c8c0731df1059e3c581668103016c0408190834f1114317416587820b9418182e9062a0594131418f8d661f8c4628797079e1edc0e1413b95aa044a040c13b010105b60b68f00830b16a46d540b58c32015c05a8b43089a2a6a0b3c073167e00140b380010006005c0158023004e00740c281ab0c3206cc0d38445031e3e7c1fb8bf30b963eec18f8c20834f32640d38c148367018c3268c99027630520d5cedd193a2c2c60c41859b3e31b45858be282cf01cc59f80ed015e1c1c0b38184834f016c0c8cb1f006a049c48d81c11475063e033876e830b06143c1884911de03a4773831f1e3906161ab8cda82cf186405782b310921e0c05a84570b4601f478c41618092286209dc063036a049c04c8a090592017208fc19115e1033e031807d0fc623142d183c1079e16840f081c30b82089482581a6818b02bc42488ef01d2186402b882b05460f0443288c51e2d02d602b88491f92240446885a108ce445a040cb1f00c6049c95882f900ba06ec51d405d963e203446a4005800a4f549e8800581022cfc002813f00ba009c74880271655017602e807301022cfc00280b5009e06140568166816b01740398081167e00143c5804f018a02b4067405d80e6020459f8005027e01740138e91003a009c015813f02821e2c007800b1b3e368c5f18d67095605cc0d983c280bb01740398081167e001405a813b023e02b4767411f82761ef40c7816124fe49043c282e91e72047c7c041618282058209dc04f1df2295c562889301bf49cc18a80de816b01cc0408b3f000a1e2c05a80ad01d902d605a86c719d901760408b3f000a04fc02e8023004e419202ec05d009e01cc0408b3f000a06ac09d8167836e013c0a081eb24e6059c71141b793c63c120d5c04f015a02944f18cbe827701cc0408b3f000a01743c5804f1d4e033e40f8893028207ac9398e05062a45dc78940c593c63bea02ec05d00e6020459f8005027e03140678023004e31ca067c00f001612ac067813b031f013c41088ef11ba003c00584ab0282016407b839d02c338740b39272819f04ec0278ef9193e295c776853d004643cc87a8412818b01cc0408b3f000a01743c5813f1d4e0314011802718d90316007800b095602d6027881f1126208446e814124e60c5407680b512922c0c2098b92816b37fc8bb8ef480bb013c0398081167e001402e80c5019e058409d804f103e221c09f81eb1b9202d479940cf81022cfc782847f13c50316027813f01c21e2c6cf8ee1004e278a02ec04f00e6020459f800500ba031406781618056008c65540cf80ba04ec02780ce827702b40528cbc819f207c443927f0f0a0ba468c8f3906d23f8a062c0131df2327c76f847f015a208447789fd0a49017609f814101c21e2c0278dfd1b3e326401380a524e60c544ee8ee6800b01740028081167e03143c58445003a009c01184770f0a2edc0b08dce818b017400280c516f501760678081167e001402e878b009e1e140c780ad158a224c2229273023a0c54622813b221638a20c7c0731ecd06164f18f6080bb0174067c005018a4f4a065c3d3019649ca02ec07301022cfc02e8005019e35b41e9927324fe0ba43c580ad009e0614a018db2830b02b4027803512ba3b44307862b216e252c4d88fc8823f13e4056804f13d62dbc8c8919d12660da41b385f110d21f7a067c0cf01022cfc93f82e900ba490493983d3015a013c002882116de071c468836306d21e143c58dcf24ca19ac4ae8ed10b4618ac20a818f1f3a42dc86c904d1881033e0398ef1000902ee0db844280bb001402e80bb015a020459f8369009e4e22062c78b000902ee002805d00e6020459f80cf06d2013c0529388816b0da405a8fe280bb02ec027800500e6020459f80c513c601743c58cc680bb033c056927f05d249cc18a811f09a623343c58c7f00ba2f2208fc7070f0a0d5c65d40cf8f1632f202ec02f036a01747f68565059220643899058818b029405d804f000a01cc0408b3f0f7a0614062927324fe278c08e82e9023e2b1c27d80cf233a00bc2d1807d1891047e02780a50e0e0c5450588930f0a204c7f581ab06ae3ca429e8b03082e1da446680fd01fe17ac1c0811f0cd208ba0d5c0a5104223bc27d89fd019e003401792b3189903160038839104224d427e82ef0e36083406241859416221c052927324fe04743c28315030a) (ReplayFast.packedGroup 6 0x2904082413b800a033c02b80e502760f4c4f1802b0046009c6fe8c99041a367a09dc073019e039406f8b3f016a15ea06fc70700ae3b7401587af0256237455040b5805602bc05a40cf805e001406f81a702ca019c7e7861b020a033c65081611789033e00280df034e05940338fcf020a186c06781611465047603383330ac6153c09d40cf800a037c0d3816500ce3f3c08280a90c36193401780731c0a30746d380490536454440d8007120221b443f811d02ee2cfc78788610c32033a082c61b005e01cc77d8c9d020a30620b2c02f00e63bbc7758c17021700740b040df9da6042c06f800500ce111c00a801701ca05840b28a3282c31c1c02489e3167e02bc0b0416580ce111c8d6838e81bf00140338447002a005c383802f00e63bec76e8081193a012452680df025616a44688a90821700140338447002a005c0178073021638046fe8e05015213ec14e810517e614746b385a91f66443430c88d1167e222491c927e821700140178067088e005400b8339020a28cc0398005005e019c223801501120ce4076829d0f063c7407789851e310416383804913c62cfc053816081df1ae403e87e3026623141e781c30376412c0d1896b0f4d022603383332266158c36c85d90226022460640e5805e0ce206fc0731b4502060c78c18805f001401780ef01be041400080030056008c013801d01ca052c5bd8081027e0f4c0b2408182ea042c005814304960c7c62180811995052e0138ae68217052c0ba810b027e071c3228dba8217003c00581670c8a30cc659916f097e02040854167801606e20a5c4db0c8a059a082c02f01be03bc07281bd020a080c59f9417028249cc93f836907d2052a082c1bd01ca00bc06f80ef000a0e0c0828b3f07a649cc93f8865062a0ba43b488931636236c1b48b5d1bf104161c1805700b2004c0578b87119a2c04409881f11ba250414c829710b23b243c2810520620d9c3628f850a762b347ca83191f9247c42bc86610b8a18444618403100e1cea101c057015e001c4288785191e0da4646820300260c8a101c0af1092250446e80570a762b347ca8fc923e215e433086110bd6242440388010e75071e6dd8b211b6506f6072802f0e0e01645038b0682cf37bc59084da82170b3454540e58f16037e077802f000a042c0b3805701ca2cfc52b83d301be3c2c43288930ba22ba478440e581de02bc0e7816700ae042c017800b000a03940de88210046009c00e8c9f1b4a020460d41bd91ba23bc088831f1e11039607780af02ce1c1c085800508fe3b7c0e380e50379059e383810b005e004c167416598e62f9c25f8280822314ec8f58b5308dd042e017801301c203bc00292b30222042c0988b3f027e0f4c939927f062a0ba43c182031b5a3b9c78e84bf0502009c29d8ca7015243ea098c5cb00a618640578fbb1649044601780130e0e3fec0778cdb00ae1c5c05781d1004e1e0c41088ef00264acc0748f1c82171e0c088810b005d0446017810d8f060384773410b8c8a3bd2077c073067e03bc7b341058e0e221c44988a902ca0d82077c785026100be0028167021a00bc077927f05d249cc18a83d302160954383835724fe0ba493983150f163c94619802b08e500be93983d310ca49fc383802f083e22dc1fc809990121f42017c02f00b60b240e081110132130c260810503ea07f410a8396822300bc1648b9c81df04340b3927f05d249cc18a80050e0e01cc1ab80ef04fe134c60d8357040609fa085c64d0b7a28bc085807d134607d2077c70706ae1acc0a29273062a0f4c43281a70a2a0b94355847100ae044477c8b5f16b63b7c7848f071e1600ac29d80ef081e232447390ed1fd23e747db848d029104460d385150d5603b43598315164a14ec3c180ef1dce3c6446488e700563e742ce8fb6821b0444086816724fe0ba493983150e0e0d5c0cc82558f16134c5db4111821a059c00280730e0e0f4c9398111034e49fc17488651de206643c58e8d04ae0da402b83151fc61e144408f991f2e1da47c283831f2a170412a8e28821b059c002810d034e1c1c222927f05d249cc18a8ffb056611c2101c4d3146504360b3810d040649fc1749273062a0ace2698968850323541648f708407262c039800502ce043407383d310ca080c14082fb056a49cc18a82e505650bee93983d30e0e43e412a862525690ace29d802b00ae0acc02b802b0a76421c24587830cfa382c2e58523169e0a5427c8f7119450b961e9886502650a061e9886524e61c1c03e8281056b2c94784428180ae0c5429d82810b823e5425e90ed11a6231c3d488f11e310a0629d802b04aa0a04159cf071c0613e45a785d11e150a0629d87830cfa382c2e5899903ae329a101c16724fe0ba49398315000a0f4c43287070b4601f40c281f7040616a411a90f91e0e22dc0fa862509f2107c4ef92a504b706ec0db4185830a3c22101c53b03ee16a425d8e0283ef080c6d2410d82ce49fc1749273062a00141e9825b04fe111c03380150082034c0fb81fb03ea189408683fb236212bc2fb427f982e01248cb425b82ce00141e992730e0e04442384255846a1c9c45b81bb083d04465528aef021a0442125c53b0a7108de00e8a32845f3a8477542298f162eda111c78b186d083611a8ed0840b00bc1098b2283ef18ac11b81f683c719542df41dd9dda))))) (q (q (q (ReplayFast.packedGroup 6 0x4e743800580ba00b400e8027004600ac03c800500e6004c14e8dc11e5602f41758c8105a2122c93b8f66802700b400e8027004600ac00b80030002004c03c8005005e0204062809b00c6069c7098cab046a084c96a409b9d4202cc0ba83831ac6224c445885d11da21fc04d805b0492069c6558205024e13cc1bf91eb05d23cdc12e83630cd6499445a81a90b760dec112817e813730a45e4864d042616f4168817102d602261b880828103073c14e9417028204fc5f38db318e61d2424584ad1b7649dc6e7402f805a007401380230056005c0098079005e001404080c50112018c0d3825680c72fe4614806315d9022675080b302ea2edc02d8f9f034e01c46558b1f024e246c21881c112ca026c9c784c50482164a040c081027a016400e8023005611dc58f8bb7123607041ed83b30776041412b4081828605d40a5405d802601e4017920c805b004c0178079241a01e4039802d1d9e004a016c0130f0a02040248057005a037c03c8f571b9e14746224053825a4322016c0b500260a745a2888710aa22047cb878506d2037c0298079005e0014039802d167e38a4031823507a649cc0fa831503fe09ec0a7837d033900b614e8b45110e215441e878506d202bc4c68afd0086015c383802d1c5202246228aef199a3e8c0778f80805b02bc0e781451c3230cc0d38f25005a32cc10085731d0500b658f802d024e4ac4174830705f23d4c02e84f904b5037e029807901be2b9c00940df802601e40398ecf00261e14029807904f2004c057836915fa0a745a28885114e221c437885511023e5c0298079000a038c06f847704023f340a785f501ca0f04181831506be09ea072c0af06c2077c0ed83810c2a08cc86a817881bf051400981cf028602bc4c6805706d22bf402c8079000a037c5db812705f201740dd83db15960ecc1dd80f712ae12cc3f240df8016004c03c800512c22eda05ac01300f201cc7674053802601e403980df1d9d004e03c802f000a01cc009810b01ca008c013801d08fe3be4782829d00a605d49e28da5193e306c0e78b1f024e047448d80b51e1207047838acb12ae122c5868eec823b4f140e78da5053a05d433c8f0b1dda291493b410b80f20014072802b004e007476f8da51836111428a40e5805e01e478280731df2004c06fc053010103166398db316162f9a05ecf2b197a2c2c61b40b383661114792401380f200bc039801300ae02cc7828a571df2504c057802703d502ce00980791c0601e40398ef9005e3c1402b80050e0e02cc64f8a411dbe00ac05e812b1e1223441998a6b244613e478340b380f201cc77c802f1e0a015c0118080802701e4017800500e602cc06f8eed1c06504c013814514ae02bc0e78f05001607ac0248c1b0026327c58f812725620be4183805d0cf606ec4ab8ede8027380c7828a57015e504c01381eb0092306c1288f09039e0a7402c8013001e002c4c28f0701ca3b7c06284d681cb06d481887e300fa3a7c2d182e92129037e06f8079005e00147768e031e121bfc044c6d9088e1f040448039095a047206fc00501be2cfc0598079005e3bb42238067002a3c14701870707a649fc11a80e5116e07d4069939a81bf037c14e80b3015e1cc403c800500e63bb422380671c061c1c00a8017069e012460d81dd130a03bc78340e5802a005c861851515da327c60d8edf0092285c27d818681bf01e40178f048167064403cc78b01be014c19f8079005e001405985cb01ca2cfc1e9927310ca0c54085829d0102148c013853b168d042e18a88650b963c4429d90ed07163c4a072c0df0166014c19f8079005e00143c18f130102008c00e80e4820b16f43cd40e58f06073c0ba81311846271465340b3867e037c072878300f2014c040801d004e008c0ba80e1000a336c77380b30f62308a059cbeb016631e206fc78b067e01e4017833901be015c040802703a1037e03c871700e600140178079067e0ce414e80e1039e1e0c5d88145004e05847738cdb04a23c740a18251002601648188783001e002c6119175095a03142d885b71e3215844c28483194e062c56540c58e0e155c03e88c50fc61a1c3e385b10b6e3a7c11d821d05ae045a05ac3070a3d02ce25691f31515020638380de80f31e2c0028081034e08dc0028081034e1c1c062805302ea00bc03980b300f202d406fc34f13c602bc59f40b580e6001401780c5010201e4222870700a604ec65080391d423bbc2e58a1711b643a47ca80af016a3c4203cc44b01c62d545ac80791df502ce383802f01660414054881f069e224c085408183aa020205ac33324e62cfa040c0050e0e03140298073016a0d3c4f18b3f015e029c76e80df010102d60028707018a014c01780731df63b840b28ca102ce3bbc2e580b5023e2cfc09d8c1d07a649fc920800d10ca23541748f0f1e2213e455581b71f5e07046d34167805e001406280731df605946508447149a04ec6d3829b0b9a3c4a0b2c0530f7a02a427d881f000e2c5449988390b4616a403e8f0f05de0a8c5129120827732840eb8c1c8217060c1ca4079993a06ac01c8079045d020664e8eeb010229349d38da2819f111c20e40c5800a04ec0d380e502ca03140858bf2818b059407280050276069c067805700e6018c5208aed0c36278c0b08b3f178a03145f14165800a04ec0d380731c02) (ReplayFast.packedGroup 6 0x26e05680a918c1025612c878500de3ce2045c6550b6208743f187c7090619b415b402f811600bc04a80ec80e7042403940958f16022a047c44306524df2045ce0d005f00bc0478095011600bc0e786bf017e42f427985fb0f0644b47898f1d000a3a3c04d82bf27a24b1c0d4813b1e3102fe35f887916c902563c5808b805e022c047c6cb1659022e01785fb095a073c0478f051e12025416e820b152e3ad4279809b1a4e06a478384590f26022a04ac02f011e3a1c04a8f090bf63c1401984ad00c2111c35180590d76121424391ad1f3e3c1c33a8c9f0ada26142c482952495025643c8f0b1d6a1e040168f0c811f00bc0e7808f012a026e36184d70d5212b41058a970caa00cc0308447025a1fa429490cf0aa22a740978196812b023c017912d095a0b743618a970bf6092c15f92c707ca12b454b84f30bf61e146aa8f7b027606a40c0408f805e023c896802d0495023e35f8878805f00bc04d808f0db2025424580bf0af6066c0708aef0c321b6424581170f0e4004654419b81c22bbc30c81171912324c093c00515c904960928e80817f00bc04786d90916025404d81cf1dbe3ad405f81170526400401640bfa266158c030844708ca077464f800b0cf2049c2ed8196811f00bc34e808f088e108c096867a811f1a7404d802f00c2111c05f80e1046614740478abd0b8212d436380af09c61e0c0c9c5a91b59023e070851d15de073c0478619015e066c64481931b11066e057861903361e1c0028ca9032636ba0cdcc931b2a064e2d480f8811f111c7cf80610d9e213c88d8b39011e066c54f416f888e489a05fc09b005e3a1c05f81091d6a0566002912c824b00141104109896a0af47b8810881371e2c223802f024a026c096c49b0845026e092844701360494057812d0dfa0d5c0374109957a12d455281090d1504b6092812d0f1236a479d4125805e0494223869d1642108a092c1250f0a44b412580051d5104b611793f0824b00bc0968095017f02bc34e806f849244b2017c02f017e05bc0ac819304361af43a6806f16ca1e1c3c193d11e3a013c2a08125004a4efa0c9c02f02b21af43a6816f017e00c42238d211d5e064c0f88ee483270c144738f97034648b20acc16f017e00bc0db8158824b013c30c80af060a150418d87950fba239c2028feb127225cc07e873f104e16041a1812482b3056410a93d116ca1e0c7898f191e3a0c6c4cf416f817e00bc76f8d2703261af43a68eb5015e111c0b781f11e1105be78587811e1a0c6c2a0807d02de168c188867d193d064e78384f902b23c1478582151d6a06a478490010ae102fe3c580bf005e02bc34e878503261af4067912d049635547c2807d0a820c6c2d1816f0cfa0c4466641938f0a05640c941a98ec61b5a0c9d12d049606046aa900109f23e143aa86d6818f018422391ad18fd02fe10a802e80e72af425a8aa500e6298c34582bd0cfe064c05f80c6805f44b41ac869d046e02bc223802f0e621b2c12a878b0f0618640d48e8f09f200ac7d985a9046236b212ad401000a09463fc824a805f1a7405781cf088e09243c587830c324f447478f1d143600bc4728ebb118e1b3c6d48f191f5e36b45649030849350040028249049737d475a424980c2111c3678da90cf6060427c8b2f126609243c28f051e124d4c8d682ef193d092603084471ef63e149a991ad05de333211bc1cf00c2111c34e82370f161e0c30c93d11d1e382c017802b009a3aec2fe8b430d9e13e40d44237846e3a1c6938e03005600147458eb50d9e36a436d8f06846f1e147548e291aaa00ac0028e8b1bea1b3c6d486db1f0108ce01580250ba6430c644422f9d7e0014749420d804a00846cf4109857a19fc14290990211045e012820c812700dc3bf407f80fe024c290407f8d9e01fa049c6a50d52019c195884f22361d344148399207e104449081170126043a07cc02501f1085636786e4841b13ec7e090728213042405041ab80da1b3c0d58aa6840b029466242038d9e002400b872111ae1c7a0ffca5d03d71e240efc7851ee9070602c84470d9e40c20dec1c1037906ae3f681ab13b1076e0ed801b00422f120edcbe3003231b2031c06317c600746c44063804e018a0eccd15005634820eac99117e107460e8802b003e301a0e8ce81003a30520e3cee7004a329a0e0c01f004a2f120decc15003232620ddc1bb186200945e541bb8032007c65741b994c23a62045c03f0dfa0c041c4808b22060d5496341b78d820ef20dac36d20cd06ce27c819083571a3c2b641a99e3a293c78c41a3852a022a0cec7851d85064697e845082b305640c7c447031701840188014830f163448e40c595ee03120c1c0252241032e09f80ca82ff007c50f4179814a12920bbc04f0a6d05c647b845e82a300940a84167877222820b2c0251139058609f92a082bb1a3c41a414f809627b20a5c009210504ee35c854282631a9c0ae40738d9201ca096c6c90b0d025e04b89f6823f143c16d411d81522c12085c75d0769041e37c884a820b00344f940ef8a0e1cb2002c25900090396012843e81bf02b40ec40c5827a133a05ec6c1020d02d637c86868167007c575409b8d96293a040c7890f0a3e4203cc079179e01345f94079808a011c67a40738d3e161a031c01b180d004e009805d8f1600b600980052715004e009800527d1)) (q (ReplayFast.packedGroup 6 0x1c1c01180a504460114409882f02ca1e2c0a7c3571ec1044e08b819881d301340238bd281930da40a940a1804e00745f5408780962564237407f803a2fb2029c05300fe44b2029d12d00a61c1c86283cf03860cac53f87e301d2412c98b40538192177c0438197225a1c1c19582e305d243141e7927326260e9402980a102263c147848f071dbe399460d411381420cac8968707218a0b8c9899273079e032402985df010e065c17483a504fd035e015829681430cac8968707218a0b8c9899273079e03240298087074a177c0cb82e901ae044c3c28eed1e123be429d80a082273d5c7c28f670a760482029c06505720a2c029898705460c4a029c391032a014c22140c9a25a0624195912d04f242942ef8087032e1c1c17182e926260e9403280c9022614bc0a781a70f0a3d5c7c087551ef6048479c8491235a054466641a79e0a3bb47848f0701423b7c2488763235a054464f414f80ca0cac896870705c64c4c13c90a50192044c2978087074a065c17481a701421e14090cf571ef6053c62240a19e0a306c0a78eec810f44b4383832b218a0f3c9398a7f0142070c12e8235010e03a40908142846b0284896818981d21c1c1958279218a0f3c9898a7f074a1f8c164408786e2021a074c32b0e0e43141e781c304ba29fc1d287e320961e5c11a90a2814302843c18ed3225a1c1c19582e305d243141e7927326260e942ef8065032e08ec59f878b1e3a3c647898f010a7603a4129814f11ca382c5d88c2310723e8c15c8ca703120a2a11dd12d01c2035c34e40a1a25a1c1c195827905c60ba486283cf24e64c4c1d285df00ca429406492d70226437c11d852f0576159c34d858501421e0c76982cd032d028603282b90a2a0284561828a85771e0c7698065065644b438382e3262609e485280c90226153429792d711720ba486283cf14fe0e940cb82cf05761f2c60f814f059228fa167c707074a065c032832b05c64c4c13c90a50192044c29782e902c60b3660f814f147d0b2603282b90a2a0a2c529879c85774ae43e7912b14b10ade011801d17910ace013801d17cd0a8e032832715b10a6e71080e91c5d0a663e5895484871be403e87e304861f1a14bc01d18510a4e3668658850b14ec1a042818d9a461a08fc11f010a16e213fc7850d3a1d547bd86351889096602a825884f71b3431b42798d561ab41c9425d87760ec485142418482448a12dc3ef0f3909662e890f522da2c7212acf871e76311c29d93c084a3389c5fc80b31c25014e193805284931e1c7af42479ef64e4462242379e0a3b7c7838fd5193d08d61d982d50daa0d54083423380be1022117c70704431b3c80e421d89620aec37940a3808a028a01cc0390bf210042b7421b8fe20f520c4c18907b5085600b925d03a1082e554900d0e864d7c2b741f18b461882047ca950d92023a090c707218a0cac1e781210385043e1c3849481af283c06b8709001e0cac8629107255a4c4c0878113079e0c4c2ae8a09124a284a0eec313153210cc1ea40a3814a028a0d4c66f245218ca0d1c45d043d066e028812e832f4faca00418f80a248ba0b7c5c902dd062e30c83ec8223208446e88ef0221028e00c811b0145049600c812482df015c2a2831b21fd057e2a289ac8267029c4d3412f8a8a2c9a096c6d12171049e14f8499109227a416c892b0e6e1f12092c04b0932257a08bc78b00bb01749c540ed86b2355a02ec05d0d8e111c642912c80bb056402e407f8e0e1482039c13f0c990176039824b015a134402e807f27a501ce12580730d9e02fe123912c80ff02fc03f4073849601cc367806d0ff21e140b7869d1f023dec3aa849f165e0a9424e40bf80da1b3c290884f06561c1c9be815f08720d341a982df25ae08d41ea407389a201745db406f888e09346ab4061878e0b7a017c02f017e039a017c07300de1b0c26b86a9095a2a5c1058655006600bc0308447022e03b41ec4117888e01cc019806100de1b0c26b86a9095a2a5c1058655017e00bc0768e4c80df01bc086c013225901ce039810d00621a743ba867a821b063c039c06f017e01cc08680e10249043605f8e87017e01bc002811680e702fc037802f00e62cfa084c7871b5d01ce0848073021a13ec2238061046602a428e912d000a0f4c6c485a9233a3ecc58a804f0c1e37a487b8d14821b0494039410980e6018422391ad024e3222039c1591d0d01be03780bf00e6016443c8e3680e701bc0198061088e0052037c07300de02fc10a8b6480e701bc03980bf021901ce05f806f00e61fe45b240cf815a02a462c4073805e2cfc0308447235a0264896406f817e3ad476f8215017e01842238109193e46b433d806f1626349a037c0bf0212327c0308447235a19ec0568a1d00e6033c03741179e1a1e0478541098ff202a4039806e817f1e2c767805d8f16017405f802f0d86135c35484ad04162a5c32a803300c2111c9ff80ed8eea1fa408440bf8f1602fc02e86bf01d90426294869b0b1e2a3a076c8791be902fe016912c812b1e24667405da25a1a7402e84471642062a02ec05d0129026e20f8302812b02546fa409987a649cc93f87070266277c45b87e7013102563c580950d3a01842238b21235a01cc3a68785225a2a0c66686ff015201ba04ac78b012a29fc125409596660944030844700b246b404d86b30129) (q (ReplayFast.packedGroup 6 0x1c24028821908921514097878b0f0a40c437b864d01be4e8c2498c4481bf41f49a58c2880ff1e2403f40818a7a441203fc10f0102009c03f4081802a043c06f808119de361408f887b11ba37646e8815f1bb5020608f808081bf01440258bda8103043c0408d6101561e2c738408186d2043c00a808117b6344c6af804b1036001c453887f0bd2356c36481531a9a23e46ab4081821e005406f86c900a21e144ea8a850102314424c812e81bf014441088ef10263fac1e288a9110e054c59f805106d22d1414a828f05220c541be83610f0a07ac06f8f9282a70da43848152821f043c050c7850141043e08781d2829f343c0538c6082532f5467e8c751a9d043e08f8b3f0f160054055821911ba043c0a786c91b9a2f9c0948dc8829f1c1c6e68be70a8a40749e08db2821f0054087878b029e45f444386c90f0a3dec5d38c44829f45f4443814e821f043c59f414b980239a463a8de0821f1e2c00a80510156206c42d815d0d9205940a5810f02c1060e6e684eb1add059636480ab00a2204c4178785048e38a20aec15d002a1e2c0b28707015640740b4cdc11b9a2f9c0598db282bb0da400a917d115202ac028815c82cb45f445480ab00a205741b48a2d1b9a2f9c09493fa82c335c45ee81291ae90576383815396de2c5c7d4414f86d22d14131829505d22b5c930829114de27020a5cdd31bae2fac094c54520f9022605585cb05da063c6eb4035806a16f416892650112058208fc703065a399c7dc83f307460b9a08bc709089214442fc80bf1fce1f6c08b84ef029619bc0f68039065a2a6208bc709089214442fc80bf1fce1f6c277814b0cde0c3a089c6b32171042e224902e8203179c76340d39dd21e1c76f4079808a01e200ac015225901e60528078818f007405282ef03c9031603490888177011475140998aae1f8c08f407982360cf2037c50f0251011e382862d02523f940fd4015808e11c40e0801480db349c0708d208083306c0708c14802b011c00a8eed1da60056023822f0e0e010400a8d2100da0d5c694406d805e2f3c6928d271a2a1b3c22390311c6613e489f93e311960ba4474927f04ee2cfa00ac70706ae010401781d1002a3b7c7828ef91836127c3fc8f090a82064427c8da91e0d00566d48041005e0744036844701762cfc939927f07a61fe400a832105d206ac04c85c100f201bc86180d3072207ec4fc860f052a031412f8196818b221c47f85a10f06064c34e40bb9b5200bc0e880ab005e01b436780bb008a28ca05dc8210f061a7478086db1e3101e69398321065210ac16a92e913f101be0368447002a1b3c8c78ae10626034c0fa40418082256c0788d2d034634246908d150d9e01b439085490e0e34a403c8bcf0a3a114c66e865f18b2080408b80a700de34aa03ccd2901e234b46908d150d9e01b4390852f0e3e0c54152849f116238cc82b8927230901064ad81a30aaa1c7c8fb806d1d8e1b3c39080791c9a080c70192050176010203cc19700da3b1c0d186cf00f2147422988ad0216031203ccda90346155438f91f7088e08540368ec7008201e40638e4f04063812063c6cf00da1c84297871f062a03c406384211c8e2ff47288b31093e0a9482b89270dbd031e367806d0e4214bc38f831501e202ac101881f1c123af470340c587b21e0c1018e0a80831c7c190832900da3b1c367913d018a110c58f8040817f016492c8511085e13ba023c0470382066205dc5550d9e271c3df85e10202044a023c19703321b3c05f81d3033201b405d86cf008e22b406380ed8f0a2b4a063c0ed0f16068c06341178e3e0c8419485550d9e2acc22193a5096604042f041138e3e0c8419486cf00da1c8438389c714ce219c221895507921f4a063c8b11b52114c4ad806d1d8e042c08993ff018e080c7094113a81a080c71140c788a602c40368ec701e24ffc10180c71c4a389c100806e821736a44ad86cf00da1c8438389c714ce17843dd88670a5625543cc40b1814a02c2076c71f06420ca40d1855523ee01b476386cf0e4203c40208b1f0f7e145c221815d231244f410e80ed0f1630041018bf881db0da43c593ff0156080c59b8e228177066408b8ef081471c1c80e86cd24e602641448fce80df140c1778183107e4d4a023c0470e0e08840cc405d8e0e00f480e86bf0b7a0b444ad8a5102e21334286860a808f011c0cc851d0f16111c03690c302161b3c02e8cbd18c2155438f8721034647dc18a852f190e210c0628c7e809b01a486186ab163e00d4939927f04260ca419081c9017605a2023c7070046044c0cc86cf00da14740a9804d031203c438f872103463b1c18a852f00de2f4469d8d0b008e029c40f893f1b52256c69c90571a6d01be367806d0e4214bc38f83150406028c5ff404d8a3a01b436787bd009a068c763814f14521e2c076806f1a1e353c6a880a70a0639820a7c6cf00da1c84297871f062a080c051878b18010136103851d0e0e008c052804d102620bc3c58c3702ca053a0a9c70702a606242aa871f034647dc9ee86cf00da1c84297871f062a028c0628bf4831334cc61380a508aa221c6d483571e5e1754796415382a6155438f81a323ee06243c580c519f90626367806d0e4214bc38f8315014608a2062c95b0e3e0c8419486cf00da1c84383913d018a110c2ec83c90fce219c3ea4153840e) (ReplayFast.packedGroup 6 0xe604080a301ce013435c8038815f021c89640a3809a02840408011002a25a40578493014644b2057cedd010e034a051c05108ca01f405785a3210d013605080150102013429e80ad00a225a40518a5b1dc5028e03f898a809b013400893052259013689680a101020044051801508ca02bc0288d7b1dba3bf477c80e10926421c3e685a90a06368c64e804d0195028e6bd8c1881430a4c00a80a1010200440568051018e028c89640c782220ad2050c0a1225903067888f1302be3c12050c08101420042057c52f01e64dca050cd7b01cd02261cf8608810302040e940878d7218b4079803903dd0206040801500a202b440b88e90a7a00440e780870f163f2483a863d0f122c0c20b8c4717722ed433084970af24012043c051015a204c7f58f990a7a49fc93983d305d20c541968b6f01fe0da4112878b1f92183c0fe813f0282060c6e74081810244b2041c78b0bad02067788d7b0021010e052835c80230044021801d12d101fe29e84930365010e0218b3e80ef02946414043802209840088015008601dc10c88dd00fe020429e93c11dbe2524773408188c2306a03fcef9183205b476e40778156014410c88ef01ce14f4040807720fa01fc2308f0c80ff1c1c14082a7126e3c1203bcc1b184a23e41408c208087010c00a801112d244b410c88dd08ca256c4ac819b010e0ad4297832d00720d4406a4043802225a400a87090d7e02ac0218069240e14bc83e810b00b901a69fa8f0680bb3c4c3c18f048087005438484650e16010c02e8117056a0cb41f98b7704360b9a02ec95b0cee0a0478880c71949010e02880ab000e20e435f8545033641f424582d10dce0a9c6508da70156046c17780c0807b00740118677032500e622486cd208d0046008801d0a36005403f8b3f002200740158039007a01a402181d5184e062c6144043803a010c04180770e060cb41f98b7700ba0b9a041c01d0006151429c822280ff004401c801d00562b3c2de86bf1fc2043a02ec069001e002416885bd0d7e0a0482f83d5208a10c4041816a8023074c59f8015007a01fc02e8089002211943c5878501921b3438183f30d5e0ba43598f670a7a0482044c04310f602ac38480430f161e147c286cd065a42e4359835101aa14bc06f405d967e005401c805d0b7a1afc82f84f30f161e145d18f6680bb00e401e8069001e002400a84650e12056c16885bd0d7e25fc7f0850d00ba10f404189b280ff00e401e801500fe2cfc021887b11ba15143c5819080ff2cfc0218164807302840e98089007200f400a807f167e45f405788870022132c366870307e60ba412f878b222a07ca057c04301560da405780c98f163d946218f370926105a057cfa507e501fe01c803d00d2005403f804301da02ac1b4878b0f0a2dbc17483f31f0902260e9803d002a022459f804310f623bc46e80090d7e1e2c3c2839d1ecd022601c803d002a022482a8069015e1c243c580b1133a052a057c0af13a9022601e8009007201a406482a9002a1afc0b880890a220cb41f98b7705020772044cdcd011235d2064c0ab225a02be1b480af166e0a044ad8a6c815f0a0403bc78b188500e601e80690086005401c807701922cfc34980fb1452124c05780b312be33ec2e58d46815f02bc3cf8fd119f503ee69a88f91a65032603b803d002a01a43498d6112b61e2c09440778072005401e804300ee2cfc43d812f11ba032438387890e620572064c04300d202ac2a287310f1605a41b48b6f05d20b8c18a884304a2387203bc015007200f403b806900ff1e2c6c0814b12b6275203bc069008604bc3c5807717f2124c70940778156204c7f5818f025e17ac8be88870a8a089c42185cf01f60c5418b831d049e15fc54c910707820ba457d8ff516de097c32083df06ca0da403b8a8d118500e60e98015007a00e459f82290156151483e8043025e122c43d88ef031e112c034800900fe4e8c828845f0b4613cc1f88dc10192387203fc73121f6172414d4039802a00f4114873108ca05240ca807f0072045c28886271551065603485450086063c4098f99123e0f5a0a4c73100d20024021846510f604bc46e848b029200e408b862707c505262a280ab20fa112c3c593a302e241442d1814918e6032463f414989e61fdc71a8227034100f60a4803c83271ca415b4149803a08a206bc78b01ad043e3c582b6807b00f459f407f8f1602c201ec03d0156074a01ec78903a6043c03f80150292064c028803d03be14f408f8c4f14b63d0a01ec21911ba014401e82d10b7a1afc245846309e62e8c7b490a71ee9064e028812f09161cc410c88dd05a205760ae88f904a9057661e84931e61052600a807f02ba05220c8c7850d3a4f046224149823e05140c8821911a201443c58f6518862ea45d58f370a7a124c41189d708da13d40a48fc88323047c10c88dd00a20b4424584171eca429c7b9415d80fe057400a418980a20596522812e82bb0144097848b043223bc168869d09261e2c61b8ba313fa13cc27c8bc90ece3102087c1d300fe0054087811f02c2014410c812f0916151416888dd136a4f043c58c46821f1c2408f810f0d9205740b0c78b07c9057610c80510a8a04bc24582d101bf237406f8ac727820f9a06fc78b01bd043e38480510432047c087815d12b61e2c7bc934b1e6d057637b864c821f)))) (q (q (ReplayFast.packedGroup 6 0x17fa03fc03b012e1e143c58fff13ee0de417482950d3a3d9c666878b0f0a015c0a28025015213ec5808c8f018d015604b869c8087015c232809700861a741b9805516d227dc1bc8295058e27ec03f80e7017e06f406782b516c6327c0688d2680ff1e143c58f811ece074c0dd807f1889026e45a80ca80ab0dcc021809b06f20f3c02a40d3a19649ca066c30904dd011e09e844904622824169804702cd032e76381cb2226011e1e9804681930fac04d40c7804a039400340c582ce0b4a060c04905e500f601e8d54817f0f3c38386c50fea0cc43ab80b90ee20edc2b44097a25a00140cb8275017e16f404b80bc817f1b0c2de82d113ee0de437440278c7e009a05dc30d058102e6192875e815f015c7eb827d06fa0c5420d40a38fde189c1f587d6814302c40a7409d865e0b8a04acea71a49013e02780948133146425b90c6812b015c4dd408f838a360c7cf4083864a1c0c4f882e701030bdc1e6844280f31fbc3af401f803e02ea039c02905e901c605480f88033006403c405f8df23aaa02ac0430199014e02a80e8809b11d40004043858a06d201ac0530001009e4019140804700049f58e7f003b00b491540178e0e08aa00ac57d23210046348852c80071e1c7c84001832e0054008801d0002000c0118027002e010c0ec8c5919ba11946938035279a349429c82812645010e0e98017803a00ac34e8017003a009c0018001002a010c29e853903ed010e0088017003a009c01185ff01ce00d61198511017e1c1449881091b49005e00e801700561a7200bc017003a009c0018001002a1e2c3c28dcf07523d9a019c78b08ed005e00e802b002e26dc00b801d004e00cc288878b0f1224c46e84033802e0074011878b0129005e00e8027004600ac00b8011002a35ec34e870500be01c476380bf02e200cc0ba88aa80671c1405f85070cbe143402f8143026e06b4304862702f621343eb839907920ae422183210515007600e826103a6007600e804300210076019801508ca02049918073006a014400e80991d4a0134333809d1042020c7848ef91e16237404784e71c0502763c1801508ca4c8c752804d0cce020c87d808f1c1502660288edd1dbe3b940568b62810301cc057803480e700cc01a8015003a00440398b3f01561194991805100be204c7f5808101060af433f831501fa1b2408c823f0916027400683a08107014411f84911df63c145b18f1081033b7476f88f91dc901ce0198035002a0074008912d156601cc03bc3d91c9901ce10c88dd0df6014415a819b0916262c9a580c10d920af4345867f0d624e0c37883b110c500ce00880330087017c08f40338f121e2c0218033002a11942b5803500e602ac05680a5167e3da49208cbc80e71e143c58051104223740398051104223bc3c487850f161c2c8968f67175a09343f1853d1f92187c5818417132e198424780b880e71b247c2874b1ef5018e2e585c91c4100ce01a8015003a0044232892900c600cc3c580b11af60252031c0a50065016629e83408087007434e4035803a00d400a80510022010c02680591dbe3c1c59e8ef880b3013400a869d0f0601444108f1908ae039a021c0591dbe018c05580431c99018e384805110424d2c78286c90225016602f811f0e12112402887870d3a038411983f500c601644108f1b2696256c7874063815602946418d7b195101663c18051194e29242cd818f030900d63c2878b003a004400a803500b202b47b340598f0a1e2c028882111de1a7401ecf670c3e13e40c040358f0a1e2c01980ab225a35ec73740338e121e143c58051078a2084454869d269600cc3648f7a80671c24224805f0dee42e40a983f527f5007600e8261006a0074008801500860144019805f007a2084026c0ad01cd00f6038803c808735ec8964035806a09ec00a8011006a00740218b3f0d7600cc10c803c80870ebc04c912c806b0054008801d006a2cfc10c8033002a1afc01ec8ef11ba0e740734035802a004402f8033075e00740808ec70e1201c405f817109e600d401cc0ab00ed00d602883c5104224cc46e80c1006a3c1c64f846b1e1100d63c182b500d211ac653401d83a60054008801d006602b4028882111de237435f839c803b074c008801d0f163b3c01982330a2201640b8401d8022007401982a91de10076008805f023e00d400a80510022017c3c580391ec632f4039801c80731e2c01a8039014a1e2410f8cce80731e2c0088039002900d601e827b002a00f401a878b02b62cfc0c48f64807b00f400880150066017c3c580b1078a221c0808e671ec618ec65e403d802200543c580b100730f1449983af0066017c3c28f6700e205c427981811f0a33342358f7a806b00d413d801500a2004401a8039000e2144019878b106e2cfc7b28cbd1b82066c1008369091607c40aa403981562cfa01ac015002200e40ba80510066017c3c580b1006a001c41c8ec700e205c4279878503021f646e78ccd05de2eca01cc0510066017c0a18ec70f1600d67b18cbd003b37041b48042802300e400e8a290072005c008803d03a2018c30d8445215a031401a403d807a035c01c403d802a00f429e8039000600043c58539056500f601c801d0106007401e82228073020401c8d270072020421d4039809a005401c853d015a01440408a5b12d1013605080811315) (ReplayFast.packedGroup 6 0x16c4a7805880b70a7c58086c10f16169c10b4027800e00bc01d84650d821e2c3c28789077a01fc1148f7b03021d546668bad09fa02a406088ef125624d41a084e10f8a4d4c38a853f0a661284178802680b300dc36082ff0126494c1ba91c106a64ac201dc059000e00bc00f846501be016c36083bd0bfe02a415a8969009244b4383805d22a2207c40b8935112621ac234876b062a0984181927300760f04171822505d201cc06b83d880e701cc64f405b803e001c23280df005e1b0402e912d077a0ad44b48049053e01e43c18f19194e13f44c980a90182016c72a4079993e380c78580a9074d01ce7828f091e0e13f49a94007800e016636085a72259011e3c58f7a80430244163815722de12fc8e88680800f00840038198804311c4003c0211de2001a020c6c1018a00348dd809d01ea005a01ec031011d001e0108057000e1b0400f8c9d1dba011c01e8efd00b2025405389d300820f4c21b836f266e3be49cd8c191fa2380202ccedd193a140c0398ef8808f07fc010c01f000e0084896803d860202bc03e4021808e1e2c0238057000e007c0108c77154602a442488ef1e6a13ec56688111efe3ddc38186c50d821e2430f889b1f0601e46a84021808e001c02c8021015213f44248acd11de234412b87851f0a131c360912d007a31145b5886500620afc05e83ea80b311dc023c057000e011c041801f0052015c8e98b43071e02a42c191bd10922b347238ee911de3b941e9805910ca3482041cee3013e328a023cf07003e001c0148c9f0152212446891d30106001c64f80470152007c014884911de474c270805911a21b040cf80bf1a4e3c3403cd1bb00f1011e00f80290152474c566884911a23c24023808380623b5476f4047803e00a4054884911de016446886c1017e349c8dd8046800f001c01f8774800f020c0038d7e8107001c041803f0eea23d2041c007007e1dd4783404796d60bf40414007808e1e2c023800701ed01e603c809d85ee28241374007808e001c778408f857e02f403cc707011e0bf4064400780ae011c0688021015213f440b88e900b2137c29780070f1600fc8dd80210f0a1b040508f850e061b146aa8b6b066601e2003c0470f16034405484fd00ae011c010881711d2137c29884e100b200fc3c286c101421c2c07f8d5309ca1c1c00380d3017a010473680e505d2023e04e8272800f008401f86c101422ea45d58f790152015c4098f970f0a1114003812501aa1a644b7844106b6023c73640ff89fa35545b58333225a0ba493980e51cdd0346019804680831c1c93f82fd008102f616191b8808f011c238405b926a38f493f40478e1600fc360805b008e0afc07f404780b617fc073802100ae00fc36084fd0152011c4c985830f06028442488dd11de0e7405e8f1c808f02a4010803f0d82306c02380a11e11011e01f91bb00ae1114360827525663c2c78680d1084a380c52b8e4d1f56011c041405b8bfe0404073802100ae00fc36084fd0152028442488ef126a187c270860f00b6264c2c18783017a394c19a8f1e817b3c8469789c91ca9016e010803f0d8202842228f091e1602a401080571092207c47788930c3e349c02d8b6b017a0ba40728e4c820317fc07380a909fa008408087831092308c47784e10b3e049402e41019e0a306c0658f0a81ff0b1c0ab817322de12fc3c881870de503f615f8031220e4b9499c898904e503ee339860c81f31c2415040f3897238c2074c5c71c990396010876481bf076c010802f1935035600d8049029a170a04dc299212d001e00f8821000e24d44168851013637246e681271b75026e01f86c301363d547a88f531c3232cc3b1839b09fa49ba04dc09b01aa3de2066c0370199032e02b80ca81af18640f040d58b86389a069cc371792310c1428c4081a30e2c5a040cb80361e92047c08f0265031e13a812c818b1c0c8f04029841a31b40148c98817b25bc701838b22ee0c5412c40af812e03aa050c0a9013714ec56684f30479021637c889b0fc601f404b80eb00be09a484b86050b7e1a5c32780850e8a2a2204bc13903c5023e4298fcc810346248c5891280db244c871858d0eb501ae3bc856b0b2d0096192802480ab0bdc137834705bd011e17e83c712f1010e289811d13a5010620f802480772854864858915a90096173808105c5007e89686c10076025c13a80430892169c1b982cb00aa00947ff89f705ee35ec34e82b52566005c02e804712ce059c04780bd008201b407080a10b46007a012c055008600ec16583730b4e1c1404b81451ffe27dc1bc82e905ee0a546bd869d01363c2c7838c9f1c9a140c01280a707c2504c7018ec702ce444c072806b031a27ec1f587ef111602bc238409b9af60a5422480970f0603841ec81c7013605dc4d48d2e817f08dc7764055808600ec16585a70892025c3c2878b00aa35ec34e807f1f0a3e046668e6f00ae4acc28180a710223dea02ac78b0f0a169c02184490076025c4fb82951af61a746668e6f004a029c0bb8b0103a626a471440438076025c13a80431ffe27dc1a680550b4e2da4383869d08e2111c0178a070cf640c406282d31d42034a02ac04300aa01fe3c58785033206dc7c240558f1601543c280db13ee0a54021803b0b4e06646668b211d4203440e940438b4e015c04b804300fe1a74073805d121a)) (q (ReplayFast.packedGroup 6 0x1c243608a82802b124400a400180460002014c0330bfd00960b082b480431c0c012401d940a007a00dc01b2259002e0058871000f001c086400ba25a002c01a801ba296004e45987070051003e17e806080071b040078027101e006c36087091506003c3608027101e10c422487090fd200f4008869d147a038c8a590310012002c001820b0c46189c0d880210d3617740e6801300320074015802d833211c2015c49300290076058878b0071006611489688027038c0288053008a2fda007c709005a010400880e30d821fa45418709001d0046015912c801f082c0d48913150e194400840058246003c0028e37000a003c0268eb1043d003e0038012800b021c00286bd006900160028035001e00740178018801f1af4188803714aa03ac99d82ad0e222954156803706220aac37c800e809b49042a98211009a00140ce404d80fa168c038860f07a61cba017c6bd101e1be403e87e306f216d421a87bb212d006601a86f9086a1f8c03e830b0622001404b808500be452c186871100321f4431287f516321a6c2df401d80fa03ac7ff8096801f1f8c02381070fa21fd49634005800a00d40078df5000a00d471b800f802600165b0801d007e1aec37c800f005e001480e824307960f4436891bb017500be04c8519000a02d2007c00f094e1baa007c0dd242a1b1c007803f0169003e90a86c701ba01bc0178665007e01f43e380570c56003c54488091401007613d803f0df20a9c00e83d10099018e99086ec80af01f437c80b52052015a02dc6fb0059016615793a104d9015e28c808a800b00148c3405586560b8a027c7e90069013605a851904850126878936d229d0086296802080830cb45bb804115324d741ea4047806e1b048a587fd0199010601a83f3065a0b9c14686cd1c762ab201ec2b10d4e04c40188271009a0eac19590a2805b22cc44783010d7a441c97281a5005a051c01dc2af06de09b2016c6bd06024b2488440279166009c3a7402b91661ce401583eb0e9d00ae01f914a80531ecc013c3c91019008e35381310b4e013200fc5df0001007601f914b061a190c8a483751651005e0568204800b00143c58029000e02340ac8028800b1b3412580171e16001c75480050f123e2200bc007005a15c2001c029000e000c00e80171d2500760018029000e1e0c00b8e98800700a40ac80030052001c00e40038052001c35580e10f06000c01581030372075c01140038f0600a400390610052001401d8783003e1b1435586a9004e000c14e84910f5e04ac0be85a911ba2344495883117062cec2378fc70dc2207c0d784d500f6371c03182311875009e014800500761e0c3628027000500ee3c18029000e1b2c01d401f8052015c00386cb007a007c74d403d8d9600a43c18057000e00ee74e8005049100a6014803b0d9a37d201dc6cd16c9005600a91f080531b3412540278056124402b86a904110086277937909d9007e00293b8802f00144cd80052761001e00380170e1226e200bc017000e007c896801b86021ce49729107027616941a5836f13110066544840d0e5d005e00f801701da007c0fb8017800e1c2400b801900362c843248027225a0d5c6bd80210f0a39d47c08c4b05c23e32010c7850a061e2c1148f7b1cde029c0bf401b800e005c896869d0aaa1b0401f80ef0041005e00c8199000e005c89680f90d82006402b801b004e1e2c3c28f811cde140c05380e510460ba407e8228804f00cc00c401b8d3a005e0038275225a1ce417b87350e1200fc22486c12062005c36891bb0146016a00bc73905fa0bdc39a850d0a0e00fc360801706de46e41dd879b0b621f1c2a5820e8033001c384801f0036009c01480f10d8217fc34e912d140e19ec6bd805d0c9225a4024849f053e006413090cd09e6114405b8046804f001c360803f01de44b42aa802180ea1f1c141401b800e007c00d8021005244b4238805700761a742ff87091af6010436082b504c2009c2a280a5006203f405e82bf058e055c11f87ef07d6020424587d10f1e1bca01dd12d007a001c6bd802100ae1a742ff802792d201a428189ff1046234405383d901d1008600d8007007e1cd439c91bb05ee0bf4221805b0042189c0bd4021800e1c2400f87390e6a22f417e82f7003600fc8dd844300b600ec283850d0fde015401082e909e6009c027805919360394724405980b2039403b405b8a0e1f1c0444059994a329c62c8c9f02de32a202ac7090d8a02e42ad84190a95009e39c82fd05ee00fc8dd84430e6a143428386c1004e107c0108a990d0a102c08a855d0832250a01ec6c10079006e00d80070d82031a023c0e51c8e39445988150807718a411c83cd03f1006e23880070d8244b400d803101fa02f415f82fd002d006e00386c1225a35ec01d801b00ba25a40bc826080771c240e2822d0abe219419982bf0ff601b2013c1c502c608b42af80f301f6416a00dcca118b22f146538c830156032a003c01b000e1e2c00f8e8c8037007c0fb8007800e1e1400d4007800e039a00dc0071de23c04003c00700361b1c22386c110ad006e00d874700361b0400f8775007e0214896401b803602b4013803b000e00bc01b84470d82007c13a82ff0b4e024c929805923820d4c02a80d903d2019c6b0401b8076006c3c280468037009c01d8007005e007c13a82290036) (q (ReplayFast.packedGroup 4 0x494c01e804300ca015419590a30722437c45d86910b120902005c871055e10dc00088b3000629fc353804305fe00dc8a3826b06da001651192b080031b04438800f0e0e0f4c862800126ee004c21b801d101e002c438927f08620f4c3839377101243144598135000a004415792730006452c1b7800d007e1abc5418a2b0a4e0a1c264862b0c4a01ac12286a1037e1ee41df40118d6e008c99085911561003e4388021001e011c1948e3e801f00444388021001e000c00b80a9015a31ac3c481e6802321c401080110d461aa401d89ce802321c401080110d820162008c8710042003c00189cf0d5a004400f400f9166019453f805506561aa400780590fe5008643888b306020bfc01e802100ca29fc195827900920054134826521462b5c1cc83b10cad008617f8003003f008400bc01f002e3532010c0a9015a31ac00fc7891d4e033c692401d90e2000c08f801d0bbe2ddc00f80090086452c010400b8016030a00ac00b21490046005908a80070044125803500b6009c384804f006a44b46bd801500064f5a013c6c1006900460088d9c80470abc3648062802b009c8a5803f06de1c2419590c504ba026a008c015006a004434e4015804600d4384878b086a1b04027803d147a3b4c8968029003201746bd804b002a029c1ec4023806a) (ReplayFast.packedGroup 3 0xe21c4002801b000a00fc34e8001000a00c400c400180160024438811f0002000c06d8025016600b2005c00d001621c4367885680171b04002c03510e10006438803510e2000c00080050d4a29fc4dc8042800b000443888b3001604c400782ff006e494c0498105002a451c8e68fff0009003e438800b000222cc001804300ca0cac13c8015238a003c132826700aa0b7c354911b080e096c594400f865601944278ad70d524c4c221400b801600044388003086210dc157933307aa010c6be884e8017000443880030e0e004c21882af0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36064 : (runProg 6 (evenMask 217) (s36064,get4 s36064 0) p36064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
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
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h69 h85 h89 h105 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u48 (R u32 Z3274 32) 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z676,Z4913,Z676,Z676⟩,⟨(R u32 Z1578 32),(R Z6786 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z7345 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z175,Z3489,Z175,Z175⟩,⟨(R (R Z962 u17 17) u51 51),Z5775,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1812,Z6932,Z1812,Z1812⟩,⟨(R u48 Z2460 48),(R Z7512 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z332,Z3706,Z332,Z332⟩,⟨(R u85 Z1128 85),Z6230,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1941,Z7063,Z1941,Z1941⟩,⟨(R u113 Z2719 113),(R (R Z7710 u89 89) u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z534 u9 9),Z4092,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1371,Z6569,Z1371,Z1371⟩,⟨(R u48 Z2050 48),(R Z7195 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z7825 u105 105) u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z721,Z4932,Z721,Z721⟩,⟨(R u32 Z1630 32),(R Z6835 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2319,(R Z7375 u123 123),Z2319,Z2319⟩⟩,⟨⟨Z192,Z3536,Z192,Z192⟩,⟨Z1001,(R Z6022 u123 123),Z1001,Z1001⟩,⟨Z1838,(R Z6986 u89 89),Z1838,Z1838⟩,⟨(R u112 Z2487 112),(R Z7544 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z374,Z3764,Z374,Z374⟩,⟨(R u85 Z1175 85),Z6334,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1970,(R Z7118 u89 89),Z1970,Z1970⟩,⟨Z2775,(R (R Z7732 u89 89) u123 123),Z2775,Z2775⟩⟩,⟨⟨Z561,Z4734,Z561,Z561⟩,⟨(R u32 Z1420 32),(R Z6630 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7239 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u57 Z3003 57)⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,⟨Z773,Z5060,Z773,Z773⟩,⟨(R u96 Z1655 96),(R Z6864 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),(R Z7416 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z268,Z3618,Z268,Z268⟩,⟨Z1028,(R Z6076 u105 105),Z1028,Z1028⟩,⟨Z1863,Z7012,Z1863,Z1863⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7591,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R u65 Z443 65),Z3825,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1219 32),Z6414,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,(R Z7138 u105 105),Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7761 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z605,Z4768,Z605,Z605⟩,⟨Z1466,Z6713,Z1466,Z1466⟩,⟨Z2189,(R Z7265 u105 105),Z2189,Z2189⟩,Z3108⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z5198,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1762,(R Z6894 u105 105),Z1762,Z1762⟩,⟨(R u48 Z2402 48),(R Z7454 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3656,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z6165,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z7044,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7691 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6508 u89 89) u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,(R Z7172 u123 123),Z2021,Z2021⟩,⟨Z2840,(R Z7797 u105 105),Z2840,Z2840⟩⟩,⟨⟨(R Z644 u9 9),Z4849,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z6751,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7300 u105 105),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u112 (R u96 Z3300 96) 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z692,Z4918,Z692,Z692⟩,⟨(R u96 Z1600 96),Z6796,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R Z7349 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z180,Z3496,Z180,Z180⟩,⟨Z981,Z5958,Z981,Z981⟩,⟨Z1817,(R Z6948 u89 89),Z1817,Z1817⟩,⟨(R u48 Z2469 48),(R Z7516 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z336,Z3719,Z336,Z336⟩,⟨Z1133,Z6262,Z1133,Z1133⟩,⟨Z1953,(R Z7071 u89 89),Z1953,Z1953⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7714 u89 89) u105 105),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,⟨Z1377,(R Z6575 u105 105),Z1377,Z1377⟩,⟨(R u112 Z2065 112),(R Z7204 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7832 u105 105) u123 123),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z738,Z4936,Z738,Z738⟩,⟨(R u32 Z1638 32),(R Z6841 u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2336,(R (R Z7381 u105 105) u123 123),Z2336,Z2336⟩⟩,⟨⟨(R u1 Z201 1),Z3560,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1014,Z6038,Z1014,Z1014⟩,⟨Z1846,(R Z6991 u89 89),Z1846,Z1846⟩,⟨(R u113 Z2511 113),(R (R Z7550 u105 105) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z382,Z3799,Z382,Z382⟩,⟨(R u85 Z1185 85),Z6361,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1974,(R Z7122 u89 89),Z1974,Z1974⟩,⟨Z2783,(R Z7739 u123 123),Z2783,Z2783⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨(R u32 Z1432 32),(R Z6637 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2145,(R Z7243 u89 89),Z2145,Z2145⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3394,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),(R Z7435 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z285,Z3633,Z285,Z285⟩,⟨Z1035,Z6086,Z1035,Z1035⟩,⟨Z1867,(R Z7017 u105 105),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7610 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨(R u96 Z1235 96),(R Z6423 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z7146,Z2004,Z2004⟩,⟨Z2820,Z7770,Z2820,Z2820⟩⟩,⟨⟨Z614,Z4775,Z614,Z614⟩,⟨(R u85 Z1501 85),(R Z6724 u105 105),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2203,(R Z7272 u105 105),Z2203,Z2203⟩,Z3134⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z5269,Z926,Z926⟩,⟨Z1783,(R Z6899 u123 123),Z1783,Z1783⟩,⟨(R u48 Z2408 48),(R Z7468 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z304,Z3665,Z304,Z304⟩,⟨Z1095,Z6180,Z1095,Z1095⟩,⟨Z1918,Z7048,Z1918,Z1918⟩,⟨Z2674,(R Z7696 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z506,Z3877,Z506,Z506⟩,⟨Z1315,(R (R Z6525 u89 89) u123 123),Z1315,Z1315⟩,⟨Z2025,Z7178,Z2025,Z2025⟩,⟨Z2865,(R Z7802 u105 105),Z2865,Z2865⟩⟩,⟨⟨Z650,Z4863,Z650,Z650⟩,⟨(R u96 Z1546 96),Z6758,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),(R Z7309 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z697,Z4922,Z697,Z697⟩,⟨(R u96 Z1604 96),Z6808,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2304,Z7354,Z2304,Z2304⟩⟩,⟨⟨Z184,Z3503,Z184,Z184⟩,⟨(R Z986 u81 81),Z5970,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,(R Z6957 u123 123),Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R Z7521 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3738,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1140,Z6294,Z1140,Z1140⟩,⟨Z1957,(R Z7080 u123 123),Z1957,Z1957⟩,⟨Z2750,(R Z7719 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z545,Z4168,Z545,Z545⟩,⟨Z1394,(R Z6601 u105 105),Z1394,Z1394⟩,⟨(R u112 Z2073 112),Z7211,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2988 122),(R Z7842 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z748,Z5002,Z748,Z748⟩,⟨(R u96 Z1644 96),(R Z6846 u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2343 u105 105),Z7398,(R Z2343 u105 105),(R Z2343 u105 105)⟩⟩,⟨⟨(R Z218 u21 21),Z3591,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1018,Z6050,Z1018,Z1018⟩,⟨Z1852,Z7001,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z7579 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨(R u85 Z1189 85),(R Z6373 u105 105),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1978,(R Z7127 u89 89),Z1978,Z1978⟩,⟨Z2787,Z7747,Z2787,Z2787⟩⟩,⟨⟨Z590,Z4745,Z590,Z590⟩,⟨(R u96 Z1446 96),(R (R Z6647 u105 105) u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2176 122),Z7248,(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R Z3075 u58 58)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5117,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6883 u123 123),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R Z7439 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨Z1039,Z6105,Z1039,Z1039⟩,⟨Z1871,Z7023,Z1871,Z1871⟩,⟨(R Z2626 u123 123),(R (R Z7616 u105 105) u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z481 u9 9),Z3858,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1242 96),(R Z6495 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,(R Z7153 u105 105),Z2010,Z2010⟩,⟨Z2831,(R Z7776 u105 105),Z2831,Z2831⟩⟩,⟨⟨Z620,Z4781,Z620,Z620⟩,⟨Z1508,Z6738,Z1508,Z1508⟩,⟨Z2209,(R Z7277 u105 105),Z2209,Z2209⟩,(R Z3153 u121 121)⟩⟩,⟨⟨⟨Z146,Z3451,Z146,Z146⟩,⟨(R Z933 u81 81),Z5355,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6909,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R Z7473 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z315,Z3677,Z315,Z315⟩,⟨Z1115,Z6194,Z1115,Z1115⟩,⟨(R Z1923 u69 69),Z7053,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2678,(R Z7700 u89 89),Z2678,Z2678⟩⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,⟨(R u122 Z1349 122),(R Z6530 u89 89),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2029,Z7182,Z2029,Z2029⟩,⟨Z2872,(R Z7810 u123 123),Z2872,Z2872⟩⟩,⟨⟨Z657,Z4904,Z657,Z657⟩,⟨(R u96 Z1556 96),Z6765,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),(R Z7313 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,Z4927,Z715,Z715⟩,⟨(R u96 Z1608 96),(R Z6831 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,(R Z7363 u105 105),Z2313,Z2313⟩⟩,⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z991,Z5994,Z991,Z991⟩,⟨Z1828,(R Z6982 u89 89),Z1828,Z1828⟩,⟨(R u112 Z2480 112),(R Z7529 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1166,Z6314,Z1166,Z1166⟩,⟨Z1962,(R Z7088 u105 105),Z1962,Z1962⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7725 u89 89) u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z554,Z4652,Z554,Z554⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z6622 u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2084,(R Z7220 u105 105),Z2084,Z2084⟩,(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z766,Z5020,Z766,Z766⟩,⟨(R u96 Z1649 96),Z6857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2347 u105 105),Z7405,(R Z2347 u105 105),(R Z2347 u105 105)⟩⟩,⟨⟨Z251,Z3613,Z251,Z251⟩,⟨Z1023,Z6070,Z1023,Z1023⟩,⟨Z1857,Z7005,Z1857,Z1857⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7584 u89 89),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z404,Z3820,Z404,Z404⟩,⟨(R u32 Z1212 32),Z6385,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1988,Z7132,Z1988,Z1988⟩,⟨Z2807,(R (R Z7752 u105 105) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z595,Z4749,Z595,Z595⟩,⟨(R u96 Z1456 96),(R Z6651 u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2180,Z7257,Z2180,Z2180⟩,(R u122 Z3094 122)⟩⟩,⟨⟨⟨Z113,Z3424,Z113,Z113⟩,⟨Z883,Z5161,Z883,Z883⟩,⟨Z1750,(R Z6890 u89 89),Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z7445,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3647,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1072 85),Z6129,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1886,Z7038,Z1886,Z1886⟩,⟨Z2648,(R Z7628 u123 123),Z2648,Z2648⟩⟩,⟨⟨Z488,Z3862,Z488,Z488⟩,⟨Z1255,(R Z6503 u89 89),Z1255,Z1255⟩,⟨Z2016,(R Z7161 u123 123),Z2016,Z2016⟩,⟨Z2836,(R Z7781 u105 105),Z2836,Z2836⟩⟩,⟨⟨Z634,Z4816,Z634,Z634⟩,⟨(R u32 Z1520 32),(R Z6746 u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2224,Z7289,Z2224,Z2224⟩,Z3158⟩⟩,⟨⟨⟨Z164,Z3460,Z164,Z164⟩,⟨Z944,Z5399,Z944,Z944⟩,⟨Z1798,(R Z6915 u123 123),Z1798,Z1798⟩,⟨(R u112 Z2434 112),(R Z7490 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z321,Z3699,Z321,Z321⟩,⟨(R u85 Z1124 85),(R Z6205 u105 105),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1930,Z7059,Z1930,Z1930⟩,⟨(R u113 Z2712 113),(R (R Z7705 u89 89) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z518,Z3984,Z518,Z518⟩,⟨(R u122 Z1353 122),Z6545,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2041 48),Z7187,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2888,(R Z7819 u105 105),Z2888,Z2888⟩⟩,⟨⟨(R Z668 u69 69),Z4908,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),(R Z6772 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z7326,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u48 (R u32 Z3280 32) 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z678,Z4915,Z678,Z678⟩,⟨(R u32 Z1581 32),Z6788,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R (R Z7346 u89 89) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z176,Z3491,Z176,Z176⟩,⟨Z967,Z5875,Z967,Z967⟩,⟨Z1813,(R Z6935 u89 89),Z1813,Z1813⟩,⟨(R u48 Z2462 48),(R Z7513 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z333,Z3708,Z333,Z333⟩,⟨(R u85 Z1129 85),Z6234,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1943,(R Z7066 u123 123),Z1943,Z1943⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7711 u89 89),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R Z536 u9 9),Z4100,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1374,Z6570,Z1374,Z1374⟩,⟨(R u112 Z2058 112),(R Z7200 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7826 u105 105),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z723,Z4933,Z723,Z723⟩,⟨(R u32 Z1632 32),(R (R Z6837 u89 89) u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,(R Z7377 u105 105),Z2329,Z2329⟩⟩,⟨⟨Z193,Z3540,Z193,Z193⟩,⟨Z1004,Z6026,Z1004,Z1004⟩,⟨Z1843,(R Z6987 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2506 113),(R Z7546 u105 105),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z377,Z3793,Z377,Z377⟩,⟨(R u85 Z1177 85),(R Z6357 u89 89),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1971,(R Z7119 u89 89),Z1971,Z1971⟩,⟨Z2780,Z7733,Z2780,Z2780⟩⟩,⟨⟨Z562,Z4735,Z562,Z562⟩,⟨(R u32 Z1425 32),(R Z6631 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,(R Z7240 u89 89),Z2136,Z2136⟩,Z3005⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨Z774,Z5063,Z774,Z774⟩,⟨(R u96 Z1658 96),(R Z6865 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z7419,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z270,Z3619,Z270,Z270⟩,⟨Z1029,Z6078,Z1029,Z1029⟩,⟨Z1864,(R Z7014 u123 123),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7595 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3826,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z1221 32),Z6418,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1994,Z7140,Z1994,Z1994⟩,⟨Z2817,Z7765,Z2817,Z2817⟩⟩,⟨⟨Z606,Z4769,Z606,Z606⟩,⟨(R Z1488 u21 21),Z6717,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2191,Z7266,Z2191,Z2191⟩,Z3109⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z5225,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1763,Z6895,Z1763,Z1763⟩,⟨(R u48 Z2403 48),(R Z7461 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z300,Z3658,Z300,Z300⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6170,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7045,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2659,(R Z7692 u89 89),Z2659,Z2659⟩⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨Z1307,(R Z6509 u89 89),Z1307,Z1307⟩,⟨Z2022,Z7173,Z2022,Z2022⟩,⟨Z2841,(R Z7798 u105 105),Z2841,Z2841⟩⟩,⟨⟨Z645,Z4857,Z645,Z645⟩,⟨(R u32 Z1533 32),(R Z6753 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7301,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 (R u96 Z3306 96) 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z693,Z4919,Z693,Z693⟩,⟨(R u96 Z1601 96),(R Z6799 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R (R Z7351 u89 89) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨Z181,Z3498,Z181,Z181⟩,⟨(R Z983 u81 81),Z5962,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,Z6949,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z7517 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z343,Z3722,Z343,Z343⟩,⟨Z1134,(R Z6266 u105 105),Z1134,Z1134⟩,⟨Z1954,Z7072,Z1954,Z1954⟩,⟨Z2734,(R (R (R Z7716 u89 89) u105 105) u123 123),Z2734,Z2734⟩⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,⟨Z1380,Z6577,Z1380,Z1380⟩,⟨(R u112 Z2067 112),Z7207,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7833,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z739,Z4942,Z739,Z739⟩,⟨(R u32 Z1639 32),Z6842,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2337,(R Z7382 u105 105),Z2337,Z2337⟩⟩,⟨⟨(R u1 Z205 1),Z3561,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1015,Z6042,Z1015,Z1015⟩,⟨Z1847,(R Z6994 u105 105),Z1847,Z1847⟩,⟨(R u113 Z2513 113),(R Z7551 u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨(R u85 Z1186 85),Z6366,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1975,(R Z7123 u89 89),Z1975,Z1975⟩,⟨Z2784,(R Z7741 u105 105),Z2784,Z2784⟩⟩,⟨⟨Z567,Z4741,Z567,Z567⟩,⟨(R u96 Z1440 96),(R Z6639 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2151,(R Z7244 u89 89),Z2151,Z2151⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5070,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R Z6876 u123 123),Z1712,Z1712⟩,⟨(R u48 Z2363 48),(R Z7436 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z286,Z3635,Z286,Z286⟩,⟨Z1036,(R Z6094 u123 123),Z1036,Z1036⟩,⟨Z1868,(R Z7018 u105 105),Z1868,Z1868⟩,⟨(R u113 Z2613 113),(R Z7612 u105 105),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3837,Z475,Z475⟩,⟨(R u96 Z1236 96),Z6446,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2006,(R Z7150 u123 123),Z2006,Z2006⟩,⟨Z2821,Z7771,Z2821,Z2821⟩⟩,⟨⟨Z616,Z4777,Z616,Z616⟩,⟨Z1502,(R Z6729 u123 123),Z1502,Z1502⟩,⟨Z2204,(R Z7273 u105 105),Z2204,Z2204⟩,Z3141⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z930 u81 81),Z5272,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6900,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R Z7469 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z305,Z3666,Z305,Z305⟩,⟨Z1112,Z6182,Z1112,Z1112⟩,⟨(R Z1919 u69 69),Z7049,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2675,(R Z7697 u89 89),Z2675,Z2675⟩⟩,⟨⟨Z507,Z3878,Z507,Z507⟩,⟨Z1324,(R (R Z6526 u89 89) u123 123),Z1324,Z1324⟩,⟨Z2026,Z7179,Z2026,Z2026⟩,⟨Z2866,Z7804,Z2866,Z2866⟩⟩,⟨⟨Z651,Z4866,Z651,Z651⟩,⟨(R u96 Z1547 96),(R Z6762 u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),Z7310,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z702,Z4923,Z702,Z702⟩,⟨(R u96 Z1605 96),(R Z6811 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2308,(R Z7355 u105 105),Z2308,Z2308⟩⟩,⟨⟨Z185,Z3505,Z185,Z185⟩,⟨(R Z988 u81 81),Z5974,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,(R Z6960 u89 89),Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z7524 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3739,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1147,Z6298,Z1147,Z1147⟩,⟨Z1958,Z7081,Z1958,Z1958⟩,⟨Z2754,(R (R Z7721 u89 89) u123 123),Z2754,Z2754⟩⟩,⟨⟨Z548,Z4184,Z548,Z548⟩,⟨Z1403,(R Z6602 u105 105),Z1403,Z1403⟩,⟨(R u112 Z2074 112),(R Z7213 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2991 122),(R Z7851 u123 123),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z749,Z5014,Z749,Z749⟩,⟨(R u96 Z1645 96),(R Z6849 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2344 u105 105),(R Z7400 u89 89),(R Z2344 u105 105),(R Z2344 u105 105)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨Z1019,(R Z6058 u89 89),Z1019,Z1019⟩,⟨Z1853,(R Z7002 u105 105),Z1853,Z1853⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7580 u89 89),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z392,Z3816,Z392,Z392⟩,⟨(R u85 Z1190 85),(R Z6374 u105 105),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1980,Z7129,Z1980,Z1980⟩,⟨Z2795,(R Z7748 u105 105),Z2795,Z2795⟩⟩,⟨⟨Z591,Z4746,Z591,Z591⟩,⟨(R u96 Z1450 96),(R (R Z6648 u105 105) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2177,(R Z7250 u105 105),Z2177,Z2177⟩,(R Z3078 u58 58)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5128,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6884,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z7440 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z290,Z3642,Z290,Z290⟩,⟨Z1040,Z6113,Z1040,Z1040⟩,⟨Z1873,Z7027,Z1873,Z1873⟩,⟨Z2628,(R Z7617 u105 105),Z2628,Z2628⟩⟩,⟨⟨(R Z483 u9 9),Z3859,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1244 96),(R Z6498 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2013,(R Z7154 u105 105),Z2013,Z2013⟩,⟨Z2833,(R Z7777 u105 105),Z2833,Z2833⟩⟩,⟨⟨Z621,Z4782,Z621,Z621⟩,⟨(R u85 Z1512 85),Z6739,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2212,(R Z7281 u123 123),Z2212,Z2212⟩,(R Z3154 u121 121)⟩⟩,⟨⟨⟨Z158,Z3452,Z158,Z158⟩,⟨(R Z934 u81 81),Z5359,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6910 u105 105),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R Z7477 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z316,Z3679,Z316,Z316⟩,⟨(R Z1117 u21 21),Z6197,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1924,Z7055,Z1924,Z1924⟩,⟨Z2679,(R Z7701 u89 89),Z2679,Z2679⟩⟩,⟨⟨Z511,Z3884,Z511,Z511⟩,⟨Z1350,Z6533,Z1350,Z1350⟩,⟨Z2030,Z7183,Z2030,Z2030⟩,⟨Z2873,(R Z7813 u123 123),Z2873,Z2873⟩⟩,⟨⟨Z660,Z4905,Z660,Z660⟩,⟨(R u96 Z1557 96),(R Z6768 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),(R Z7318 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3323,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z718,Z4928,Z718,Z718⟩,⟨Z1624,(R (R Z6832 u89 89) u105 105),Z1624,Z1624⟩,⟨Z2314,Z7364,Z2314,Z2314⟩⟩,⟨⟨Z189,Z3530,Z189,Z189⟩,⟨Z992,Z5998,Z992,Z992⟩,⟨Z1830,(R Z6983 u89 89),Z1830,Z1830⟩,⟨(R u112 Z2481 112),(R Z7532 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨Z1167,Z6318,Z1167,Z1167⟩,⟨Z1966,(R Z7096 u89 89),Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7726 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z4668,Z557,Z557⟩,⟨(R (R Z1410 u89 89) u123 123),Z6625,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u57 Z2086 57),Z7221,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z768,Z5029,Z768,Z768⟩,⟨(R u96 Z1650 96),(R Z6861 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z7409 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z256,Z3615,Z256,Z256⟩,⟨Z1024,(R Z6073 u105 105),Z1024,Z1024⟩,⟨Z1858,(R Z7007 u123 123),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R (R Z7586 u89 89) u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z405,Z3821,Z405,Z405⟩,⟨(R u32 Z1215 32),Z6398,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z7133,Z1989,Z1989⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7753 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z599,Z4750,Z599,Z599⟩,⟨(R u96 Z1457 96),Z6673,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2181 122),(R Z7258 u105 105),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,Z5174,Z894,Z894⟩,⟨Z1759,Z6891,Z1759,Z1759⟩,⟨(R u112 Z2388 112),(R Z7446 u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3649,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1077 85),(R Z6141 u105 105),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7039,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7688 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,⟨(R u57 Z1258 57),(R (R Z6505 u89 89) u105 105),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2017,Z7162,Z2017,Z2017⟩,⟨Z2837,(R Z7785 u123 123),Z2837,Z2837⟩⟩,⟨⟨(R Z639 u9 9),Z4828,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z6747,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,(R Z7292 u123 123),Z2233,Z2233⟩,Z3166⟩⟩,⟨⟨⟨Z165,Z3462,Z165,Z165⟩,⟨(R (R Z958 u17 17) u51 51),Z5511,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1801,Z6917,Z1801,Z1801⟩,⟨(R u112 Z2435 112),Z7491,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z322,Z3701,Z322,Z322⟩,⟨(R u85 Z1125 85),(R Z6206 u105 105),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1931,Z7060,Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R Z7706 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z4052,Z522,Z522⟩,⟨(R Z1354 u89 89),Z6549,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2044 48),Z7188,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,(R (R Z7821 u105 105) u123 123),Z2890,Z2890⟩⟩,⟨⟨(R Z669 u69 69),Z4910,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1561 96),(R Z6777 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),(R Z7330 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u48 (R u32 Z3283 32) 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z679,Z4916,Z679,Z679⟩,⟨(R u32 Z1582 32),(R Z6791 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z7347 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨Z178,Z3493,Z178,Z178⟩,⟨Z971,Z5887,Z971,Z971⟩,⟨Z1814,Z6938,Z1814,Z1814⟩,⟨(R u48 Z2464 48),(R Z7514 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨(R u85 Z1130 85),Z6238,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1948,Z7068,Z1948,Z1948⟩,⟨(R u113 Z2724 113),(R (R Z7712 u89 89) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4104,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1375,(R Z6573 u105 105),Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z7201,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R (R Z7828 u105 105) u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z4934,Z724,Z724⟩,⟨(R u32 Z1634 32),(R Z6838 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2331,(R Z7378 u105 105),Z2331,Z2331⟩⟩,⟨⟨(R u1 Z195 1),Z3542,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1005,Z6030,Z1005,Z1005⟩,⟨Z1844,(R Z6988 u89 89),Z1844,Z1844⟩,⟨(R u113 Z2507 113),(R Z7547 u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z379,Z3794,Z379,Z379⟩,⟨(R u85 Z1178 85),(R Z6358 u89 89),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1972,(R Z7120 u89 89),Z1972,Z1972⟩,⟨Z2781,(R Z7734 u105 105),Z2781,Z2781⟩⟩,⟨⟨Z563,Z4736,Z563,Z563⟩,⟨(R u32 Z1430 32),(R Z6633 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2138,(R (R Z7241 u89 89) u105 105),Z2138,Z2138⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z775,Z5064,Z775,Z775⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6867 u105 105) u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),(R Z7421 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z272,Z3620,Z272,Z272⟩,⟨Z1030,Z6081,Z1030,Z1030⟩,⟨Z1865,Z7015,Z1865,Z1865⟩,⟨(R u113 Z2602 113),(R Z7598 u105 105),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨(R u96 Z1229 96),(R Z6421 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,(R Z7143 u123 123),Z1996,Z1996⟩,⟨Z2818,(R Z7768 u123 123),Z2818,Z2818⟩⟩,⟨⟨Z611,Z4771,Z611,Z611⟩,⟨(R Z1490 u21 21),(R Z6720 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2198,Z7267,Z2198,Z2198⟩,Z3115⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z5237,Z921,Z921⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z7462,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z302,Z3661,Z302,Z302⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6174,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1899,(R Z7046 u105 105),Z1899,Z1899⟩,⟨Z2671,(R Z7693 u89 89),Z2671,Z2671⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨Z1309,(R Z6510 u89 89),Z1309,Z1309⟩,⟨Z2023,Z7174,Z2023,Z2023⟩,⟨Z2847,(R Z7799 u105 105),Z2847,Z2847⟩⟩,⟨⟨Z647,Z4858,Z647,Z647⟩,⟨(R u32 Z1534 32),Z6754,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7302,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 (R u96 Z3309 96) 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z694,Z4920,Z694,Z694⟩,⟨(R u96 Z1602 96),(R Z6804 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),(R Z7352 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z182,Z3500,Z182,Z182⟩,⟨(R Z984 u81 81),Z5963,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,Z6951,Z1819,Z1819⟩,⟨(R u112 Z2472 112),(R Z7518 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z346,Z3733,Z346,Z346⟩,⟨Z1138,Z6290,Z1138,Z1138⟩,⟨Z1955,Z7074,Z1955,Z1955⟩,⟨Z2748,(R (R Z7717 u89 89) u105 105),Z2748,Z2748⟩⟩,⟨⟨Z543,Z4160,Z543,Z543⟩,⟨Z1383,Z6581,Z1383,Z1383⟩,⟨(R u112 Z2070 112),(R Z7208 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u57 Z2916 57) u58 58),(R Z7835 u123 123),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z741,Z4943,Z741,Z741⟩,⟨(R u32 Z1642 32),Z6843,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2341,(R Z7386 u123 123),Z2341,Z2341⟩⟩,⟨⟨(R u1 Z207 1),Z3572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1016,Z6046,Z1016,Z1016⟩,⟨Z1848,Z6996,Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R Z7559 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z385,Z3810,Z385,Z385⟩,⟨(R u85 Z1187 85),Z6369,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1976,(R Z7124 u89 89),Z1976,Z1976⟩,⟨Z2785,Z7742,Z2785,Z2785⟩⟩,⟨⟨Z573,Z4742,Z573,Z573⟩,⟨(R u96 Z1444 96),(R (R Z6645 u105 105) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2154,(R (R Z7246 u89 89) u123 123),Z2154,Z2154⟩,(R Z3024 u51 51)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5078,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z6879 u123 123),Z1723,Z1723⟩,⟨(R u48 Z2364 48),(R (R Z7437 u89 89) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z287,Z3637,Z287,Z287⟩,⟨Z1037,Z6098,Z1037,Z1037⟩,⟨Z1869,(R (R Z7020 u105 105) u123 123),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z7613 u105 105),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3852,Z478,Z478⟩,⟨(R u96 Z1238 96),(R Z6493 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z7151,Z2007,Z2007⟩,⟨Z2822,Z7772,Z2822,Z2822⟩⟩,⟨⟨Z617,Z4778,Z617,Z617⟩,⟨(R u85 Z1506 85),Z6732,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2205,(R Z7274 u105 105),Z2205,Z2205⟩,Z3147⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z931 u81 81),Z5294,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1787 u33 33),(R Z6906 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2428 112),(R Z7470 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z308,Z3668,Z308,Z308⟩,⟨Z1113,Z6184,Z1113,Z1113⟩,⟨(R Z1920 u69 69),(R Z7051 u123 123),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2676,(R (R Z7698 u89 89) u105 105),Z2676,Z2676⟩⟩,⟨⟨Z508,Z3880,Z508,Z508⟩,⟨Z1347,(R (R Z6527 u89 89) u123 123),Z1347,Z1347⟩,⟨Z2027,Z7180,Z2027,Z2027⟩,⟨Z2867,(R Z7806 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z654,Z4867,Z654,Z654⟩,⟨(R u96 Z1548 96),Z6763,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),Z7311,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3222⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3320,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z704,Z4924,Z704,Z704⟩,⟨(R u96 Z1606 96),(R Z6829 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2310,Z7357,Z2310,Z2310⟩⟩,⟨⟨Z186,Z3506,Z186,Z186⟩,⟨Z989,Z5978,Z989,Z989⟩,⟨Z1826,(R Z6964 u105 105),Z1826,Z1826⟩,⟨(R u112 Z2477 112),Z7525,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3756,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1148,(R Z6306 u89 89),Z1148,Z1148⟩,⟨Z1959,(R Z7084 u89 89),Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7722 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z550,Z4584,Z550,Z550⟩,⟨(R Z1407 u89 89),(R Z6603 u105 105),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2076 112),(R Z7216 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3361,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z761,Z5016,Z761,Z761⟩,⟨(R u96 Z1646 96),(R Z6854 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,Z7403,Z2345,Z2345⟩⟩,⟨⟨Z249,Z3595,Z249,Z249⟩,⟨Z1021,Z6065,Z1021,Z1021⟩,⟨Z1854,Z7003,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R (R Z7581 u89 89) u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z400,Z3817,Z400,Z400⟩,⟨Z1193,Z6377,Z1193,Z1193⟩,⟨Z1981,(R Z7130 u105 105),Z1981,Z1981⟩,⟨Z2796,(R Z7749 u105 105),Z2796,Z2796⟩⟩,⟨⟨Z593,Z4747,Z593,Z593⟩,⟨(R u96 Z1451 96),(R Z6649 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2178 122),Z7252,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5132,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6885,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2385 112),(R (R Z7442 u89 89) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z292,Z3644,Z292,Z292⟩,⟨Z1041,Z6114,Z1041,Z1041⟩,⟨Z1875,(R Z7029 u123 123),Z1875,Z1875⟩,⟨Z2646,(R Z7621 u123 123),Z2646,Z2646⟩⟩,⟨⟨(R Z484 u9 9),Z3860,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1245 96),(R Z6501 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,(R (R Z7156 u105 105) u123 123),Z2014,Z2014⟩,⟨Z2834,(R Z7778 u105 105),Z2834,Z2834⟩⟩,⟨⟨Z622,Z4789,Z622,Z622⟩,⟨(R Z1515 u89 89),(R Z6741 u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2213,(R Z7285 u123 123),Z2213,Z2213⟩,(R Z3156 u121 121)⟩⟩,⟨⟨⟨Z159,Z3455,Z159,Z159⟩,⟨Z936,Z5362,Z936,Z936⟩,⟨Z1796,Z6911,Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R Z7481 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z317,Z3686,Z317,Z317⟩,⟨(R Z1119 u21 21),Z6199,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1925,(R Z7057 u89 89),Z1925,Z1925⟩,⟨Z2680,(R (R Z7703 u89 89) u123 123),Z2680,Z2680⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨(R u122 Z1351 122),(R Z6541 u105 105),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2035 48),Z7184,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2879,(R Z7817 u123 123),Z2879,Z2879⟩⟩,⟨⟨(R Z665 u69 69),Z4906,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1558 96),Z6769,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),(R Z7321 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z719,Z4929,Z719,Z719⟩,⟨(R u32 Z1627 32),(R Z6833 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R Z7370 u105 105),Z2315,Z2315⟩⟩,⟨⟨Z190,Z3531,Z190,Z190⟩,⟨Z993,(R Z6002 u105 105),Z993,Z993⟩,⟨Z1832,(R Z6984 u89 89),Z1832,Z1832⟩,⟨(R u112 Z2483 112),(R Z7537 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨Z1168,(R Z6322 u105 105),Z1168,Z1168⟩,⟨Z1968,(R Z7100 u105 105),Z1968,Z1968⟩,⟨Z2773,(R (R Z7728 u89 89) u123 123),Z2773,Z2773⟩⟩,⟨⟨Z559,Z4688,Z559,Z559⟩,⟨(R (R Z1412 u89 89) u123 123),Z6626,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u57 Z2089 57),(R Z7225 u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z771,Z5057,Z771,Z771⟩,⟨(R u96 Z1652 96),Z6862,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),(R Z7412 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z257,Z3616,Z257,Z257⟩,⟨Z1025,(R Z6074 u105 105),Z1025,Z1025⟩,⟨Z1859,(R Z7009 u105 105),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z7587 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1216 32),(R Z6406 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,(R Z7135 u123 123),Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),Z7755,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z600,Z4751,Z600,Z600⟩,⟨(R u96 Z1458 96),Z6685,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2182 122),Z7260,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3428,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5179,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1760,Z6892,Z1760,Z1760⟩,⟨(R u112 Z2389 112),(R Z7451 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1083 85),(R Z6142 u105 105),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1893 u33 33),(R Z7042 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7689 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨(R u57 Z1261 57),(R (R Z6506 u89 89) u105 105),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2018,(R Z7165 u123 123),Z2018,Z2018⟩,⟨Z2838,Z7787,Z2838,Z2838⟩⟩,⟨⟨(R Z640 u9 9),Z4839,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1530 32),Z6748,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7294,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z172,Z3463,Z172,Z172⟩,⟨(R (R Z959 u17 17) u51 51),Z5676,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1808,(R Z6921 u89 89),Z1808,Z1808⟩,⟨(R u112 Z2436 112),Z7493,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z323,Z3703,Z323,Z323⟩,⟨(R u85 Z1126 85),Z6209,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,(R Z7061 u105 105),Z1934,Z1934⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7707 u89 89),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,⟨Z1360,Z6553,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z7189,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,(R Z7822 u105 105),Z2891,Z2891⟩⟩,⟨⟨(R Z670 u69 69),Z4911,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1574 32),(R Z6782 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R Z7343 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u48 (R u32 Z3284 32) 48),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z680,Z4917,Z680,Z680⟩,⟨(R u96 Z1599 96),(R Z6795 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z7348 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨Z179,Z3495,Z179,Z179⟩,⟨Z980,Z5954,Z980,Z980⟩,⟨Z1815,(R Z6939 u105 105),Z1815,Z1815⟩,⟨(R u48 Z2467 48),(R (R Z7515 u89 89) u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨(R u85 Z1131 85),(R Z6250 u89 89),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1951,Z7069,Z1951,Z1951⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7713 u89 89) u105 105),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,⟨Z1376,(R Z6574 u105 105),Z1376,Z1376⟩,⟨(R u112 Z2064 112),Z7202,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7829 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z735,Z4935,Z735,Z735⟩,⟨(R u32 Z1637 32),Z6840,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2335,(R Z7379 u105 105),Z2335,Z2335⟩⟩,⟨⟨(R u1 Z199 1),Z3559,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1010,Z6034,Z1010,Z1010⟩,⟨Z1845,(R (R Z6990 u89 89) u123 123),Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R Z7548 u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨Z1180,(R Z6359 u89 89),Z1180,Z1180⟩,⟨Z1973,(R (R Z7121 u89 89) u105 105),Z1973,Z1973⟩,⟨Z2782,Z7736,Z2782,Z2782⟩⟩,⟨⟨Z564,Z4738,Z564,Z564⟩,⟨(R u32 Z1431 32),(R Z6635 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2141,(R Z7242 u89 89),Z2141,Z2141⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z777,Z5066,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6868 u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),(R Z7434 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z284,Z3632,Z284,Z284⟩,⟨Z1031,Z6085,Z1031,Z1031⟩,⟨Z1866,(R Z7016 u105 105),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z7605 u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,⟨(R u96 Z1232 96),(R Z6422 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,(R Z7145 u105 105),Z2001,Z2001⟩,⟨Z2819,(R Z7769 u105 105),Z2819,Z2819⟩⟩,⟨⟨Z612,Z4774,Z612,Z612⟩,⟨(R u85 Z1500 85),Z6721,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2200,(R Z7270 u123 123),Z2200,Z2200⟩,Z3121⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z5243,Z923,Z923⟩,⟨Z1770,Z6897,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z7464,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z303,Z3663,Z303,Z303⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6178,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1911,Z7047,Z1911,Z1911⟩,⟨Z2673,(R (R Z7695 u89 89) u123 123),Z2673,Z2673⟩⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,⟨Z1312,(R Z6518 u89 89),Z1312,Z1312⟩,⟨Z2024,(R Z7177 u89 89),Z2024,Z2024⟩,⟨Z2852,(R (R Z7801 u105 105) u123 123),Z2852,Z2852⟩⟩,⟨⟨Z648,Z4861,Z648,Z648⟩,⟨(R u32 Z1535 32),(R Z6757 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,(R Z7305 u123 123),Z2242,Z2242⟩,(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 (R u96 Z3310 96) 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z695,Z4921,Z695,Z695⟩,⟨(R u96 Z1603 96),(R Z6807 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z7353,Z2295,Z2295⟩⟩,⟨⟨Z183,Z3501,Z183,Z183⟩,⟨(R Z985 u81 81),Z5966,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1820,(R Z6952 u105 105),Z1820,Z1820⟩,⟨(R u112 Z2473 112),(R (R Z7520 u89 89) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3737,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1139,Z6293,Z1139,Z1139⟩,⟨Z1956,(R Z7075 u105 105),Z1956,Z1956⟩,⟨Z2749,(R Z7718 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,⟨Z1385,Z6597,Z1385,Z1385⟩,⟨(R u112 Z2071 112),Z7209,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2985 122),(R Z7838 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z747,Z4981,Z747,Z747⟩,⟨(R u96 Z1643 96),Z6844,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2342 u105 105),(R Z7393 u123 123),(R Z2342 u105 105),(R Z2342 u105 105)⟩⟩,⟨⟨(R u1 Z212 1),Z3589,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1017,Z6048,Z1017,Z1017⟩,⟨Z1850,(R Z6999 u123 123),Z1850,Z1850⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7578 u89 89),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z386,Z3811,Z386,Z386⟩,⟨(R u85 Z1188 85),Z6370,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,(R (R Z7126 u89 89) u123 123),Z1977,Z1977⟩,⟨Z2786,Z7743,Z2786,Z2786⟩⟩,⟨⟨Z588,Z4743,Z588,Z588⟩,⟨(R u96 Z1445 96),(R (R Z6646 u105 105) u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2159 u58 58),(R Z7247 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3052⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5105,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6880,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z7438 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z288,Z3639,Z288,Z288⟩,⟨Z1038,Z6102,Z1038,Z1038⟩,⟨Z1870,(R Z7021 u105 105),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z7614 u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u9 9),Z3854,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1241 96),(R Z6494 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2009,(R Z7152 u105 105),Z2009,Z2009⟩,⟨Z2823,(R Z7774 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨(R u85 Z1507 85),(R Z6737 u89 89),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2207,(R (R Z7276 u105 105) u123 123),Z2207,Z2207⟩,(R Z3152 u121 121)⟩⟩,⟨⟨⟨Z141,Z3447,Z141,Z141⟩,⟨(R Z932 u81 81),Z5342,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6908,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R (R Z7472 u105 105) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z314,Z3670,Z314,Z314⟩,⟨Z1114,Z6193,Z1114,Z1114⟩,⟨(R Z1922 u69 69),Z7052,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2677,(R Z7699 u89 89),Z2677,Z2677⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨(R u122 Z1348 122),(R (R Z6528 u89 89) u123 123),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2028,(R Z7181 u105 105),Z2028,Z2028⟩,⟨Z2870,Z7808,Z2870,Z2870⟩⟩,⟨⟨Z656,Z4903,Z656,Z656⟩,⟨(R u96 Z1549 96),Z6764,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),Z7312,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3229⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z714,Z4926,Z714,Z714⟩,⟨(R u96 Z1607 96),(R Z6830 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,(R Z7360 u123 123),Z2312,Z2312⟩⟩,⟨⟨Z187,Z3510,Z187,Z187⟩,⟨Z990,(R Z5986 u89 89),Z990,Z990⟩,⟨Z1827,(R Z6969 u123 123),Z1827,Z1827⟩,⟨(R u112 Z2478 112),Z7526,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3758,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1158,Z6310,Z1158,Z1158⟩,⟨Z1960,Z7087,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7723 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z551,Z4644,Z551,Z551⟩,⟨(R (R Z1408 u89 89) u123 123),Z6609,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2079,Z7219,Z2079,Z2079⟩,(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z765,Z5019,Z765,Z765⟩,⟨(R u96 Z1648 96),(R Z6856 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u105 105),(R Z7404 u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩⟩,⟨⟨Z250,Z3596,Z250,Z250⟩,⟨Z1022,Z6067,Z1022,Z1022⟩,⟨Z1856,Z7004,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7582 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z403,Z3818,Z403,Z403⟩,⟨Z1199,Z6381,Z1199,Z1199⟩,⟨Z1983,Z7131,Z1983,Z1983⟩,⟨Z2797,(R Z7750 u105 105),Z2797,Z2797⟩⟩,⟨⟨Z594,Z4748,Z594,Z594⟩,⟨(R u96 Z1452 96),(R Z6650 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2179 122),(R Z7255 u123 123),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5150,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z6886,Z1749,Z1749⟩,⟨(R u112 Z2386 112),(R Z7443 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z293,Z3645,Z293,Z293⟩,⟨(R u85 Z1070 85),(R Z6126 u89 89),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1880,(R Z7032 u123 123),Z1880,Z1880⟩,⟨Z2647,(R Z7625 u123 123),Z2647,Z2647⟩⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,⟨(R u96 Z1247 96),(R Z6502 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2015,(R Z7157 u105 105),Z2015,Z2015⟩,⟨Z2835,(R (R Z7780 u105 105) u123 123),Z2835,Z2835⟩⟩,⟨⟨Z627,Z4790,Z627,Z627⟩,⟨Z1519,Z6742,Z1519,Z1519⟩,⟨Z2214,(R Z7288 u123 123),Z2214,Z2214⟩,(R Z3157 u121 121)⟩⟩,⟨⟨⟨Z160,Z3456,Z160,Z160⟩,⟨Z941,Z5378,Z941,Z941⟩,⟨Z1797,Z6912,Z1797,Z1797⟩,⟨(R u112 Z2433 112),(R Z7488 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z318,Z3697,Z318,Z318⟩,⟨(R u85 Z1122 85),Z6202,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1929,Z7058,Z1929,Z1929⟩,⟨(R u113 Z2708 113),(R Z7704 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z517,Z3976,Z517,Z517⟩,⟨(R u122 Z1352 122),(R Z6542 u105 105),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2038 48),(R Z7186 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2887,(R Z7818 u105 105),Z2887,Z2887⟩⟩,⟨⟨(R Z666 u69 69),Z4907,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1559 96),Z6770,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),(R Z7325 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3326,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z720,Z4930,Z720,Z720⟩,⟨(R u32 Z1628 32),(R Z6834 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2318,Z7371,Z2318,Z2318⟩⟩,⟨⟨Z191,Z3533,Z191,Z191⟩,⟨Z999,Z6014,Z999,Z999⟩,⟨Z1834,(R (R Z6985 u89 89) u105 105),Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z7539 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z357,Z3763,Z357,Z357⟩,⟨(R Z1172 u21 21),Z6330,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1969,(R Z7105 u123 123),Z1969,Z1969⟩,⟨Z2774,(R Z7729 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z560,Z4733,Z560,Z560⟩,⟨(R u32 Z1419 32),(R Z6629 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u57 Z2095 57),(R Z7238 u89 89),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z772,Z5059,Z772,Z772⟩,⟨(R u96 Z1653 96),(R Z6863 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),Z7415,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,⟨Z1027,(R Z6075 u105 105),Z1027,Z1027⟩,⟨Z1860,Z7010,Z1860,Z1860⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7590 u105 105),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R u65 Z437 65),Z3824,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1218 32),Z6409,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1991,Z7137,Z1991,Z1991⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7757 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z601,Z4758,Z601,Z601⟩,⟨Z1463,Z6697,Z1463,Z1463⟩,⟨(R Z2184 u105 105),(R Z7263 u123 123),(R Z2184 u105 105),(R Z2184 u105 105)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z5183,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1761,Z6893,Z1761,Z1761⟩,⟨(R u112 Z2390 112),Z7452,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3654,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6143 u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7043,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7690 u89 89) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨(R u57 Z1267 57),(R (R Z6507 u89 89) u105 105),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2019,Z7169,Z2019,Z2019⟩,⟨Z2839,(R Z7796 u123 123),Z2839,Z2839⟩⟩,⟨⟨(R Z643 u9 9),Z4843,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1531 32),Z6750,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2237 u105 105),(R Z7296 u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z174,Z3488,Z174,Z174⟩,⟨(R (R Z960 u17 17) u51 51),Z5770,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1810,(R Z6925 u105 105),Z1810,Z1810⟩,⟨(R u112 Z2437 112),(R Z7494 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z326,Z3704,Z326,Z326⟩,⟨(R u85 Z1127 85),Z6210,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1936,Z7062,Z1936,Z1936⟩,⟨(R u113 Z2718 113),(R Z7708 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z533 u9 9),Z4088,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1368,(R Z6562 u123 123),Z1368,Z1368⟩,⟨(R u48 Z2048 48),(R Z7191 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2892,(R Z7823 u105 105),Z2892,Z2892⟩⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6783,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R Z7344 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3262 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36064 ok36064)
