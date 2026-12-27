import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22053 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9371873825534146887724) (lf 22541666230281) (lf 22541666230281)) (node (lf 1548465) (lf 127550328455176) (lf 1548465) (lf 1548465)) (node (lf 16577847527) (lf 945840589646413850) (lf 16577847527) (lf 16577847527)) (lf 3293511)) (node (node (lf 119859250970779) (lf 8855337977568157040698) (lf 119859250970779) (lf 119859250970779)) (node (lf 114912724082829) (lf 1071933684510507020) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1125990074983792676) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 846773498580074636) (lf 111059332055054) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 46734814781461) (lf 1107993268392067086) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302006923448) (lf 945863679390810154) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7600770210677578252312)) (node (node (lf 3825655833) (lf 141303619682354) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 115454224252948) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 1044950569250865222) (lf 3326217) (lf 3326217)) (lf 6420223629252828135454))) (node (node (node (lf 112161730035853) (lf 7600959373956556062766) (lf 112161730035853) (lf 112161730035853)) (node (lf 1026937276964864197) (lf 137447141163016) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9150666052579048063176) (lf 7748515301152875118618) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375445)) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 61028197556239) (lf 111055640625166) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896979) (lf 107756703268902) (lf 7986896979) (lf 7986896979)) (lf 3506559)) (node (node (lf 3288719401) (lf 141303619682324) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470535) (lf 1126035154961088526) (lf 52232641470535) (lf 52232641470535)) (node (lf 138004481663163) (lf 1126015363751493674) (lf 138004481663163) (lf 138004481663163)) (lf 9371864807339775852568)) (node (node (lf 67623924949035) (lf 1157552661676752978) (lf 67623924949035) (lf 67623924949035)) (node (lf 8523604055) (lf 127550328717332) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 9224480056511715786868) (lf 3359007) (lf 3359007)) (lf 9298239963929923944478))) (node (node (node (lf 221205) (lf 9150548926545760272430) (lf 221205) (lf 221205)) (node (lf 57729259970569) (lf 909804095508955148) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 9224317877447106904090) (lf 16846282987) (lf 16846282987)) (lf 3162467)) (node (node (lf 161631833538599) (lf 9372062995410194464846) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465169) (lf 90162503909390) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982748884) (lf 137447141163046) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 9297861653864642740240)) (node (node (lf 3691421747) (lf 141298250596388) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 90163309215764) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 134148203790386) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9371657643955939688476)) (node (node (lf 12685107357) (lf 1342291976) (lf 12685107357) (lf 12685107357)) (node (lf 761937) (lf 1071984262045827092) (lf 761937) (lf 761937)) (lf 3522857) (lf 7379535391378320605224))) (node (node (node (lf 117659959279768) (lf 9371783759039157452854) (lf 117659959279768) (lf 117659959279768)) (node (lf 1486246157188956235) (lf 9224065668171392303116) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856929839) (lf 1098968476816818212) (lf 62129856929839) (lf 62129856929839)) (lf 3408241)) (node (node (lf 1044936280432255140) (lf 141300398063624) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1728595) (lf 127550328487950) (lf 1728595) (lf 1728595)) (node (lf 136905775440087) (lf 1108000964973576230) (lf 136905775440087) (lf 136905775440087)) (lf 7600959357463881646096)) (node (node (lf 134702859460773) (lf 3355787297) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733439179) (lf 134148203528212) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 1108013059601662002) (lf 1056881) (lf 1056881)) (lf 7600959364060951412764)) (node (node (lf 12819325103) (lf 738675003700232200) (lf 12819325103) (lf 12819325103)) (node (lf 1892581) (lf 9076536759274302636058) (lf 1892581) (lf 1892581)) (lf 3350935) (lf 8855392010868080934952)))) (node (node (node (node (lf 1188989886728896521) (lf 7379517380278345973806) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 2105529) (lf 111055640805384) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 1107970178647670810) (lf 66528037642281) (lf 66528037642281)) (lf 3162443)) (node (node (lf 8117414157133615939724) (lf 9371873833230728282170) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14832738507) (lf 9002893890470824935436) (lf 14832738507) (lf 14832738507)) (node (lf 16175194345) (lf 9224254832549881741348) (lf 16175194345) (lf 16175194345)) (lf 3244411)) (node (node (lf 25841409253391) (lf 141303216979982) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 945866977925742606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979499) (lf 1107993268392067114) (lf 69827377979499) (lf 69827377979499)) (lf 9297915701458217795608)) (node (node (lf 8120639529) (lf 1157552660737228868) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 135247849472020) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 1108016358136594502) (lf 3293455) (lf 3293455)) (lf 9297915704756752678942))) (node (node (node (lf 43433863667727) (lf 9298059828740921819182) (lf 43433863667727) (lf 43433863667727)) (node (lf 125358554316997) (lf 134148203790344) (lf 125358554316997) (lf 125358554316997)) (node (lf 9150666052579047833768) (lf 9076680874462378754074) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539285)) (node (node (lf 29140078370853) (lf 9371900864724097204300) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405666967755) (lf 134148203380750) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 127550328487974) (lf 7718199347) (lf 7718199347)) (lf 6420151563962208682000)) (node (node (lf 3288702993) (lf 88521021210650) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415315) (lf 84665750994964) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052309766652090) (lf 107756837699634) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 9371873814539030609944)) (node (node (lf 138001394393243) (lf 1157562557281550418) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523603999) (lf 137447141326868) (lf 8523603999) (lf 8523603999)) (lf 3178789) (lf 7379481348182792060968))) (node (node (node (lf 679963) (lf 9371927869829187059758) (lf 679963) (lf 679963)) (node (lf 1044953874766045380) (lf 76968364245004) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16980517093) (lf 9003083049351756234778) (lf 16980517093) (lf 16980517093)) (lf 3309923)) (node (node (lf 31338833174537) (lf 9372026969911710318676) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965257) (lf 1125990074983677966) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 111055641034790) (lf 2023543) (lf 2023543)) (lf 7600815242275805528080)) (node (node (lf 7717969971) (lf 1107975676944629796) (lf 7717969971) (lf 7717969971)) (node (lf 14564384981) (lf 945846087204503572) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889951) (lf 1044946171204288562) (lf 140204578889951) (lf 140204578889951)) (lf 7895963154052764991516)) (node (node (lf 12684992669) (lf 2550300680) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 1108019656671526932) (lf 1827033) (lf 1827033)) (lf 3326251) (lf 7600959370658021179432))) (node (node (node (lf 118759605141657) (lf 9371864823832450269238) (lf 118759605141657) (lf 118759605141657)) (node (lf 119860593524939) (lf 882782497342275596) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826438094895) (lf 882795691481841700) (lf 69826438094895) (lf 69826438094895)) (lf 3506545)) (node (node (lf 1342130966965370923) (lf 141304022384648) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7718215763) (lf 107756703334414) (lf 7718215763) (lf 7718215763)) (node (lf 1144050661371723958) (lf 1126030756914511910) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 9298059812248247402512)) (node (node (lf 134152768102564) (lf 141300800765994) (lf 134152768102564) (lf 134152768102564)) (node (lf 138003676356819) (lf 107756703268884) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105585) (lf 1126030756914511922) (lf 2105585) (lf 2105585)) (lf 9298059818845317169180)) (node (node (lf 17114325175) (lf 84667093172232) (lf 17114325175) (lf 17114325175)) (node (lf 1908965) (lf 882790193923670042) (lf 1908965) (lf 1908965)) (lf 3506497) (lf 9150548923247225389096)))) (node (node (node (node (lf 42333143965709) (lf 9150404811357684154414) (lf 42333143965709) (lf 42333143965709)) (node (lf 1613893) (lf 107756703334408) (lf 1613893) (lf 1613893)) (node (lf 1621357445551554600) (lf 909811792090644506) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342667)) (node (node (lf 10551960982613844549646) (lf 8855365006862502707272) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13758931085) (lf 9076870017950147264524) (lf 13758931085) (lf 13758931085)) (node (lf 16175145137) (lf 1125990074983956516) (lf 16175145137) (lf 16175145137)) (lf 3441021)) (node (node (lf 12752126127) (lf 141297579147284) (lf 12752126127) (lf 12752126127)) (node (lf 134705007206611) (lf 1044950569250865166) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 130849266253866) (lf 68727731871803) (lf 68727731871803)) (lf 7600878297068635340824)) (node (node (lf 12416622761) (lf 141303216980038) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 945863679390810132) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 9224444004624952574026) (lf 3490065) (lf 3490065)) (lf 7600959365160463040542))) (node (node (node (lf 1187857) (lf 7896134300734210031662) (lf 1187857) (lf 1187857)) (node (lf 179226167279687) (lf 1126010965704917000) (lf 179226167279687) (lf 179226167279687)) (node (lf 7449960523) (lf 1071941381092065306) (lf 7449960523) (lf 7449960523)) (lf 3318163)) (node (node (lf 99517413531813) (lf 9372062994310682837068) (lf 99517413531813) (lf 99517413531813)) (node (lf 130855844045002) (lf 84664945688590) (lf 130855844045002) (lf 130855844045002)) (node (lf 68727597867093) (lf 107756703334438) (lf 68727597867093) (lf 68727597867093)) (lf 7822104113566684741648)) (node (node (lf 7583703057) (lf 1157552657918656538) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 945840589646282772) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227422780) (lf 1071964470836232242) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 8855401009271242670104)) (node (node (lf 1126004373065261210) (lf 1157562558757945448) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070879) (lf 1098989367538040852) (lf 14967070879) (lf 14967070879)) (lf 3326245) (lf 9150368779262130241576))) (node (node (node (lf 5704687637) (lf 9372062977818008420398) (lf 5704687637) (lf 5704687637)) (node (lf 127557846040777) (lf 909804095509004300) (lf 127557846040777) (lf 127557846040777)) (node (lf 1135039063198040236) (lf 9224470999834437779482) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3309929)) (node (node (lf 89464347826477860678565896) (lf 9372081014206750490710) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448521) (lf 111055640772622) (lf 14027448521) (lf 14027448521)) (node (lf 69826975260759) (lf 945866977925742630) (lf 69826975260759) (lf 69826975260759)) (lf 9297915697060171284496)) (node (node (lf 29140480991253) (lf 17247551526) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 2818883604) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 1126010965704917042) (lf 140204310388927) (lf 140204310388927)) (lf 7822203199355556839452)) (node (node (lf 4228341791) (lf 4697784328) (lf 4228341791) (lf 4228341791)) (node (lf 1810641) (lf 738675004102967322) (lf 1810641) (lf 1810641)) (lf 3326259) (lf 9298059825442386935848))) (node (node (node (lf 6107160603) (lf 8855392018564662329398) (lf 6107160603) (lf 6107160603)) (node (lf 1679437) (lf 76970511908876) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 882795691481907236) (lf 132507192058063) (lf 132507192058063)) (lf 3277173)) (node (node (lf 33538124898317) (lf 1157552656979132428) (lf 33538124898317) (lf 33538124898317)) (node (lf 7718264915) (lf 127550328553486) (lf 7718264915) (lf 7718264915)) (node (lf 2039929) (lf 111055640870954) (lf 2039929) (lf 2039929)) (lf 9298113855443775946768)) (node (node (lf 31339772796967) (lf 141303619682346) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 127550328487956) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 9224281871739832057924) (lf 3416479) (lf 3416479)) (lf 9298086840443081441308)) (node (node (lf 1056825) (lf 1125984577425457160) (lf 1056825) (lf 1056825)) (node (lf 2007269) (lf 1071941381091803162) (lf 2007269) (lf 2007269)) (lf 3195205) (lf 9372026945722454507560)))) (node (node (node (node (lf 112711552868493) (lf 8855274920576303972398) (lf 112711552868493) (lf 112711552868493)) (node (lf 178125984563269) (lf 127550328553480) (lf 178125984563269) (lf 178125984563269)) (node (lf 136904835915977) (lf 1098962979258777626) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 270365) (lf 9298113886230101524552) (lf 270365) (lf 270365)) (node (lf 44535523106831) (lf 2818736142) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255348851) (lf 9224416962136467374116) (lf 8255348851) (lf 8255348851)) (lf 3359103)) (node (node (lf 130854635831471) (lf 8657453076) (lf 130854635831471) (lf 130854635831471)) (node (lf 1098999269653364932) (lf 1126015363751493646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 67627683373115) (lf 1107996566926999594) (lf 67627683373115) (lf 67627683373115)) (lf 7822320290746845429784)) (node (node (lf 16711622825) (lf 1157552661139882058) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1107993268392067092) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 9224444009022999085138) (lf 3473689) (lf 3473689)) (lf 9371873817837565493278))) (node (node (node (lf 82209907429036952849055752) (lf 9371873826633658515502) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 48933166964805) (lf 1108019656671526920) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 9224281848650087874586) (lf 7181262891) (lf 7181262891)) (lf 3473761)) (node (node (lf 125356406571173) (lf 9371909873022863589454) (lf 125356406571173) (lf 125356406571173)) (node (lf 1712209) (lf 909811792090447886) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250681396) (lf 127550328553510) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 7379400270195359711248)) (node (node (lf 11879686289) (lf 1157562553523453978) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 1107970178647539732) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 111055641034802) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7600770212876601507868)) (node (node (lf 8389107757) (lf 1157562559697469558) (lf 8389107757) (lf 8389107757)) (node (lf 17114587343) (lf 1071972167417741332) (lf 17114587343) (lf 17114587343)) (lf 3260711) (lf 8855256902879259574312))) (node (node (node (lf 1302681) (lf 9372026952319524274228) (lf 1302681) (lf 1302681)) (node (lf 58829174317131) (lf 693631310979350540) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135039062795190444) (lf 882795691481808932) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3285391)) (node (node (lf 1044936280432255140) (lf 9372081032898448162936) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16174948557) (lf 107756703268878) (lf 16174948557) (lf 16174948557)) (node (lf 13798732086666477846614) (lf 1126010965704917030) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 9297942718657935556624)) (node (node (lf 64325524299813) (lf 141303216980006) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711884953) (lf 111055640772628) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 1108000964973576242) (lf 2105473) (lf 2105473)) (lf 7822239228152575868956)) (node (node (lf 8523341879) (lf 130849265844232) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 7748371185964799000602) (lf 2105553) (lf 2105553)) (lf 3424567) (lf 8855364989270316662824))) (node (node (node (lf 120409073901723) (lf 9298239977124063477814) (lf 120409073901723) (lf 120409073901723)) (node (lf 12249052440094493458444) (lf 76970511974412) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8855513644349823500462) (lf 1044925280483164196) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211639)) (node (node (lf 11879686285) (lf 17247322126) (lf 11879686285) (lf 11879686285)) (node (lf 14631469267) (lf 137447141163022) (lf 14631469267) (lf 14631469267)) (node (lf 136905775554793) (lf 134148203626538) (lf 136905775554793) (lf 136905775554793)) (lf 9372080975723843518480)) (node (node (lf 11437512784544570728486) (lf 111059332055090) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8191345281055680184474) (lf 137447141097492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 9224471022924181962820) (lf 3547567) (lf 3547567)) (lf 8855401011470265925660)) (node (node (lf 1564849) (lf 1125990074983677960) (lf 1564849) (lf 1564849)) (node (lf 16443547813) (lf 84665751126042) (lf 16443547813) (lf 16443547813)) (lf 3162439) (lf 8855220876281263800364))))) (node (node (node (node (node (lf 40133852274697) (lf 9372026947921477763116) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548449) (lf 137447141064712) (lf 1548449) (lf 1548449)) (node (lf 135255904026855) (lf 1044919782924959770) (lf 135255904026855) (lf 135255904026855)) (lf 3342663)) (node (node (lf 15944730714125) (lf 9150485882748046737466) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849541) (lf 1098955282677383180) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323012656) (lf 7453367401470543560740) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3449251)) (node (node (lf 1433647) (lf 141300800765966) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1126007667169984526) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854496202495295672) (lf 1044942872669356074) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9297870665461944008728)) (node (node (lf 8120639543) (lf 141303753916466) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 127550328553492) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1071972167417741382) (lf 3293453) (lf 3293453)) (lf 7379454321087469649950))) (node (node (node (lf 25840603766799) (lf 7822320302841473335342) (lf 25840603766799) (lf 25840603766799)) (node (lf 116561924391109) (lf 111055641034760) (lf 116561924391109) (lf 116561924391109)) (node (lf 9150666052579048063144) (lf 8560172040397571784730) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597)) (node (node (lf 1319065) (lf 9372062992111659581512) (lf 1319065) (lf 1319065)) (node (lf 61029271330887) (lf 115454224007182) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986896947) (lf 4697964582) (lf 7986896947) (lf 7986896947)) (lf 3539327)) (node (node (lf 3288719377) (lf 141297579245594) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 738675003700232212) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663447770) (lf 1126030756914511914) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 7822347312344609701912)) (node (node (lf 67623924949019) (lf 1157555960211685458) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054815) (lf 130849266253844) (lf 6376054815) (lf 6376054815)) (lf 3408159) (lf 9372026940224896368670))) (node (node (node (lf 417813) (lf 9298122879135705120814) (lf 417813) (lf 417813)) (node (lf 99135754527527676485877768) (lf 1071933684510212108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 8781695098869074690074) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 1384489) (lf 9372081009808703979598) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 90163309215758) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982748852) (lf 945863679390810150) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 6198817656675055681552)) (node (node (lf 63225610018867) (lf 1157552658589745188) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120901705) (lf 882795691481792532) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 135247849635890) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7379454319987958022172)) (node (node (lf 12685058221) (lf 90162369511432) (lf 12685058221) (lf 12685058221)) (node (lf 729169) (lf 1108013059601661972) (lf 729169) (lf 729169)) (lf 3195179) (lf 8855274917277769089064))) (node (node (node (lf 10330573028833030774804) (lf 8855337975369133785142) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1486246157188972619) (lf 738667308058443788) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826572574799) (lf 1107975676205776932) (lf 69826572574799) (lf 69826572574799)) (lf 3441009)) (node (node (lf 32438747504683) (lf 17247551496) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227757764691) (lf 130849266024462) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775308983) (lf 1126015363751493670) (lf 136905775308983) (lf 136905775308983)) (lf 7822320286348798918672)) (node (node (lf 103366442524836) (lf 17247387690) (lf 103366442524836) (lf 103366442524836)) (node (lf 138003542139091) (lf 135247849373716) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 1126027458379579442) (lf 2105599) (lf 2105599)) (lf 7822320292945868685340)) (node (node (lf 12819325087) (lf 84664945688584) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 9224110711864247484442) (lf 1925349) (lf 1925349)) (lf 3375425) (lf 9298113868637915480104)))) (node (node (node (node (lf 1188989886728962057) (lf 7600878309163263246382) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 2105521) (lf 115454224187400) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 1125984577425588250) (lf 62129453998121) (lf 62129453998121)) (lf 3195211)) (node (node (lf 990895282853224588) (lf 9150666026733141884986) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13758980237) (lf 1098955282677547020) (lf 13758980237) (lf 13758980237)) (node (lf 16175194321) (lf 909817289648947236) (lf 16175194321) (lf 16175194321)) (lf 3375485)) (node (node (lf 61026049810471) (lf 141303753916430) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530437) (lf 1044946171204288526) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979483) (lf 1126007667169984554) (lf 69827377979483) (lf 69827377979483)) (lf 7600842268271616311320)) (node (node (lf 8120639513) (lf 1157555959272161348) (lf 8120639513) (lf 8120639513)) (node (lf 14832853197) (lf 137447141163028) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 1126030756914511942) (lf 3326223) (lf 3326223)) (lf 7379481342685233922078))) (node (node (node (lf 1215997190170869775) (lf 9371846805035894243374) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 47834058006599) (lf 135247849635848) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 9224254827052323602458) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359063)) (node (node (lf 160531650773029) (lf 8855419052257054507084) (lf 160531650773029) (lf 160531650773029)) (node (lf 131406606491851) (lf 135247849226254) (lf 131406606491851) (lf 131406606491851)) (node (lf 2007157) (lf 130849266024486) (lf 2007157) (lf 2007157)) (lf 6715299469142098378768)) (node (node (lf 7583703085) (lf 84671052791834) (lf 7583703085) (lf 7583703085)) (node (lf 14564384979) (lf 882790193923571732) (lf 14564384979) (lf 14564384979)) (node (lf 2072701) (lf 909834881834975282) (lf 2072701) (lf 2072701)) (lf 7896161310237346398232)) (node (node (lf 138001528610971) (lf 1157555961688080488) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070935) (lf 945866977925742612) (lf 14967070935) (lf 14967070935)) (lf 3195173) (lf 7600842277067709333544))) (node (node (node (lf 679987) (lf 9150666020136072118318) (lf 679987) (lf 679987)) (node (lf 118761216090308) (lf 76969169551372) (lf 118761216090308) (lf 118761216090308)) (node (lf 16980517069) (lf 9076870025646728658970) (lf 16980517069) (lf 16980517069)) (lf 3342691)) (node (node (lf 57727112241161) (lf 9372081013107238862932) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 2818883598) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 115454224416806) (lf 69827109511255) (lf 69827109511255)) (lf 7822176171160722800656)) (node (node (lf 7718002739) (lf 10804871206) (lf 7718002739) (lf 7718002739)) (node (lf 14564384969) (lf 1071946878649925652) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 1071967769371164722) (lf 140204578889919) (lf 140204578889919)) (lf 9297915703657241051164)) (node (node (lf 16980091053) (lf 2818736136) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 1126034055449444372) (lf 1827025) (lf 1827025)) (lf 3391789) (lf 7822320299542938452008))) (node (node (node (lf 1269787) (lf 7822347328837284118582) (lf 1269787) (lf 1269787)) (node (lf 128656686547147) (lf 76970511876108) (lf 128656686547147) (lf 128656686547147)) (node (lf 13503521126143666798638) (lf 90164651442212) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539313)) (node (node (lf 1417261) (lf 882794047046451212) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 4698030094) (lf 63228026216531) (lf 63228026216531)) (node (lf 1144050661371592886) (lf 1126035154961088550) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371864802941729341456)) (node (node (lf 134153036538020) (lf 141301337702442) (lf 134153036538020) (lf 134153036538020)) (node (lf 122610245066907) (lf 4697964564) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 1108019656671526962) (lf 3219847) (lf 3219847)) (lf 9371864809538799108124)) (node (node (lf 17114325167) (lf 1044919782924828680) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 84667093270554) (lf 16443580645) (lf 16443580645)) (lf 3522881) (lf 9298122875837170237480)))) (node (node (node (node (lf 1206988891270283277) (lf 9371765740242601426990) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 46734412161093) (lf 4698030088) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361843598065704) (lf 945840589646479386) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391821)) (node (node (lf 14966579355) (lf 9298086864632337252424) (lf 14966579355) (lf 14966579355)) (node (lf 14832738445) (lf 84664140333070) (lf 14832738445) (lf 14832738445)) (node (lf 16174948529) (lf 8560199067492894195748) (lf 16174948529) (lf 16174948529)) (lf 3473789)) (node (node (lf 130854635831471) (lf 2818842644) (lf 130854635831471) (lf 130854635831471)) (node (lf 134704470319301) (lf 1071972167417741326) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243696219) (lf 137447141326890) (lf 69827243696219) (lf 69827243696219)) (lf 8855256894083166552088)) (node (node (lf 12416622745) (lf 141303753916486) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 1044942872669356052) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 9224471026222716846154) (lf 3522833) (lf 3522833)) (lf 7822320294045380313118))) (node (node (node (lf 9346855575561) (lf 8855364992568851546158) (lf 9346855575561) (lf 9346855575561)) (node (lf 179226167328839) (lf 1044950569250865160) (lf 179226167328839) (lf 179226167328839)) (node (lf 7449960491) (lf 1098962979258941466) (lf 7449960491) (lf 7449960491)) (lf 3375457)) (node (node (lf 125906229502117) (lf 9372081008709192351820) (lf 125906229502117) (lf 125906229502117)) (node (lf 1071978771065200842) (lf 84665214124046) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 68727597867061) (lf 4698030118) (lf 68727597867061) (lf 68727597867061)) (lf 7895891089861657165840)) (node (node (lf 11879702701) (lf 1071941381091762202) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101266) (lf 1044919782924828692) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025498824769596) (lf 1098986069003108402) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9298239960631389061144)) (node (node (lf 4094124077) (lf 1157559260625666158) (lf 4094124077) (lf 4094124077)) (node (lf 14967038159) (lf 1107996566926999572) (lf 14967038159) (lf 14967038159)) (lf 3162407) (lf 9297942731852075089960))) (node (node (node (lf 29139004497941) (lf 9372080992216517935150) (lf 29139004497941) (lf 29139004497941)) (node (lf 1044953874766045380) (lf 945832893064839180) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1080992568731861164) (lf 9224480007033692536858) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3342697)) (node (node (lf 128104984289445) (lf 9298276037806919712880) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948559) (lf 130849265991694) (lf 16174948559) (lf 16174948559)) (node (lf 69826975260727) (lf 1044946171204288550) (lf 69826975260727) (lf 69826975260727)) (lf 7379481334988652527632)) (node (node (lf 64324987412517) (lf 141300800765990) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 3355754516) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 1044950569250865202) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8855220867485170778140)) (node (node (lf 8523341883) (lf 111055640625160) (lf 8523341883) (lf 8523341883)) (node (lf 2105565) (lf 738675004639838234) (lf 2105565) (lf 2105565)) (lf 3473717) (lf 9371846801737359360040))) (node (node (node (lf 50031738740763) (lf 9298113876334496874550) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921925) (lf 909804095509184524) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 90164651507748) (lf 140203773452495) (lf 140203773452495)) (lf 3309941)) (node (node (lf 11068316686594672459788) (lf 1157555955514064908) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12470512453668972429395) (lf 130849266089998) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528440393833) (lf 115454224252970) (lf 66528440393833) (lf 66528440393833)) (lf 9298122862643030704144)) (node (node (lf 34638307680295) (lf 141303753916458) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 130849266024468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 9224317900536851087428) (lf 3449251) (lf 3449251)) (lf 7896161312436369653788)) (node (node (lf 1056817) (lf 90163309215752) (lf 1056817) (lf 1056817)) (node (lf 1876165) (lf 1098962979258679322) (lf 1876165) (lf 1876165)) (lf 3227973) (lf 9372062974519473537064)))) (node (node (node (node (lf 112711552966797) (lf 9150422825756193669166) (lf 112711552966797) (lf 112711552966797)) (node (lf 178126521434181) (lf 130849266089992) (lf 178126521434181) (lf 178126521434181)) (node (lf 136904835915945) (lf 1107970178647736346) (lf 136904835915945) (lf 136904835915945)) (lf 3457359)) (node (node (lf 270361) (lf 8855401035659521736776) (lf 270361) (lf 270361)) (node (lf 52232104534087) (lf 3355607054) (lf 52232104534087) (lf 52232104534087)) (node (lf 7852679251) (lf 9224471005331995918372) (lf 7852679251) (lf 7852679251)) (lf 3383707)) (node (node (lf 15973466287) (lf 17247387668) (lf 15973466287) (lf 15973466287)) (node (lf 1098999269854716100) (lf 1108016358136594446) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114248139091603013227069498) (lf 1126010965704917034) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (lf 7896107267041817853976)) (node (node (lf 16711622809) (lf 1157555959674814538) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1126007667169984532) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 9224471030620763357266) (lf 3522841) (lf 3522841)) (lf 8855392005370522796062))) (node (node (node (lf 96767761850508) (lf 8855392014166615818286) (lf 96767761850508) (lf 96767761850508)) (node (lf 57729259987013) (lf 76968632631308) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958123) (lf 8560235090792355086362) (lf 1958123) (lf 1958123)) (lf 3490145)) (node (node (lf 30239724216359) (lf 9150666037728258162766) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465229) (lf 945840589646282766) (lf 5436465229) (lf 5436465229)) (node (lf 13724918087124272185396) (lf 130849266090022) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7600761199080276983824)) (node (node (lf 16174686381) (lf 90168610930724) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 1125984577425457172) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 115454224416818) (lf 2089087) (lf 2089087)) (lf 7822131141761518780444)) (node (node (lf 8389107741) (lf 76967156219912) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 1098993765584617492) (lf 17114587295) (lf 17114587295)) (lf 3309863) (lf 9150404808059149271080))) (node (node (node (lf 14429708441) (lf 7600896327959819272246) (lf 14429708441) (lf 14429708441)) (node (lf 58829979623499) (lf 693631311784656908) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 90164651409444) (lf 1957999) (lf 1957999)) (lf 3309935)) (node (node (lf 127555161366692) (lf 141296639508488) (lf 127555161366692) (lf 127555161366692)) (node (lf 14027432081) (lf 4697964558) (lf 14027432081) (lf 14027432081)) (node (lf 13798732086666477846582) (lf 1044950569250865190) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7379517363785671557136)) (node (node (lf 64324987297813) (lf 141303619682342) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 115454224154644) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 1126015363751493682) (lf 1056895) (lf 1056895)) (lf 8855256896282189807644)) (node (node (lf 4228243487) (lf 134148203380744) (lf 4228243487) (lf 4228243487)) (node (lf 9445732885817342951584) (lf 8560027925209495666714) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522871) (lf 9150512894450206359592))) (node (node (node (lf 102265185861787) (lf 9372026953419035902006) (lf 102265185861787) (lf 102265185861787)) (node (lf 12249052440094493409292) (lf 909804095509250060) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9372026984762365821102) (lf 1071946878650040356) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3252619)) (node (node (lf 103915460010125) (lf 17247387662) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631485651) (lf 945863679390810126) (lf 14631485651) (lf 14631485651)) (node (lf 136905775554777) (lf 135247849472042) (lf 136905775554777) (lf 136905775554777)) (lf 7822122132363240767512)) (node (node (lf 135252682408119) (lf 115459526115378) (lf 135252682408119) (lf 135252682408119)) (node (lf 9224371956933029609626) (lf 107756703334420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 9224480030123436720196) (lf 3178761) (lf 3178761)) (lf 9298239962830412316700)) (node (node (lf 1564833) (lf 2818883592) (lf 1564833) (lf 1564833)) (node (lf 15369543845) (lf 882790193923702810) (lf 15369543845) (lf 15369543845)) (lf 3211591) (lf 9371729710346070769708))))) (node (node (node (node (node (lf 40134926016521) (lf 7600869301964008489006) (lf 40134926016521) (lf 40134926016521)) (node (lf 2105533) (lf 3355787272) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 1071941381091835930) (lf 1908841) (lf 1908841)) (lf 3490121)) (node (node (lf 85837127663781805736280084) (lf 9371864826031473524794) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758980293) (lf 1107962482066341900) (lf 13758980293) (lf 13758980293)) (node (lf 111225898279995991730552880) (lf 8781532974780047196196) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3187075)) (node (node (lf 26941189349415) (lf 141301337702414) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 135247849635854) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 1071964470836232234) (lf 2056315) (lf 2056315)) (lf 7822176175558769311768)) (node (node (lf 8120639541) (lf 141304022384690) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 130849266090004) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 1126015363751493702) (lf 3211535) (lf 3211535)) (lf 7822176178857304195102))) (node (node (node (lf 43432789811215) (lf 8855337970971087274030) (lf 43432789811215) (lf 43432789811215)) (node (lf 125358017413317) (lf 115454224416776) (lf 125358017413317) (lf 125358017413317)) (node (lf 8855486620552901755048) (lf 8781532969282489057306) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749)) (node (node (lf 1319057) (lf 9372081006510169096264) (lf 1319057) (lf 1319057)) (node (lf 61028197523471) (lf 127550328307726) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332435) (lf 111055640805414) (lf 8255332435) (lf 8255332435)) (lf 5756068777307456864272)) (node (node (lf 7583703087) (lf 141297579278362) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856315822162) (lf 84664945688596) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144052860663447738) (lf 1126034055449444394) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 8855364980474223640600)) (node (node (lf 67623924883483) (lf 1108000965712068690) (lf 67623924883483) (lf 67623924883483)) (node (lf 8523604047) (lf 134148203790356) (lf 8523604047) (lf 8523604047)) (lf 3490079) (lf 9372080983420424912926))) (node (node (node (lf 679957) (lf 9371909855430677545006) (lf 679957) (lf 679957)) (node (lf 128107132035269) (lf 693631310173995020) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250187) (lf 9076843004048964386842) (lf 16846250187) (lf 16846250187)) (lf 3228003)) (node (node (lf 22542605918217) (lf 8855401042256591503444) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 882795691481792526) (lf 7583965261) (lf 7583965261)) (node (lf 1117027413064843444) (lf 1098986069003108390) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 7379409277394614468624)) (node (node (lf 7717953587) (lf 1157555957124677668) (lf 7717953587) (lf 7717953587)) (node (lf 5973286937) (lf 90164651393044) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 137447141326898) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 7600815248872875294748)) (node (node (lf 12685058205) (lf 3355557896) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 1126027458379579412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244331) (lf 9150422822457658785832))) (node (node (node (lf 10330573028833030774792) (lf 9150485880549023481910) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 120410416455883) (lf 9002749775282748817420) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 1125990074983694372) (lf 69826572574767) (lf 69826572574767)) (lf 3457393)) (node (node (lf 1342130966160048171) (lf 141302814277640) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 63228026200147) (lf 134148203560974) (lf 63228026200147) (lf 63228026200147)) (node (lf 140204310323415) (lf 1126027458379579430) (lf 140204310323415) (lf 140204310323415)) (lf 7896107262643771342864)) (node (node (lf 1098981675520925860) (lf 141300398063658) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510733439131) (lf 137447141064724) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 1099009158747635762) (lf 2105597) (lf 2105597)) (lf 7896107269240841109532)) (node (node (lf 17114325179) (lf 84665214124040) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 84665214222362) (lf 1925351) (lf 1925351)) (lf 3440961) (lf 9371900844932887904296)))) (node (node (node (node (lf 1155085) (lf 7822239238048180518958) (lf 1155085) (lf 1155085)) (node (lf 2105505) (lf 134148203560968) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 882790193923768346) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 1302559) (lf 9372062984415078187066) (lf 1302559) (lf 1302559)) (node (lf 14027432133) (lf 9224281840953506480140) (lf 14027432133) (lf 14027432133)) (node (lf 16175194289) (lf 1098968476817080356) (lf 16175194289) (lf 16175194289)) (lf 3391869)) (node (node (lf 61026049810447) (lf 141304022384654) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771155) (lf 1098989367538040846) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 111055641034794) (lf 69827377979451) (lf 69827377979451)) (lf 8855220865286147522584)) (node (node (lf 12416639157) (lf 141300800766022) (lf 12416639157) (lf 12416639157)) (node (lf 16980353243) (lf 107756837699604) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9224317903835385970762) (lf 3440913) (lf 3440913)) (lf 7379517371482252951582))) (node (node (node (lf 1216014783430656015) (lf 9371864819434403758126) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1468220762757857351) (lf 137447141326856) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925227) (lf 945840589646643226) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 160532187643941) (lf 9371927886321861476428) (lf 160532187643941) (lf 160532187643941)) (node (lf 1071978771065200842) (lf 137447140917262) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 66528306159669) (lf 135247849406502) (lf 66528306159669) (lf 66528306159669)) (lf 7379382255796850196496)) (node (node (lf 3288670225) (lf 141297579343898) (lf 3288670225) (lf 3288670225)) (node (lf 135804653068499) (lf 84667093172244) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227619420) (lf 945863679390810162) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 8855392002071987912728)) (node (node (lf 104466222637210) (lf 1157559260223012968) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070927) (lf 1044946171204288532) (lf 14967070927) (lf 14967070927)) (lf 3260709) (lf 7822203205952626606120))) (node (node (node (lf 1946361877) (lf 9298239972726016966702) (lf 1946361877) (lf 1946361877)) (node (lf 127557309112516) (lf 882782497342128140) (lf 127557309112516) (lf 127557309112516)) (node (lf 16980418765) (lf 9224443978236673507354) (lf 16980418765) (lf 16980418765)) (lf 3178857)) (node (node (lf 57727112224777) (lf 9150666042126304673878) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 3355754510) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 130849266253862) (lf 69827109511223) (lf 69827109511223)) (lf 7895963147455695224848)) (node (node (lf 11289920815357227335731) (lf 17247322150) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16711885015) (lf 1107975676205760532) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824415) (lf 1098989367538040882) (lf 140204578824415) (lf 140204578824415)) (lf 9371702679952213475356)) (node (node (lf 1564735) (lf 3355607048) (lf 1564735) (lf 1564735)) (node (lf 2105567) (lf 1126035154961088532) (lf 2105567) (lf 2105567)) (lf 3457325) (lf 7896107275837910876200))) (node (node (node (lf 50031738724379) (lf 9298086854736732602422) (lf 50031738724379) (lf 50031738724379)) (node (lf 128657491853515) (lf 76969169731596) (lf 128657491853515) (lf 128657491853515)) (node (lf 13503584176538449985582) (lf 909817289648717860) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178869)) (node (node (lf 33538124898341) (lf 1157532865769537548) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 111055640870926) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 107756703334442) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9298086833846011674640)) (node (node (lf 1098981675520925860) (lf 141302814277674) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003676356811) (lf 111055640805396) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 1126034055449444402) (lf 3318163) (lf 3318163)) (lf 7822347314543632957468)) (node (node (lf 17114325151) (lf 1071941381091704840) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 945840589646381082) (lf 15638241477) (lf 15638241477)) (lf 3547567) (lf 9371909852132142661672)))) (node (node (node (node (lf 1207006484530069517) (lf 7600896323561772761134) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1459212463857270853) (lf 111055640870920) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136905372803303) (lf 1044919782925025306) (lf 136905372803303) (lf 136905372803303)) (lf 3457357)) (node (node (lf 999903581619609754) (lf 9371873840927309676616) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8117504253868195217548) (lf 90162369560590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464106941382832) (lf 9076707901557701165092) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3506557)) (node (node (lf 15973351599) (lf 3355713556) (lf 15973351599) (lf 15973351599)) (node (lf 1098999269854716114) (lf 1098993765584617486) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243696187) (lf 945866977925742634) (lf 69827243696187) (lf 69827243696187)) (lf 9371765728147973521432)) (node (node (lf 16711622837) (lf 141304022384710) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 1071964470836232212) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 9224480033421971603530) (lf 3408153) (lf 3408153)) (lf 8855337962174994251806))) (node (node (node (lf 82209907429036952849072140) (lf 9150512897748741242926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1646665) (lf 1099005860212703240) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 1107970178647900186) (lf 8255266891) (lf 8255266891)) (lf 3408225)) (node (node (lf 125355869667493) (lf 8855392031758801862734) (lf 125355869667493) (lf 125355869667493)) (node (lf 130856783577295) (lf 84665750994958) (lf 130856783577295) (lf 130856783577295)) (node (lf 66528305913909) (lf 111055640870950) (lf 66528305913909) (lf 66528305913909)) (lf 9297843639466133225488)) (node (node (lf 11879702697) (lf 1071941382367461402) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 1071941381091704852) (lf 1777753) (lf 1777753)) (node (lf 16980599029) (lf 1107993268392067122) (lf 16980599029) (lf 16980599029)) (lf 9372026936926361485336)) (node (node (lf 4094074925) (lf 1157560360137310318) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1126010965704917012) (lf 17114587351) (lf 17114587351)) (lf 3211559) (lf 7379508369780556333096))) (node (node (node (lf 46731190542357) (lf 9371765743541136310324) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663051) (lf 1098955282677137420) (lf 1663051) (lf 1663051)) (node (lf 1135039063197843628) (lf 90162772361252) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3211631)) (node (node (lf 128105521160357) (lf 9372063014101892137072) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448465) (lf 135247849373710) (lf 14027448465) (lf 14027448465)) (node (lf 65428660084791) (lf 1071967769371164710) (lf 65428660084791) (lf 65428660084791)) (lf 7600842263873569800208)) (node (node (lf 64324987412501) (lf 141301337702438) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 107756703236116) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 1071972167417741362) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9297942725255005323292)) (node (node (lf 4228309039) (lf 115454224007176) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 7231862351899992031258) (lf 1777873) (lf 1777873)) (lf 3506485) (lf 9371864816135868874792))) (node (node (node (lf 6107389979) (lf 9371900852629469298742) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688581) (lf 1125976880844193804) (lf 51132458688581) (lf 51132458688581)) (node (lf 9372026984762366017742) (lf 909817289648783396) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342709)) (node (node (lf 97318390243469) (lf 1098955282677243916) (lf 97318390243469) (lf 97318390243469)) (node (lf 119861130461395) (lf 134148203626510) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445145505848) (lf 127550328553514) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9298239956233342550032)) (node (node (lf 65424633258023) (lf 141304022384682) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 134148203560980) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 9224444001326417690692) (lf 3482023) (lf 3482023)) (lf 8855392004271011168284)) (node (node (lf 96718788214909369626001440) (lf 909817289648668680) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1876133) (lf 1107970178647638042) (lf 1876133) (lf 1876133)) (lf 3293509) (lf 9372080988917983051816)))) (node (node (node (node (lf 94568470151309) (lf 9297996778346138517550) (lf 94568470151309) (lf 94568470151309)) (node (lf 178126521466949) (lf 134148203626504) (lf 178126521466949) (lf 178126521466949)) (node (lf 128108608430249) (lf 1125984577425653786) (lf 128108608430249) (lf 128108608430249)) (lf 3277139)) (node (node (lf 270353) (lf 9150548940839411433544) (lf 270353) (lf 270353)) (node (lf 61028197556295) (lf 107756703088654) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 9224480012531250675748) (lf 7852679219) (lf 7852679219)) (lf 3408255)) (node (node (lf 1450033) (lf 115459526115348) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1126030756914511886) (lf 1761367) (lf 1761367)) (node (lf 140204578791643) (lf 1044950569250865194) (lf 140204578791643) (lf 140204578791643)) (lf 8855337958876459368472)) (node (node (lf 1531963) (lf 1157560357721391178) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 111055641034772) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 9224480037820018114642) (lf 3391773) (lf 3391773)) (lf 9298122870339612098590))) (node (node (node (lf 114361021759633) (lf 9298113871936450363438) (lf 114361021759633) (lf 114361021759633)) (node (lf 40136939708425) (lf 76969169502220) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 8781596019677272358938) (lf 2056427) (lf 2056427)) (lf 3514795)) (node (node (lf 161631296618535) (lf 9298239990318203011150) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436465225) (lf 1071941381091704846) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 134148203626534) (lf 139104933028053) (lf 139104933028053)) (lf 7822122127965194256400)) (node (node (lf 16174686377) (lf 882795697723179044) (lf 16174686377) (lf 16174686377)) (node (lf 5973385289) (lf 90162503909396) (lf 5973385289) (lf 5973385289)) (node (lf 69827243729007) (lf 127550328717362) (lf 69827243729007) (lf 69827243729007)) (lf 8855148809891132719132)) (node (node (lf 12685107381) (lf 76969169485832) (lf 12685107381) (lf 12685107381)) (node (lf 778333) (lf 1108000964973576212) (lf 778333) (lf 778333)) (lf 3326247) (lf 9297978760649094119464))) (node (node (node (lf 1761433) (lf 8855274924974350483510) (lf 1761433) (lf 1761433)) (node (lf 58829979639883) (lf 693631313126834188) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574827) (lf 909817289648685092) (lf 69826572574827) (lf 69826572574827)) (lf 3342703)) (node (node (lf 127555698237604) (lf 17247092744) (lf 127555698237604) (lf 127555698237604)) (node (lf 16174948553) (lf 111055640805390) (lf 16174948553) (lf 16174948553)) (node (lf 13798705064518622036022) (lf 1071972167417741350) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9297978747454954586128)) (node (node (lf 93091568025198314593337364) (lf 141303753916454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 127550328455188) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 1071984262045827122) (lf 1056893) (lf 1056893)) (lf 9297978754052024352796)) (node (node (lf 8523341871) (lf 135247849226248) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 8781388854094412939290) (lf 942187) (lf 942187)) (lf 3391803) (lf 9298086847040151207976))) (node (node (node (lf 119857371906203) (lf 9372062982216054931510) (lf 119857371906203) (lf 119857371906203)) (node (lf 114912724082885) (lf 945832893065084940) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 1098968476816916516) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3277175)) (node (node (lf 12684992677) (lf 17247551502) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 1044942872669356046) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 137447141163050) (lf 136905641238745) (lf 136905641238745)) (lf 8855139800492854706200)) (node (node (lf 3825655861) (lf 141302814277682) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 4698030100) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1107996566926999622) (lf 3211529) (lf 3211529)) (lf 9372026939125384740892)) (node (node (lf 2105535) (lf 3355754504) (lf 2105535) (lf 2105535)) (node (lf 16040927463) (lf 84667093303322) (lf 16040927463) (lf 16040927463)) (lf 3227975) (lf 9371765739143089799212))))) (node (node (node (node (node (lf 40134926082057) (lf 6863008546213539004462) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515697) (lf 107756703268872) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 1098962979258712090) (lf 66528037642313) (lf 66528037642313)) (lf 3539273)) (node (node (lf 85837127663781805736280076) (lf 8855364999165921312826) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713566560397) (lf 1125976880844259340) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161131920359472) (lf 9076680879959936892964) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3219847)) (node (node (lf 61026184060967) (lf 141302814277646) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 137447141326862) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979507) (lf 1098986069003108394) (lf 69827377979507) (lf 69827377979507)) (lf 8855193843688383250456)) (node (node (lf 3825541145) (lf 141300398080068) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 134148203626516) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 1108013059601662022) (lf 3244303) (lf 3244303)) (lf 8855193846986918133790))) (node (node (node (lf 43433863553039) (lf 9150485876150976970798) (lf 43433863553039) (lf 43433863553039)) (node (lf 125358554284229) (lf 127550328717320) (lf 125358554284229) (lf 125358554284229)) (node (lf 9150634525732254580904) (lf 9002893898167406329882) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490133)) (node (node (lf 1351717) (lf 9371873843126332932172) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 130849265844238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 115454224187430) (lf 8255332403) (lf 8255332403)) (lf 5829855753602429288464)) (node (node (lf 3288703017) (lf 84665751052314) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856315822150) (lf 84665214124052) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1135045110511911098) (lf 1126035154961088554) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 9298086838244058185752)) (node (node (lf 94905178124558541550665754) (lf 1157560358258262098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6375989279) (lf 135247849635860) (lf 6375989279) (lf 6375989279)) (lf 3522847) (lf 6862972514117985091624))) (node (node (node (lf 417819) (lf 9298140893534214635566) (lf 417819) (lf 417819)) (node (lf 128107668906181) (lf 738667307118788620) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772262573) (lf 9224416956638909235226) (lf 15772262573) (lf 15772262573)) (lf 3260771)) (node (node (lf 57727112241189) (lf 9298239993616737894484) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448785) (lf 1107975676205760526) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 1126007667169984550) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 7379454313390888255504)) (node (node (lf 3959873587) (lf 1157559255659610148) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 909817289648668692) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889967) (lf 945866977925742642) (lf 140204578889967) (lf 140204578889967)) (lf 7822176177757792567324)) (node (node (lf 16980091061) (lf 84664140333064) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 1126030756914511892) (lf 1827037) (lf 1827037)) (lf 3309867) (lf 9371783751342576058408))) (node (node (node (lf 84628054252200188107194376) (lf 9371846809433940754486) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1053962173398221003) (lf 76969169698828) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856700463) (lf 90163309264932) (lf 62129856700463) (lf 62129856700463)) (lf 3482023)) (node (node (lf 1342130966965354539) (lf 141303216979976) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 6107603027) (lf 137447141097486) (lf 6107603027) (lf 6107603027)) (node (lf 1144050661371723990) (lf 1108016358136594470) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 8855337954478412857360)) (node (node (lf 134153036562613) (lf 17247551530) (lf 134153036562613) (lf 134153036562613)) (node (lf 122610245066955) (lf 3355787284) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 1108016358136594482) (lf 2105593) (lf 2105593)) (lf 8855337961075482624028)) (node (node (lf 12819292335) (lf 84665750994952) (lf 12819292335) (lf 12819292335)) (node (lf 15705358564) (lf 84665751093274) (lf 15705358564) (lf 15705358564)) (lf 3473729) (lf 8855401018067335692328)))) (node (node (node (node (lf 24740957921293) (lf 7896026214343152943150) (lf 24740957921293) (lf 24740957921293)) (node (lf 9445588753034933305504) (lf 137447141097480) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098088) (lf 84667093368858) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293515)) (node (node (lf 10551960982613844549658) (lf 7822347338732888768584) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14027432077) (lf 9002956940865608237068) (lf 14027432077) (lf 14027432077)) (node (lf 16175145169) (lf 1107975676206039076) (lf 16175145169) (lf 16175145169)) (lf 3416479)) (node (node (lf 61026049777679) (lf 88521021014036) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785989) (lf 1107996566926999566) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732068443) (lf 115454224416810) (lf 68727732068443) (lf 68727732068443)) (lf 9297942723055982067736)) (node (node (lf 16711622839) (lf 141302814277702) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 909834881834975252) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9076870052035007725642) (lf 3457297) (lf 3457297)) (lf 7822239229252087496734))) (node (node (node (lf 1216014783430770703) (lf 7822347324439237607470) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 179225630408775) (lf 1098989367538040840) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255299691) (lf 1044919782925189146) (lf 8255299691) (lf 8255299691)) (lf 3539291)) (node (node (lf 160532187676709) (lf 9372026965513663807564) (lf 160532187676709) (lf 160532187676709)) (node (lf 122059751022794) (lf 738675003700232206) (lf 122059751022794) (lf 122059751022794)) (node (lf 64329148440629) (lf 137447141097510) (lf 64329148440629) (lf 64329148440629)) (lf 7600743184681767469072)) (node (node (lf 7583703081) (lf 141297579507738) (lf 7583703081) (lf 7583703081)) (node (lf 14967038163) (lf 909811792090447892) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792889672658288700) (lf 1044942872669356082) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9298113859841822457880)) (node (node (lf 137451705696443) (lf 1157560359734657128) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587355) (lf 1071967769371164692) (lf 17114587355) (lf 17114587355)) (lf 3309861) (lf 8855220874082240544808))) (node (node (node (lf 5704458261) (lf 9372026949020989390894) (lf 5704458261) (lf 5704458261)) (node (lf 127557845983428) (lf 76970511728652) (lf 127557845983428) (lf 127557845983428)) (node (lf 1135039063198040268) (lf 9076897047244492931098) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3211625)) (node (node (lf 89464347826477860678582280) (lf 9298239994716249522262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448525) (lf 4697931790) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 137447141326886) (lf 66528440148023) (lf 66528440148023)) (lf 8855193839290336739344)) (node (node (lf 1482805) (lf 17247387686) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1125990074983677972) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 1107996566926999602) (lf 140204578824383) (lf 140204578824383)) (lf 7600842270470639566876)) (node (node (lf 4228341815) (lf 107756703088648) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 738675003834531866) (lf 1810649) (lf 1810649)) (lf 3506477) (lf 8855337967672552390696))) (node (node (node (lf 3959676955) (lf 9371873831031705026614) (lf 3959676955) (lf 3959676955)) (node (lf 128657491869899) (lf 882782497342308364) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203907735783) (lf 1125990074983727140) (lf 140203907735783) (lf 140203907735783)) (lf 3195253)) (node (node (lf 24741897609229) (lf 141296639983628) (lf 24741897609229) (lf 24741897609229)) (node (lf 7718232147) (lf 115454224252942) (lf 7718232147) (lf 7718232147)) (node (lf 1144050110474928310) (lf 4698030122) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 8855391997673941401616)) (node (node (lf 1499191) (lf 141303216980010) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 115454224187412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 1126035154961088562) (lf 3350935) (lf 3350935)) (lf 8855364982673246896156)) (node (node (lf 466993) (lf 1107970178647539720) (lf 466993) (lf 466993)) (node (lf 15638241445) (lf 1044919782924927002) (lf 15638241445) (lf 15638241445)) (lf 3178821) (lf 9298239969427482083368)))) (node (node (node (node (lf 95118293082253) (lf 8043618181331607306286) (lf 95118293082253) (lf 95118293082253)) (node (lf 1459212463857270853) (lf 115454224252936) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132506789404841) (lf 1071941381091901466) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)) (node (node (lf 270367) (lf 8855392028460266979400) (lf 270367) (lf 270367)) (node (lf 1695823) (lf 2550300686) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 9224281854147646013476) (lf 7986913395) (lf 7986913395)) (lf 3539325)) (node (node (lf 130854635831471) (lf 10804936724) (lf 130854635831471) (lf 130854635831471)) (node (lf 1098997070630109380) (lf 1108000964973576206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243499579) (lf 1071967769371164714) (lf 69827243499579) (lf 69827243499579)) (lf 7600959361861928157208)) (node (node (lf 12416524441) (lf 1157540566511796298) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 1098986069003108372) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 9224416987425234813010) (lf 3424537) (lf 3424537)) (lf 9298059819944828796958))) (node (node (node (lf 82209907429036952849072136) (lf 9298086850338686091310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 44535120453701) (lf 1099009158747635720) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255266859) (lf 1125984577425817626) (lf 8255266859) (lf 8255266859)) (lf 3440993)) (node (node (lf 125356406538405) (lf 9298122896727891165262) (lf 125356406538405) (lf 125356406538405)) (node (lf 130856783569098) (lf 84667093172238) (lf 130856783569098) (lf 130856783569098)) (node (lf 13724936103172250681428) (lf 115454224252966) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 6198808649475800924176)) (node (node (lf 11879686313) (lf 1157555956453589018) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 1098962979258581012) (lf 5973401685) (lf 5973401685)) (node (lf 16980599005) (lf 1126007667169984562) (lf 16980599005) (lf 16980599005)) (lf 9372080980121890029592)) (node (node (lf 8389107765) (lf 1157562559160598638) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1044950569250865172) (lf 14967038111) (lf 14967038111)) (lf 3227943) (lf 7379517376979811090472))) (node (node (node (lf 46732801155093) (lf 9371864822732938641460) (lf 46732801155093) (lf 46732801155093)) (node (lf 50033081294923) (lf 1125976880844013580) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135035764260307116) (lf 90163309232164) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3244399)) (node (node (lf 101166882300068) (lf 9372081028500401651824) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027432137) (lf 3355787278) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 1107996566926999590) (lf 69826975031351) (lf 69826975031351)) (lf 8855220860888101011472)) (node (node (lf 64325255864357) (lf 141302814277670) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 4697931796) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 1098993765584617522) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7600878299267658596380)) (node (node (lf 4228309023) (lf 127550328307720) (lf 4228309023) (lf 4228309023)) (node (lf 2105561) (lf 738675005982015514) (lf 2105561) (lf 2105561)) (lf 3359031) (lf 7822347321140702724136))) (node (node (node (lf 120409073885339) (lf 9150666024534118629430) (lf 120409073885339) (lf 120409073885339)) (node (lf 42336231399437) (lf 882782497342373900) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017710) (lf 945846087204618276) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3162487)) (node (node (lf 11879686309) (lf 17247289358) (lf 11879686309) (lf 11879686309)) (node (lf 14363033811) (lf 135247849472014) (lf 14363033811) (lf 14363033811)) (node (lf 113643749955257345633878072) (lf 130849266090026) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9372026932528314974224)) (node (node (lf 11437512784544570728498) (lf 111055640870945) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 138003407790235) (lf 135247849406484) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 9076897070334237114436) (lf 3514795) (lf 3514795)) (lf 9371900838335818137628)) (node (node (lf 1564857) (lf 1044925280483049480) (lf 1564857) (lf 1564857)) (node (lf 16443547845) (lf 1125984577425555482) (lf 16443547845) (lf 16443547845)) (lf 3342661) (lf 7600842279266732589100)))) (node (node (node (node (lf 112161729937549) (lf 9371783754641110941742) (lf 112161729937549) (lf 112161729937549)) (node (lf 117111747322053) (lf 135247849472008) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789159081) (lf 882790194058133530) (lf 132506789159081) (lf 132506789159081)) (lf 3293523)) (node (node (lf 1319071) (lf 9298239987019668127816) (lf 1319071) (lf 1319071)) (node (lf 43435743043599) (lf 4697784334) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255365235) (lf 3355787302) (lf 8255365235) (lf 8255365235)) (lf 3441023)) (node (node (lf 3288719405) (lf 141303216979988) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587207) (lf 1126034055449444366) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578660539) (lf 1071972167417741354) (lf 140204578660539) (lf 140204578660539)) (lf 9298059816646293913624)) (node (node (lf 32439015923739) (lf 1157562556744679498) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054863) (lf 115454224416788) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 9224480053213180903534) (lf 3490077) (lf 3490077)) (lf 9371909846634584522782))) (node (node (node (lf 936845490254913676) (lf 9371900848231422787630) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 57729259986953) (lf 76970511679500) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925323) (lf 9076743924857162055706) (lf 1925323) (lf 1925323)) (lf 3539297)) (node (node (lf 161631833489447) (lf 9372026966613175435342) (lf 161631833489447) (lf 161631833489447)) (node (lf 7583965263) (lf 1107970178647539726) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 135247849472038) (lf 139104664330421) (lf 139104664330421)) (lf 8855139796094808195088)) (node (node (lf 16174686353) (lf 1157532867380150308) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 90162772344852) (lf 8120901717) (lf 8120901717)) (node (lf 69827243728991) (lf 130849266253874) (lf 69827243728991) (lf 69827243728991)) (lf 9297870667660967264284)) (node (node (lf 12685107373) (lf 76970511663112) (lf 12685107373) (lf 12685107373)) (node (lf 778329) (lf 1126015363751493652) (lf 778329) (lf 778329)) (lf 3424553) (lf 9371765736944066543656))) (node (node (node (lf 1761439) (lf 9150422830154240180278) (lf 1761439) (lf 1761439)) (node (lf 1486246156383649867) (lf 7748326142271943819276) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129856929871) (lf 1044925280483065892) (lf 62129856929871) (lf 62129856929871)) (lf 3375473)) (node (node (lf 127555698294953) (lf 17247141896) (lf 127555698294953) (lf 127555698294953)) (node (lf 16174948497) (lf 115454224187406) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672231) (lf 1098993765584617510) (lf 140204444672231) (lf 140204444672231)) (lf 9371765723749927010320)) (node (node (lf 134702591025317) (lf 141304022384678) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 130849265991700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 1099005860212703282) (lf 1056889) (lf 1056889)) (lf 9371765730346996776988)) (node (node (lf 12819325111) (lf 137447140917256) (lf 12819325111) (lf 12819325111)) (node (lf 23757471850) (lf 9002749782979330211866) (lf 23757471850) (lf 23757471850)) (lf 3473723) (lf 9371873823335123632168))) (node (node (node (lf 119859250954395) (lf 9372080996614564446262) (lf 119859250954395) (lf 119859250954395)) (node (lf 14027432139) (lf 1044912086343630860) (lf 14027432139) (lf 14027432139)) (node (lf 9372022478413690945710) (lf 1107975676205875236) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408249)) (node (node (lf 11611185293) (lf 111055640731662) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158341) (lf 1071964470836232206) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812229816) (lf 909834881834975274) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6420178589958019465240)) (node (node (lf 3825655849) (lf 141303216980018) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 111055640870932) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1126010965704917062) (lf 3293449) (lf 3293449)) (lf 9372080982320913285148)) (node (node (lf 1548473) (lf 115454224154632) (lf 1548473) (lf 1548473)) (node (lf 16577798375) (lf 909811792090578970) (lf 16577798375) (lf 16577798375)) (lf 3260743) (lf 8855364991469339918380))))))
set_option maxRecDepth 524288 in
private def p22053 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15641e983cd040a07f404c8387037614cc34a85770b3e021c03581b106f6221403688ac831315942b484550ace158c45888b3115e15640c4812f0812198c00b876b070e06ec38a853307861a4c24386658aea1992331c5670ac622c42b488af081204bc0c4855907ae083410486eb059a121c33185730d0213dc1a3872180d21c82434c565041215a422a80ff040a1166255816c88ab11641f184548857082c1028100885310ac1f0842890cf238c470823b11c917062bc85c090c3165c03248558462204e10d87fd9b8a17e2079c5630ace21f42b2887f07ae0f4c3fe80f307e60fa41f889ad09620c6c43a47bf82620b3424341b7836e14ca38ac1bb070e13dc299867f020f1a3c34640f39026158c08387bf0ace21f40c487fd0ab20f5c106820901e613dc1a380690e29204e2b285630ace21f443f8209040a12ac2598e3e8dbf36c407340f38ac615a443d812f0aca03cc22784510ffa15641ec820d04161a042b98663090e0b3436f8019007d17d610e81b98bee16c405741078ad2159407984510ace082410281070372130a2cdc8cd017d0d0e2d781658c6217d2083c56302ca15a42b280f308a2082410281070b362152083c5630ace21f443383430ad221ec16485650ffa21fc2ac820b03fa12cc0c289ad09ee10841fe868112b626cc2b98663090e041c089881282cb03cc0b2841d07cd05962b180f30ad21594228844f10c21ff42b3887d10fe08244d684b302ca2152430c5670aca0f641eb84c107ce087c20e82488ffb158c2b4887b0ace21f420487bf080a1736105820901bd172e34186908b3702c40b643c18af2166a06cc0b101b106e6058816281e70814079820907c6159c2b28ddf124103ce1048205128e03cc2558166825710fc1f283e30ad2159c2b283d9084610840588e2f08b103ce43080a7087e158c2b4887b0aca21fc2ac800d01fe1ff409581b901e6172c2e685710aea198434985330782390c2414861928e10f421f83e507c6158c2b3887d0ad221ec2b2887f0ab20f641e9820d040a022c3af8387037614cc34685710cc2390426088611c5e116443480b1058a1efc0978409090d251e1f185630ace21f42b2887f10aa130c25989471c8121862b181fd040a06bc430856710fa15a443d88670842101c4c0c97d12da06844d8494787c600342b1856710fa15a443d856510fe15641eb83d31242029c07f87fd08b204ac0dc80f30522173418d857510ea1a4c25883810a6524862b1856710fa159443f8209040a05b442a84b3128e26044904e4587be17bc23ec6850c8111ee23e83e508f5390e2b1856910f60f641e6820b03fa116c08b82b31026119c4374e419242158c10283d3041a022c3af8e3d009a1c5271fc16710a938f61eb820d041201a24c0c151130138ee2b485650876113a71cc40108e9374613b8dd09c6f02f400485b30af71a142bd4df38aca158c2918375122116f62de8df3046138d610581fd022138ce0ad80ae923f247c02289a294df158c1dc83da8c7f0f342b1863e94d329bc0848a689c630bdc1bc46ff804e009437f479185a20eb4716879107b60994476c34f045123ae47588ed041d38be10f838f052938b61c4838b045138ae38080230e1536be1ef8daf01c91e4616882ae8f171e4401380250f151e463c88023104124fe49f81f48c7f0abc15a844308ed18ee2bc863e811302841cb801b0111185e2bb863b0789173e1c280f304f6173c31e8616927f178c34cc69b0d3124f649f893d041d38a60d18cec9c4f0fb41134e25887a115a711c43d08a5388609b81c3016204020b2c0b10386059270fc3e907cd387621e83e69297252c4a6820e9c37077c0d64dcf84be373c0734de987be37a405e4e19805e385e2a285fc9c2b369c3054e1388020f9a708c02f0b0f16dc2a2c67b0b0d0e862ad83a10a89383e2a3840109dd383622083e69c17156c2a245e783ea199433385e68d1319ec3444e0987f20f9a315c69b0c55381e32f86198d3618623e2c5690aca158c461846511791f0e085810f11f11f062b485670f8a1f0420387c29c0b37bc11746018c621802701c10901d1380605e80ad119b37842d945c98ad2159c466456f8ade17226ffc4391bfb098c6e780e89bf737241174df9818237de2b785bc9beb16f41198df38ade180a2c2c6870b0937c62b485670842108c11a80c3045e02f46f7c6010c6216ea43bc5690ace102c2068876919b102c20688cc9bab37541ef460d8cf618322d8c56f0b61379e2b485651bcd368e2198da28c3f18c430f461d8cb218726f6c10b01c937ae1ef8de98b6a1a1c3214de7850a113a6f2c0c70159378e08780c0923708ec1174911922224b4020891a9bc31a142d44ddf82c6130a6e0cdc1126d37762b682609bb736b43064dd987fe26d26ebc4d710a137563248dd38c1e098a6e8c2610c1208626e7c5c70c1f18c4307456d8c1e0f7c2b686489b4b042c2b58da49b9b0a741318dcb846637266db860a9b8f098410e86098c12371634285ee9b87030c05e4dc18082247a2b5c5c30ad616d405e4dbf892e0f7a6decda901d136ee1ef82331b73190c6dbc6870bf536d61ef8daf01d1171633d85c49b6736ac07446458c8a0f7a6d1cda31b630f7c6d7c5c51b5b19ec3224dab818236a62e18da78d0e16d26d2c10b086603a26d1c10b01d1244602180471221) (ReplayFast.packedGroup 6 0x6944db45e587be36e411745cf87b20f34157859e8b4f208444a84651121167e2b48563041607f4088847a8b3b026402a818700cd165e2b0812f0816121a2cac43108d6097c2c9c60f0cb516461d7855685bf0ed4199424f9022375c420413f85be04fc01e424d849a0f5412742d785ae0e2c1ed458f8ac212122c6c125090512fe25f83910a71022e050808a8af301840c980688a6306ec298457587d20eec0f685570aaa0ffc70e457387e608922b8c3f3045113de1a583b305a20f6a259c43b08fd12c61e2863301210d7e047835f0c5e169a22cc15302b62df2214c3c50faa018a1e1c9ab0216255a163c5bd017d08361fe84228247164c2f6860681c30dcc19940d7801e15942b1856711b2048c452840707b20f3406b8907131e03844cc82af053e230a06bc5630aca0f64105820d007a1be409183cd03fa035c15a81190aca158c461800f10a6119c22c40e18ac615941ec820b041a00f437c800f0ace236409188a5080e241c47280e1085600cc1fd8225050e23c206bc5690ace035c21441238ad20f641eb8123078609441fe8e350c7d048e2b1856502461be446182c71c6a11662b28563118615a4429847b004e242220ec66907a718f42c842c78aca158c0078e35058d0f0e1ec83cd05690b1e233885280cb026c032427b8ace158c1ff84e684a7053c26141b787d606161ff83e681c3003c2b2856307b20f5c105820901c209443fa84b3114905b617e84c0810b0e1c0dd8533010a1a5431e859e816302c40b681a3034a258a0b6c975033e2612094c5790b4d02c64928939034224b2043c3f108a1014e00785670ac6223420487c68073255c4d7817512f9003e2b4856307a608341028039001e022c3be40178bde0872007c5650ac615a446b81bb070e159c46a85590412081409485710d1a003c0db853308b22162008c3fb044d003e09485710ac615a402984ab001e094c2b18569025215c40c280871191003e2b48563030a23241ec820b041a00e401f86f70c26159446b838707ae0f4c007831b0422087c00b8011058e09ea029c5690ac604a42b8868d0aca235c0dd83870ab214ca007c5630ad2083410483d700d21cd4029885907b2082c01c803f0dee22841e1816d0162003c40142539142158c2b483d90416083401c803f0dee0f5c104806911be000c39a41858ac615a4346856511ae06ec1c3856711aa1564258853282db158c2b483d90416083401c803f0dee0f5c10488db000601a439a40878ac615a41ec820b041a00e401f86f7025215c42ce856511ae06ec1c3809902da087c00b8011010e01ac488416d87b20f5c12541298aca158c2b488d70376026401c856711aa15641ec83d707a6083410585950cfe061442c8e3d0e6a0d1c0c5806500c6015401f88c90dee000400187f1114205b405380b11006003c0948253083a0c6a094c1290422087c00b82c70b9d05b62ac820b041208140b680e1083b12ac20284f6830b158c2b4856711aa16540c28e3d0e6906160c28099068e014c03143858d06165a151c5e503e900e601c812387b20834105803c807300e42b185690dee38f439a820b0412048c45080030546037c06bc5690ace082c10483fd08420fbc06b42a391ba238c2b4856307b20f3415a88e7054a22fa091c56900720f5c1ec824b0b9a107410581fd105a048c088863e8247158c2b486f70ace235471e8735068e026c006856511ae156445f8e35109e11ec0138123121223f401a82a3053a163c4818575050e18e400b8385078900e62b185690dee38f439a809b001a1fc4000812d10ae15cc2c6882d0071215e00085630ace15a446a818b068e026c43046278b2e1a0c2c645778aee189a416c5630ad20f64105820d007a1bdc1eb83cd05820b2c16388bf1142005c15782870495176e2bc85da8d3704344ac45d78d36175a390c125090d198e4a8896702162642259c40b0cc506de25981b6885710ac4338987047e2622375c5690ac61bac20387208dd715a42b186eb114118ce2d086328fab165c34186368fa715d42c7462f8af218ba3b5c65f0b431a6c2d045cb8b96188a33cc6870cf110ae433824108551c8620687f08e2b0fe405b46eb88121f4a331c00511c910ae11e898e878715a42b384290ac6235439a87f11142103400388e486870d0c05642b38af2164a0c4cdb907bd04ae4d0804b12f902ce02589a080db0f7c6ed825e802f159c2b188b10ad222bc2b2820503fa115400b806d01660fc422783e5087a388421187d5035e10244c088848167005c2b2856908aa082c10281890202158c2b388b10aca22cc25888a9002e01b42b4856508aa02cc227812b0ace158c45888af01621f5420483d907ae08341058209007e239437580010e41062603680170aca15a422a85630ace22c44578189016202cc3ea844f08120f9421189ac80db005c2b285630ace22c4459885700da12cc0c483f51c7626cc4b88563041607f4089895b021620b20c4c5650ad210ac22a411784320d0c055406d8ace15941f884c2802f159c2b188b10aca22cc00b84b310d2215a00bc5650ad2115407f85630416082400b80e103121f5200bc5650ad211540068563115e15641ec83cd041607f420283e9089e38ec21e843f00da1dac00b86eb013a04c416684870cd215dc2c88035022e0acc4168027114d01b62b185651166)) (q (ReplayFast.packedGroup 6 0xe402fc11307ca37ca01cc0b300721a6c1e683d9056a082c0fe811102260f942b485650ac6082410281af00be0c7c2d48839106e20cc40a81710a1a0ffc0b989b880bf08140fe81af016600e434d83cd07b20ad410581110ad2159c2b180b1102a206440d881f023203cc23184cd064100e610581fd016604442b4856304120ff4200847b00be255c407898f007205ec14b86f9063a093a0b8c40912ad03ce059869b100603042da86870b8603cc4ca82a5136d03ce0b8820503fa06c407985ef034a0a94497417192ce0a944b740f38d36082c0fe81110ad215942b1881d1032207c284846301d225ba029c20b03fa02cc088805300be1a6c07984050fe5017e10581fd016604442b48563080211ec2e7897312ba260c4108171021226e40d0873480a7132420281130806173c410817100a602c4070837300be0202029c0b3080a132420185cf02e220840fe820902f6082c088856700a61fcc07987b70f82121426685110816220a242c9750212257a206c4f309b9102605985a902260f946f985670ac6100c4c789ab1362266422e850b04c6182c34385fb0b6a08cc6f1831d02de13aa190c3fd1bb105ce0bd8172863f0dcc13741739016159c2b18839099a20d20b8c11307ca15942b183710a4504ae32c867c8233263c15289aa822705c40fe820b080204641ff87f30b9a04ac0b883ff0b9a1fcc05984010226043c48f412b825603ce2b380f2822707f41058119079a0f6415a85690ace25644ab88030b4e044c0b98465081905ce2b485670fa905c605985670ac615641ec83d7079a082c10481fd066605ec2048403056a0464202869b049e264c4ae8983134e26d41528831101620e441a831f064205c40b987b109ea141434085410d061a7a204c1fd041205ec1eb83cd066602cc1f285650ac6082c08885cf0b3e208429284090b9220442428109049e1cd40d08982890b12144b9482187ca15942b1820503fa06bc0d683770a45205e0618de88b9326542e489b8902320444ae440987fa1fcc2e683d7079a0ccc204812a9007254415289588b53200c2d489908f6315940598973021220dc2b18839086626e4252850d020b36c470140f381e604143d884070f511a6e34d8109021e25ba34dc69b129920464a8832312a912164b5832312cd10262b384850811203e4b6810912ad201e1198db70b85200e15082a513191a5614f86f88b930c8c4d444858ace12142e486948b530a7c4cd4409890a227420487cc88fb0f7c23e85a88ff308cc235867b0bf9169e2b485630b4d1fde70280c08f8718cc2fe467b8cf6195a3d7cda70be11bae722821c881b103445d40f38ad2159c079465b8bfa18fe217853d0c6719ec32b846c890b15a4242453f886636d2059c3e5016637cc482804b11f502ce05988f88a23044c2b485670a2214343e0888b081a2202288c5690ace159432d44cb8c0208ca242c7e70b92226a089c5670ac6003c37587c30816228a082c4090816209a079c84b0f5e103441240e186e60bea059c63f099603cc10281fd035e082c0898909121a03841ff80b30ad2158c1ec83cd020a121440f881908c60ad440a448587ca0f842b485650a221214286884d108e118c29f8836890b0f941f085690ace15942b183d907ae003c42884070909041626587a7121102ce2b2856312fa0f0c0d0881f103a142c40b83730165038631f84cb01e608140fe81af0416044c4868909041205ec3d380e11306068439a810481c30f5c1e6853d049e038431947a7821623da242c82b0fee113a079c4cb01e6082c0fe8113080a08140d885690ace082405884851036206420480df0f4d121626584848fef0a1412447bb8c0e15a42b1888708ca2222079c20503fa06c426585690ace158c105811301e60ffc4d889ab12620f0c4ab898f086e069407487f9103e20642e1816f08c61a1c27585fb0cfd190e3218dbe81e7082c0fe84cb022608140d8863f04aa02c43dd80f30e6a121624287f68e6b0f941f085690aca158c40f881d0a16205c29fc265089d12160858dc081e707f4104817b0ac6041439a80f312b214f43038888820b15a42b38563102a207c40d8819100e133423189b481e707f4104817b0ad2156439a810b020a25fc0ba80f310ba216c29f82bf090a381c15344cb899623e2323c64707bd1ede2b485670f6e21dc431840910c91fe64d88931086e06946d947f79246011c4a747bb9272011c4c244cb88020ff448384cb11f91ede2b485670f721eec20387b68fe70f641eb8250899723dc485890d0ad2159c104820503fa06bc47d817b02ea068442e885f01e6102420384cb058d1fa66f580be8c7f23e448185cf07b20f34156863e8fb710e42b28563107220dc286850b1bf91f563ec87db080e1f223e1c5670ac61bac3f9463f841607f408985650ac6243448488f711fa1f0c14e8839106e143431f424f8ace158c12747c78ad2159c41a8833080e2082127c24f0f8e1334265880e8f8f158c2b3824f01e6133c42246558d0e195239ac9b50216257237ccdf501811bde14e88fc8d2b101c3f4464b8c960f7a346c64307bd19fe18e82328cb7234c3f7840d113d18fe1f283e10ad21594227845104e203ac31f45118a2e144406b463f8872373a319c56301ae2124288881e8c5f1fe423187f68c2708ec10c460788d2119c00745ef926e) (q (ReplayFast.packedGroup 6 0x92449083cd01620ab421585a682db15942b185c70c1e028c1ad852281af02c4490896f1316266c4c889ab047605b44a28253043210e42b285630be6059430683df01460d6c06b89b7087a148a06bc50f0a26035a129c5690aca09c413b845501fe23ca0b6c9211316264411d896f0162266c21c85670aca173c3fd89b30c5e094c2d7816502da086a129c5670aca094c05647fb8ff605941ef849d12fd1fee2b485650432086c13882fd05fe11544d180eb1001173e21c85690aca0f8c1f889b30b9e09c422a80eb0ff6086c17e82ff1346200617b831d10ae16bc1ef84af015d1fee2b285630be605942e283df01ce12640ce8525136d173e21c85650ac608642f981650c1a0f7c051849906b6148c4db40b1924215a42b2820b040a173c496892510560fd4497810108aa09c405889ab128a24c4317c0c712b102c6102820b02020f5c1ec82490ad2158c2d380b1100223ac07787ff0c5e1fea475c20b041208140fe8943127a08ec4a048018416082410281fd11e223bc11d88ea8fff181c2b485630ffe1194400493192de262c4c889ab128a23cc077823b022d24be21f828b04d520ae21f803907cd169e2b485630b4e181c4128463105524b62e780390ad2159c1ec83d707d2092c2104925879a0f6449082b489eb03bc27a45cf87e6173a0b8c23b02e11ff63fe822e82e305c4117492387ea0f9a490c0390ad2158c21d8476923f10ec23a4911887e09aa486c09d078a17ac3e98385006e07bc033490b87120dea0cbc19700d1241e279840e920b08d42124903864608ca47ec323104123ee14e825e902f042440b48f7804e00da472c175017d238e18e88e185fa0bda46fc043166923761fe83e691b70c7446cc2fd05e9235618e88d386ea0bea45fc8bf19612306100820702cd22fe0238be8917732cc459c04316ad04ce0e18133041d22c60218bb6897313cc25c48af81ca03ac456cdc30169205e40b80b501d636ba454c04516f9229e17f8b608c8319141ef860d0c0219022dcc12b0b712296574823d1389228e1918230914324fc2a1489d8c1a098238ac19101bd035606a815f0e2920ce4198610913715bc32e489586b60bec18e8820911b0bf417c488b8a4e14940f4859089ff063c27f4641853e1902444ca7d110f010c52946418c8208ba442cc7b1107010c5a5488186b609c4051487f865e0bea43ecc7310ef010c5a248698c8a0f7c306816504c221961ad886490cf010c59e486585f20bf410e435f873a0d7a431c37505f121861198321863a0c821b4c36306d20f6a42fc30f05f121766f0883090b70c4c17b42e78c8a0f7c306816505cd132e1ef829f0995216614e806c90af1804118484f808a2dea424c3eb07cd211e02f85c69083012c60748338ade0392418c0c5015520b60c48820904f04340724821853a08ca40fc04b103b01145a941f58b4a07d240dc35b04c5206608480c0902b012c409c0451495186e30d83c490230624118480f809632c2405c04b1965200e1f683e68c13182412f47d58c8a04242e280e48f8b03146f447c1847608c23dfc04516450b9e10e82e704c11ede08480e48c9b19342a147b1847e08c239ac04517091c860228b348dff13cc25d468f853e372c12f468383521a0a343c3fb01711a1616d803c8d0706ac1074681808a2cca00ac033002919f611e82308ce3012c336c0451681199e0258c728cb3033405542a3824a0a8a32bc0451649193e0258cba8c9b185c350464987f608a2320c25f046a09c4112463d853e08ca31dc4830c7319941e2435f812e0d7a2bac5630ae9021604c80848c6f1bfc7154631807237c22cec3410b3916362b0858c8a63157429846058ac21c822a0c55b0a81150e2ad8542806b027401a44878ac2121a033c09b00cd018e04d80628a5f157429745338aba14ca296c55d0a59120e2b084828bc318f430245a58c7a16922e8c5e10ba116062f085808b0718c42c1457f8c6215fa30dc6670c35185633386148c5b1a0c31646238d06188a2ecc6830bb1177634785dc8c6b196433845fb8d0e193a2bec6870af917be342866c8bdb1a1432643df8c920f7a1e2c639078917ae31b83c48bd318d41e241f58bd207d229ec53d085e11b2047c097011d00de04e80368123025c04845978592165a2c8c5630b2112fe2b284be8bc715843df40a58c0e1f1201fc0a5007d00ee052803a807b029401e44958ad21252051c43904c101a605180688b9f10fc6f345038ace140a2abc5630aad14062b3850089ff159c27f4095813e02522aac5630aa9154e2b185528a73159429c413f814a04fa044c1c9011116fe34185be8b9b07d41e2863b0bd517262f181f48b6b07d42f685ea8b3f031c05f42b7856e167c6b784a91b39167e25284a71ab10ade25084a3093e356a158c3df1b5a195a08dc2b707960ac208ac11503f2046a2c5c2fd04351626218825e8adb08bc2accdb70b5514464ce8323132d13d623e80aa89d719041ef447b8ada098c1ad847b05f513762188dd4890b159c2b1800f1182101c44a447b863a36ea204c56d04c60c861ad82fa849f1ff411841b19b92098a00bc685002d05ce409822e82e31ff410c411984760bfc10d411382de0c7437c40f38bc2162a059ce110181017e318858880a717e46e282148073017c01c840500a502c64b3896d04762592029c5cd00a6) (ReplayFast.packedGroup 6 0x253e166896c8bd70ffc2f540dd887e25a206dc0dd040e036a49cc44112a5091e123895a905710fc4b1479188761e423d3c43b0f4d14c6222882a84bf10e412f41e7870e14c20e4c3f503cd006e0e4801a89c70fd44a7434d869a138a3ddc3f30f750d5e0f28938832f0d5c0cb498987f608924c3c23b130b133c20949838482086a211c4890845088e1e883d505a2089411183f706291076152810f0df109e61bf8278806b0b3401a841d12d9260633d85b68b1f0e3429c41e781fe02d209ac4670b1d044609a81e7022115561d785548a670e1c2994639859a18e42f1497f8876384a4bec43b0855029621980a4929b10f44a6480387fa200a33bc5ef0ced169e21785a692eb369c0a380c092e70cc417d4971887612241fe847692df10ec4a6489b913611b24b6c131090518ee09882cd0c7525ae21f828b04d9243e021890e90230c4c17c45eb87d613e421045c98542043420641778b92175c0bb43258bd618b4192435384762042009c099013a004a0c9c19300d30d4c0344139821a10cc235401b8036022a01fc139007d25a6142826c92cf070c0b1496584da0b3c137496384fe15a24afc43d0a6a149a238c47110970b4c24a444b81fe0fd44a7829108a6112c22b46f7859e1bdc17d884b05f1257610c8259045d256e1858e2692b30cac17a4957888609ba4aac7f3075a09b2382c3ff10051b2e36580030e09254e2a38e3888bb031422e8830919b23340554117847a031408b495187d613e421340579b8a378410d80570159251e183824109e6086c4a38412929f03fc05c494d87d2237248dc2a5123523ee21888fa8c4f189c01b494b8046076c04844bf83c6025419783b105f503ee07e80f702d503d607a80fb02d5071e0e384be928f059432849458af6002216ac2d5075a0ad24a1c28b01fe007a4a0c3fb016d24f649e893f927e0a841528d38927f352c14f8d3e877707b41dd8094927b2bcc575829d15d924e61d7851f0aa524de1dc81e90aa519261fd864904da08941a783ad07120b440ff42d787560b5a304c27704310e5e13b86090439022e1cb808a87270e4c04549318172064405a492d8482086216ec2dd092924864908008924b34f411e8d2e924316042fb4911847a0862484c53b0a51239e473841291f30dc417d42d786960b5a479c2a104c523c60c7842b0a0523be1c5829491d70c1c10d41af84e2087203dc1af00f5217642e85b28897071c22584bf0c910e562288453038e0e5429c48e98476104411788e78c021942428c3e507c2115c22882d90929212e1a483b3876607fa419c4010a8e139a415c37104d9133e6d38db70462133c05f44e389c613fa400c34d0a011ffe22083fd10911fee19882f68fe70a1448847db86b2066c03444478196104c22380be8f8f0dc417c47bb852208923d3c48907fa1e440f584748f230ff424484788def0e2c1c782f88d0712242294133887a387a007c00f02650da6007836889ef003c34142d7801e0b5a1edc00f09ed083e007879083ff003c1ed416b801e083a0b4c16b03fe05a234dc4d708d919ce1388663852e09aa158c2b108d9194e0b2867286870d0c10d463186ea01f2317c35d1bb9181e06580bc8bcb069407440d7853a035a2e7c1a11b6916a624f83de8b4f14f424f82b08ad30dcc1364567853e035a2b2c27101ad158e2f784ea8a2305d437c450f834203a2286c0c70179142e0ad80ac8a0f03bc71944d9892e0f7a206c4390819121606380ab08bb233405e44479bee194a215c3f107cd1036419825e801f38d4007440788760f9a1ecc23b0bc90f5e27984d8879b10cc07241b9837208621e1c601045d0ab6138821884f716bc0554253892e1032125c10f0179087e24d82ff05e5082e08580bc8413041c2f442059c8a086a0fecdd30b8d05b622e83de8163166c05540398d1a17ec209400f80722484058800f07d226444ac89090b52087a071c29d0862035e6fd825e8073035c01c82a10ded00e6058800f07d2035c1ec8921079a0ab401c8e1d0416082410281fd01c605b447c894b043f1a6c318416d82da1f6c318895e82db04343d340e392ce198c3ed899481af02c40078969086626342b3856900720fa421180c3084208d42b283d907ae254c125810b017a16ec2db86010b8a08c418e80d708aa087c13d82f70a21035e07580e4801f00e406b83f3001e0f9a052c10b1b5d003e05280b11242266c4b483d9079a0ab410281fd087a05b4223800f0ffe038c0d787ba801f02c4052843d133e25a4490899b086626641ec83cd055a15a42b287f30b4e1f1c1298407001e10ac426416d81ae0fcc1ec83d704a20892052c0a51242035c1ec83cd01620ab448485a9121226ac4c883d907ae082c12888e7007a15cc11f82910dc200cc47940a581620f6449083cd055a0f5c05282510b4d029621880d707e602c41ec8921079a0ab411a850d053a02943e3896d0fb605b44d840a5924202941e1896c814b0f6449083cd01620ab4052850d053a08d421880d7047e121428788e90a0e142c6ea450f87e600e470e450d846a035c1f983d912420f3405882ad131e143433187c68a1b259c21885690aca181c1298407001e21340b689950857141c2868db482db15a42b2843d089e114413880eb02da0392129c6070ad2159c2b1884b08c62142124c43d1c11035e06b83d707b2)))) (q (q (ReplayFast.packedGroup 6 0x3d207dc07b01f51bde03d86f68c9301ec324400f80f6003a1b4c07b06d113de03d84f687b701ec1ed457980f615e2107c07b041d07fe03d8a6e82d701ec0ff403f80f605aa00cc019007d380607b813d07250e5e1ee839686d70cbc1b582fa99bf0a1421f844e95a703ac568c3f11c492b3e13b80a2936b0a5c18f497b9bc2142a48bc0c5015916f62de80c091d30ff470646318f661f740148788813f027c701407b91d201ec318891692c30fcc22b491792f6011448b490f850a15ca318c90f00f618c22c3c02d0b0e02f248ec43d085518c602586308a431484424463180862472223c3130ff5080e08685a683f710e407240a189e6111a04fcda9103101ee04f80a1040607ec318807a904f10cc41341fd83fa0392494c10909091ac600386b09227042405e48e991d2243e023890e91d3245c02089288bab08ec42a45d384ee371a27fc35509fd16365688ad3053a2b3a230c1a503422f4a121c22b048504de1f083e5089d040609b810087270fec05a433f92c2010c48942c58662234a0c1c1c50725057618882f880a3031c11d817111d208bc0b982c50bf2180c6db837f1bc217b46fb80ad082602fc05e81b503060cfc25a814100a205742e985d50cca15dc2c6830908c20ba4346418d831a26d2662c43b091a0e521c4c535087a257c29283af07120de2027c04f00150e3e0628e0086930e3c1a448a78caa14f22efc6650bbd1a8e3518cc3198a0c0c5aa46a38d46229c5ad46a3860e0c0466f45db8bb61a8a02bc57b018a015c0054e6785ee0fdc16b4e65898e13041aa81950a0110861f4842091e30fa4244839188a6113c0e583910a710ece1f288f104d90d261a483b285af089c11482d705f1398e0218b509cc301146534e5f8096329a6fdc109021e33da6fcc10b1bf226e231cc09d0c7118ee2b0863a9873095461c4d9f9b3e37ea4cac44513290f5e24b83d69aff0fac6bf4d9b8952366a2f2c4370bc9049615f812484470fa41114955887e2552140c443050106fe017835b033a023404041ad837e06b272ec5350a4525b618e896c88d711ac4824e258a6a389272dc1751031108624484209cb3113c2378522920b36dc6d3822f120a02f26efc4451bbd37262228dc89caf08ec06382c6884f08d427884269b17110c70941b7887e06da6bfc4f9098134366868d7f0872344a686c437086a3432688cd111b1610cc6894d11886e10bc6884e558a6a113a61ccc39086a3132559cde31565244629a895f0a4a21440fc85908a5324442944e53887210c467b442589121092482c0c312093946183842299a310e466841ed83da155a235c48108d538fe29a8e3f12bd393e29a84c69c9b05d46f14d9982061e42690ccaf085e32aa68fcd991a4210bc68f4d99886e10cc6cc4d159c9a345421a8d209c9b10dc21c8d8c9a370e342274d179a3610bc68b4c39886210bc61c4dbb821a03a2262c14f1b761312725cb65086a2d62670c4a309523382705cc53094238ba094ce0b012204a435148af821622ba724c4f909cd391e69084a719e5367e25184a71b3d390e67d849f19f9390657c849915e938fe2918e3d83ca155a71dc4c7098220060ca8800855b08d41564e39888a0f9a71acb8b093e2e22719c4a3094e2f32717cc3f093e3102715cc7f093e320270fcd59092e355a708caf7093e2be2704ccc1093e32fa703cc1b1bfb127c60e4dfb9ace127c6b44c8d82aa3232149c28f052537ce1bb896a9be304242864de788620f7a6efc37704d923362528d448c2b031c08588cc8abf068c689418f831e140a0d8c29f036218f21e2c6150789103e2b0855f081d37761f48b329bb70fa45d6467f852e19fa6ecc5b31bc2370a6ebc5470a512336466850c9b97372c275499f8bde267a1e0c3c10d2d29560a88a549ba7033c2e0866a9b9f054c0a88b749b9737143094d9b893a129c6cd4dc986ee09ba6e1c15101591ff611e87fc9b2f354c2538d968cc709c4331822e9b8308ec30185f7045e19cc3094dbf8a8a00ba6ddc4f1082536e66858c2b033e34da488c53b08d91ff63fe89109b67128c2538c9c9b63031c2854daf87d2275a6d6c23d045d2c6657784a71631367625284a915f12d2e24d84a915e92c7611e88ea957316c42854981847a05ca342c46b13021432149c29303fd008601a8410803b00743428020936f39144c1403d838a070c4db8201038a070c01e801c86370d2418d49b98866192a4dbc02105b600724dac1df02d5269e21889a6876709bc4b283b288eb0f8c1f084750892148a4d9cab9157a0a7455b49b180862a824cbc9971552054457a49ad935a2b0a4d7c33109d926b60218a9493572bb421c8ad69353042c28649a788722b8a4d1cb1d086e2b8a4d0c23d0435267e27884ba871f0e241c7826c933b10e413145b98b72094a154caa108722a62140c2a9050209aa4cdc32b05ed266611e8854932f054c0ad8a9a932b0dc429888f18dee09ba18cc8f106a20bda18bc319079e0c5a4c9c0c71323054c056498f80862a924c6c7af0435227611d82048be722742f9498b8342039a4b6c16f09d925a60228a9a92c70dc44b546ff8872205a31cc5610c7118ee04e863a8c93192413544b9892e12e2211c4970dfd088e1fe8422826b0b3c1114035826200d2092c1250269256e200897c92ab0a144aa49538882384a042c55d0109) (q (ReplayFast.packedGroup 6 0xe860ec83a094ab299452a8a828ceb056c21180c7157219d2133c44504cd39763058db7104121fe0b5836910fd09f613e816a9c9f08ec4754e499cd6282a419c3f11c9d166e063859a863320cc4ad897f0632383a48fc43d1cb90d361fe891e86330fa41f183e1069a0c626f3c0ff051e2b426eec04113c9376e50288d98086272a455c23b11561f02113c3f70626089a116c23d12ba08b4131831d06b6236410d4dd3833e37fa6d7c3ab06f536860258a18827f10ec1fa828b01fe250c09f845291e710c447945dd82a2355c1808d328b9717740d3452f8a5e172c184418d837a06321dbc3ad059e05aa1a7c3ff1c910a1e2008dd283830a7c11740e185f20bdc1b0832902d5022e1b9828704fa0a0c185816b00fa02061db80e080fb020403e81c1011504d64b5892f075a0a2c48783f3026a15c41a78e2d02d500e624b84f300710f3608583cc8adb08fc2b686589b2705240a2859a9b0f031c4fbc68d09d6369c6f089f7017d35de0238d098096341e0218b309793017c016400b847616ec300891b00152f0e2d58e748b9f129c2e74ba589460d1e0ba8df8849f0cc447c4063868e093c1f88043008e2cdc591849d02a62cb46ee8063138d289e251849d189d27de0a080ac869303141a4466f818e0d260ba859a84bb0904050424f808619bc1a4824f173a27dc12e8347168e376c11d8d030b5e02b40638b58935f340c1ef44bb894e12746c9447b853e11ea127c66f144e26bc19888d3097609741f88043174a2f2c24e824e974b12ec337825d0086129c21a8ba4944f12ec337825d0086128c127cba5086a10e41f48b7116f2234c431831d05fa289c1274ba587be340c11d823d1b5d289e11d835304b205ca4d7c4bb13ee0fc40218bc9093a0fd41f48b4d1786018c4ee4877894e12746d044bb87c60f8449184ba814305d405044bb87e2010c5d2849d00860fc45d28d0710ee010c5ab816f13ee19bc12e804302ea289c05685af0b5a059431a84bb05fa1fec5d344bb897613c44d78a2b07d2260c6c349af87c226ba683c043168a27dc0218b57144e166e2cd80ac944f031c06283e9144d27de1f8804313ee0d1c5a28c6982a62e924fbc3e307c2248c4fb4a3585fa0bec1ad8dc693ef31a40a2866f04ba0fc402189f702a628d468183df08722dd251ac23d04760fa451a49f798d20514337825d0086341c11d823d07d227da683cd0307be10e459f4c698cde0d241f8804318d2054c5d84c6987c60f844918c689a0718040b288ab046131a61a48b4691570c74470821a8cef234c73388628ce70bf42ea466f8086012c33b8b9f0cde0fc4021804b11560fc43378043009619cc4ea8063819a018a5dbc043172f012c5cf4b43853a0f0c6f348ab82a62eea33bc04300960fa45db4673893a2eea337c3470cc7010c0258b488b3318040b2822f0ce608621a3c3e307c2248a005c5bb0b6618042bf81650bda08bc11880090016086410d841308220e7c1a3837f0c750cee3468dcb1b6e198a12ec25d1d2d018e056806308f9062e021804b1755018e066823f015a16ac6db857d0bf608c4117800b00121044209833b0316018c22f894f0cca1662226c043173909761a4825d00860fcc5c7434986e60d2417d425d87e6010c0258b9100862d0c21a8b9b06ea0fa41fa8b43086a10e474c83f107c60be417d82fd063a0cc4685867718d2341c6818d09089a11240a984230cde19d46db85b1046208cc056840b04b2097445546778a4614ec6348d071a0634240a984230cee0f5a430c8611ba92d0e02183e91726010c1f88d7709d637841fa8b971686054c05680c716a93a6602183f317193a5e1f980431d2b012c5c84d77894612746bc82c51aed35e6253849d1af13a4e24e847c8ac7158c25d4d7b894e128c6bd4e9180862e3a747c043008e2caa746c331174d093e11d824f0c250d261f1837306913a2e0258bb69d1302f401380089d0f0bec1a4c34905f1374e2a3844108ed1dae1b1885e8b2f05fc05d81788853026c1c1805508510d162cb80050816374a094c3a9005211a40944125824a00a40ed876a80cb075c1d380908007000c0c0834500c9154e0f585529bb3011c486c04116a5189e0ba8dd886970d2c0b5461f894a12a460e45338c3e183c17983dd04c107ce1ee868e83e324340f881f300cf189c0334503837614ca20fc3a5057a185a104c099070e08240f342dd827a107c16e44bd897a140a160c09705820094742c3a709613a0e16d8018854715841514e81837a078401f462f894a18ba73fc04b0092306248fc489123d083e3f983f301ba083c4874e7d853a042c6ff4e7b8942062445141fb818236a40fd4a6f862629ba73cc04700822d02212c3fd07d21092168c35505a205aa3b5c76b012139de4e68045142d2496492823f048234a273ac0ad028a1a326eccdd9017d39ce3368c769ce3010c59d4e6f82b6292a736cb8b02a62f2a12bc2bb04ae0a9a735c04b140939a60ca81629ccf0bf418e85d493b7276c50e815b1399276e0a9815113b5375e2208dd69c5f09141124e25862601ea705ce0b094a38ba2ffc04b17f1096e0258c0c843f126c31e85f90bfe36dc6e2861d0d1a087412d821e80f701ec17b42d79bea02f203dc07b05ad0d2603d834894df01ec73343b380f60eca0c6c07b03190a4e03d8292932b01ec4ca40f580f6) (ReplayFast.packedGroup 6 0xb6c04e805b03c600fc08e800302f61f8c3fa87d10f7a1d2c384855b067a06043ee83a5085105ee74b85030e8d000e3488693070a199424387cf0e0e1b3c00187b88253101428285750d4e0ed416f816b10c60ae416d8089013b02741de81290cc2041c29687dd074e1e22094c129074e1b242f187d882531e1c3028780813b02743a287c90d921f643eb87dd070e0cf431c409d825202743f787b3024a1e22094c78502521eb204ec09d1d2e17a4345833d0b421e0c3d4894b0d8d036600883f10a6a130421e80d908320f9a06cc3f10a6a130400884fd1afe10f4227842500ce036413f816b06da09ba094c1250fc1027604b809d0d850366008842507e200a429a843d1afe20cc260819501370064048c7db00c1019e21e873e8053004429a843d07e2113c2ba82f70921006644581df02f5003e0f0800e801b003414a40118a6a10f41f8844f106606f426081950956141404885010336200473283d507920cd406c86a70252004414588f91b92022400c80291c4207e422d81ed0aae07a40304029811200a4033809b000e06ac16082cd05960e7c15e85e903e21bd2165c76f059622f20f8c09b073e17a43bd884d0706015401381f0859b1de446782cb8b3a0f040f342c18dde1dd446388c5116a0b2c2ae82c08357001c2058da11465019e0d582cb00ce1bec396872f0e561c8c2b082c1873e0822033c2cb013a019c3998731064e1c92033c005081628cc02489ea8053022401481ab0e321c7c38d871d0e2e02741a24029813602241bc83bb0052225c371888f1132208c3c98561070e019a014c38300aa00a4373889f112220943ca855d00cf076c16040298ac2019c36986e10d8a0afc0ed80290dca026c1cf84b080cf04bc0c380010f160b3403343798d721d9c3b087650ed21d8c1a2c2cd064f0e7c73442a38e3e015444c41f9864e0a8c36387d10f9a1f3c3e4838703f10a8e1a282a30596157428182090d2619944a787e7073e1f621a2c6cd0d92244436843278e8a1d0c35b87470e921d2c1cf82bd013a17a2151c7e30fd61f743f7838303f10a6635f80550ddd09960f38055118d07e61cf863a83571acc35286af0d5a244435a412987e214d40488e65106613040ca8501087a113c094852704ca004641981bd03860fc429a84c1032a00443b883ce825303641f88535098220cc0ca80910a020f240f2855708e625f207ccc1301ef012c0228b2881b320cc1f88535098206540de843d089e024440085010a4a399406c819b038607e452340d9923e14d421e8525106606f40e183f1098206541bb84f7002203e41e7407780ee0222048c535087a0fc42278833037a070c260819509f6152407b803f0a96149448f81ab071602443fd8378812320cc1f88535098206540de843d089e13ec07b80d9038600fc2a585250356022448f838b076e078c740818d039a1324255850507320eac23282a3068a163419b812901320e0c2cb80910f4a214c46b80290ac20afc74240918ab6150434f86a10c5a169430b832705320afc04887a08b2f21b446188370a82176c2cb458d866e3a5c34586990b42175c31585410bb2163404b80910bd20c9c2cb8299107116362ae87410f4616343cc45d98aba21bc3af858d10f50d160e18195007e073425583451d2e1a2c34c85a10a8222e43cf8845005202421a2c8430f3a23440ee88b6826304c41a242a38386065401f81cd0c6205fc34e85410eee20fc46588c90376165c2ec809905451a7634e869f020e17642cb875103ce20f2318c8750f1e20340ee886a88cb119438885410d3a1a8408385a51d2e1ef43c4863100ca1f72388c7ed0fea1f7c3f8874d066e15742c6c2bf041111963f287850f5a07743eb435981321c9c394870b0e221c940dd846502420d622a4c27f051205ac1b68549123d020e4d9858d0106290c5208a3f1cfa28ea011c7390d76008c3a74e69866e17a207bc1bd01ee0fc429a84c11066070c7344e97870214b22f4c55d070217a20fcc1f903590f3e1e783d5052939d609d849492cf078c0d6485783861dc607f81628bd317a4083852c8e7f0f1c1c58e3e8d4f07ac007463781f6259a1a2c17f01760d12248c43d0a6a149448f838b076201e41bc448d87160eac0b541bd887a0fc429a8451098206f420a8132840f18dc35786a700521aa2094c7710efe1cfc3aa875d03b204a20dec3f10a6a13041038833087a06f429240118022058a0dec1bd087a11440ca8163016a0d5e09e80de840f2b4421e83f10a6a114416c84c11066081c1c583af02d613f427d835707cd081e568843d07e214d422882d9032a257c0de81e5007e1244246820710ae38fa103c3c9040d291e01f818d03c60182488c39f057a157410442498492058a42bc4df07cd0d660bf835886af10f41f8853508a20d5c237891084070a9410145a990ae16a2476c28507e623b4487415594aa05540a98a46914f10bc6dd810d114e170a19dc23b067515ae084856b0f6d39ae1058da90799021e29a80868ee7292c1d0c04114b505e626b81d903020e842ed81788743135c1d047598eb21dcc26b877691ef306c0218b38840f15242a68501040e1252450c121000223da1acc55b1141066e1ac819b0a01399e23785569573316462f823b18b51ac655c86b10dc52ae600280010e3107760ee812894cb2e045c382ff16f5))) (q (ReplayFast.packedGroup 6 0x1e5fe832318010016002815118d100166468b44800737ac2cf40018a6a0fc421e84c1037a000409d800307ce10542384003906606f4000813b07e214d42608195038600fc006818d03c606f400083f11066070c29a84c1032a04ec01f800d03ca10f4003800f000a000a007c833037a070c1f8853509820654000813b007e00340f2891f082a1482006c43d07e214d4292854b0a9e003420a83e6801b12541ea8500800f07ac0f08524800b12cc200819b10020182001c1bd00020fc441985350982065409d843d07ce105424a83d50a0213840484001906606f41f885350982065421e84ab0a0a113c00884051afe13f4033809d01b2000c1f3896f0832006400085270a4a05ec2ba86a70b2205ac74181cd0572003c16f82e110c6022401480230132009402a87db040e001c00681e703de05fc34980050d55001e01387030e66001c3874025870600d401380370612188431285a10cca02143d0887900ca009437a4037877e0cf43cb889f024a20a201ac383013200340dd81e702fe14bc34583bf067a168436d878d12962022007c535106610f41f884c1032a00446bf896f003200042928575012100362ae81bb03ce1a4c34b86650b6a0214090812d0dad001e1d38124800314d4419843d07e213040ca80111afe25bc00c84fd00ba00042ba8578800b1f4c3328037010a001438e400180ba20cc1f88535098206540de800d087a113c00884fd1afe019c04e8e8307ce25bc00c841901b2000c20284ab123e1f6c00082b902d600d403040018036065400781c30a0a020c097808500ee19ac33085c1020e01e4103818702c6029c06886b1000e000474b86e88107020c096812105321aa203cc3b103c601e404a408381ae020c04d8752810705fc05d80830ef21dbc3be86fd08d205e2041c0830d2216fc06786b100aa1cc43998725073e048a06bc71310e201543ad405d90660fc429a84c1032a06f40068857087a113c00d801109fa35fc033809d1d060f9c4b780190832036400184050956016c48f835b091a0eac15c827f0666218c02e8636813720ec02a870c81070994281873280ef158408e8085013219a433081070a06009c0d582a303b601541c1841f0e6d0176007819d0a0a07340f1805d005201dc011c1ab03ce1a2c34985a10cca021401140298052026c3b486c10ef61d54098875c80ef015410380830e020d641d4872880b70ed471e400d802225bc29a8d7f087a003402d891f076a38fa02dc00d07e214d42608833032a06f421e844f002213f46bf8067013a003c74183e712de006420c80d9000610142558505091a0eac28f807705720ccc170886301ae060401381ab070604a402d81db061218a431282b30cca021437a884d11421cca0edc341067a1c7a0d5c899118e21cc3788131107904a604c84ab0706076c09781290cd215dc184833d105206ac37441db8f42227c37a884d11ae076c012833d0ab63a120c0c38703ce1a2c34886930b42188c3328967010a008c18483bf067a1b9c412894b0f29008e45a879b10e2008c37740d7897e035a08ec4870cbe19a4330869907a6041c0c08e97023a009a0c0c6bd0d6200da08ec77f0eba07641d284630a85035e25580290136009c360877b03561d5204dc52d1d2e0ef43ba876d0ea2049439d40298d161a4c2d0866500520216097848680531dbc3ad873d0d7e008e0128064801b0fc429a84c1106606540de843d089e00446bf8067001e3a0c4b78019080a12ac282800d01360ae41e5827f1c7e147c03b802300521d6474b86930cca38c427b811d090e1df43ad84d70ef100a629a843d07e2113c0088d7f00ce06f4741896f013609fc1e58e3f001a12ac04240238a6a10f41f8844f0982004427e8d7f00ce02744198195037a3a0c4b780291c7e006406c800304e203ac25580d700460216042806b1c61035e6738cd715aa1724656402380462c146be8d89021e0a843a7402381ae363c58d829f0045035e0c08b0f08620a7406b86bb0ede1d5c098874e8303043c152874e813714d421e83f1089e00446bf8067098213f40b58833032a00d44b7809a824702642ae82091cd20ce444b403592de15d41d8891e801b20cc1f88535098206540de800f087a00446bf83e712de006420c844f09fa019c04e80d90006009c01a816b0732003201ac535087a0fc422784c1002213f46bf8067013a20cc0de80d900060f9c20c819512de00640078027080a0ae41e5827f1c7e00a428f8035119e213443c87a111ae135c0ee4035825e060424386690bc200d2013c89310da20dc37681311179003600883f10a6a130421e83e70832113c27e8d7f00ce027441981bd01b2000c202800d113e1bd446788c7109a0cf415e8005025a009c1218123006d003629a8833087a0fc42608195002235fc1f3896f0032106422784fd00ce02740de80d9000610140c08e27001900d601a81ab88ce009c55341818dd21bcc36e86d9045602ec2338ccc801b04bc09486690bc2197c30c82bf001a00d641e884310520cdc0028242801b0afc2338027054e00d412a800c82f7149c1d7852482530afc24340d98386065420d824880cf25bc033409d859e0edc0ff891e80070fc429a84c1002213f46bf8405087a113c41981bd03860654255850501b20f9c4b784190032019c0948525123e003c03b848d0572) (q (ReplayFast.packedGroup 6 0x303c5fc8c1d12de305c085829d0b4d0c9e193814c87ab128c6fe42eb97c62f444b78bdd02160bac5eb83d381820a741e7c63f0b6d0f260318be6878f09dc43443c58b3e300a1c0c4a317cd09762518c1284b7030437c85b709a218ca10ecab31809036606c8c3517c22fd46148133188a0874115c257187d087660d823b123a313c0f5cd0302a616bc6f240d981b22f3c0998beb17d22fbc5f3891d17e6054c0f58b24820f195c5f640d984ba096c1bc800d81b2128442083230bfe10e473d868d0c8e13ac0258e7f046e08e46db861d1b8a24ac49382ff020e2084119822b043a0a6c00640d985c203640ce800105fa12841bc804b17f210e437586df04e22b4a12ec25d087a0eec1f3425d86f204cc12e843d123a0e041db84390d1a192c2758db70b6237141df83c51876361c60943c587ce22ac1e0c06318290efe6178c331326303a1c0c381180d09765ed891d17be2f4c12e89e0873b09c41ce43bd981a010c595438197f20e0460143a781860e9a1ddc06318190ede251849718310ece6838c12876305d43f443ab818a1fa21d4c2fd00010e9e11a8424874b01dc21d844a873f192c27582050b6217b417e84c501590e76075818c873314ac28d4391864619f21c5c42509fe088a03cc0ad0b5616b46f08db70bf619e431a807887130a9408782d683f307e41d7851d12150e1e1f78184870b391458e43838cfa156448b438182a619ba1bcc37918210dfe4c187af0c0d0de60218b2e86db208414e87c286cf0ffc099436380c62f4a070c30d01c10d861b1815c85d705d45e942e5894e2f4a171cbd300862c8a10ac29d02160b32051c3dd014608c417182eb0be60852051c5f90bfa3714306821505ca028a1acc0bf047626321a5c3ab06950d46633834580862cfa082c1a102090d060218b2683fb03bc0fe433d894e36d2082c4a702090cd66fa80be86670544593432781521fa2184cc11060701045bf42df97f20b760208b6685b739e45e942cf80822e2a166c23f1c0a181a04dc91f0772026a165cbff00822db2164c3af12150b0607f818c831f139c0c784ee857b10fc4b040e181c20d9c17c42bb85a61fca110c3f70626216c1ed822085670fcc21f808901ba0acc22942b9887e0e42159c1cb0b1d0ac642587f2854f0f1c1e48314834b0d8442f41a3834633bc2af8bfc83470a9c0d181a51a890a9e60781a1186d068e0d1819f1a250a0e1fb8e3b071a20420f2c1e5035909f6141827c854708d43dd4247862600020fdc3f3048e21fc1468e2e83a31fec1988a348167397447d408f887204240fd8819013e02cc0d985bb03a2183c4ce825f073a0df4047835f0b46012c2e5429986e60eca14ac5bb0c0d055625481548513011c13fc041170104a61b3812884f30a2413f816a84cb36e413281a503423032132ce2917f508261048d0084af011459c4253808a012c0248b28849333b457481091961090e50289c5021227f2115c2f30942012460d421f80963402104c04b19d9081e5df80431ab507fe084860683fb042c6d583cc807f058401f41f987ca10b4273899f09d507c6191863c83df10c4158411980c604641f083e31246298a0f4c49f086a192a0f3c0c7021237a20edc11d037715643d841198232018c53341198376046406381db07e22a2c05f80c70b6637842858a4e83b706ec08c859f0b7618040b281e7115606ec08c859f0b66378406381db0a160fcc52641e7837604640f4859f0b6617b46f085bb02ca37dc06383f10476395c056821b0822104c2b084b511ea2a3c0f382e30c95046608c81bb80c606ea08cc0630232299a0f5ce4f0ca6394208cc06303d20fc40b780c7150629e411d81eb0b5617c40568119043629f425a88e7115507b624c843709d507ae6d380bd020617ec6db83e307c208ec3e0822f0826104418e829709e2133c240846709da11e454841e987e6018c53b41e78bee180c11d822f0462184c4ae821b073e0aec13c837f066e0f120f0c0510ad9077e17e885483bb180c45541db87e20fcc54441d9886e10d453941cd854a201c04c4105886e04120e3c43702ea068404f41c390b6204418e835b036106f618c854712720ca423a848b06d106ee1f48a7e835f0fa45f741ab874e023a0cdc49f137106561f884c708ae0bf40d741798f22063414b8178831b10ec1f48682830f37ac40c4181854204346ff417b92ca09b4144816a82f309c412f4163908e00b20aac49b094a35b209dc437087235c2098c4a908fa370a097c19d06b6375a096c19d121104a61b0816a824b13e41a784ed03d21552091c1530239048611f80cb0bf6261208ec0cd0159041e17f821e81b30e2400040258956009206bc4311b99034621b85ce819f10d4317409d887623c204dc43d1c7d01de1fd8076813310cc6dd4095894621da048c351097902261f98cde810b0ff42104083886622ba03cc49704a6108c279890709720f5c20982c90702076419e823309d6117c1d285090c9901de3dd829101fe072427182dd1c460e4c1fd85711312071c22a845708760b72033c03f01ea034c1c940658872336202eca490082296202ac15b0bb900de0238a44806b012c5dc4029887207f2013c5e7090500965328303060e34b2002c0051a821164639402380822e2200cc15514aa39bc531401181de39aa007c5590155003612b837d0c35) (ReplayFast.packedGroup 6 0x55c113813397ee04cc5f98b250932056c0fc870482af02ec0b780d902e6195c5f4837917ee10d45f6815717e612641e2415797d22fac1bc8be507e225fc5f8829d02ae0de20b9c0bb0cae02ec5f680d901762fbc5e7816f17ee05cc5f9849917ce054c0d781f907cd09ce14e83df1baa180444a417381b205bc4b7827282df02ec21e83c907cd055e11d8439029b08bc0b985fd05fa183440d82f8823b0fdc70940bb86960cdc06c84c906f202ec19687bf029a1a041ae84eb1bc21a346d380c7017e02f402581d51256249c60c89e7023a055c32c414d886a0532098cda71b6e151c22080bf017a05bc0818e0f0cfe11fa05dc34b06f202ec19b82f30d021efc20383f707ce10b430f868d1b4e031c42080bd06f604c459a810b164d0dee60e8bf908aa305a1a5c33701760de41a58bd91876304c06382f318820f8c21a83b286970cdc05d80d906960cb40c7c7fb06620c3c18582fb031e0dea196c2f30175089e1138811065a216a1a5c0d9088e02ea0c7c3af031d0cb6196832904a20f441bd433781ee0cda19ec29d050e182c4ce4337817603641bc82f3066e3104609843507da101c61e8c010216143c2e1828718590cde17182f30e0a04cc19e83370696056c0fc434b89622ca20fcc7fb066207e219ecc190593010c59b41338626089c6bf824510b60be41c6834a817703dc09980d906f202ec5ea8c21185610d419e8c23018e303425387e902de1fec19882fb059213ba19ec379185610d44b78bfb184a042c132833d18190ece2758de11b862cc21b1cc47094e30520a1c3370286314219bc499093a307214dc9f1094e279a139c33108910876063821c8287129c60c40bb826603641b180bb02860eca0bbcdcb113a0d4c1ec827304ea0cdc14d832482870de41ed817712fe25f41df83c1018e11f411d80bf1a0616bc32883df1bca104c0a184ad183105de1ed81770966117c248846b0929117e32285c508be11ac6c38c168967031c5fe8c05043b08ec14e822f00a2003a0bbcc471806310c22a8c2e81770364099836307d225fc1bc848306f20f6c0bb86450b8a13ac6f0868d043a0f9c05d845f050e312460b84b18ff60cc40a981f985fa07e417d40bb97f2301c05d899082ef0f6c246849102ee125662684a7182d05de085828708aa170c0bb8c1c892330dc2538c0e891b302c2538bf8843b13e41ed868d0c8a36dc6d385c5043a117c143848791be305a22fcc371862117c607421d97fa301410e896d104102ee6d38bfd180a087414e80bb02b1120e6208c01187a11546164449824a0bea1f1cc41094e304a1b1c37917c62f445eb836308aa25fc5ee43bb886210e4602413381ee04ca1aec49b09523062143c10b053a0562099c3b31c3a04cc1dd41eb8a8e0c640de831d06520a5c16b827b02060a1a099c0d902660d7470e81eb05a70cc418c427b87c6112416983690a4507ae48e8379078209ec6248c31182e08ec0f5427b818e10c41df823b053a340c028827a877f30cc6078e93077d11f62dd85b30c0205946f088ab077d11ae14e810b00a2121220cc9a91b5237b21aec43d06c60f9a0f4c43907d2151c244834d12e20a5c08189050b86182c074812f04c505de0a580e882b3195423540d982b2041c0ac835d179e03641798beb13c62fd40f4817717e507a61bc8bf517de2fdc0f485b1019a142c592435d82b2041c0ac80d902660d721ebcbe700862c921aecbf517ee127c1bc843517d605dc5f984d90c02218414e841882ef0de45fb8435044e0f5c42d415986ba23da0abc15902ae047c0bb435d81ee0d7223cc68d0c96369c2d8842102ea02fc063847580862cca210cc15183236c4594435d86ba0364171847508420de223aca6f076511c660b8c0f17f20a74702820a88430f54210847113ce11ce02189c688e310d4062847303d20eac2d8817508e111ce0628b370c4e3062203c3f3080d0a0e189885b10220a0c6d744718a162ca2234c7bb14b5119e3468da708b10ef617c82f706b60c7406b435d81b20bce1f98e1c81b303641de421385c2382c0228b2d019f10d4323861d06ba0c8c73d82f30426033a232c791126e25c222fc10b0a1d116606288e51bd22fe40858c16829b012c60e40d981b20de40a68c5317c22fd421a8c3508b2311422f84639b0e306a22ccbf508b2302222fc4a71835116622a896f1895115621a810b053a115422c85150a3211b42c9899c88b30a7408584351cfa03a4289889a88ab042c21a8db51baa145c0f7444f9b862ce2225c0eb055b1094156818c8853303c211c043165910867388c1c8837167c4f542eb80862a4a0a6c0d906f20f6c175814d17ee2fbc24f83c58d1a36dc5f5823b03822ac20a6c41b078a0f6c1ea868d0c96369c2b785d1083e05d421081a1029910862cf8c46883f17ec60a8c0f018e261a1e2cc0b03d237dc5fc81750789106e1ed8bdb17c6127c5eb83d9053e2aba175c0d905d50f4e08583d285d70bac5f28bf717d6105420cc96f17e105e608180eb02f110561018ab08817030405f8103018625c4111853b09e2136a1ebc31d046a16a21a0c34117f10bae1bc82eb07ae102a0a6c14d017e02a4073440b87b60f543468da712de08742058415034237e460b44158c9617442b7868d1b4e36d4073810b182e053405480be881737e462643db886a10e460543d782ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc0178e5b00260e8c4d2832483f709c410881fb14fa026c0778d57170200940ad85f4871f0d2c6794381932a0e04024808d1a0d0e06024808d06bb2654609435980922fe21a3c14b1b4903de04680f7068e0ddc6e48ddf0dee010c5cf434b80862dba1a3c3771b92377c37b8d3a81ef01242118049181d02360468df301ed023604686708137111404d8848811b023440a431181de031442e8912811b01140258311066603dc54d816f17060cdc6ef83771b920a5c084808c866f11141f48184811b01f45c4808d1c32240a07bc04901ed0cce022804b16cd0cb64a285f886470a146ef4311809622a217bc04516cd0b9611e85988593123c15a42c7808e2a6a147c04117050a260208b7a85070a9440383cc84e708d42b9425d8082273212dc96f1435096647c87c7063a0bf44cc4227818a36b411e8e8882631004098421d808e010454d404980920872112c10b086637a210ec995051107ee6a98a7d15de05bc679419b8866042c3e2409b888a09bc1ff83fd013505de0218aa282df03bc4944123853a1372083c22504e223ea07cc00701f102ee0838007819e05bc0038bf7094e2f9a003c0cf02de050c05d817709220de420084950336048c003821d044e30ac2538c0c82df0f5c05d8379024605dc20082e3019e30e42758de103f605bc00382271b0e10820b7c16f181907ee6c381fa82ef05dc1eb4241847605320bbc8f706f2033c1ed8379000e033c09182e302ee095c120417784ae05dc629843508c505de12b80c702ee30ac6068435076105de12b80c702ee05d46c38435186e08ec1ac88e3058d095e70383d5094e314a120c28308f107ee60b821d181d05de0638c1b181e107c11d85ab0be21a3410c80ab04b201420b7c8df0862361a091c00702dd033e00380bb06f20b8c091816f08520f5c0638341019e10040bb8c0d182e11c4008823508d105de1a080cf080205dc1f2849d03f6111c16441fb88723094613829d0216106434280eb04b905de21c80c7004237a408589ec819f033c21c80c709d6079c3f48de1156a05d422740cf85ca033c25182471851033e17284ab019e3032091c257024608ec120843902ee07ec200825b17e107ee21c835d03f5096e14e814c82ef048c120843904ae08ec17080c7043a096c264840108e224d4499814502ed096e11d825b05ca09cc0a2c1450292166a139cc1b083e17c42c5800084b710e411d814d053e031c23187e902ea2ad2120cbe517f2095c259840118120ccc337412384ae0f941f0812308022ff45f58c3107760efc20c80010a6a03ac0778311061a115c52e828f10fd048e12b834104b60d7421c8be713c613ac6f083e102460904066839f17e5096e12d8c0f094630d212ec481010d096e21c81e7156d095e6018c15087230bc12b8c4508022fbc621829d06620bec204814b06b639f212bc43917de128c3468da702ea0eac20d402188720f7c30084eb0bda15ec066823f00122d0c27a81c1004108ae5fa849717e507ee1ef889d0c020bf417b831d0f62278a0fcc10f0a79033e1238c1880af08f46d680570bf100362188272800f00341bc80bb07fa0eec1ff800717ea2fc41db8bea800f02ec1ff800d04560de405d83fd001a0eec0678007078a0de414e810b04b605b2003c3bb180a300400384a11059033e00688411859003600680bb07fa0ffc1bc80cf03f22fd46048c531896115461a41f986f202ec1fe800d019e07e41bc80bb07fa00340678341090e0f541bc83fd08520eec0b640cf87fa0ffc17180cf03f62fd46258b391812042c1de8313189e056c1c789ee83f70ffc1fe82e3019e0eec0fd8bf104e6125c5f9821386260ef20fdc3ff07fa0b8c06783bb0682121c0b6824705c905b6085829d1bf20f7c0f7860109ae208206cc76b03f5033e1dd8beb186a091c196868d1b4e11644f4400d86f202ec1fe83bb07fe003406c8e0b02da0f7c30082130782120c12b80cf11fa3132109cc35186e084c61640d987fa0ffc19b80d917d230a46128c1f17f63034615817507a503661fe83ff01b22fd40fccbf103f22faa06cc3ff07fa0d2c1dd8c3517fa30dc618810b01b107e65f2841517ed00361bc80bb07fa0ffc1c0816d04560de405d83ff07fa0eec19183c103f20f7c300825d001a30f212ec8fd18020d1c60941f983f20972191c0bb07fe0de461a800d185905b61dd8be91852309460f8bfb18420a7408584a1064620843fc836d0c0205b21e0c3c117e10f163908c3c87832fd41dbcbed075f12840c488fc84b70e3412d438186f202ec1fe83ff07760e0428283af17e230146258abd182e0a7c1d9c175011d0ebe1dd827306ba0a7428283af18122afc60d8149011d0ebe14e83bb09462fe455a8dfb011e0e3626a84d306d90e065f58c3517fa303c55b837b894605d40c3435d87022fd21a5c3fd07760ffc1a58bf113da312c60b84a308cd0d2e1fe83bb07fe0a7419089e313ce27945d289ee866f2f3c5e88be117ba2e945e9432d986a125c6194321847a053207ccd0901f106ee0dd865885cb0edc5138c1a83f312842548c1a835f0a4c229419b85ca2f8a0c7cdb71b5905e614e882102e70c844ce416f88ea30520abc4d91b6a1b7c307817882670a7c6d640d9833615bc28785a7053a303a05dc0bb0cae055c05d816f179e03645f68133031e02ec5e780d902de) (ReplayFast.packedGroup 6 0x56400982c701f200e400789b10256128c0cc813111a6218c18e82fd0baa263a098c43900962c4458b80c708d62f0c0988b1283331274251804b0332234c431831d05fa215411e819d808627020cccb17162a0ffc48e412b8872012c02180631b0e2a9421c83df0c02010c00982c701f204ac46988e9063a2084553412b88721a340958b1707fe0a1c0f48b12825710e4323812b0c9637dc0ba816d08162c4a0cac039001e0b720acc00f075600e20a7c96f134d04760258038801f003c00982c701f200e408e8039058e1414048803908720dec0218013058e03e45db81479d1a234a08ece91023a012c08480431756218c17e8bad06fe274a08ec04b00c6010c22680f79756234c474831d175e274c0628388801f00e4007804316d1003e009803901ee0294021800e81ef00e400982c701f2012c031804316d603dc6e78b6f06ea234c474833103e103de5b788d3063a0e0c4e540a580862db2048c29f011e10e40848149028e36d2007cb6b16d2003c5b84075943e254c50d4039814a004c16380f902b201d4578809115de218c17e88d3063a031c56b89ab01ee047457a803915ee25fc0f58aea8073031c24b803909ea08d451e87bb114a2baa08ec24715d6175457440f7863a031c579810b15d624f416b409195e2031c21e8ad7135602440a780f71696000408e8aeb05fa2ba417785d4829f13d41ef84eb147a05946f080ad0156053c0758997087a14d4568819505222ba2048c0c715e6185408580eb127a02445a58224812310f4568808704e212042ca407582b2029400982c701f201d40f780c7012206642008547080e0bdc1748109087214342d985b71bc21714074819d1bae0dd46ab850b170106660638199021210e449481e70a1a03ac2dd85b30b6e18043078de10b8a03a40ce838d1c3e234c18e863d060a35020ccccf319f6218c17e819919f219d45b34199848e0ba2048c1ef018e10f408a8e531bf614342428de90b7616cc2db80eb0c1e37842e2867b015a0e2c074819d071a0a8c25784ad0746149c49e811b0f5620bc41a819901210e8e1ad837511e635521c6c95f11022b421c5ccf319ee0d646774305892e142c5c442a39aae35941ba82a10a5107be6a988d3063a0dd40f7833119ea10e40848d610546357c24b87c514310a8e29a897d123e34f42a7854d1cce1a3c138813683df234c1ba83311aba35840f88d5f03f634f203ac15900ea07bc15184010a8e101c17b83050872079c24d8045170d0c161518401080e0ba217bc43d0a6a14940ce82e9021210e41d142e999da003c67742a3818e394c6fd8de90a1a121424d85bb01d6183c17482ef05e214cc479827115a235920f7c0a5034d01d60ac80a5034e0bdc08484391252079c28680eb00ea0ba417782f10b762b441388532834f01145c14159814a004c16380f915da35240ac8cf1077616ec0b78d470c0229ec469831d1a721f0411882a31a55061e4b48aee81db22a469d40e5853e12241fe83e9021210e448285c30c1603941ce825e814b004c16380f901da2534052412d8f8a284a052c0a515e610c4575836715ee04b4577837511a60c740f88821034e2bd2096caf308620ebc57b40a587d210f40528187030a04b46aa8d6706ea234c18e81f11ca618f46b281a78c021362096c43d0862043c0f781a7060a3564469831d039a04b41b64305821e10c414f8505011e0e340b641ef88620d6c1ba88f3060a35620d3ccf319f60dd446981f103f633e20c3c3e9087a06140c3843903de069c6b341ef808a10e41d78b88830f33dc21883af19f502964548d3f06ce33bc08782a1086234ec6a1837511a6218c17e81f11a82125c0c380a5044a07bc26680a90ac507c64af805b123d069e0f884a1031103b600982c701f2069c469831d19e22bb428281091a722bb4202896f1a9624f40768232834f004c09cc3bb1a8d044e1ff8112822304441c540ed8bfa15142e2867b054a10cc04c8827027200b423681d301da178c2ef81a6877701145bf43b7854216220a6c29d086205321d8c8e9154d0b760218a9e858f010416e82c68757010c54c43a39b7a14321cfccf9082613cc67d43819bde36b20fdc43103f6190a1aec43901d10d6612583890b760c7430782fb06b623ca1a7c4971a650cde4748b72864b23a45d142dd808e0b72182c1fb0c150b7600982dd0471003e063829f0476014400781c0860725bc67b42dd86060a7c03882dc847301045be411389f20d3c08984e8846f0fcc4a940758942126c6b54071821201d42c2802f00de01c46ff40758872170c30580751c0507f6220880283f7043c14f8db71b4e195431e869b1bc506e61ff895082ef030c22541599a9237c46784153854a043c0ac407580ea267207bc4a109522bda009c9950025023611f8049819638da009c0490026023404dc04316910126009808d18ed004e0098963011a01240098df31aee37cc6094013811a004c04d80f706ee37246ef86f700860a145c840f786ee37246ef86f7050a34b204dc995011a012404d835d088a297c55d816f1876018c0c28c3f02ea07f44a68c3c81370d644ca8d768027023407b83811b92377c1bb829704e21bdc0b8838f03f622c40bb81091b920a5c6ef827106ee1bdc19b809b110e03bc0218bbb02a606e405785f5047208dc2d585af060a36dc2c28da70b06)) (q (ReplayFast.packedGroup 6 0x8f425042f780662f2213ac7f312aa0acc15d82b4845b042402384bd0a2107d6214845883a7180c30885f70459067e1b98972800f001c44240b3847a26ba003c00706a1023e186899a800f0bdc0fa829d04aa12b4047848701662b0c56081d302160cc44b988d306b6374c00340b3853a09540598007033e01c462b41d395862b1c5608047097a12e20cfc335033e0f6c17d40b3821a141414e843305c201ac469831d039a035c059882106da074c13a83b2890f141414e843305c231c4562810d066a0bec18e81cd01ae02cc410836d03a6067c1be83b38bfa0d7c6df433584aa0d6c1ba8181033e001a17bc1f5095a023c14e82f7053a0ecc4b9835b133a182c6db8dad138627e419a89f287670a741d989ad090e043425f43b39592320464e8c6500e20eca17bcc7119122b140d082f70966060225fc9f318fe196c6d644bd91aa001a0a6c23d029912e608585108637010c5a641f1887a0bec17c81f1063509a6119827104d107d60fa8c75082a07d625682e306e625cc4ca83bb135a080c5a6804318fd03c607881f483bf0c740ef44b586e625aa243c1a100862d3454a83ed854a229a171ce7905c50eee1dd8c8087b70c740e6433d887e10aa110cdc91bbe0a5c13887fc831306246d641fb892e121a047c08f18f6220c047c1fb011e319a0fdc22107b610cc04789f318ae085463c83ed03f60ffc19e84b386b625ca0fdc08f18ae0f6c1098c7d18fe07ec5614221811e088463a44b18b8a183404c43db811e31dc047866c8283385c016408f868a198c11083db0442198c2588213023604540b4806b053a010c54a8b3d021a20140a0846b011d12c61108414895f0a1429844ad8cc639ca110c25505b60d4411088828503010c0238b228443095416d886700260eec08584a7034214fa0fcc65d054a07e2094c285034a0882070c44305023a1c0708128844308843f94495847612541a944ab9c0636a448942db8cda0b6a250c59907bd0b6e63a82db18ee126e1b9843f1d0d09a614b8268892b238c102449184f209aa243c1210d19043e152810f059906fe17e87c6813323cc150810d037e0262173c27705cd12160228b8a8907207465b43b79c9a38541db409f8296052404f447f894e361a23ec043177d11e625384a91ae511c60218b5a88db04242f2446b82160f52234c4311955019621b8064881b09dc20641d983b229d21a6c7910aa60d32233c439086e3542231c439086e365222fc3c918d91166469837510c610f418dc31b0a6e01e209ec13d10a1113e0218b78889b128c24b8cf88897125c50e4449892e2bd2214c8d306ea07c2211c0eb0f6d108624f84a31aa1107e65a841b80862d621f1c3e31a2e10cc6c8441986e63a1a20ac043168d104e0238e708817010c5da440982a22d621f1c4371a2d0f6e023800687ab36ac15e43bf877e38421e9c5bb0b8e020a1e7c439086a342a1e6c439086210d469143c9887210d463743c5886a349a1e0c56f1c050efe25184a716410ef6150810f079e39321ddc043169d0ec66b284991ad10ebe6b184991abd0eae67c849919f90ea663e849919010d1e253849d163d025604a8346874734d41c7c49f1a6d0e3621a8b7887172b340218a96870710e421a8cae869f0d3c69a4381887210d467e43658872283a1a3c3470932125c6b743479ad6127c6b6433583420602199ccb1060b010c5aa43018946129c675412587fe0492012c21100490ace14282b282f710fc0bd42bd886e143a053c2850579021e21e8086801f029c00742f7990a229c64342ed82a239b20aec36502b9026e007809b18ed0ba60218b70837b06f44bf42d782422852163c04117090a8e2458136850f0ea46a64273852e1592112c4a11ac107be1388272804b299401283011aad07ae39a8d5483d3266450241999b2627da0cac04b1a1d05b60218baa82b3010c4ea414f8ffe34c20a3c0451399051634689751b6903de3468dd51b6e0bb411940a586660e3a048c29d0702082a03cc52300b6149a01cc439078d003e01c8013058e03e40078091014a03dc02583ab00f210e40218aa5028a361a03cc8ff12022c24585837511a6031c408831d132e2c3403c8331161d03de048803900260b1c07c804b008603dc55188d306622aaa07bc013001e024401c804b00860b1c07c80a501ee128c0098aa108720fb40b683b081ef2b7407b814f15b903de1f68adf01ee234c474849d063a20b457140f795be04c457240a581220b7401c4091801e00e400982c701f214140a380a50122012c07b804317560dd44698811063a2eb45d8811d06622eca08ec1750b72396a07bc04b07da010c07b40a5828e00e400982c701f2056408e80a5008606640a0804316e2031c05685ab1b6e065431e41998026029414f8b71018e0cd40cac31d11a62dba0acc147001e00e400982c701f2012c021815916ee0b145b7415987da05d45b788d311d20c7420e8b72828f00e400982c701f205640ca819900c6010c5ce8439174e254c0a3804b1b02360c063834703cd06662518043173a10e40f38ba0832b004c0ca804306ce2e9a0cac043173a10e41bd4159825600e2098c31310c504ae0218b6a801f00e400982c701f2003c0ac89b1032a04ac0258afb11a60c7409884a306622c02098c4390262361c57e413188720f7c031860111d2208457f412b832a) (q (ReplayFast.packedGroup 6 0xe445c28d8b17110eae14f8320874f35e469b84991a650e6e5028a6d09b633c21ccc3cf027633fa1cac42d031d0cbe197809300c10db614f836c871f13bc172437d94260dfc69e437b943a1264510436d84ee1ff21afcd3b094e36121aec3db18090d4e662839509121c52097c12f0c0d0d1e2258a1e86730ce424b8d6511d2357a19ccd6711d23582170c1650c1e0b82194c27703a108961128d5286370f4c14e83c2814709dc0514319853e0b32170c27710ca2b3a005c0cb001607fa16ac1090d2905e61e986010c1e05e2160c43110b106f613b8aec816f02dc0de80b8816b03d405a413f827e24bc4a182d512d5092e125891a856710cc17042a18866042c0a24291806604241e982a11791037e1fd829101fe07244988e231c02037a03bc2c100ed020e2b78df701050abe3c882b3048a0aba140c28119e10b86322868d0b8a369c04142c185220b0216bcdf70ade108c45642d18756129c24e8d2484631a346db847b04622bc411f89c4858712ec22c42bd89fa12a427a424b9bde092a159c791077225c2144cad70c8233c212fcdf7122507be1fd83d3053a1804307825f03de08ba140c81715d909ee40b8aea848b0a34122857284db012c68a422d9a72353c16b8d4883af012c68e41c187f607020e7c3fb0dfd070605c8941037b03ac061856a836710dc23f41ab9d1e0a220bfc479096505ee264838e824f10f472a40cf8026033a079c4bf1c8d03c626e8e4281930c04704402b868e3902003c0071359002601981090b0203cc6fb856f001200b401588190f6e049c06481d701e206aa0abc1090579001e0038663000e39ca0a0c2ab09120fa42218223084a0d5416882791a3605ea039cdad00660502017c44307be37a41d38598800f21f40ab800700e600bc221826d0501055e039825505b5028624482b2812f08fc0504073805e01cc04b8157000d025e4338415012e0d1414f822d0635025e1e48097068901ce003802f00e6055e200840680e70b6c039824718ce10e463f852118f901ce1e48072825f37dc0ee402f805e0d42039c52708f500be1d4802f00e6316c09782d3192104be08480d118e501ce017897f087610040ab83190a8e06f418e8329052e09ec11984770bfa040c2e28073087206c4097835c82af00bc4bf895b06da145c039c06305b500be0178c5b191e01cc6488013191610e41bd8c7280e7316c0e38c72805f00bc4b780730212004c0ab843905b6320c6498c95047605d402384bd0b79055e039801302ae0b6c1bd8c9482af11ec14f8109013e31fc6388c79092e08ec63e87f700021354339407398ae31646318c5f094601cc21c899518b901ce1ec8353053e0c7447c8c5c805f00bc0398157086e0eea0abc48907d20ff4293843b0c8a1a342e281570212025c7018905190231d44da846082af191434485c509120fa421d8c6518ae068406880e7020603ac4b884510a760e62039c02f08760b6c0398437079231946448c9d193204240ba804704762f8c4da87f680e700bc16d852700e6025e084837b01a23272039cc59157226ba017c527087610e401783fd01ca10ac6328c5718c631840d08156805f10e414f852705c2132c03686450c960f7c6ea839b06fa15142e28df70c02070455c82c3067204246f487d51c060304017817f024e06cc0e7809700e617341af8949038e24ea293cdb31c55148e14f82408a43125c23d451f855e0d32250c4a1086610bc685446588722a32231c43708722ed21c6c38d16d90f1623183c488bf10dc59d43c5878a34621b2c45f086a0d9222fca31086e2822088c11108c9029e04482bb014d07762fb81dc84db0dcc13643c98792117c21b8c96843b087455a451d86e207c228dc9a3086610bc57345118a222dfa28ccb8b086e2d9a147c28f18290b1e1638c16896315142584481890217aa28bc43908f50a261448c0c8893112457b4515902629f2289ca8309322a1a288c43916cd143e67984391a8d09fe13f8c1285df394c1778cf085d7011c1754509932e02ba27ac4a71b190276148809d0ae10bfe67982ff19f1063e27a818f063d140e543843714d914066b1843719e913fe21f8334898313046aa44fd9a8e12946a844b39a6e129469644599a9a12646a8415582aa11620d3c1a71aa50f8e1f184b289f7285c2528a2084db255c13682ab0116256413e44f9809611f227bc4a71795063e14b818e89eb0dcc44689a0831f063c2f844f180962a8a0f2c04b02b107364af81e5123d01be08682a5039a08cc0378e1885930fa4229818d0591053e69b814f1a5d13be21680b288e7011c23944ed89120ad2274c84f1a590d2e025834a847308e460744e78086293a270c12b19dd077e17d81df05f1137625184a71a4d136e11e860889af010c5d444d38086011c59644d1847a133e46981df10c50b3e21084cf1a9d008e12b82cf093e008a267c421094e3652266c0470681008e0118c1a871f35ec1c744c79c8a24b2177ce530866352a06bc2ef05e2035a053c0a71cea0222262c2fd000200921c0c38108ce33c21f1c42f086633f21e6c3cd07c5130625484a51ad112fe25484a519f912e60218047166112ce6b4843719ed12866ba84371a09121e25488cc88b3366c6ad84991aad0f6e217843318150ece29e859304bd0ea6003887c86db0ea424e84a7193509d60948274866b) (ReplayFast.packedGroup 6 0x10c082806d048e01cc1918bab039e2a8a036c04300963a3c5c68b9106ea26544698973153a2e3c18e806d1731014e21f82850c9100de0048053020a012c021812114de00da090c04300963a3c090813b09362e42090c04317262e6c06581a109562a72029c00900a604161a5804314de2da2029c00900a625bc712804317362e540ce8b9902ea11aa029c04b008600de5df8105154500261fa8009006e014c0908a1307ba12a425189bf144a28ac1278329144504860298037001204846778b7d03e629e45be83dd1a7209dc0228d3b0082303c0e888631a860bf45758497072e042449f8d4106fe1ffc69e4121806e002409583dd013e0b72029c0370012014c50984a71459014e01b800900a604820ecca87094a29f2092c4a5090904861ee8cef14f235145be848706be127c6a183291a7201040ec897280a7129c26b4037806e00245098009006e010c4e84037801200dc6778053006f00dc004812116fa04940f9c045132a34ea092ca791a7210e417383df05c234ea090c00909ce00dc0048121132a2eda090cbb70086011c5ce8b2d087209dc4698a9f098e3a345d083b7064900de004803709ce29e201bc0370012049409084671a7235145be8277002e35040228d3b098e34f44b78d3f021606746a1893d07650676198816c8243010c5d481a10242368c5d1412192fe0482092c1251a8a2df402280411a76303c14c843f085615a46a08271002d056621b8433178d04965db80431752011c596837312e6048654f80f3838e2e9a029c009025500de00484e08017050415a400980120564004800b00a600dc0798ddb0242273450a82770082279c469831d03e62712090c3dd013e0672079c3dd005e288450a849f04ee074450f4037932a00bc51089cd093e287c020819f053500be25382948013002c029800901e600bc268877309a200da017c02f02422a1c53d849f08aa2a144bf8a808243129c0218a5681e708f412c8121149603cc1d04121894e03cc129402f94ea129c5364009847a002c1ee80530012134412c802f03be0d6c6e88308805f0f742518043008e2ce41948378801308f400583dd00a600bc090812503be0d6c6e882cf16fe25e44bb80410ff60bf410d85f700122bb2092c3dd094e010c71983291769048611e812103be0dcc0ec80411716126424f8b871712362c3fd8331058e049417e810b06fe2e0a0ecc3730286095c6c587fb06620b1c09282fd02160dfc1b1412187ba129c04f8043155900be1ee80f1005e2d9c090832919e1048611e80f300821232079c37303bd00be253844e8017002c0ac800b005e014c07989950242285421c82771b962864474885914350486021804713a6271c21c827711a60c7434789c081e7002c6ed406d82ea0b52005c23d005e014c036800b132a02cc21c851105de23a44a98d49045a353c06585f1128e0a1c10d40e391d207c2005c0b3086610e412c8043175e23a45d6800b055101b6017805300da2d9c071899505de0e6c47489530be233d40908cfa81c70e1467c843d00020bf44db8cf511d2061421480f280db08f426784cc805f00bc0ec815906ca376c0368a21139a285413b8dcb1432005c50e825b02160a7407183b30b2a08d42408a1e802f07b4183801680db010c4ef89d304ee372c4eb814508aa01b414b8d9913b10766017805306060d340ec4037808600da1a6c0b3086e11920ecc303005e014c0ec80b2860700bc181834d086e10e41dc434d8166014a181c23d005e0d34678838104ee372c071830319e90d361a6838f80860e321a6c23d00862db413b8567153105b609282fa82b326ec02189bc805f05b40ac802f066b10dc51082958086277a017c15902da014c14a89cd005e01044f3402f86e6090c21f882b063e15a419d807d1432020401782b4852b11cc1b9804313be25cc4e081c713b9094e0238a6082db0564029816d072a10dc129827f8a32010460e4253886e0e54209416d80d6014a0accddb00a613fc1ca84cd05bd03ce0208bf8814710fc14c842a80d70e3c1ef405380d6014c051816d014a0564444823d07ba094c02180f284a70f745c0809f154505b6035805301460a540ac40a382da0294051823d028d028e02284a916fe028c525416d828e0884129405380a605b40acc159142d05b602981478096051a029c0a500d6014c13f8439052a05b42874295844201ca13fc23d04fe0a5402180f314f90a5611e8a53069a2eaa13fc4450669014e052806b04fe10e4029804b027109fe11e806b00a6012c02281390722292a029c04b04a6131411e8dc91bbe0a5c13880531b5903ce6a38277077501ae03580f304fe0f0c50b823d14fa055415b83dd052a351c13b856716310a566c58d55021610fc0db82e5052a354a1e1c27f094e11f213fc4a509521212035c06b040f094c039c4b904fd01ae052806b086e01cc10343b988160e02039c04500961462035c0a500d601cc1dc8a7d1a8e285c13b823d0777159c57743b980e6010c52989d5175608f41a6c2770ace2a8a039c3b9170229f450b823d070a355c5778109006601cc71b8297054a032c6aa8d53036e255c1b7834c8773010c4ea8bbf0342368c19a8443177101ae035804b008a27345258b7f047a0e4613b8567153501ae02280a5009601ac4e68a4b153608f448a8919021200240398603054a)))) (q (q (ReplayFast.packedGroup 6 0x1b600e81fd008a29bc0824067806e019c677808101da00ec43182fd15d6042406c4067801200dc033804100da28140528ced17f2218c56b809f85fa027a036c045027e02dc50b807900da354a05bc439003a0fe404480b715e204240908df701fe22b205bc12f0212134410e4067803a01145378d53014a061c14f810901bd00de0218067001203b4677801d15d629bc01b81c912de030c69f80410416303c25885b6806f04245098d3d124a0364065803703fd019e05b80670226029400e83f9008a047650b823d063607ac0728aee822702dc004811315ae07244b780c306b233da089c0b700ce00240e4896f018624f4089809103a6097c5794113938a0d6412d40b780ce002405b80a500f20a7c08480451aa6037e1668a16816f0e0405b8a0507562b5a05bc01d07f207240618089012202dc12f8120816f2bcc4bf83bf0165022650c85231389019e1c0811d00ce33b4274801d07f22ba4084813a80cf002406f801d01aa0e041fc8045014a061c0448105016e0a7c08482b702c2044c2a88066823b047409fcd2f19da2ba414f8109059a284209dc2d702430a7c301861102e618f208ec0df008a02940c38d5301120a7c08482cd09f5041667981ef1aa903ce0218d3881bf29bc00e40d986fa34a2045c37301160bd204fc29f1301023609f8008810701040cf8142803b002407f84e3118207240c88167038a0072040c02d001101e60228aee80ef2ba413284aa80eb08ec18d40739442284c22a8a1a80e3127427b406d82120c62027c43d1245013604a897f0761012602181388077134c11c40378b7615fc027402f88862372016c3a500ee037a005c0f317510026004800b005a2814508802f07f6284c01b8147142e29bc1a384af099228540f78074806f0dec53784fa805f002c0168009142228144e281cf041e2852016c0630016002401b84a9093a00bc0168a07141629bc506402d8946127401681e514de12bc5178a29147207bc4a98a36806f002c46c80490016002401b806d095e010c01d404980162364004800b005a010c03c803b93a6073c4e0403780160792016c043139d002e1fa800b001200b401b803b014a2d9c537804105a211345fc82c519f500ee004800b005a00dc1ee804900e229bc03d84af00e6020408481c1127e045408d88c10306064c385803b0e9e1b54026803314950206575811d15d901ce53783dd08b607f44a98339019611240e0856b118203ac38a839280e3061c28a803301da061c084808d00e207f44a9822480930024005802d006e083c0168009001600dc0248a6f00e60ec428982c3052200aa039c02d0016002401b804914de25fc04a4049830e0764084803301da0124038c1eb07a60a945e4404992fe0ada01bca7719da13a40d58d29006e26541ba8d2b04922ba44b98033069e01240728428806f34a467683a702f634d44bf8072805b00b4005849d09520f740048043006e027c0828b74806f010c5518a6f155100b600584a70012010c0368b9a80170fd401b800b00e2020c040800b006e03640528cf116ce29b4677804117f20dd44698ad712e60c74019829f0c7a17e42fe85ed0a8a00b46fd88e919ea032c11f839e81b301c4040800b011204ec0908a7b15da042401980d9011a3522090c439039e048410e88e911a60c74118413b9a7210e413d4121839e04760f78af2812f0b1411c40898272073c0c340718102002c0048b7b14ee01c46958045132a34b2038cced1a520924574829f006601c4024843d181a13a4072838703e902060058037001201b40408083895e0a14476890f04520c5415383d11c5a14dc128826709da0222040c009006e002c036804b0086011c04080a5099a2a645b58b7506ea234c4b9831d16ee05d404b841d066e2dc2040c13b01022e745508bab06f207e4469895311d20c745d9811d1759020604080830222073c0fc809711d22a92088c6ff153d020e0e78aaa810313244a981f3173e3a344698b2c80db010c0368b68801700240418079041e13a453b81ab04922ba4019804906e610fc415826f0ad20a5c03e85870102030c00540798012083c021804b1d1e2da45c880791735020e004808302220e04676828919dd04460218b6916d62db41c686411531020e09083810502048400481970222010404181cf156904460e78a9a810700dc0908009032e07441c0811103de073c579818712fe2bdc04181fb15e1020e1228082822304841c0827a8107020c088832f0a3d07466a681cf15e9065e6948a771a5609245748291006634c40728048824300dc0048121008604ec0cb81f903a22ab40e78bb483f307cc5d78a511542042c1e982a505ed07ce0f781cf154d07460e88aa112fe071c5d941d1839e25fc5558175012e0f545528103055d065e54f8b9d1752293c0e38291174e058e4bf8ba282772ec40e78aa88243010c5c78a4d171a2e6c54e810902ae00cc14f8162810b0a1447680a1121e08a412882bb0571020e3ed8085032e088a03cc37312e62a740e38b98806f00dc03c8a6f014a061c0e7820f027101e601b800914ee020c21e853509d206ac1ba88d312e609245748079006625bc0244083806e00246768a771a5234dc274824915d200cc024896f033a34c469a808303f101266978925009101ce698819d12e634bc1b982151a5500de00480370096) (q (ReplayFast.packedGroup 6 0x8e008801d003202cc01b401980320074007802500460adc0148035005603ac21f892f05160fc44b581b712b60eb422982b50926212a015c109001e117427d402980460074008800f005e0af401a829f00520144072802a8053003c15e8035053e0424017892900520bc40728d96805f00c415e4023804a006400e800f002200fc051802301460384017403f8032004400e800f006e00fc3fd895b05fa24f44c0403f859e0eac1df4037801e2854510808908aa096a017c00f058e00bc062820b0b7610fc172402f84ba0a6a012c019003a003c0088025005e0764077803502de1edc2e1802b056e007c1f583ff02a6130201acd9d163100be00c801d002200d4012802f001e08740b7831113ce0a3c020801f033a38d201ac01d00220064012802f01de003c1b98e8705f6110c18e89731b3e0a0c1df402f801e2a1c525849f150a067c1d04025804a00bc0778035062206f408b4035938a090c50a829f081900be53d89bd147a0a7c02b402b9b2e12946b14025801e2dfc5c5849f08aa2e244ad8b848043090c51085e513cd0066008802b07be059400c8025134239da00cc01d002200ac010802f01d6006421f892f051625ac19d83ad0ad20b2414740198c8a17140078009005e03bc08c8a87147a00642368a5b05321452017c4eb1bc21f54284401989d637841ef81651506292c00c850b1c9e0c1c47585630186109c53f402b804200740078155012a020c5c58499170d0086008802100562dfc6a68385142900ae0108011003a13ac6f083df0c0200ac0998997122d00ae00e84eb1bc2003c03989db005637940728a188057004400e84eb1bc20f7c0b2800f00e6276c6f280af015a05dc5784021803a003c1618155002200ac14f8241075e0fa401b401d8012001a008c009000e00445748249003a0084274800f0faa36d40778265096a29da010c43f0012001c00783a702fe0e8c0db84191a5e031c03b401d80222ba40048007001e34a4695802103ce34bc072801c804334dc1d3817b08aa0122008c0110012001c010802f021204b2017c00f1a8a121c24c849f1a7635042238d428023083c0048007004200440f3800f005e29bc09c829f034e03940f5845501ee356a017c021002200240038035021205a40178115023624f4402403582121f540548de8805f0fcc0f3800f0faa03bc017809d0c823522017ca7b01ca29fa008c009000e003c017803502aa0adc1fb8d8b002100d60048007001e04a41f9827508b60132017c009000e003c0178155056e0af44ad803183d600d4018402f80420024003800f07e600bc01bc1090012001c007816905860254026829f12fe115408a811b171635b40ad8804805f0c4c0e184210ff6353a010ca9b004201e421f82850ad20872010ca9b15d62bb403c802f0012001c01b8213138a2bcc010896f15e100de00480071536003c57c8af503da11546f08af30a0e142c51e80c7013a2bc2017c009000e003c57c83bf094a00ac2238aee802300bc6aa8a17018a004409a8a7c806b0af406b84c0806311546ad402f801e0492016c25500120b6a00fc3eb005d00766958d291a6e11546984009811a0022005c33d06e2247c27288f8801300dc0058b7f031600dc0058b9d001200b45c7801d0392274c11e80c301fe2db44b78baf0216082c71b85bb006218040b2801f0cfa09c418e88e1042d007601b800b16fe0074004806d16da2ed423184a70169002e00e800901fe07240058035010e105c48e4035809e00fc01b8009001600b405b896f079a3a5401a8bb7003a0fe4159829d0312272a027c00b001203fc0e4801d00ea013c20b808680eb00dc005896f007e00240e480c3005a0f3403a801d033a02045bb8b73077a2a62040c4a7054206842558aa680eb2ea45cd8b79178e02444ef403f806e002407f800b003a00fc0e480c3005a2df45b3851116f62734048823d170a063413987a6801700240168037003a01b403a800b1d2a2e5c05b8097086a020204bc04b177d0206278829f07b23a2a005c075006e0074004806d0392030c01683f9010225fc05c88e50b6e37dc2e280cb012e2dac0058a9e812f077404b40cb978a2dc40ab8aa4812f0f3c04b4081806e01d400e800900da00b41fc83cd0102129c065811116d5032e04b80cb16e20a845e040cb84760f645a1829f154d025e04b8b6881730074036803707f22ddc71983c5102e2aaa040c08116f101d601b801d001201b401683f916fa2e0c5b38b7b171601d401b851116ce00741fc80b9093e205c54d40b9971225fc5c240b78952129c5df40b5803a00dc1fc8aa1102e2db204bcb9b03422a741e08120810300741fc8b9b17522f1403a8bc6809334c44ad8d34806f00dc0798043001200dc024802d1a5633c40e480c3010235244b78a151a96082c2dd8601127a36b2040c1dd04be2bb201bc043006d00fe06a83f901ea02d405c80d3007d01b61fc843d0a6a138c0e480ff08a2057c1ab403b87f200ea033c3f91c1a110429a800101fe379c228830d08de0da448f403b887a14d402781c901fe04f42284037803a0fe401b806700da0204076803b11d2025c0fa4081803a0104607813101d901b6033803700da01140208081014a33b45fc886311a60bf418e81e8810300741fc8081023a13a2040c4050a0a00741fc88e902f20b1c50d84d1029d) (ReplayFast.packedGroup 6 0x14400c80eb085a146c04c80c5106216ac6db857d1b4e02f40848d11044e00fc250403380a6001a013c053000e009c0078381004e0144062801901d602c40078175078a0f34031897e804f014c0138c5d08723152013c0ad011202b401380af004e0064075894d00a2328c65481bb063a234c72f402780a6023400c80eb009602a4032843900a2024466488d312de0c740dd8cd28033014c02880330032009c21c803700ca02a462e804d01223324469896f063a334c20481da809b012c019403780a601b40138439086e00642058032804f014c0198019004e001c01b8065073209b402880c5009e013417e87fb078a189c5b6404d80a2343411e80c5009e0d0c0a88b6c806f01440198019004e015c6508ca51596012c0488ca3013e218a013c053000e0064019802700ae02bc019802700ae01441f980191946012c04888d311d204c418e8ca91b9e076a013c019071e00ca00cc42d0032009c01b8323007f0a142b4803e806f006401980370026265472f40378066009c04b84a0804f10b420c80330032014c003804d0196116c19f803704e2065402a8027043d01560ca821f00a2031421682e5047a1ff42dd8219052e02f42f881031b6e15f43c8822715c100de0198019032a014400c8053000e00cc02680cb031a10b4135829700aa0cfc10f803703ad015656c8adb03c22b82026c42d1946013402a8ca0809b0144216818f1cbd0066019804d00260064025806a809b014c02f8007006610dc028842d00f2028c18f83730ad20a5c06e827101360bb41a4804c80f310dc27c405f885a02dc02f84a1050a15a403c40b7816e017e009805e816f00cc04bc0970096347a04bc051085a063c6884033812e02dc01980b9085a106403cc0791a3d02e604b80b7006610b420c803e806f014408780268067014c04b8007016e014421680b9018a02fc01b8033086e2be4489820f0b760b9469b4033817e01440628ad719f600cc536892f0516083c14b818d19da07842804033817e01442168033019633b40c7823d19e60cb445140cb885a01561428569014900de05b80bf0172014400380c5085a100419e841900aa140c0658cf315ae00cc0698ced0142011401b40d385fe08f449089a08197014421b831115f102fe67784371a890156216841908020cf405b80b900a2031409a828b031a036c12689250a320c5c0b487b500aa1f2a05ccc9f086e330205bc05100260c8c6588221196502be2348ca4815310cc21c8cd4812f014c046c381000e003c0564079808a056201fc03f00f1014e00480af00a60234650809716a10236057805101520024029842d01190046008809c8153002402980a90033265400c805080bf2654219805e8133026469040b586ea038a057c009012a010c056ccb50872327a00cc221003102a6407806a813b338c21b8ca6811b10dc663808d16c9026e0288cc70ffa333a04cc433086e33a2046cccf031e0232001c0510006050448e824d062e1a8c35886cb0f95025e028842d1946063c730406587060194652409596b210e45a8409199a2329a045c08b065609f2046c04519c502260218e4a810733040218b64802700240094077801232d4004841a80e70024036c00f000d0146036805100e6003c00482db00eb003c21c800918cd01ce0368051001e00240098057087227d2028c33500a20e3c1c0405180ee0cd4216807312de0142039c41900e60d72028c07700ea0cd404140278476031c2168dc10b3216c46fb86511bca02ac28680bf081e10440be8051036a047c0ea82bf004d020e270842d01020c7c2b4829704e205c4174850081030d0402380410a3101e65b9842f16f101d603a8077866a392203ac365066a10b45038285139615a46ee4073808e0f8a036c9fb00da10e420f406d93f610dc40f8a03132a27fa035c9950646330a02fc64f19b9013e0278057801e00241a2404f886a113a026c04300c6384c5e640498872001201fc0451a3d000e00180450052000c1fe804b00122d0401bc00f034e2e2c01180a4806b0f941f08e58805b0aac1b78956800700940018009006e198c0164003800600dc00480131ab600fc0018034807f000c1fe8d5280070ff44588401006e00fc0ba84a30012004c0218003177e10dc5b74037880200dc01fcbbd0086356201bc3fd006e00fc458800f02ea128c0218bab177e10d4001403f801212b201bc3fd0012354c63b809b1ab600d60118cf2803f10dc00f864b02ea06842b785d1064e262a018c009013500be0228b6a80570024635800f1a2500a640f802596b6010c65b40238366007a010c1c7003f10dc00240199016332a00bcccd104e328a008c04516c9001601180210032001469f819b1425001600c80210022008c32585b1004a001400f8d3d03ce2baa002cd41001e3514004800516fa37940578017073a34f2012c0191a720064011800f002200841ef864b00be0594307856f15d604243ea81e71c0637a40758d3d0346030c04c82ad1a7d008600c80250042003c2438d3a804b0064008802315d604240078d45093e350c24c8d4104221fec17e895b033a0362011c0190043002463940198022007400c80210d1a369c1ef857f0c02008c0a38045044e2a6a011ca17044e2bba010c011003a006432285c5001e008c035802107be18041b982f905f60bf418e82690dd5))) (q (ReplayFast.packedGroup 6 0xe41ad8009008601dc0418b5503420e2c14f80510c2215bc02780eb0061009e00280110012010c4b9807716c6128c04d4023801200340418b510392138c1c58191007a0fb40b3803916bd00860048077149209dc0328b5d05822d7c21d804a800b010c008800916ae010c00f899506e625cc7198011004e00840028055138227744ef89cb04062762010c00916a9007e00880090086011c5924011808e007c07c806300860b8c5938b2500ae2cec0118011087e061459c80210055007e021802d009a2d140358ba716ae003c00f8ba880d700b4021804d00c625cc1ad837306ea2e745d481a1153e06040b1404d825600b6016804d06a10156221802e809b013404080c5005a2362026ce63005b010c031804d00aa0e2c086806b05320dcc71c897306022d7c2218569005a00bc5aa406b809a01541c5810d083e0e2c0218b5f1392025c0538b5480ab01340848043000e020406289c0809b01cc026806b11b1013602a814b029236ac026407380d6010c4e4406b80e6010c5a88073008601ac03e84d116a901f64ca8099083d01ce04f800680d70344035804d0b86369c04180c1029201f2035c1a10106052c02a403992de002401c806a80d30d6c0e6403982ba0dac047816b07f210ec245803901fe06ba01cc00914de0ccc006800912b60324004807700720e2c04b8013140100e6651803914d5017e04e8cee805f00bc6db831f0ad20dcc14b82710466236c02f406186621fec03480608037126400d406b9bb20f5a033c095083d00b6016808a80b3003445f800d00b2278c1b68a5880b301044e4823d00b209dc524401f893e007a01dc0670075016e1f8812680af00240674055811a000a025c3fd07de0f9a018c43b07f61a1c1a98392803725ec02a4011851e011c23a400d801a012c40f400d809600c41f4801b087a015c00689951bbe01ac0c28ce104e2004402f405780620fa4025801b087a32dc0c280b48097002400783a9129a00c2024c009103d00c600d8031132a01cc45d800d196219dc65c4031809222ec004800f0cce00c2024c0490906012c024800d1bbe09c46e4829700d605c466d4049801e00a402580308053002416d804918cd003620f805700b6012c03f800d005211c2006c8b30096011424e8471001a004c031804316ba23a45af407f86ea01fa02dc01b060900a600088d3061a00a202bc01b060a016c20f88b300ae01fe025847080af09dc469831d00ae0e2a02dc043149100a621e85350856257c48f83b509ca016c1498034803700a4054800f003612b2014c02900370c8c00d807300fd006e282801b013a01cc45940a986460024054841f015622cc00c40ab81520024191807f80fe107a054c0090051028e22b845105b223ba04cca6f0716011404c8b6312e62d4c11b835b093a048c5af407f80fe0e2c17983ff14de028c022407f94de0e2c022807f014e025424e8cba814f0fcc4bf8a6f008a0e2c051c099012a127465f407f94de011403f800d093a2d4a03fc2f308b6100c0218041058a2f9a00cc01914de01146608499013632ca03dc04117cd0066537804507f601ec17e830b061e21fc00c8cbb11d2254c7068cb9197e13cc24b80550bde12dc295828d0545006603f860f0c0232cc1fd829d003101fe5a98a6f008a01045f388d3066201fc65f40a1800633c204fc0c5010102760018cb2806f12bc01b4097853e025a04dc0950715001611e81de8007000c00240998006148204bc00306410256001847a8127000c4d740918006174a046c003028902260018204810b000c1e340818006066203fc00309b101f60018db480f3000c44e4075800606c2036c0031b8d01960018dca80bf000c37540598006159a02bc0030d1d015600184ea80a7000c13040518006098a027c00301cd013600180e8808b32f40218b60807f000c0c44037834a0a1421f83f3025200dc202803f014e14e410081cb0562114a01fc12907e6021201bc275087e0a142b4812901422d740208bee8067000c059402f80061a32015c2eb0439009e1b980dc803308bc11a8106802b01cc1c5401380061252008c2fd00021a8a001c011000600541bc804100320044231801301290066008801500060b2a00ac0030872005400c8041008601d45f2401b8056328a00cc015087200440098b50802b10e421a80110006302c020838c8027003c0048b470872015c5a040118022000c04084370022000c13f8047099a010c22f4011932a081c001c019004e00446ef8e83085a0ddc4b28df300a6372419189950026006c03e807f0126016415a81a90202000a008c033004e014401b802d0022030c06680c5002a32a421b8ce4802b10b41f48489084a08340a0835509210046013805100660064075842d015616ac2d78da7002a10dc0178913199e0b9466382850ad20042017c01901d6014401980ab0b5e009c2168b0705ca083c5814015803203ac0288033015616bc013842d002a2b6c172820f15b1005600c80eb00a200cc05585af004e10b400a8ca305ca3284142856916a2011404e4015803203ac01980ab004e10b41078015051600ba00ac027003203ac019820f00a202ac2d58da7017a16bc2c1857d1b6e00fc138801514e2089c534403f804e00640758033041e02ac216802f8ad208242d58da70afa36dc0288227005e343a01bc033004e) (q (ReplayFast.packedGroup 5 0x24012400b80020292002c81f004a00060078005001a00a4000800b002a32c2000c00d005227f4005800d005232c40008c5716a60fd4064897f1976053420f843f083201ea006c00d000a000c009800105a2004467b800b19da005c050829d007e281200bc00d000a000c000800b19da004c168843f005e0b7a009c00d000a000c0098cf5002233dc0008cfd002e08d456b8dfb054a169c67d816d03720c740618388802f00340028003002633d4008800b19da000404980f103be05b40db835b063a028403a8ad6802700340028003002233dc0058ced018e092c56b4011801a00140018011001633b44b7801319e9004600080f112b60b42006c00b000a32c400a800d000a0004064801112de0672006c00b000a000400680110192256c65d8cb1197208ec3fd82fd043617c46db891b0715003600580051972004c658400b800a002c537800100be0044006803700ce0e2a006c00319fa2d9c5028cf9018a006a005c00d0015003e002805e801b007401b400b805a107c002801918ad0006006800105c600044ca800d01f2003c0114001800200244ca841f000a0062000c00b0002009c0108009008a007c002801593fa00cc02f400b804e10f40108923001a1004004800b11f20054002831d193e2f9c65d806f00bd002e004841f000a27f465d814d00bd000621e802112460fd4006853500020d9c005803b12e6028c07e80170a4a386c0d681f703c6018200bc53507ea152c26f80fb02be130a000c001061a14d41b0843d0042248c1fa800910fe0f2c6f3802b007207c41ad80a301d6100c20f848f00b609c402986110ade005402c8016804f00340d54021800e00c40078021004e1fec4b9824f05fa0d6c048841e804f00d4018800f007a0d8404781f110fe0dc4013841e807b00840188035001e00f4042851d083d00f6007801f008900d6018800f001a25bc01a82d3007a2fac07c822b17de06fc03c403d801e00d4022801f001e25bc0188021010a107c02087c705fa02245ab823b16b900d6018800f004200340008361011e256c17e887f0796122c0158087083e01a40484031801e003445f402d800a00a2010c021001a0b8a015c001061a14d448e837104f200d40f8402780020bf429a891d080607c4247835b026e09c40364021801e003401089630176008e002890c8043003c006805c803f127424b8cbe80230b44001808309320112002c0110012010c5ab80430022007c0028021004e0dd41ad800900ee020c5af84a702450086008800900862d44021801f004e0dd40028011007201c400480630056020c0d0897f16c6008c010402b803e009c1ba80050022) (ReplayFast.packedGroup 1 0x7000a000c04f800300020792001c0050006002a003c0070012012400340098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22053 : (runProg 6 (evenMask 217) (s22053,get4 s22053 0) p22053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s22053 := ⟨⟨⟨⟨⟨⟨Z158,Z5487,Z158,Z158⟩,⟨(R u96 Z1649 96),(R (R Z6812 u68 68) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2612 113),(R Z7427 u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5713,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1954,(R Z6988 u89 89),Z1954,Z1954⟩,⟨Z2840,(R Z7521 u89 89),Z2840,Z2840⟩,Z3860⟩,⟨⟨(R Z1142 u85 85),(R Z6139 u71 71),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2145,(R Z7135 u71 71),Z2145,Z2145⟩,⟨Z3103,(R Z7645 u85 85),Z3103,Z3103⟩,Z4929⟩,⟨⟨(R u32 Z1419 32),(R Z6524 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,(R Z7776 u99 99),Z3359,Z3359⟩,Z5194⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5543,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1759 u97 97),(R (R Z6838 u68 68) u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2675,Z7446,Z2675,Z2675⟩,Z3707⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1993,(R (R Z7045 u71 71) u74 74),Z1993,Z1993⟩,⟨(R u49 Z2907 49),(R (R Z7568 u83 83) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3885⟩,⟨⟨(R u32 Z1206 32),(R Z6224 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2200,(R Z7172 u71 71),Z2200,Z2200⟩,⟨Z3151,(R Z7672 u85 85),Z3151,Z3151⟩,Z5028⟩,⟨⟨Z1484,Z6632,Z1484,Z1484⟩,⟨(R u48 Z2407 48),(R (R Z7259 u74 74) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,Z7852,Z3460,Z3460⟩,Z5308⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z5574,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1834,(R Z6893 u71 71),Z1834,Z1834⟩,⟨(R u113 Z2718 113),Z7473,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5836,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R (R Z7082 u71 71) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u121 121),(R (R Z7587 u83 83) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z4766⟩,⟨⟨(R u9 Z1257 9),(R Z6368 u99 99),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2255 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R (R Z7702 u89 89) u99 99),Z3234,Z3234⟩,Z5072⟩,⟨⟨(R u96 Z1548 96),(R (R (R Z6731 u68 68) u71 71) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2462 48),(R Z7279 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3515,Z5363⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5662,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6945,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2791,(R Z7498 u83 83),Z2791,Z2791⟩,Z3827⟩,⟨⟨(R Z1041 u68 68),(R Z5992 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2083,(R (R Z7112 u71 71) u85 85),Z2083,Z2083⟩,⟨Z3033,(R Z7616 u83 83),Z3033,Z3033⟩,Z4860⟩,⟨⟨Z1351,(R (R Z6449 u85 85) u89 89),Z1351,Z1351⟩,⟨Z2326,(R (R Z7224 u74 74) u83 83),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7721 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5149⟩,⟨⟨(R u96 Z1600 96),(R Z6779 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2506 113),Z7409,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613,Z5399⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5522,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1654 96),(R (R Z6821 u68 68) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R Z7432 u85 85),Z2646,Z2646⟩,Z3661⟩,⟨⟨Z721,Z5731,Z721,Z721⟩,⟨(R u118 Z1958 118),Z6998,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2867 118),Z7530,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3869⟩,⟨⟨Z1160,(R Z6156 u71 71),Z1160,Z1160⟩,⟨Z2159,(R Z7145 u71 71),Z2159,Z2159⟩,⟨Z3107,(R Z7650 u85 85),Z3107,Z3107⟩,Z4950⟩,⟨⟨(R u32 Z1431 32),Z6548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2375 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R Z7792 u99 99),Z3388,Z3388⟩,Z5206⟩⟩,⟨⟨⟨Z320,Z5549,Z320,Z320⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6853 u68 68) u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2679,Z7451,Z2679,Z2679⟩,Z3715⟩,⟨⟨Z894,Z5801,Z894,Z894⟩,⟨Z2006,(R (R Z7050 u71 71) u74 74),Z2006,Z2006⟩,⟨(R u49 Z2913 49),(R (R Z7572 u83 83) u85 85),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z4737⟩,⟨⟨(R u32 Z1215 32),(R Z6306 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2218,(R (R Z7191 u74 74) u89 89),Z2218,Z2218⟩,⟨(R Z3157 u121 121),(R (R Z7688 u89 89) u99 99),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z5035⟩,⟨⟨Z1502,Z6652,Z1502,Z1502⟩,⟨(R u48 Z2411 48),(R (R Z7264 u74 74) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3488,Z5330⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5580,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1865 u99 99),(R (R Z6904 u74 74) u83 83),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 Z2771 118),Z7483,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3773⟩,⟨⟨Z997,Z5849,Z997,Z997⟩,⟨(R u48 Z2047 48),(R Z7094 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,(R (R Z7597 u83 83) u99 99),Z2999,Z2999⟩,Z4791⟩,⟨⟨(R u9 Z1270 9),Z6395,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2269 112),(R Z7208 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3249,(R Z7706 u89 89),Z3249,Z3249⟩,Z5082⟩,⟨⟨(R u96 Z1559 96),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R Z7290 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3525,Z5374⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z5679,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6961 u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2807,(R Z7502 u85 85),Z2807,Z2807⟩,Z3831⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6028 u68 68),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u9 Z2093 9),(R (R Z7118 u71 71) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3047 u121 121),(R Z7629 u83 83),(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4866⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z6464 u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2333,(R (R Z7228 u74 74) u85 85),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7729 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5155⟩,⟨⟨(R u96 Z1605 96),(R (R Z6784 u68 68) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7413 u83 83),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3618,Z5405⟩⟩⟩,⟨⟨⟨⟨Z262,Z5529,Z262,Z262⟩,⟨Z1712,(R (R Z6829 u68 68) u89 89),Z1712,Z1712⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7436 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3670⟩,⟨⟨(R Z749 u11 11),Z5764,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u118 Z1969 118),Z7032,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2879 118),(R Z7538 u99 99),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3876⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z6176 u74 74),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2168,(R Z7152 u71 71),Z2168,Z2168⟩,⟨Z3115,(R (R Z7656 u85 85) u99 99),Z3115,Z3115⟩,Z4994⟩,⟨⟨(R u96 Z1450 96),(R Z6588 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),(R Z7250 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7814,Z3397,Z3397⟩,Z5269⟩⟩,⟨⟨⟨Z353,Z5560,Z353,Z353⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6862 u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2693 49),(R Z7457 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3756⟩,⟨⟨Z920,Z5815,Z920,Z920⟩,⟨(R (R Z2026 u71 71) u99 99),(R (R Z7069 u71 71) u83 83),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2958,(R (R Z7578 u83 83) u89 89),Z2958,Z2958⟩,Z4744⟩,⟨⟨(R u32 Z1221 32),Z6328,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2231 75),(R Z7195 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3182 u54 54),(R Z7693 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5043⟩,⟨⟨(R Z1516 u85 85),Z6672,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2431 112),(R Z7269 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496,Z5337⟩⟩,⟨⟨⟨(R u9 Z469 9),Z5585,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z6909 u74 74),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u118 Z2782 118),Z7487,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3799⟩,⟨⟨Z1015,Z5862,Z1015,Z1015⟩,⟨(R u112 Z2061 112),(R (R Z7099 u71 71) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3011,(R Z7605 u83 83),Z3011,Z3011⟩,Z4797⟩,⟨⟨Z1315,(R (R Z6416 u83 83) u99 99),Z1315,Z1315⟩,⟨(R u112 Z2280 112),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3255,(R Z7711 u89 89),Z3255,Z3255⟩,Z5108⟩,⟨⟨(R u32 Z1575 32),(R (R (R Z6755 u68 68) u74 74) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2478 112),(R Z7399 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3561,Z5380⟩⟩,⟨⟨⟨(R u9 Z631 9),Z5689,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1924,(R (R Z6973 u85 85) u99 99),Z1924,Z1924⟩,⟨Z2819,(R Z7512 u89 89),Z2819,Z2819⟩,Z3847⟩,⟨⟨Z1103,Z6080,Z1103,Z1103⟩,⟨(R u9 Z2102 9),(R (R Z7122 u71 71) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3052,(R (R Z7635 u85 85) u89 89),Z3052,Z3052⟩,Z4887⟩,⟨⟨Z1362,(R Z6484 u85 85),Z1362,Z1362⟩,⟨Z2338,(R (R Z7232 u74 74) u85 85),Z2338,Z2338⟩,⟨Z3331,Z7747,Z3331,Z3331⟩,Z5170⟩,⟨⟨(R u32 Z1638 32),(R Z6792 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7419 u83 83),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3633,Z5414⟩⟩⟩,⟨⟨⟨⟨Z289,Z5538,Z289,Z289⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6833 u68 68) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2662,(R Z7441 u89 89),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5772,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1984,(R (R (R Z7041 u71 71) u74 74) u85 85),Z1984,Z1984⟩,⟨(R u49 Z2898 49),Z7556,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3880⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R Z6191 u74 74) u89 89),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R Z2187 u74 74),(R Z7157 u71 71),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3124,(R Z7665 u85 85),Z3124,Z3124⟩,Z5014⟩,⟨⟨(R u96 Z1457 96),Z6608,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2401,(R Z7255 u74 74),Z2401,Z2401⟩,⟨Z3436,Z7829,Z3436,Z3436⟩,Z5291⟩⟩,⟨⟨⟨Z379,Z5565,Z379,Z379⟩,⟨Z1820,(R Z6881 u68 68),Z1820,Z1820⟩,⟨(R u49 Z2700 49),Z7467,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3761⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5827,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z2030,(R Z7074 u71 71),Z2030,Z2030⟩,⟨(R Z2968 u50 50),(R (R Z7582 u83 83) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z4758⟩,⟨⟨(R u96 Z1241 96),Z6348,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2247 48),(R Z7200 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3207,(R (R Z7697 u89 89) u99 99),Z3207,Z3207⟩,Z5065⟩,⟨⟨(R u32 Z1534 32),Z6712,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2435 112),(R Z7274 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3503,Z5359⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z5649,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨Z1874,(R Z6933 u83 83),Z1874,Z1874⟩,⟨(R u118 Z2786 118),(R Z7491 u83 83),(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3823⟩,⟨⟨(R Z1037 u83 83),Z5872,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u112 Z2070 112),(R (R Z7108 u71 71) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3020 u51 51),(R Z7611 u83 83),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4824⟩,⟨⟨Z1325,(R Z6436 u83 83),Z1325,Z1325⟩,⟨(R u112 Z2287 112),(R (R Z7219 u74 74) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R Z7716 u89 89),Z3264,Z3264⟩,Z5131⟩,⟨⟨(R u32 Z1579 32),(R (R Z6760 u68 68) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2484 112),Z7404,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3575,Z5393⟩⟩,⟨⟨⟨Z660,Z5703,Z660,Z660⟩,⟨(R Z1948 u54 54),(R (R Z6983 u89 89) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2836,(R Z7516 u89 89),Z2836,Z2836⟩,Z3852⟩,⟨⟨(R u118 Z1137 118),(R (R Z6124 u71 71) u85 85),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7127 u71 71) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3080,(R (R Z7640 u85 85) u89 89),Z3080,Z3080⟩,Z4903⟩,⟨⟨(R Z1385 u11 11),(R Z6503 u89 89),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2343,(R (R Z7237 u74 74) u85 85),Z2343,Z2343⟩,⟨Z3339,Z7767,Z3339,Z3339⟩,Z5179⟩,⟨⟨(R u96 Z1645 96),(R Z6805 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2557 113),(R (R Z7423 u85 85) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642,Z5427⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5505,Z159,Z159⟩,⟨(R u96 Z1650 96),(R (R Z6817 u68 68) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2626 u83 83) u99 99),(R Z7428 u85 85),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,Z3651⟩,⟨⟨Z676,Z5714,Z676,Z676⟩,⟨Z1955,(R Z6989 u89 89),Z1955,Z1955⟩,⟨(R Z2864 u54 54),Z7523,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3861⟩,⟨⟨Z1148,(R Z6140 u71 71),Z1148,Z1148⟩,⟨Z2146,(R Z7136 u71 71),Z2146,Z2146⟩,⟨Z3104,(R Z7646 u85 85),Z3104,Z3104⟩,Z4935⟩,⟨⟨(R u32 Z1420 32),(R Z6528 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7778 u99 99),Z3378,Z3378⟩,Z5198⟩⟩,⟨⟨⟨Z308,Z5544,Z308,Z308⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6848 u68 68) u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2676,Z7447,Z2676,Z2676⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5787,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1994,(R (R Z7046 u71 71) u74 74),Z1994,Z1994⟩,⟨(R u49 Z2908 49),(R (R (R Z7569 u83 83) u85 85) u99 99),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3886⟩,⟨⟨(R u32 Z1209 32),(R Z6300 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,(R Z7188 u74 74),Z2203,Z2203⟩,⟨(R Z3152 u121 121),(R Z7684 u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z5029⟩,⟨⟨Z1485,Z6640,Z1485,Z1485⟩,⟨(R u48 Z2408 48),(R (R Z7261 u74 74) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3462,Z5309⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z5575,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1843,(R Z6897 u71 71),Z1843,Z1843⟩,⟨(R u113 Z2719 113),Z7475,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3767⟩,⟨⟨Z989,Z5837,Z989,Z989⟩,⟨(R u48 Z2041 48),(R (R Z7084 u71 71) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u121 121),(R Z7590 u83 83),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z4768⟩,⟨⟨Z1258,Z6380,Z1258,Z1258⟩,⟨(R u48 Z2259 48),(R Z7205 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,(R (R Z7703 u89 89) u99 99),Z3235,Z3235⟩,Z5078⟩,⟨⟨(R u96 Z1556 96),(R (R Z6734 u68 68) u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2465 48),(R Z7281 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3519,Z5369⟩⟩,⟨⟨⟨(R Z588 u11 11),Z5668,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6948 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2795,(R Z7499 u83 83),Z2795,Z2795⟩,Z3828⟩,⟨⟨Z1044,(R (R Z5996 u68 68) u99 99),Z1044,Z1044⟩,⟨Z2086,(R (R Z7114 u71 71) u85 85),Z2086,Z2086⟩,⟨Z3035,(R Z7617 u83 83),Z3035,Z3035⟩,Z4861⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z6452 u85 85) u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2327,(R (R Z7225 u74 74) u83 83),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7722 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5150⟩,⟨⟨(R u96 Z1601 96),(R (R Z6780 u68 68) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2507 113),Z7410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614,Z5401⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5524,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1656 96),(R (R Z6822 u68 68) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R Z7433 u85 85),Z2647,Z2647⟩,Z3663⟩,⟨⟨(R Z723 u74 74),Z5747,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u118 Z1960 118),(R Z7006 u99 99),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2869 118),(R Z7531 u99 99),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3873⟩,⟨⟨Z1161,(R Z6164 u71 71),Z1161,Z1161⟩,⟨Z2164,(R Z7146 u71 71),Z2164,Z2164⟩,⟨Z3108,(R Z7651 u85 85),Z3108,Z3108⟩,Z4971⟩,⟨⟨(R u32 Z1432 32),Z6556,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2376 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3390,(R Z7793 u99 99),Z3390,Z3390⟩,Z5225⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5550,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1770,(R (R Z6854 u68 68) u99 99),Z1770,Z1770⟩,⟨Z2680,Z7452,Z2680,Z2680⟩,Z3716⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5807,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2017,(R (R Z7051 u71 71) u74 74),Z2017,Z2017⟩,⟨Z2946,(R (R Z7574 u83 83) u85 85),Z2946,Z2946⟩,Z4739⟩,⟨⟨(R u32 Z1216 32),(R Z6307 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u75 Z2219 75),(R Z7192 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3158,(R Z7689 u89 89),Z3158,Z3158⟩,Z5036⟩,⟨⟨Z1508,Z6660,Z1508,Z1508⟩,⟨(R u112 Z2428 112),(R Z7265 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3489,Z5332⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5581,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z6906 u74 74) u89 89),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u118 Z2774 118),Z7484,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3774⟩,⟨⟨Z999,Z5852,Z999,Z999⟩,⟨(R u48 Z2048 48),(R (R (R Z7095 u71 71) u83 83) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R (R Z7598 u83 83) u99 99),Z3005,Z3005⟩,Z4792⟩,⟨⟨(R u9 Z1273 9),(R (R Z6402 u83 83) u85 85),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2273 112),(R Z7211 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,(R Z7708 u89 89),Z3250,Z3250⟩,Z5086⟩,⟨⟨(R u96 Z1560 96),(R (R (R Z6752 u68 68) u74 74) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),(R Z7291 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3528,Z5375⟩⟩,⟨⟨⟨Z618,Z5680,Z618,Z618⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6962 u83 83) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2810 u51 51),(R (R Z7503 u85 85) u99 99),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3832⟩,⟨⟨Z1095,Z6062,Z1095,Z1095⟩,⟨Z2095,(R (R (R Z7119 u71 71) u89 89) u99 99),Z2095,Z2095⟩,⟨(R Z3048 u121 121),(R Z7632 u83 83),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4875⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z6468 u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2334,(R (R (R Z7229 u74 74) u85 85) u99 99),Z2334,Z2334⟩,⟨Z3320,(R Z7730 u89 89),Z3320,Z3320⟩,Z5164⟩,⟨⟨(R u96 Z1607 96),(R Z6787 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2550 113),(R (R Z7414 u83 83) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619,Z5406⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5531,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1723,(R (R (R Z6830 u68 68) u89 89) u99 99),Z1723,Z1723⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7437 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3672⟩,⟨⟨(R u75 Z763 75),Z5766,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u118 Z1970 118),(R (R Z7038 u71 71) u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2882 118),Z7540,(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3877⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6185 u74 74) u85 85),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2170,(R Z7154 u71 71),Z2170,Z2170⟩,⟨Z3117,(R (R Z7659 u85 85) u99 99),Z3117,Z3117⟩,Z4998⟩,⟨⟨(R u96 Z1451 96),(R Z6596 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),(R Z7251 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,Z7816,Z3399,Z3399⟩,Z5270⟩⟩,⟨⟨⟨Z354,Z5562,Z354,Z354⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6863 u68 68),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2694 49),(R Z7458 u99 99),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3758⟩,⟨⟨Z927,Z5816,Z927,Z927⟩,⟨(R Z2027 u71 71),(R (R Z7070 u71 71) u85 85),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2959,(R (R (R Z7579 u83 83) u89 89) u99 99),Z2959,Z2959⟩,Z4745⟩,⟨⟨(R u96 Z1229 96),Z6333,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2236 u99 99),(R Z7196 u74 74),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3184 u54 54),(R Z7694 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5052⟩,⟨⟨(R u32 Z1521 32),Z6692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2432 112),(R Z7270 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3498,Z5338⟩⟩,⟨⟨⟨Z471,Z5586,Z471,Z471⟩,⟨(R Z1870 u68 68),(R Z6910 u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u118 Z2783 118),Z7488,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3800⟩,⟨⟨Z1028,Z5869,Z1028,Z1028⟩,⟨(R u112 Z2064 112),(R (R Z7103 u71 71) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3012,(R Z7606 u83 83),Z3012,Z3012⟩,Z4816⟩,⟨⟨Z1316,(R Z6420 u83 83),Z1316,Z1316⟩,⟨(R u112 Z2281 112),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,(R Z7712 u89 89),Z3260,Z3260⟩,Z5111⟩,⟨⟨(R u32 Z1576 32),(R (R Z6756 u68 68) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2479 112),(R Z7400 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3568,Z5381⟩⟩,⟨⟨⟨Z634,Z5691,Z634,Z634⟩,⟨Z1925,(R Z6974 u85 85),Z1925,Z1925⟩,⟨Z2830,(R (R Z7513 u89 89) u99 99),Z2830,Z2830⟩,Z3848⟩,⟨⟨(R Z1121 u54 54),Z6088,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2104 u33 33),(R (R Z7124 u71 71) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3054,(R (R Z7636 u85 85) u89 89),Z3054,Z3054⟩,Z4892⟩,⟨⟨Z1371,(R Z6488 u85 85),Z1371,Z1371⟩,⟨Z2339,(R (R Z7234 u74 74) u85 85),Z2339,Z2339⟩,⟨Z3333,Z7753,Z3333,Z3333⟩,Z5172⟩,⟨⟨(R u32 Z1640 32),(R (R Z6795 u68 68) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7420 u83 83),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3635,Z5416⟩⟩⟩,⟨⟨⟨⟨Z293,Z5539,Z293,Z293⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6835 u68 68) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2663,(R Z7442 u89 89),Z2663,Z2663⟩,Z3684⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5775,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1988,(R (R (R Z7042 u71 71) u74 74) u89 89),Z1988,Z1988⟩,⟨(R u49 Z2901 49),Z7565,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3881⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R Z6192 u74 74) u89 89),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R Z2188 u74 74),(R Z7168 u71 71),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3127,(R Z7666 u85 85),Z3127,Z3127⟩,Z5015⟩,⟨⟨(R u96 Z1458 96),Z6616,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2402 48),(R Z7256 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,Z7831,Z3439,Z3439⟩,Z5294⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5568,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1821,(R (R Z6889 u71 71) u85 85),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7468,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3762⟩,⟨⟨Z941,Z5832,Z941,Z941⟩,⟨(R u48 Z2032 48),(R Z7075 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2970 u50 50),(R (R Z7584 u83 83) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4760⟩,⟨⟨(R u96 Z1242 96),(R Z6359 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2248 48),(R Z7201 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R (R Z7698 u89 89) u99 99),Z3211,Z3211⟩,Z5066⟩,⟨⟨(R u32 Z1535 32),(R (R Z6714 u68 68) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),(R Z7275 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3505,Z5360⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5655,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1879,(R Z6935 u89 89),Z1879,Z1879⟩,⟨Z2787,(R (R Z7492 u83 83) u99 99),Z2787,Z2787⟩,Z3824⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R Z5956 u68 68),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R u112 Z2071 112),(R (R (R Z7109 u71 71) u85 85) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3021 u51 51),(R Z7612 u83 83),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4839⟩,⟨⟨Z1327,(R Z6440 u83 83),Z1327,Z1327⟩,⟨Z2295,(R (R Z7220 u74 74) u83 83),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7717 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5134⟩,⟨⟨(R u32 Z1580 32),(R (R Z6761 u68 68) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2487 112),Z7405,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3579,Z5394⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),Z5704,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1950 u54 54),(R Z6984 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2837,(R Z7518 u89 89),Z2837,Z2837⟩,Z3854⟩,⟨⟨Z1138,(R (R Z6128 u71 71) u89 89),Z1138,Z1138⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7130 u71 71),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3081,(R (R Z7641 u85 85) u89 89),Z3081,Z3081⟩,Z4914⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6506 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2345,(R (R Z7238 u74 74) u89 89),Z2345,Z2345⟩,⟨Z3351,Z7768,Z3351,Z3351⟩,Z5188⟩,⟨⟨(R u96 Z1646 96),(R (R (R Z6806 u68 68) u83 83) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2558 113),(R Z7424 u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644,Z5430⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5513,Z160,Z160⟩,⟨(R u96 Z1651 96),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R Z7430 u85 85),Z2628,Z2628⟩,Z3658⟩,⟨⟨Z694,Z5724,Z694,Z694⟩,⟨(R u118 Z1956 118),(R Z6990 u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2865,Z7527,Z2865,Z2865⟩,Z3866⟩,⟨⟨Z1149,(R Z6144 u71 71),Z1149,Z1149⟩,⟨Z2153,(R (R Z7143 u71 71) u99 99),Z2153,Z2153⟩,⟨Z3105,(R Z7648 u85 85),Z3105,Z3105⟩,Z4945⟩,⟨⟨(R u32 Z1426 32),(R Z6532 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2362 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R Z7781 u99 99),Z3384,Z3384⟩,Z5201⟩⟩,⟨⟨⟨Z309,Z5547,Z309,Z309⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6849 u68 68) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2677,Z7449,Z2677,Z2677⟩,Z3712⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5788,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1996,(R (R Z7047 u71 71) u74 74),Z1996,Z1996⟩,⟨(R u49 Z2910 49),(R (R Z7570 u83 83) u85 85),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4733⟩,⟨⟨(R u32 Z1210 32),(R Z6304 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2212 u11 11),(R (R Z7189 u74 74) u83 83),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3153 u121 121),(R Z7686 u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z5032⟩,⟨⟨Z1486,Z6647,Z1486,Z1486⟩,⟨(R u48 Z2409 48),(R (R Z7262 u74 74) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3465,Z5312⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z5576,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1856,(R Z6902 u74 74),Z1856,Z1856⟩,⟨(R u113 Z2724 113),Z7477,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3769⟩,⟨⟨Z992,Z5839,Z992,Z992⟩,⟨(R u48 Z2044 48),(R Z7085 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u121 121),(R Z7594 u83 83),(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z4774⟩,⟨⟨(R u9 Z1264 9),Z6388,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2260 48),(R (R Z7206 u74 74) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,(R (R Z7704 u89 89) u99 99),Z3236,Z3236⟩,Z5080⟩,⟨⟨(R u96 Z1557 96),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),(R Z7282 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3521,Z5370⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5669,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1899,Z6956,Z1899,Z1899⟩,⟨Z2796,(R Z7500 u83 83),Z2796,Z2796⟩,Z3829⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6008 u68 68),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2089,(R (R Z7115 u71 71) u85 85),Z2089,Z2089⟩,⟨Z3042,(R Z7622 u83 83),Z3042,Z3042⟩,Z4862⟩,⟨⟨(R Z1355 u89 89),(R Z6456 u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2328,(R (R Z7226 u74 74) u83 83),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7727 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5151⟩,⟨⟨(R u96 Z1602 96),(R (R Z6781 u68 68) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2511 113),(R (R Z7411 u83 83) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616,Z5402⟩⟩⟩,⟨⟨⟨⟨Z247,Z5525,Z247,Z247⟩,⟨(R u96 Z1657 96),(R (R Z6826 u68 68) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R Z7434 u89 89),Z2648,Z2648⟩,Z3665⟩,⟨⟨Z724,Z5751,Z724,Z724⟩,⟨(R u118 Z1962 118),Z7015,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2870 118),(R Z7536 u99 99),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3874⟩,⟨⟨Z1164,(R Z6168 u71 71),Z1164,Z1164⟩,⟨Z2165,(R Z7149 u71 71),Z2165,Z2165⟩,⟨Z3109,(R (R Z7652 u85 85) u99 99),Z3109,Z3109⟩,Z4975⟩,⟨⟨(R u96 Z1440 96),(R Z6572 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2377 112),(R (R Z7248 u74 74) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7802,Z3394,Z3394⟩,Z5248⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5558,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6855 u68 68) u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2681,(R Z7454 u99 99),Z2681,Z2681⟩,Z3719⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5810,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z2024 u99 99),(R (R Z7052 u71 71) u74 74),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2950,(R (R Z7576 u83 83) u85 85),Z2950,Z2950⟩,Z4741⟩,⟨⟨(R u32 Z1218 32),(R Z6308 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2227,(R (R Z7193 u74 74) u99 99),Z2227,Z2227⟩,⟨(R Z3179 u54 54),(R Z7690 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z5038⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z6664,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2429 112),(R Z7266 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493,Z5333⟩⟩,⟨⟨⟨(R u9 Z460 9),Z5582,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6907 u74 74),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u118 Z2777 118),Z7485,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3793⟩,⟨⟨Z1005,Z5857,Z1005,Z1005⟩,⟨(R u48 Z2050 48),(R (R (R Z7096 u71 71) u83 83) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R (R Z7601 u83 83) u99 99),Z3006,Z3006⟩,Z4793⟩,⟨⟨(R Z1276 u17 17),(R (R Z6404 u83 83) u85 85),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2274 112),(R Z7213 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3251,(R Z7709 u89 89),Z3251,Z3251⟩,Z5087⟩,⟨⟨Z1572,(R (R (R Z6753 u68 68) u74 74) u89 89),Z1572,Z1572⟩,⟨(R u112 Z2475 112),(R Z7292 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3531,Z5376⟩⟩,⟨⟨⟨Z628,Z5685,Z628,Z628⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6971 u85 85) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2813 u51 51),(R Z7504 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3842⟩,⟨⟨Z1100,Z6064,Z1100,Z1100⟩,⟨(R u9 Z2096 9),(R (R Z7120 u71 71) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3049 u121 121),(R (R Z7633 u85 85) u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4881⟩,⟨⟨(R Z1359 u74 74),(R Z6472 u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2335,(R (R Z7230 u74 74) u85 85),Z2335,Z2335⟩,⟨Z3326,(R Z7731 u89 89),Z3326,Z3326⟩,Z5165⟩,⟨⟨(R u96 Z1608 96),(R Z6789 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2551 113),(R Z7416 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620,Z5407⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5534,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6831 u68 68) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2659,(R Z7438 u89 89),Z2659,Z2659⟩,Z3675⟩,⟨⟨(R Z774 u71 71),Z5767,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1972,(R (R Z7039 u71 71) u74 74),Z1972,Z1972⟩,⟨Z2891,Z7544,Z2891,Z2891⟩,Z3878⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R Z6189 u74 74) u89 89),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R Z2185 u74 74),(R Z7155 u71 71),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3118,(R Z7660 u85 85),Z3118,Z3118⟩,Z5001⟩,⟨⟨(R u96 Z1452 96),(R Z6600 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R Z7253 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7817,Z3433,Z3433⟩,Z5273⟩⟩,⟨⟨⟨Z377,Z5563,Z377,Z377⟩,⟨Z1818,(R Z6871 u68 68),Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R Z7459 u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3759⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5819,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z7071 u71 71) u89 89),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2962,(R (R Z7580 u83 83) u89 89),Z2962,Z2962⟩,Z4749⟩,⟨⟨(R u96 Z1232 96),Z6335,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2242,(R Z7198 u74 74),Z2242,Z2242⟩,⟨(R u118 Z3189 118),(R Z7695 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z5053⟩,⟨⟨(R u32 Z1530 32),Z6696,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2433 112),(R Z7271 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500,Z5342⟩⟩,⟨⟨⟨Z472,Z5597,Z472,Z472⟩,⟨Z1871,(R Z6914 u74 74),Z1871,Z1871⟩,⟨(R u118 Z2784 118),(R (R Z7489 u83 83) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3820⟩,⟨⟨Z1030,Z5870,Z1030,Z1030⟩,⟨(R u112 Z2065 112),(R (R Z7105 u71 71) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3015,(R Z7608 u83 83),Z3015,Z3015⟩,Z4818⟩,⟨⟨Z1317,(R Z6424 u83 83),Z1317,Z1317⟩,⟨(R u112 Z2285 112),(R (R Z7217 u74 74) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3261,(R Z7714 u89 89),Z3261,Z3261⟩,Z5113⟩,⟨⟨(R u32 Z1577 32),(R (R Z6757 u68 68) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2481 112),Z7401,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3569,Z5389⟩⟩,⟨⟨⟨(R u9 Z637 9),Z5692,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1929,(R Z6981 u85 85),Z1929,Z1929⟩,⟨Z2834,(R Z7514 u89 89),Z2834,Z2834⟩,Z3849⟩,⟨⟨Z1133,Z6089,Z1133,Z1133⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7125 u71 71) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3077,(R (R Z7637 u85 85) u89 89),Z3077,Z3077⟩,Z4899⟩,⟨⟨Z1375,(R Z6492 u85 85),Z1375,Z1375⟩,⟨Z2340,(R (R Z7235 u74 74) u85 85),Z2340,Z2340⟩,⟨Z3335,Z7765,Z3335,Z3335⟩,Z5174⟩,⟨⟨(R u32 Z1642 32),(R Z6798 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7421 u83 83),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3639,Z5417⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5540,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6836 u68 68) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2664,(R Z7443 u89 89),Z2664,Z2664⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5776,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1989,(R (R Z7043 u71 71) u74 74),Z1989,Z1989⟩,⟨(R u49 Z2902 49),Z7566,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3882⟩,⟨⟨Z1201,(R Z6206 u74 74),Z1201,Z1201⟩,⟨Z2189,(R Z7169 u71 71),Z2189,Z2189⟩,⟨Z3145,(R Z7667 u85 85),Z3145,Z3145⟩,Z5017⟩,⟨⟨Z1466,Z6624,Z1466,Z1466⟩,⟨(R u48 Z2405 48),(R (R Z7257 u74 74) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,Z7832,Z3452,Z3452⟩,Z5301⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5570,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1822,(R (R Z6890 u71 71) u89 89),Z1822,Z1822⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7470,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3763⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5833,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2035 48),(R Z7078 u71 71),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R (R Z7585 u83 83) u89 89),Z2984,Z2984⟩,Z4761⟩,⟨⟨(R u96 Z1245 96),Z6362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2253 48),(R (R Z7202 u74 74) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3222,(R (R Z7699 u89 89) u99 99),Z3222,Z3222⟩,Z5069⟩,⟨⟨(R u96 Z1546 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2456 48),(R Z7276 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3506,Z5361⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z5659,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨Z1885,(R Z6937 u99 99),Z1885,Z1885⟩,⟨Z2789,(R Z7493 u83 83),Z2789,Z2789⟩,Z3825⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R (R Z5960 u68 68) u71 71),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R u112 Z2073 112),(R (R Z7110 u71 71) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3023 u51 51),(R Z7614 u83 83),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4847⟩,⟨⟨Z1330,(R Z6444 u83 83),Z1330,Z1330⟩,⟨Z2312,(R (R Z7221 u74 74) u83 83),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7719 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5136⟩,⟨⟨(R u32 Z1581 32),(R (R Z6762 u68 68) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2499 49),Z7407,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3591,Z5395⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),Z5706,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1951,(R Z6985 u89 89),Z1951,Z1951⟩,⟨Z2838,(R Z7519 u89 89),Z2838,Z2838⟩,Z3855⟩,⟨⟨(R u118 Z1139 118),(R (R Z6136 u71 71) u99 99),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2136,(R Z7131 u71 71),Z2136,Z2136⟩,⟨Z3092,(R (R Z7642 u85 85) u89 89),Z3092,Z3092⟩,Z4917⟩,⟨⟨(R u32 Z1414 32),(R Z6512 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7774 u99 99),Z3352,Z3352⟩,Z5189⟩,⟨⟨(R u96 Z1647 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2602 113),(R (R Z7425 u85 85) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3645,Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5521,Z161,Z161⟩,⟨(R u96 Z1652 96),(R (R Z6819 u68 68) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z7431 u85 85),Z2645,Z2645⟩,Z3660⟩,⟨⟨Z695,Z5728,Z695,Z695⟩,⟨Z1957,(R Z6991 u89 89),Z1957,Z1957⟩,⟨(R Z2866 u54 54),Z7529,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3868⟩,⟨⟨Z1155,(R Z6148 u71 71),Z1155,Z1155⟩,⟨Z2156,(R (R Z7144 u71 71) u99 99),Z2156,Z2156⟩,⟨Z3106,(R Z7649 u85 85),Z3106,Z3106⟩,Z4948⟩,⟨⟨(R u32 Z1430 32),(R Z6536 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2364 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R Z7785 u99 99),Z3385,Z3385⟩,Z5204⟩⟩,⟨⟨⟨Z310,Z5548,Z310,Z310⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6850 u68 68) u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2678,Z7450,Z2678,Z2678⟩,Z3713⟩,⟨⟨Z883,Z5795,Z883,Z883⟩,⟨Z2001,(R (R Z7049 u71 71) u74 74),Z2001,Z2001⟩,⟨(R u49 Z2911 49),(R (R Z7571 u83 83) u85 85),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4734⟩,⟨⟨(R u32 Z1212 32),(R Z6305 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2214 u11 11),(R (R Z7190 u74 74) u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3156 u121 121),(R Z7687 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z5034⟩,⟨⟨Z1489,Z6648,Z1489,Z1489⟩,⟨(R u48 Z2410 48),(R (R Z7263 u74 74) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3467,Z5329⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5579,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1858,(R Z6903 u74 74),Z1858,Z1858⟩,⟨(R u118 Z2770 118),Z7478,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3771⟩,⟨⟨Z993,Z5848,Z993,Z993⟩,⟨(R u48 Z2045 48),(R Z7093 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u121 121),(R Z7596 u83 83),(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z4789⟩,⟨⟨(R u9 Z1266 9),Z6392,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2261 48),(R Z7207 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3248,(R Z7705 u89 89),Z3248,Z3248⟩,Z5081⟩,⟨⟨(R u96 Z1558 96),(R (R Z6749 u68 68) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2472 112),(R Z7289 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3524,Z5372⟩⟩,⟨⟨⟨Z591,Z5671,Z591,Z591⟩,⟨(R Z1918 u97 97),(R (R Z6960 u83 83) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2797,(R (R Z7501 u85 85) u89 89),Z2797,Z2797⟩,Z3830⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6016 u68 68),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u9 Z2090 9),(R (R Z7117 u71 71) u85 85),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3046 u121 121),(R Z7628 u83 83),(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4864⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6460 u85 85) u99 99),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2332,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7728 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5153⟩,⟨⟨(R u96 Z1603 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z7412 u83 83) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3617,Z5404⟩⟩⟩,⟨⟨⟨⟨Z261,Z5526,Z261,Z261⟩,⟨(R u96 Z1658 96),(R (R Z6828 u68 68) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7435 u89 89) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3668⟩,⟨⟨(R Z747 u11 11),Z5761,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u118 Z1966 118),Z7019,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2878 118),(R Z7537 u99 99),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3875⟩,⟨⟨Z1167,(R Z6174 u74 74),Z1167,Z1167⟩,⟨Z2167,(R Z7150 u71 71),Z2167,Z2167⟩,⟨Z3111,(R (R Z7653 u85 85) u99 99),Z3111,Z3111⟩,Z4977⟩,⟨⟨(R u96 Z1446 96),(R Z6580 u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2385 112),(R Z7249 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7813,Z3395,Z3395⟩,Z5251⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5559,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6860 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2692 49),(R Z7455 u99 99),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3741⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5813,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7068 u71 71),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2956,(R (R Z7577 u83 83) u85 85),Z2956,Z2956⟩,Z4743⟩,⟨⟨(R u32 Z1219 32),(R Z6316 u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2228 75),(R Z7194 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3181,(R Z7691 u89 89),Z3181,Z3181⟩,Z5040⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z6668,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2430 112),(R Z7268 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495,Z5336⟩⟩,⟨⟨⟨(R u9 Z463 9),Z5583,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R Z6908 u74 74) u99 99),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u118 Z2781 118),Z7486,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3794⟩,⟨⟨Z1014,Z5858,Z1014,Z1014⟩,⟨(R u112 Z2058 112),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R (R Z7604 u83 83) u99 99),Z3009,Z3009⟩,Z4795⟩,⟨⟨Z1307,(R (R Z6408 u83 83) u89 89),Z1307,Z1307⟩,⟨(R u112 Z2279 112),(R Z7214 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3252,(R Z7710 u89 89),Z3252,Z3252⟩,Z5107⟩,⟨⟨(R u32 Z1573 32),(R (R Z6754 u68 68) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2477 112),(R Z7398 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3533,Z5378⟩⟩,⟨⟨⟨(R u9 Z630 9),Z5686,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6972 u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2818,(R Z7511 u85 85),Z2818,Z2818⟩,Z3843⟩,⟨⟨Z1101,(R Z6068 u99 99),Z1101,Z1101⟩,⟨(R u9 Z2099 9),(R (R Z7121 u71 71) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3051 u121 121),(R (R (R Z7634 u85 85) u89 89) u99 99),(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4885⟩,⟨⟨Z1360,(R Z6480 u85 85),Z1360,Z1360⟩,⟨Z2336,(R (R Z7231 u74 74) u85 85),Z2336,Z2336⟩,⟨Z3328,(R Z7732 u89 89),Z3328,Z3328⟩,Z5168⟩,⟨⟨(R u32 Z1636 32),(R Z6791 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2552 113),(R Z7417 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632,Z5413⟩⟩⟩,⟨⟨⟨⟨Z287,Z5537,Z287,Z287⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6832 u68 68) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2661,(R Z7440 u89 89),Z2661,Z2661⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5770,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1977,(R (R (R Z7040 u71 71) u74 74) u83 83),Z1977,Z1977⟩,⟨(R u49 Z2895 49),Z7545,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3879⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R Z6190 u74 74) u89 89),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2186 u74 74),(R Z7156 u71 71),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3121,(R Z7663 u85 85),Z3121,Z3121⟩,Z5013⟩,⟨⟨(R u96 Z1456 96),Z6604,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R Z7254 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,Z7822,Z3434,Z3434⟩,Z5275⟩⟩,⟨⟨⟨Z378,Z5564,Z378,Z378⟩,⟨Z1819,(R Z6878 u68 68),Z1819,Z1819⟩,⟨(R u49 Z2699 49),(R Z7460 u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3760⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5826,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z2029 u71 71) u99 99),(R (R Z7073 u71 71) u99 99),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R Z2967 u50 50),(R (R Z7581 u83 83) u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z4752⟩,⟨⟨(R u96 Z1238 96),Z6336,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2243 48),(R Z7199 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3192 118),(R Z7696 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5056⟩,⟨⟨(R u32 Z1532 32),Z6700,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),(R Z7272 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3501,Z5353⟩⟩,⟨⟨⟨Z475,Z5624,Z475,Z475⟩,⟨Z1873,(R Z6916 u74 74),Z1873,Z1873⟩,⟨(R u118 Z2785 118),(R (R Z7490 u83 83) u89 89),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3821⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5871,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u112 Z2067 112),(R (R (R Z7107 u71 71) u85 85) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R Z7610 u83 83),Z3018,Z3018⟩,Z4822⟩,⟨⟨Z1322,(R Z6428 u83 83),Z1322,Z1322⟩,⟨(R u112 Z2286 112),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3262,(R Z7715 u89 89),Z3262,Z3262⟩,Z5130⟩,⟨⟨(R u32 Z1578 32),(R (R Z6758 u68 68) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2482 112),(R Z7402 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3572,Z5390⟩⟩,⟨⟨⟨Z654,Z5702,Z654,Z654⟩,⟨Z1931,(R Z6982 u89 89),Z1931,Z1931⟩,⟨Z2835,(R Z7515 u89 89),Z2835,Z2835⟩,Z3850⟩,⟨⟨(R u118 Z1134 118),(R (R Z6120 u71 71) u83 83),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7126 u71 71) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3078,(R (R Z7639 u85 85) u89 89),Z3078,Z3078⟩,Z4900⟩,⟨⟨(R Z1383 u11 11),(R Z6501 u89 89),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2341,(R (R Z7236 u74 74) u85 85),Z2341,Z2341⟩,⟨Z3337,Z7766,Z3337,Z3337⟩,Z5177⟩,⟨⟨(R u96 Z1644 96),(R Z6800 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2556 113),(R Z7422 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641,Z5423⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5541,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1749,(R (R Z6837 u68 68) u89 89),Z1749,Z1749⟩,⟨Z2673,(R Z7444 u99 99),Z2673,Z2673⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5784,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1990,(R (R (R Z7044 u71 71) u74 74) u99 99),Z1990,Z1990⟩,⟨(R u49 Z2904 49),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3883⟩,⟨⟨(R u32 Z1203 32),(R Z6220 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2191,(R Z7171 u71 71),Z2191,Z2191⟩,⟨Z3147,(R Z7669 u85 85),Z3147,Z3147⟩,Z5019⟩,⟨⟨Z1483,Z6628,Z1483,Z1483⟩,⟨(R u48 Z2406 48),(R (R Z7258 u74 74) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z7851,Z3456,Z3456⟩,Z5302⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5571,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1828,(R (R Z6892 u71 71) u99 99),Z1828,Z1828⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7472,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3764⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5834,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R Z7080 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,(R (R Z7586 u83 83) u89 89),Z2991,Z2991⟩,Z4764⟩,⟨⟨(R u96 Z1247 96),Z6364,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2254 48),(R (R Z7203 u74 74) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3223,(R (R Z7701 u89 89) u99 99),Z3223,Z3223⟩,Z5071⟩,⟨⟨(R u96 Z1547 96),(R (R Z6722 u68 68) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2457 48),(R Z7277 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510,Z5362⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5660,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6939,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2790,(R Z7495 u83 83),Z2790,Z2790⟩,Z3826⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R Z5964 u68 68) u74 74),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u112 Z2076 112),(R (R Z7111 u71 71) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3030,(R Z7615 u83 83),Z3030,Z3030⟩,Z4848⟩,⟨⟨Z1348,(R Z6448 u83 83),Z1348,Z1348⟩,⟨Z2318,(R (R Z7223 u74 74) u83 83),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7720 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5137⟩,⟨⟨(R u96 Z1599 96),(R (R Z6763 u68 68) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7408,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3594,Z5396⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),Z5707,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u118 Z1953 118),(R Z6986 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2839,(R Z7520 u89 89),Z2839,Z2839⟩,Z3859⟩,⟨⟨(R u118 Z1140 118),(R Z6137 u71 71),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2144,(R Z7133 u71 71),Z2144,Z2144⟩,⟨Z3101,(R Z7644 u85 85),Z3101,Z3101⟩,Z4923⟩,⟨⟨(R u32 Z1418 32),(R Z6520 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2359 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,(R Z7775 u99 99),Z3357,Z3357⟩,Z5192⟩,⟨⟨(R u96 Z1648 96),(R (R Z6811 u68 68) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2603 113),(R Z7426 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3647,Z5484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22053 ok22053)
