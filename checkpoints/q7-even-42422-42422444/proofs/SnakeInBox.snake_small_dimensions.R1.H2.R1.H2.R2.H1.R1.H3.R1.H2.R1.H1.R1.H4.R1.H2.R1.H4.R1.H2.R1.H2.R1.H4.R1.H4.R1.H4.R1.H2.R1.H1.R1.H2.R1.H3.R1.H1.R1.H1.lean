import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38929 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1153061708849987774) (lf 909808495569223700) (lf 2113540)) (node (lf 129204361732267) (lf 8043708236831480463376) (lf 1062964968028782662) (lf 129204361732267)) (node (lf 1613893) (lf 88519813742600) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 765686708141637640) (lf 6241869853) (lf 6241869853))) (node (node (lf 1215997190170869775) (lf 3359007) (lf 8707628899397204787226) (lf 1215997190170869775)) (node (lf 3288703017) (lf 1134999473395925020) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 747686058896179222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 8707502790911056789516) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171548823) (lf 3490125) (lf 7231889380094826070054) (lf 118208171548823)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823237144659) (lf 1098971778372239402) (lf 185823237144659) (lf 185823237144659)) (node (lf 62129856946281) (lf 1098955282677825548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014032031895) (lf 3383707) (lf 9224434979833511772202) (lf 105014032031895)) (node (lf 138001260044443) (lf 7600977387255553949740) (lf 138001260044443) (lf 138001260044443)) (node (lf 999917878962176150) (lf 137449758998638) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955258445950812216) (lf 945833994456023054) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1368215) (lf 3318163) (lf 693636810684973078) (lf 1368215)) (node (lf 59926403915789) (lf 8043492068447412797464) (lf 137447141654598) (lf 59926403915789)) (node (lf 47834058006599) (lf 909815644810723340) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 882780300735184904) (lf 8523604059) (lf 8523604059))) (node (node (lf 9346855575561) (lf 3244331) (lf 84669375234074) (lf 9346855575561)) (node (lf 32439284441139) (lf 837769590141796380) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132676) (lf 909815645750247450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161865) (lf 675616916899020812) (lf 7584161865) (lf 7584161865))) (node (node (lf 84628054144109948558278664) (lf 3490139) (lf 945847186716409894) (lf 84628054144109948558278664)) (node (lf 8120639543) (lf 7896107270340352737310) (lf 8120639543) (lf 8120639543)) (node (lf 46734814781461) (lf 1062957275004371012) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 675618014128947214) (lf 16846315699) (lf 16846315699))) (node (node (lf 29140078370853) (lf 819734300642738192) (lf 9076707909254282559538) (lf 29140078370853)) (node (lf 8389107741) (lf 9298059832039456702516) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 9076428662987640897544) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140459) (lf 9002686729286012026900) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 11342585993) (lf 3244303) (lf 801723204023762966) (lf 11342585993)) (node (lf 130304812884133) (lf 7379517368183718068248) (lf 1126010965705211978) (lf 130304812884133)) (node (lf 114912455598217) (lf 801729253887852558) (lf 114912455598217) (lf 114912455598217)) (node (lf 14966972575) (lf 8707773004689676255240) (lf 14966972575) (lf 14966972575))) (node (node (lf 7674566190327676371080) (lf 3391797) (lf 9003074042152501477402) (lf 7674566190327676371080)) (node (lf 33538661834773) (lf 981896874993221660) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929432590) (lf 945846092506480676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 747674510937079820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 50029859676187) (lf 3285391) (lf 1107976775717945382) (lf 50029859676187)) (node (lf 16711622809) (lf 6641602578033813061672) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319253) (lf 7382548513) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205941) (lf 747675610851360782) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100617059377319) (lf 7895918111459421437968) (lf 107759119417412) (lf 100617059377319)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905947) (lf 666607516339306504) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084845) (lf 7748380189865518874644) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 42333143932933) (lf 3424537) (lf 1062931982680129558) (lf 42333143932933)) (node (lf 97318524510351) (lf 819741997224149020) (lf 1108015258624950376) (lf 97318524510351)) (node (lf 129207314784459) (lf 747686058761961492) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105567) (lf 1062924286232985608) (lf 2105567) (lf 2105567))) (node (node (lf 12080840853) (lf 3260741) (lf 9224254832549881741348) (lf 12080840853)) (node (lf 103915996881045) (lf 7600833264370896437278) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 91270270533670) (lf 5436416017) (lf 5436416017)) (node (lf 130307497500845) (lf 9002893890470824935436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 33537051025421) (lf 3506553) (lf 93465870909482) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 7600869300864496861228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641470487) (lf 115459526295634) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826975031351) (lf 9002893891570336563214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97318121824421) (lf 6715398548333900709904) (lf 1062957271581818948) (lf 97318121824421)) (node (lf 499761) (lf 666607520298729480) (lf 499761) (lf 499761)) (node (lf 122610245001371) (lf 9002686722688942260232) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513899808129212) (lf 9224173758960495902740) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 4630585349) (lf 1056881) (lf 9076743921558627172372) (lf 4630585349)) (node (lf 1053944579064430763) (lf 819738698689249304) (lf 1126015363751493702) (lf 1053944579064430763)) (node (lf 1459208065542299652) (lf 725157614727577612) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369933) (lf 8707628889501600137224) (lf 8389369933) (lf 8389369933))) (node (node (lf 10671497359) (lf 3490079) (lf 801725400765317146) (lf 10671497359)) (node (lf 7583703057) (lf 918828887084204060) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323595) (lf 88520753217558) (lf 130306155323595) (lf 130306155323595)) (node (lf 909417) (lf 6051198665889813790732) (lf 909417) (lf 909417))) (node (node (lf 14429708439) (lf 3195219) (lf 8707628905994274553894) (lf 14429708439)) (node (lf 135801968418967) (lf 8043600158137004769310) (lf 135801968418967) (lf 135801968418967)) (node (lf 133605361361107) (lf 97867339972658) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 9003074034455920082956) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 882803388197666866) (lf 8191210140627843104918)) (node (lf 9224227824150619963546) (lf 9298140892434703007788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108007568553951382) (lf 5534653800828964536328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812229816) (lf 1098956382189453326) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 22541129293829) (lf 3482023) (lf 7231862349700968775702) (lf 22541129293829)) (node (lf 97318390292645) (lf 7600815246673852039192) (lf 945866979402203210) (lf 97318390292645)) (node (lf 1468220762757857351) (lf 88520082128908) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 9076680864566774104072) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361882121) (lf 3391789) (lf 1107970178647900186) (lf 44531361882121)) (node (lf 168229171806259) (lf 900822184887795740) (lf 168229171806259) (lf 168229171806259)) (node (lf 8707854107422429315212) (lf 88521021653018) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129453998121) (lf 693631313126834188) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 101715094462613) (lf 3408225) (lf 1107976775717666854) (lf 101715094462613)) (node (lf 3825541145) (lf 8043699237328807100446) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 1126007669787672644) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 9002686725987477143566) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1315079681447600132) (lf 954842291477118992) (lf 9224317890641246437426) (lf 1315079681447600132)) (node (lf 12685058221) (lf 8043618185729653817398) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 6272532570977943535624) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 7231817312605183361044) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 92919001391241) (lf 3440913) (lf 9002893895968383074326) (lf 92919001391241)) (node (lf 8707709976289488486564) (lf 7896044216647034552344) (lf 115456103743570) (lf 8707709976289488486564)) (node (lf 114362699776136) (lf 945844441963970574) (lf 114362699776136) (lf 114362699776136)) (node (lf 778321) (lf 9224281838754483224584) (lf 778321) (lf 778321))) (node (node (lf 1220629) (lf 3359035) (lf 1107970178648227866) (lf 1220629)) (node (lf 64324987297813) (lf 1080983764853276700) (lf 64324987297813) (lf 64324987297813)) (node (lf 114363102478478) (lf 1098968479837356068) (lf 114363102478478) (lf 114363102478478)) (node (lf 132507057873101) (lf 765688907164893196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1270064574955225115) (lf 3482023) (lf 8707664936990316838954) (lf 1270064574955225115)) (node (lf 33539064422427) (lf 7600959370658021179432) (lf 33539064422427) (lf 33539064422427)) (node (lf 134705007206597) (lf 134148203790369) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 765690008958222350) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100067236446375) (lf 7600815242275805528080) (lf 1107993268392083524) (lf 100067236446375)) (node (lf 17114325179) (lf 8043744299713359953998) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 8707529810309797806088) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 7748398204264028389396) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9887797121271134789636) (lf 3162395) (lf 1062931982814380054) (lf 9887797121271134789636)) (node (lf 105015105904783) (lf 927828389891653660) (lf 137447141654632) (lf 105015105904783)) (node (lf 128656686547147) (lf 801729254290505748) (lf 128656686547147) (lf 128656686547147)) (node (lf 1810593) (lf 1098953083654619144) (lf 1810593) (lf 1810593))) (node (node (lf 116560313385109) (lf 3408201) (lf 90167336026148) (lf 116560313385109)) (node (lf 9002857885867424759972) (lf 6862972508620426952734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 801734202965245994) (lf 16174948559) (lf 16174948559)) (node (lf 8855504637150434525356) (lf 76972793839628) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85837127663781805736280076) (lf 3244411) (lf 7748542331546732412970) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 8855247897879028072492) (lf 103916399583387) (lf 103916399583387)) (node (lf 65427317907527) (lf 1108000967859552338) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672215) (lf 78072305467406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 101716168319113) (lf 7822203192758487072784) (lf 1126007667170328644) (lf 101716168319113)) (node (lf 96718788214909369626001440) (lf 747686057956655112) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 7453178234893030866952) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243663455) (lf 882786898207604756) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 2483200005) (lf 2105585) (lf 1107966880113295380) (lf 2483200005)) (node (lf 1417261) (lf 981868287690506264) (lf 135247849914438) (lf 1417261)) (node (lf 125907840344261) (lf 738678858970333196) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 9224137723566407106568) (lf 14832853197) (lf 14832853197))) (node (node (lf 113810124972175) (lf 3260709) (lf 9224173762259030786074) (lf 113810124972175)) (node (lf 16174686383) (lf 1135001672419213340) (lf 16174686383) (lf 16174686383)) (node (lf 112713566560397) (lf 1125988427595989014) (lf 112713566560397) (lf 112713566560397)) (node (lf 974959) (lf 666609715362562060) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 3342675) (lf 7231925408891845099558) (lf 1253401)) (node (lf 9076653869361651925142) (lf 7822257243650597011486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 133055538430163) (lf 1062947379399721010) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577896691) (lf 9224470992137856385036) (lf 16577896691) (lf 16577896691))) (node (node (lf 270367) (lf 6420151563962208682000) (lf 945853783786176562) (lf 270367)) (node (lf 4094124085) (lf 8855274920576303972398) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 7231754255613330292744) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 9003074035555431710734) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 22541666230281) (lf 3211529) (lf 7748380190965030502422) (lf 22541666230281)) (node (lf 95119232770189) (lf 7527046284777389129752) (lf 1062960569982451786) (lf 95119232770189)) (node (lf 40136939708425) (lf 1098966829160628236) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070935) (lf 74773770584072) (lf 14967070935) (lf 14967070935))) (node (node (lf 82209907429036952849072140) (lf 3408175) (lf 8707809043382299934746) (lf 82209907429036952849072140)) (node (lf 102266796671155) (lf 981886979388424220) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232104534087) (lf 1107974029354909722) (lf 52232104534087) (lf 52232104534087)) (node (lf 15906726059) (lf 7231862344203410636812) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007061) (lf 3514795) (lf 8707809049979369701414) (lf 119309428007061)) (node (lf 12416639145) (lf 9298086841542593069086) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400518164) (lf 111059332055110) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675407239156768820) (lf 6272631653468280750094) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 98967590600869) (lf 6346391609265000529936) (lf 1107983372787712050) (lf 98967590600869)) (node (lf 4228341807) (lf 8043681238323460374586) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 7748272096877392019464) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 9002704743684521541652) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 900812294652559497) (lf 3178773) (lf 82470351978518) (lf 900812294652559497)) (node (lf 25841409253391) (lf 8043699234030272217112) (lf 9003074072938827055186) (lf 25841409253391)) (node (lf 1663051) (lf 1098966829294845966) (lf 1663051) (lf 1663051)) (node (lf 1056861) (lf 9002956938666584981512) (lf 1056861) (lf 1056861))) (node (node (lf 29138736029701) (lf 3408193) (lf 747687702794911780) (lf 29138736029701)) (node (lf 103915996995749) (lf 6641584558137745408030) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 1157518573862993958) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 9076563773175485513740) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12483543195) (lf 3277173) (lf 882798992835510314) (lf 12483543195)) (node (lf 67624193450035) (lf 9298239969427482083368) (lf 67624193450035) (lf 67624193450035)) (node (lf 8117540287063797563540) (lf 137449758998598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9150688575524852891828) (lf 801718803695550478) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 57727112241161) (lf 6862963493724590800912) (lf 909834884250943556) (lf 57727112241161)) (node (lf 12819226783) (lf 88520619204628) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 5682272789415183171592) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 9002776801278559600660) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 112161729937549) (lf 3293467) (lf 1125982378402889750) (lf 112161729937549)) (node (lf 855780697969082510) (lf 1080950779503951900) (lf 1108015258624966764) (lf 855780697969082510)) (node (lf 44535388921925) (lf 909815645347594260) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445732885817342951584) (lf 9224470989938833129480) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 47832447000599) (lf 3162443) (lf 909817291662245924) (lf 47832447000599)) (node (lf 31339772796951) (lf 7822203200455068467230) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 93467145977898) (lf 14027432081) (lf 14027432081)) (node (lf 8523751535) (lf 1107962482066505740) (lf 8523751535) (lf 8523751535))) (node (node (lf 34636696870935) (lf 3375485) (lf 945849387618811946) (lf 34636696870935)) (node (lf 105015911276699) (lf 7527109346167288709164) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215052822) (lf 17247879272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 1107963581578133518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828759099802157192) (lf 7896026197850478526480) (lf 945866977925742662) (lf 828759099802157192)) (node (lf 1564833) (lf 882794046778015752) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 7231862342004387381256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711701987074490430) (lf 945837291111759892) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1237129) (lf 3227907) (lf 1098959680724385812) (lf 1237129)) (node (lf 24741897609229) (lf 7379409281792660979736) (lf 1108015258624950342) (lf 24741897609229)) (node (lf 116561924391109) (lf 801729253753634828) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980353229) (lf 801715507442368520) (lf 16980353229) (lf 16980353229))) (node (node (lf 13892968591) (lf 3424553) (lf 9076680874462378754074) (lf 13892968591)) (node (lf 11879653521) (lf 981880382318559260) (lf 11879653521) (lf 11879653521)) (node (lf 130306155323533) (lf 801729254693158938) (lf 130306155323533) (lf 130306155323533)) (node (lf 974887) (lf 666609718046916620) (lf 974887) (lf 974887))) (node (node (lf 31337759301641) (lf 3359063) (lf 7748515307749944885286) (lf 31337759301641)) (node (lf 1515577) (lf 9150422816960100646942) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 107762944622660) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846348531) (lf 666610814874189838) (lf 16846348531) (lf 16846348531))) (node (node (lf 1319071) (lf 7822104113566684741648) (lf 1098976173398474802) (lf 1319071)) (node (lf 4094074909) (lf 8855419035764380090414) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 630578721601978376) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936701104186) (lf 9224470993237368012814) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 9740205143287027277828) (lf 3195149) (lf 765694404723032086) (lf 9740205143287027277828)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 1126010965705162826) (lf 97318390243469)) (node (lf 57729259970569) (lf 725164211931660302) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967038159) (lf 1107960283043250184) (lf 14967038159) (lf 14967038159))) (node (node (lf 114908697059469) (lf 3227955) (lf 1098962979259219994) (lf 114908697059469)) (node (lf 133053390700723) (lf 1144016568389681180) (lf 133053390700723) (lf 133053390700723)) (node (lf 61028197556239) (lf 801730904430362660) (lf 61028197556239) (lf 61028197556239)) (node (lf 1126029664986939562) (lf 9002749775282748817420) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 9224317884044176670758) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 8855419026968287068190) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206611) (lf 8657895494) (lf 134705007206611) (lf 134705007206611)) (node (lf 134706483601589) (lf 8707601871202370748430) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125356406571173) (lf 7379409277394614468624) (lf 1107983372787761202) (lf 125356406571173)) (node (lf 4228309023) (lf 9150512904345811009594) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278171) (lf 9002650693891923230728) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034554964132026) (lf 738671707447132180) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 24740957921293) (lf 3211543) (lf 1107967979624644630) (lf 24740957921293)) (node (lf 61026049777679) (lf 756691601501437980) (lf 9224471030620763357266) (lf 61026049777679)) (node (lf 181425459003467) (lf 725164212334313492) (lf 181425459003467) (lf 181425459003467)) (node (lf 106390194915959185433296928) (lf 74774173515784) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 10182981046451145187332) (lf 3522881) (lf 765702103586127908) (lf 10182981046451145187332)) (node (lf 134702322573461) (lf 6420241643651337650206) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 909818394999078950) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091565) (lf 9224173754562449391628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119859250970779) (lf 3408249) (lf 909820588183830570) (lf 119859250970779)) (node (lf 67623924949035) (lf 6715425585324827770924) (lf 67623924949035) (lf 67623924949035)) (node (lf 48934106587207) (lf 111061479833674) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 9002812826777043746830) (lf 8523817079) (lf 8523817079))) (node (node (lf 57727112224777) (lf 7895981161854204739600) (lf 107759522349124) (lf 57727112224777)) (node (lf 516157) (lf 137449759055994) (lf 516157) (lf 516157)) (node (lf 138003542139035) (lf 675614715594063880) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527037) (lf 801722104512135188) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 25840603766799) (lf 3440925) (lf 7748371185964799000602) (lf 25840603766799)) (node (lf 3288719405) (lf 810740295393411100) (lf 1126034055449444462) (lf 3288719405)) (node (lf 59928551710733) (lf 88520619048980) (lf 59928551710733) (lf 59928551710733)) (node (lf 16242262244) (lf 7231763265011608305676) (lf 16242262244) (lf 16242262244))) (node (node (lf 1252047979033067543) (lf 3293515) (lf 1062939679261524004) (lf 1252047979033067543)) (node (lf 93694038668630720082395158) (lf 6715425577628246376478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855378520966094717072) (lf 1062942981353209898) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856700463) (lf 945832894944395276) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 52231030431771) (lf 3473789) (lf 1107978974741200938) (lf 52231030431771)) (node (lf 138001528610971) (lf 7896107278036934131756) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068499) (lf 129753177505900) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371592886) (lf 9002920913168100835342) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 163830319906859) (lf 7600959357463881646096) (lf 1098989367538040902) (lf 163830319906859)) (node (lf 1515697) (lf 909815644542287880) (lf 1515697) (lf 1515697)) (node (lf 1810525) (lf 6272640657369000624136) (lf 1810525) (lf 1810525)) (node (lf 1153061709118619870) (lf 1098959680724058132) (lf 1153061709118619870) (lf 1153061709118619870)))))) (node (node (node (node (node (lf 872488965) (lf 1056895) (lf 909808495971876884) (lf 872488965)) (node (lf 129205167038635) (lf 9371900831738748370960) (lf 115456103563334) (lf 129205167038635)) (node (lf 46734412161093) (lf 1098966828892192776) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 7453250292487068925960) (lf 6241820749) (lf 6241820749))) (node (node (lf 1216014782356914191) (lf 3408159) (lf 765696606430642202) (lf 1216014782356914191)) (node (lf 3288702993) (lf 810742494416699420) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 765700457405693974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 639588120282644492) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282175639) (lf 3539277) (lf 765703200816054310) (lf 12282175639)) (node (lf 105015642841255) (lf 7379517371482252951582) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505580115) (lf 1107978977626996778) (lf 185823505580115) (lf 185823505580115)) (node (lf 111225898279995991999184976) (lf 1107962482066784268) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 122606218076311) (lf 3408255) (lf 1098971775352291370) (lf 122606218076311)) (node (lf 7010609527555859234970) (lf 9371864818334892130348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002144061571222) (lf 1126035157578367094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 9002956941965119864846) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 91269532598408) (lf 3326211) (lf 693636812966674454) (lf 91269532598408)) (node (lf 59927477723149) (lf 6420223625954293252120) (lf 1108019656671526982) (lf 59927477723149)) (node (lf 5302198343) (lf 945844441829752844) (lf 5302198343) (lf 5302198343)) (node (lf 6376087583) (lf 8707745983091911983112) (lf 6376087583) (lf 6376087583))) (node (node (lf 26939175854093) (lf 3260715) (lf 1062934181703106586) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 918834384642424860) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8117504253868195217548) (lf 909811795781828634) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121032745) (lf 9002686724887965515788) (lf 8121032745) (lf 8121032745))) (node (node (lf 84628054252200188107210772) (lf 3539291) (lf 91266445000742) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 8043681222930297585694) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158293) (lf 1062957272856887364) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 7453160223793056235534) (lf 16309182643) (lf 16309182643))) (node (node (lf 29140078338053) (lf 837748699420655632) (lf 945853785262669874) (lf 29140078338053)) (node (lf 12685107381) (lf 9298113875234985246772) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 9224002615577585745928) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140443) (lf 9076473705580984451092) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 13490069641) (lf 3293455) (lf 801723204426416150) (lf 13490069641)) (node (lf 130303739076749) (lf 7527091320773662916632) (lf 9224471026222716846154) (lf 130303739076749)) (node (lf 119310502109321) (lf 882794047180668942) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114587295) (lf 909801898902110216) (lf 17114587295) (lf 17114587295))) (node (node (lf 7674638256168252850316) (lf 3424565) (lf 9076861018447473901594) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 981897974504865820) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300559) (lf 90170758856740) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868396) (lf 8707610877302113878028) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 50031738724379) (lf 3375473) (lf 1107976775717994534) (lf 50031738724379)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 10805428294) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 7231889366900686536718) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745435815) (lf 8043492064049366286352) (lf 1062957271447289924) (lf 11745435815)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084797) (lf 9002758786880050085908) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 42334217805837) (lf 3473689) (lf 82470754910230) (lf 42334217805837)) (node (lf 97318524477583) (lf 837756396002066460) (lf 1126029657402867816) (lf 97318524477583)) (node (lf 129207314800843) (lf 1157516373631746068) (lf 129207314800843) (lf 129207314800843)) (node (lf 1826977) (lf 9003074032256896827400) (lf 1826977) (lf 1826977))) (node (node (lf 14228324501) (lf 3293509) (lf 945846087204782116) (lf 14228324501)) (node (lf 134702859460773) (lf 7895981169550786134046) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 1098969579348983846) (lf 7583965201) (lf 7583965201)) (node (lf 139104127393965) (lf 9076680866765797359628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237069837) (lf 3539321) (lf 1098971775351963690) (lf 51129237069837)) (node (lf 103916399648939) (lf 7822230229749414133804) (lf 103916399648939) (lf 103916399648939)) (node (lf 65426781003847) (lf 1062964971585765458) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672243) (lf 9076680867865308987406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 101716168335525) (lf 7379481334988652527632) (lf 9003074065242245660740) (lf 101716168335525)) (node (lf 466993) (lf 725162012505718792) (lf 466993) (lf 466993)) (node (lf 138003676356763) (lf 6272586614173472079880) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872510601273245884) (lf 882786895523250196) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1409392645) (lf 2105599) (lf 1062930883168501780) (lf 1409392645)) (node (lf 128654538801323) (lf 837753097467166744) (lf 129749620686918) (lf 128654538801323)) (node (lf 1459212463588810756) (lf 725160913262510092) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6241755165) (lf 765686710825992200) (lf 6241755165) (lf 6241755165))) (node (node (lf 11745239183) (lf 3522847) (lf 7748434236359582302234) (lf 11745239183)) (node (lf 11879702701) (lf 927836086473162780) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 141297311350806) (lf 114912724082829) (lf 114912724082829)) (node (lf 974953) (lf 6272559594774731063308) (lf 974953) (lf 974953))) (node (node (lf 118209782210711) (lf 3227987) (lf 765703203500408870) (lf 118209782210711)) (node (lf 135802505322663) (lf 7379535385880762466334) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089990970954121427) (lf 909824992068845618) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140753663525040) (lf 1098955282677874700) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 8191210140627843104910) (lf 684626310076760080) (lf 882803390479368242) (lf 8191210140627843104910)) (node (lf 9224218816401005428890) (lf 9150666019036560490540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 5682227753418909384712) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 1107963581578412046) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 738672806958759958) (lf 40133315338245)) (node (lf 97318390292621) (lf 8855193843688383250456) (lf 8707809069770579001418) (lf 97318390292621)) (node (lf 1646665) (lf 76974471839756) (lf 1646665) (lf 1646665)) (node (lf 8523604047) (lf 9224254817156718952456) (lf 8523604047) (lf 8523604047))) (node (node (lf 44533509398537) (lf 3506477) (lf 1125984577425817626) (lf 44533509398537)) (node (lf 102816619602099) (lf 918836583665713180) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898083468) (lf 1062938033081122842) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500509225) (lf 693631315408535564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 119307280507029) (lf 3440993) (lf 1125991174495584294) (lf 119307280507029)) (node (lf 8120639529) (lf 7822347315643144585246) (lf 8120639529) (lf 8120639529)) (node (lf 64327135043605) (lf 1126007667640188996) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 693632412638461966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413531813) (lf 963849490866077712) (lf 1062947375842918450) (lf 99517413531813)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7231763262812585050120) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 693635711173345300) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 110511187435657) (lf 3457297) (lf 9224254824853300346902) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 8043618169236979400728) (lf 1098993765584797778) (lf 8707709976289488486540)) (node (lf 118760746287240) (lf 88520216346638) (lf 118760746287240) (lf 118760746287240)) (node (lf 1056863) (lf 945830695518486536) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496389) (lf 3522875) (lf 1125984577426145306) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 1117012562409111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999913480378728590) (lf 1125990077601628196) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873069) (lf 765688909446594572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1270064576834273307) (lf 3506545) (lf 882798990151155754) (lf 1270064576834273307)) (node (lf 67624059232283) (lf 9298059825442386935848) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510330671253) (lf 134151224066118) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 8707628892800135020558) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1384489) (lf 7895963147455695224848) (lf 1126007667170000964) (lf 1384489)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 666607519023661064) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 765693307493105684) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 112711552868493) (lf 3195163) (lf 9003074039953478221846) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 954849988058529820) (lf 1108019656671527016) (lf 7010555477762724118670)) (node (lf 128657491853515) (lf 882794047583322132) (lf 128657491853515) (lf 128657491853515)) (node (lf 1777873) (lf 1107960283043577864) (lf 1777873) (lf 1777873))) (node (node (lf 1237015) (lf 3424585) (lf 1098968476817080356) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7379481342685233922078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448465) (lf 882798996258062378) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007368015970476) (lf 1062926485121712140) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85837127663781805736230924) (lf 3277179) (lf 909820590197129258) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 9150395803058917769260) (lf 138001394393259) (lf 138001394393259)) (node (lf 65426780905495) (lf 1126015366369067090) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 1062927584633339918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6789194545579406164104) (lf 8043564121643404345360) (lf 9076897070334237114436) (lf 6789194545579406164104)) (node (lf 1564861) (lf 765700456466169864) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 7748326140072920563720) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634747966) (lf 9002893894868871446548) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 4630683653) (lf 3162371) (lf 1125981278891212820) (lf 4630683653)) (node (lf 26941055131685) (lf 6420178589958019465240) (lf 137447141605446) (lf 26941055131685)) (node (lf 125908377215173) (lf 1157515273583230988) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353243) (lf 7231925392399170682888) (lf 16980353243) (lf 16980353243))) (node (node (lf 113811198713999) (lf 3309861) (lf 882790194058133530) (lf 113811198713999)) (node (lf 11879686313) (lf 837765192095219740) (lf 11879686313) (lf 11879686313)) (node (lf 121509793849485) (lf 738678859909857306) (lf 121509793849485) (lf 121509793849485)) (node (lf 909383) (lf 7748299120674179547148) (lf 909383) (lf 909383))) (node (node (lf 13745439023113) (lf 3391829) (lf 801731997835083814) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7896044219945569435678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 133055538446547) (lf 97867340300338) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846332147) (lf 9224479999337111142412) (lf 16846332147) (lf 16846332147))) (node (node (lf 270365) (lf 6715299469142098378768) (lf 97863514767410) (lf 270365)) (node (lf 4094124077) (lf 7600959373956556062766) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 630578719320277000) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 1098956382189502478) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 40133852274697) (lf 3293449) (lf 747680008495218710) (lf 40133852274697)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 111058057232458) (lf 130303739125925)) (node (lf 57729259986953) (lf 1107974028415385612) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070927) (lf 1062924286098456584) (lf 14967070927) (lf 14967070927))) (node (node (lf 82209907429036952849072136) (lf 3457327) (lf 945840591525789722) (lf 82209907429036952849072136)) (node (lf 1089973376620331187) (lf 1080966172666970140) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197556295) (lf 1125988427864424474) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 738667309400621068) (lf 16846250187) (lf 16846250187))) (node (node (lf 6789122479188201341064) (lf 3539297) (lf 945847188595556390) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 9371873817837565493278) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530437) (lf 115459526115398) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675405039931916340) (lf 7231862345302922264590) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1026919682631073957) (lf 6641539514444890226704) (lf 9003074055346641010738) (lf 1026919682631073957)) (node (lf 4228341791) (lf 8043699252721969889338) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 639585920856735752) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134042) (lf 9076491719979493965844) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1155085) (lf 3277077) (lf 1062931982679851030) (lf 1155085)) (node (lf 61026049810471) (lf 8043744270026546003992) (lf 1098993765584846930) (lf 61026049810471)) (node (lf 50033081294923) (lf 1107974028549603342) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 9076743914961557405704) (lf 1056857) (lf 1056857))) (node (node (lf 46732801155093) (lf 3440961) (lf 747687705076613156) (lf 46732801155093)) (node (lf 103915996995733) (lf 6862945487022662680606) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465229) (lf 801732003941990438) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091621) (lf 9224137725765430362124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14631026843) (lf 3309941) (lf 9002893906963499352106) (lf 14631026843)) (node (lf 34638576050203) (lf 6641611587432091074604) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406036) (lf 945866983227408458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 7453286324582622838798) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 57727649128485) (lf 7379472327789397770256) (lf 945863681269973060) (lf 57727649128485)) (node (lf 17114325167) (lf 93469293944874) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 6051207670890045292552) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 9076563777573532024852) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13691617421) (lf 3326235) (lf 9224470997635414523926) (lf 13691617421)) (node (lf 855780697969049742) (lf 1116979577059786780) (lf 1126029657402884204) (lf 855780697969049742)) (node (lf 51132458688581) (lf 945844442366623764) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925349) (lf 9224479997138087886856) (lf 1925349) (lf 1925349))) (node (node (lf 47832447049751) (lf 3195211) (lf 9224281854147646013476) (lf 47832447049751)) (node (lf 34638307680279) (lf 8043564129339985739806) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948553) (lf 909820594022334506) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 1125976880844423180) (lf 7584210991) (lf 7584210991))) (node (node (lf 52228882915351) (lf 3391869) (lf 1062942977796407338) (lf 52228882915351)) (node (lf 138001528610995) (lf 8043618180232095678508) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415315) (lf 134151224066152) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822294) (lf 1125977980356050958) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1400875) (lf 7896044212248988041232) (lf 111057654333510) (lf 1400875)) (node (lf 1548473) (lf 74771488579592) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 738665110377365512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 81370840350740) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 1368201) (lf 3260675) (lf 1107966880113344532) (lf 1368201)) (node (lf 59926403964965) (lf 7526983234382605828120) (lf 1126029657402867782) (lf 59926403964965)) (node (lf 125358017413317) (lf 882794047046451212) (lf 125358017413317) (lf 125358017413317)) (node (lf 1826911) (lf 882780298453483528) (lf 1826911) (lf 1826911))) (node (node (lf 113811198828687) (lf 3457321) (lf 9224254827052323602458) (lf 113811198828687)) (node (lf 16174686377) (lf 837768490630152220) (lf 16174686377) (lf 16174686377)) (node (lf 121509793800333) (lf 882794047985975322) (lf 121509793800333) (lf 121509793800333)) (node (lf 581671) (lf 9076464693983683182604) (lf 581671) (lf 581671))) (node (node (lf 48929945346057) (lf 3424599) (lf 882796793812254758) (lf 48929945346057)) (node (lf 3825655861) (lf 9297996769550045495326) (lf 3825655861) (lf 3825655861)) (node (lf 51132995625029) (lf 909834887673495620) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 7453151216593801478158) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319065) (lf 7895891089861657165840) (lf 1125997771565350962) (lf 1319065)) (node (lf 8389107765) (lf 7896026217641687826484) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 8707493781512778776584) (lf 8120901705) (lf 8120901705)) (node (lf 1702428837122097210) (lf 675621312663830548) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 9740205152083120300036) (lf 3244301) (lf 765694407004733462) (lf 9740205152083120300036)) (node (lf 130304007577765) (lf 7896017195049270280216) (lf 1062960570116702282) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 738678859104550926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587351) (lf 1125974681821167624) (lf 17114587351) (lf 17114587351))) (node (node (lf 97316510998665) (lf 3277107) (lf 1107970178648178714) (lf 97316510998665)) (node (lf 1482805) (lf 918844280247222300) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 882795697723179044) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 6567788564747913576460) (lf 1941613) (lf 1941613))) (node (node (lf 7969822190145161560200) (lf 3244397) (lf 1062940778773151782) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 9150566932148176764958) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 17247830086) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 7231871352502177021966) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368103) (lf 7526983229984559317008) (lf 9224480020227832070194) (lf 1368103)) (node (lf 8523341879) (lf 8043735281518988918842) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 9224011622776840503304) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 738671709728833556) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 42333143965709) (lf 3277079) (lf 1125982378402562070) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 774706000279355420) (lf 9224480037820018114642) (lf 91277957943850287122169894)) (node (lf 181425459019851) (lf 693635715132768276) (lf 181425459019851) (lf 181425459019851)) (node (lf 1827037) (lf 1098953083654569992) (lf 1827037) (lf 1827037))) (node (node (lf 10182981059645284720644) (lf 3547567) (lf 801730898323456036) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 6641602572536254922782) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 945847192018108454) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 882782497476739084) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15944730714125) (lf 3424633) (lf 945849385739665450) (lf 15944730714125)) (node (lf 67623924949019) (lf 6862999537914772619308) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426915254355) (lf 1098989370558283850) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511255) (lf 882783596988366862) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 89464347826477860678582308) (lf 8043555114444149587984) (lf 1098986069003403332) (lf 89464347826477860678582308)) (node (lf 516153) (lf 725156514947497992) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 675614717875765256) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131228) (lf 8707664924895688933396) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 43432789811215) (lf 3473693) (lf 9224110711864247484442) (lf 43432789811215)) (node (lf 3288719401) (lf 837761893560287260) (lf 1126035154961088622) (lf 3288719401)) (node (lf 44535388872717) (lf 1098966829697499156) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 639588117598289932) (lf 16443613413) (lf 16443613413))) (node (node (lf 1252047979033116695) (lf 3342667) (lf 90167336304676) (lf 1252047979033116695)) (node (lf 93696104730989123407855638) (lf 6862999530218191224862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 93465870680097) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 9002956940865608237068) (lf 8523735087) (lf 8523735087))) (node (node (lf 86441664369572614550798358) (lf 3506557) (lf 1125993373519118378) (lf 86441664369572614550798358)) (node (lf 102816351084699) (lf 8043681230626878980140) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 1099008062255956076) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050111280234678) (lf 9076707889463073259534) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 163831125213227) (lf 7600977371862391160848) (lf 1107996566926999622) (lf 163831125213227)) (node (lf 1515681) (lf 945844441561317384) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 7231871349203642138632) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118619838) (lf 1107966880113016852) (lf 1153061709118619838) (lf 1153061709118619838)))))) (node (node (node (node (node (lf 1409359877) (lf 1056893) (lf 945837292990906388) (lf 1409359877)) (node (lf 129205167055019) (lf 711652306021744664) (lf 1098993765584617542) (lf 129205167055019)) (node (lf 46734412128261) (lf 1107974028146950152) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369941) (lf 7748398197666958622728) (lf 8389369941) (lf 8389369941))) (node (node (lf 1216014783430656015) (lf 3440927) (lf 9002776804577094483994) (lf 1216014783430656015)) (node (lf 3288670225) (lf 837764092583575580) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114897932) (lf 882794047717539862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15369543845) (lf 9002650696090946486284) (lf 15369543845) (lf 15369543845))) (node (node (lf 14429659287) (lf 3359055) (lf 7748398214159633039398) (lf 14429659287)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 185823505596499) (lf 1125993376136511530) (lf 185823505596499) (lf 185823505596499)) (node (lf 111225898279995991998988336) (lf 1125976880844701708) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7010483411371519295630) (lf 3473791) (lf 1107978974741250090) (lf 7010483411371519295630)) (node (lf 9224227824150620029098) (lf 8043708252224643252268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108004270019068054) (lf 5239505895649074839560) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955257345633878072) (lf 1062927584633618446) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8707556839604143472662) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 6641584554839210524696) (lf 1126034055449444422) (lf 90673421238059478307651596)) (node (lf 5839069255) (lf 1157540562351046668) (lf 5839069255) (lf 5839069255)) (node (lf 6376054863) (lf 882780301137838088) (lf 6376054863) (lf 6376054863))) (node (node (lf 44531361898509) (lf 3309867) (lf 84669777887258) (lf 44531361898509)) (node (lf 168228903354419) (lf 963870381587218460) (lf 168228903354419) (lf 168228903354419)) (node (lf 8707800064226900869260) (lf 945844442769276954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642313) (lf 6272586616372495335436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84628054252200188107210760) (lf 3318163) (lf 91266847653926) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 7600977379558972555294) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 107762944950340) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 675618016410648590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1315075283132653572) (lf 900799095143366672) (lf 945853785665323058) (lf 1315075283132653572)) (node (lf 12685107373) (lf 8043744285419708792884) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 5460875831733246869512) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140411) (lf 9224047658170929299476) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 11342651529) (lf 3375377) (lf 882787995034877974) (lf 11342651529)) (node (lf 130304812884109) (lf 7527109335172172431384) (lf 9224480033421971603530) (lf 130304812884109)) (node (lf 118761216090308) (lf 88520216068110) (lf 118761216090308) (lf 118761216090308)) (node (lf 778333) (lf 9002920909869565952008) (lf 778333) (lf 778333))) (node (node (lf 7674638256168252850312) (lf 3359031) (lf 9224434971037418749978) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 981901273039798300) (lf 64324987412517) (lf 64324987412517)) (node (lf 122059751022794) (lf 1062939682818326564) (lf 122059751022794) (lf 122059751022794)) (node (lf 1639371844329504812) (lf 6567806579146423091212) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 50031738740763) (lf 3441009) (lf 1125991174495911974) (lf 50031738740763)) (node (lf 33539064487963) (lf 7822230227550390878248) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311307415701) (lf 8657944646) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 765690006676520974) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282306727) (lf 6420223621556246741008) (lf 107759522070596) (lf 12282306727)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 7748299118475156291592) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 7231889370199221420052) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9887797112474236461060) (lf 3490073) (lf 1098960780235964438) (lf 9887797112474236461060)) (node (lf 105015105904807) (lf 900806791724777500) (lf 134148204118120) (lf 105015105904807)) (node (lf 1053962173398221003) (lf 765700457271476244) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1810649) (lf 9076861008551869251592) (lf 1810649) (lf 1810649))) (node (node (lf 116560313385109) (lf 3342661) (lf 90166933372964) (lf 116560313385109)) (node (lf 134702322458773) (lf 8043555122140730982430) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448525) (lf 1107976778603741222) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368016167116) (lf 909804095509413900) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85835946946058649289785356) (lf 3187075) (lf 1107978974740922410) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 7896017206044386557996) (lf 103916399648923) (lf 103916399648923)) (node (lf 47834326425623) (lf 115459526344786) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 909805195021041678) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 92919941079177) (lf 7527055287578597376016) (lf 1098986069003452484) (lf 92919941079177)) (node (lf 1056825) (lf 725164211529007112) (lf 1056825) (lf 1056825)) (node (lf 138003407855819) (lf 7231817306008113594376) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 882786897804951572) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 2483134469) (lf 2105597) (lf 81371243282452) (lf 2483134469)) (node (lf 128655344107691) (lf 918817891967795224) (lf 7382827078) (lf 128655344107691)) (node (lf 1459212463857246212) (lf 725162012774154252) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389369885) (lf 9002776794681489833992) (lf 8389369885) (lf 8389369885))) (node (node (lf 13892722831) (lf 3178789) (lf 8707664928194223816730) (lf 13892722831)) (node (lf 11879702697) (lf 954857684640038940) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849541) (lf 1062938032812687382) (lf 121509793849541) (lf 121509793849541)) (node (lf 860231) (lf 6567707499954620760076) (lf 860231) (lf 860231))) (node (node (lf 14429905047) (lf 3277139) (lf 9076563787469136674854) (lf 14429905047)) (node (lf 135801968320663) (lf 7527109338470707314718) (lf 135801968320663) (lf 135801968320663)) (node (lf 119861130461395) (lf 945853789087875122) (lf 119861130461395) (lf 119861130461395)) (node (lf 140753663295664) (lf 1107962482066833420) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 8191210140627843072142) (lf 5829855753602429288464) (lf 882803390882021426) (lf 8191210140627843072142)) (node (lf 9224227823600260169882) (lf 7600878309163263246382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973401685) (lf 6051162634893771505672) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180837560) (lf 1125977980356329486) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 738672809240461334) (lf 22541666164741)) (node (lf 130304007577771) (lf 6641602569237720039448) (lf 945866979804856394) (lf 130304007577771)) (node (lf 48933166964805) (lf 1062938032141598732) (lf 48933166964805) (lf 48933166964805)) (node (lf 6375989279) (lf 909801896486158344) (lf 6375989279) (lf 6375989279))) (node (node (lf 82208726765350394861289480) (lf 3522861) (lf 909811794506760218) (lf 82208726765350394861289480)) (node (lf 133602945179827) (lf 927843783054671900) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 88521021702170) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 8707556834106585333772) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094446217) (lf 3473761) (lf 909818391173873702) (lf 101715094446217)) (node (lf 8120639513) (lf 7896134291938117009438) (lf 8120639513) (lf 8120639513)) (node (lf 102762089264516544363790356) (lf 111055641034785) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 693632414920163342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692598437) (lf 981863889643995152) (lf 97863917699122) (lf 125905692598437)) (node (lf 16980091053) (lf 8043744286519220420662) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 639585918575034376) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 8707556838504631844884) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110512261177481) (lf 3490065) (lf 909809593067552790) (lf 110512261177481)) (node (lf 8707709976289488437388) (lf 7896107267041817853976) (lf 1126015363751673938) (lf 8707709976289488437388)) (node (lf 118761216090248) (lf 1062938032275816462) (lf 118761216090248) (lf 118761216090248)) (node (lf 761945) (lf 8707809033486695284744) (lf 761945) (lf 761945))) (node (node (lf 29139004497941) (lf 3350935) (lf 9224470999834437779482) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 1135026961187029020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122059751022734) (lf 1157562554194542628) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104127639757) (lf 765688909849247756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1270064576834289691) (lf 3539313) (lf 882798992432857130) (lf 1270064576834289691)) (node (lf 34638576115755) (lf 7896134297435675148328) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 134149076582470) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 765690009360875534) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 22542605918217) (lf 6420241635954756255760) (lf 7748542345840383574084) (lf 22542605918217)) (node (lf 12819292319) (lf 88520082333708) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 9002677715489687502856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 8707628896098669903892) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11543904397) (lf 3244315) (lf 1098960780236013590) (lf 11543904397)) (node (lf 855780697969082534) (lf 963857187447488540) (lf 1126035154961088616) (lf 855780697969082534)) (node (lf 128657491869899) (lf 88520618721300) (lf 128657491869899) (lf 128657491869899)) (node (lf 1777825) (lf 1125974681821495304) (lf 1777825) (lf 1777825))) (node (node (lf 30238650343447) (lf 3457353) (lf 1125990074983956516) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 93463186325537) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 76973196492812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3309947) (lf 909820590599782442) (lf 1302559)) (node (lf 138001394393243) (lf 9371756731943835041836) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215151174) (lf 129753177489512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775308983) (lf 78072708120590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 828759099802173604) (lf 7527091316375616405520) (lf 9224471022924181962820) (lf 828759099802173604)) (node (lf 1564857) (lf 765686712101060616) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 693629116385280008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 9076680871163843870740) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 1062930883302752276) (lf 4630814725)) (node (lf 26941055131661) (lf 6641539518842936737816) (lf 129749754937414) (lf 26941055131661)) (node (lf 125908377247941) (lf 747686058225090572) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 801715505160667144) (lf 14832804045) (lf 14832804045))) (node (node (lf 11745353871) (lf 3326245) (lf 882790196339834906) (lf 11745353871)) (node (lf 11879686289) (lf 918829986595848220) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871693) (lf 747686059164614682) (lf 130305886871693) (lf 130305886871693)) (node (lf 909351) (lf 666609717644263436) (lf 909351) (lf 909351))) (node (node (lf 31337759301653) (lf 3424597) (lf 801732000519438374) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8043618172535514284062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 1107983375673507890) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 6051198666989325418510) (lf 16443662547) (lf 16443662547))) (node (node (lf 270361) (lf 7526956208386795044880) (lf 1062947375842639922) (lf 270361)) (node (lf 4094124061) (lf 7822347324439237607470) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 7453115184498247565320) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 1107963581578461198) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926016521) (lf 3326217) (lf 9076545764274534137878) (lf 40134926016521)) (node (lf 103915460059277) (lf 7379481339386699038744) (lf 1098989367538286666) (lf 103915460059277)) (node (lf 44535120437257) (lf 1125988426924900364) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587355) (lf 74774173237256) (lf 17114587355) (lf 17114587355))) (node (node (lf 82209907429036952849055752) (lf 3162419) (lf 1062934181703385114) (lf 82209907429036952849055752)) (node (lf 133053122248883) (lf 1116994970222805020) (lf 133053122248883) (lf 133053122248883)) (node (lf 43435743043599) (lf 747687708901818404) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 738667311682322444) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 9002956955159259398182) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530389) (lf 6979895329) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407238955171892) (lf 738668408912248846) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 125355869667493) (lf 6715326490739862650896) (lf 9224434984231558283314) (lf 125355869667493)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 9150562459341049888920) (lf 8707502788712033533960) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501134010) (lf 9224065672569438814228) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 15944059559941) (lf 3293461) (lf 82470754631702) (lf 15944059559941)) (node (lf 34637770743823) (lf 9150548914451132366872) (lf 1108000964973805650) (lf 34637770743823)) (node (lf 1486237360290627659) (lf 1125988427059118094) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 729121) (lf 9224317867551502254088) (lf 729121) (lf 729121))) (node (node (lf 46732801187861) (lf 3473729) (lf 747687705479266340) (lf 46732801187861)) (node (lf 99517816152213) (lf 7895963155152276619294) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 882796797234806822) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823917) (lf 801717704183922700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119859250970779) (lf 3252619) (lf 9076680883258471776298) (lf 119859250970779)) (node (lf 67624193450011) (lf 7527055302971760164908) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834291348) (lf 111061479784522) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040562678857908) (lf 801718805977251854) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 31338833158153) (lf 7527046280379342618640) (lf 9076743947946906239044) (lf 31338833158153)) (node (lf 17114325151) (lf 10805583942) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439131) (lf 6272568599774962565128) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 801722102230433812) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 112161729937549) (lf 3375389) (lf 738675005982015514) (lf 112161729937549)) (node (lf 855780147877691534) (lf 1134993975837704220) (lf 9224471044914414518380) (lf 855780147877691534)) (node (lf 59928551710789) (lf 88520618999828) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990885) (lf 6051171644292049518604) (lf 1990885) (lf 1990885))) (node (node (lf 1252030385236410391) (lf 3244363) (lf 945846089083928612) (lf 1252030385236410391)) (node (lf 30239992635415) (lf 8855220868584682405918) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 945849391041364010) (lf 14027399313) (lf 14027399313)) (node (lf 69826572574799) (lf 909804097522712588) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 34636696870927) (lf 3416479) (lf 93465871188010) (lf 34636696870927)) (node (lf 105015911211163) (lf 8855274919476792344620) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 135250735710312) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371822262) (lf 909805197034340366) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32438747504683) (lf 8043618164838932889616) (lf 1062960569982206022) (lf 32438747504683)) (node (lf 1548465) (lf 88519813414920) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 7453223270889304653832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889919) (lf 1062930883168223252) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1237135) (lf 3285391) (lf 1125981278891261972) (lf 1237135)) (node (lf 33538124898317) (lf 7600770210677578252312) (lf 134148204118086) (lf 33538124898317)) (node (lf 125358554284229) (lf 882782501436162060) (lf 125358554284229) (lf 125358554284229)) (node (lf 6376087639) (lf 7453367386077380771848) (lf 6376087639) (lf 6376087639))) (node (node (lf 927837191354318991) (lf 3506473) (lf 909811792090808346) (lf 927837191354318991)) (node (lf 16174686353) (lf 981883680853491740) (lf 16174686353) (lf 16174686353)) (node (lf 130305886822541) (lf 88521021374490) (lf 130305886822541) (lf 130305886822541)) (node (lf 13208400242012188098598) (lf 9224038646573628030988) (lf 13208400242012188098598) (lf 13208400242012188098598))) (node (node (lf 48932092846101) (lf 3359067) (lf 9002893904764476096550) (lf 48932092846101)) (node (lf 3825655849) (lf 9371783745845017919518) (lf 3825655849) (lf 3825655849)) (node (lf 51132995624981) (lf 945863684692525124) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 666610817558544398) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319057) (lf 711647907975233552) (lf 7748542335944778924082) (lf 1319057)) (node (lf 4094009373) (lf 7822257255745224917044) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 630578722004631560) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936633724986) (lf 8707538824106122330132) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 9740205152083657170948) (lf 3162383) (lf 765694407407386646) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 8855247886883911794712) (lf 1098989367538335818) (lf 130304007577741)) (node (lf 99135754527527676485877768) (lf 747686058359308302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967038111) (lf 7748542312855034740744) (lf 14967038111) (lf 14967038111))) (node (node (lf 114908697043081) (lf 3309875) (lf 1125984577426096154) (lf 114908697043081)) (node (lf 31339638579237) (lf 981894675969933340) (lf 31339638579237) (lf 31339638579237)) (node (lf 61029271330831) (lf 90170758578212) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930637) (lf 7231871351402665394188) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269787) (lf 3309933) (lf 91266847932454) (lf 1269787)) (node (lf 12416524441) (lf 9298140884738121613342) (lf 12416524441) (lf 12416524441)) (node (lf 134704470319301) (lf 129749620408353) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 747675608167006222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691323431) (lf 7600770206279531741200) (lf 909834881834991684) (lf 3691323431)) (node (lf 4228243487) (lf 8043744288718243676218) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 6051198663690790535176) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372076526007534436538) (lf 8707601874500905631764) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 42334217707533) (lf 3375385) (lf 909809595483504662) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 783713199668314140) (lf 129749754937448) (lf 91277957943850287122137102)) (node (lf 120410416455883) (lf 738678859507204116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 1107960283043528712) (lf 1827033) (lf 1827033))) (node (node (lf 10182981059645553156100) (lf 3178821) (lf 882795691616272420) (lf 10182981059645553156100)) (node (lf 134702591025317) (lf 6862963501421172195358) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 91270270484518) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590605) (lf 882782499758440460) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537051025429) (lf 3449251) (lf 93465468256298) (lf 33537051025429)) (node (lf 67623924883483) (lf 7379508371979579588652) (lf 67623924883483) (lf 67623924883483)) (node (lf 48934106587159) (lf 1107996569813041226) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511223) (lf 882783599270068238) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 89464347826477860678582280) (lf 8855211853688846254096) (lf 1107993268392362052) (lf 89464347826477860678582280)) (node (lf 516145) (lf 725157614459142152) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 8707538817509052563464) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345131196) (lf 801722104914788372) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 43433863553039) (lf 3490077) (lf 765696603746287642) (lf 43433863553039)) (node (lf 3288719377) (lf 981877083783626780) (lf 3288719377) (lf 3288719377)) (node (lf 51132458639373) (lf 1107974028952256532) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676933) (lf 7748272099076415275020) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671562903) (lf 3391821) (lf 1098968476817358884) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 7896017198347805163550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 93469293789226) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826438094895) (lf 1062926485121990668) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572614550798350) (lf 3539325) (lf 1062942977930657834) (lf 86441664369572614550798350)) (node (lf 138001260109995) (lf 8855337969871575646252) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804116164759) (lf 1126029660020228204) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 945833994053369870) (lf 2039929) (lf 2039929))) (node (node (lf 163831125229611) (lf 7896125277042280857616) (lf 1126010965704917062) (lf 163831125229611)) (node (lf 1450145) (lf 88519813693448) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 747672309632122888) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 1125981278890934292) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 2483101701) (lf 1056889) (lf 9002956945263654748180) (lf 2483101701)) (node (lf 102266259734699) (lf 774702701744455704) (lf 1108000964973576262) (lf 102266259734699)) (node (lf 1459212463857270853) (lf 1125988426656464904) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 765686710423339016) (lf 6241820701) (lf 6241820701))) (node (node (lf 1216014783430770703) (lf 3473695) (lf 9076563780872066908186) (lf 1216014783430770703)) (node (lf 7583703081) (lf 900814488306286620) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082885) (lf 88520752939030) (lf 114912724082885) (lf 114912724082885)) (node (lf 1099008066820014244) (lf 9076437672385918910476) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12282224791) (lf 3162451) (lf 765703203097755686) (lf 12282224791)) (node (lf 135801968418983) (lf 7896026205547059920926) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410953392339) (lf 882803394304573490) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 1062926485256241164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8191075032088930599054) (lf 3506559) (lf 1125993373519167530) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 8855419034664868462636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108007568621101206) (lf 5460866824533992112136) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775554777) (lf 78072708399118) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 9002704744784033169430) (lf 13745036271621)) (node (lf 90673421238059478307602444) (lf 6715371531134182948888) (lf 1126035154961088582) (lf 90673421238059478307602444)) (node (lf 5839118407) (lf 76972793536524) (lf 5839118407) (lf 5839118407)) (node (lf 8523604055) (lf 9002893888271801679880) (lf 8523604055) (lf 8523604055))) (node (node (lf 26939175837705) (lf 3326251) (lf 1098962979258941466) (lf 26939175837705)) (node (lf 168229171789875) (lf 981884780365135900) (lf 168229171789875) (lf 168229171789875)) (node (lf 8707854109071898132620) (lf 1157540563290570778) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642281) (lf 6567734521552385032204) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84628054252200188107194376) (lf 3375457) (lf 1098969576328708134) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 7896125284738862252062) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 1098986072023400516) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 675618016813301774) (lf 2007157) (lf 2007157))) (node (node (lf 1315079681179164676) (lf 927820693310242832) (lf 9076743938051301589042) (lf 1315079681179164676)) (node (lf 16980091067) (lf 7896044233139708969014) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 6051171642093026263048) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163867) (lf 6567734525950431543316) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 13490135177) (lf 3408145) (lf 882787997719232534) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 7822257240352062128152) (lf 1062964968028962898) (lf 6936768500368374268044)) (node (lf 972891882211803272) (lf 909815644944941070) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 778329) (lf 9076707886164538376200) (lf 778329) (lf 778329))) (node (node (lf 7674638256168252833928) (lf 3522871) (lf 1098962979259269146) (lf 7674638256168252833928)) (node (lf 64324987412501) (lf 981902372551442460) (lf 64324987412501) (lf 64324987412501)) (node (lf 999913480378728590) (lf 90170758905892) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1639378441399271468) (lf 7231889365801174908940) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1270046982769180699) (lf 3457393) (lf 801734196858339370) (lf 1270046982769180699)) (node (lf 67624059232307) (lf 8043618178033072422952) (lf 67624059232307) (lf 67624059232307)) (node (lf 134704738771093) (lf 17247879238) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 7748398200965493506062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282355879) (lf 6715371526736136437776) (lf 1098986069003124804) (lf 12282355879)) (node (lf 12819325087) (lf 9298239987019668127816) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 666607518621007880) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 765693305211404308) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9887797121270329483268) (lf 3522841) (lf 1125982378402840598) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 918821190502694940) (lf 135247849963624) (lf 96218744414351)) (node (lf 119860593524939) (lf 1157518572655034388) (lf 119860593524939) (lf 119860593524939)) (node (lf 1810641) (lf 9224434961141814099976) (lf 1810641) (lf 1810641))) (node (node (lf 14228553877) (lf 3342663) (lf 1062939679261245476) (lf 14228553877)) (node (lf 6936804533563976614036) (lf 6715398556030482104350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448521) (lf 1125991177113255974) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368016167084) (lf 945832893065248780) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 1125993373518839850) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 8043591158634331406380) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426781003799) (lf 1098993768604794962) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 945833992576876558) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 97318121808009) (lf 7600842263873569800208) (lf 1107993268392411204) (lf 97318121808009)) (node (lf 1056817) (lf 738678858701897736) (lf 1056817) (lf 1056817)) (node (lf 120410684874907) (lf 693629114103578632) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 8707745989688981749780) (lf 69827243728991) (lf 69827243728991))))) (node (node (node (node (lf 4630618117) (lf 2105593) (lf 1098959680724336660) (lf 4630618117)) (node (lf 128655344124075) (lf 963853888912588824) (lf 134148204068934) (lf 128655344124075)) (node (lf 117111747322053) (lf 725164211797442572) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 9076563770976462258184) (lf 14832853205) (lf 14832853205))) (node (node (lf 96217938927759) (lf 3227941) (lf 9002812833374113513498) (lf 96217938927759)) (node (lf 11879702673) (lf 981879282806915100) (lf 11879702673) (lf 11879702673)) (node (lf 130305886871749) (lf 88520753266710) (lf 130305886871749) (lf 130305886871749)) (node (lf 860199) (lf 7231790286609372577804) (lf 860199) (lf 860199))) (node (node (lf 963870386419859607) (lf 3293523) (lf 9224137740059081523238) (lf 963870386419859607)) (node (lf 7010591510958326464662) (lf 7600896314765679738910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 133055269994707) (lf 97867340251186) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153054011597390000) (lf 1125976880844750860) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1318945) (lf 6346364587667236257808) (lf 909824986230341682) (lf 1318945)) (node (lf 1548349) (lf 8043618181331607306286) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 6272523563778688778248) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 1062927584767868942) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852209157) (lf 3178761) (lf 747680006213517334) (lf 40133852209157)) (node (lf 103915460059301) (lf 6862963498122637312024) (lf 9076743951245441122378) (lf 103915460059301)) (node (lf 57729259987013) (lf 88520082178060) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523603999) (lf 945830694041993224) (lf 8523603999) (lf 8523603999))) (node (node (lf 82209907356971112272592904) (lf 3359023) (lf 945840591123136538) (lf 82209907356971112272592904)) (node (lf 133603213615283) (lf 954865381221548060) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523139599) (lf 1098966830100152346) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726091) (lf 9224065668171392303116) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280490633) (lf 3490145) (lf 909818391576526886) (lf 119307280490633)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 111061479538758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 693632415322816526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 6198817656675055681552) (lf 1098976173398753330) (lf 125906229502117)) (node (lf 4228341815) (lf 9150548930943806783542) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 7453124191697502322696) (lf 16711885001) (lf 16711885001)) (node (lf 138005018534075) (lf 693635713857699860) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 110512261243017) (lf 3522833) (lf 945838390623387670) (lf 110512261243017)) (node (lf 1433647) (lf 7600977376260437671960) (lf 1062964968163213394) (lf 1433647)) (node (lf 972891882211803272) (lf 88520216395790) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761937) (lf 945830695921139720) (lf 761937) (lf 761937))) (node (node (lf 46731190542357) (lf 3375425) (lf 9224480007033692536858) (lf 46731190542357)) (node (lf 101716973740197) (lf 1144034160575987740) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059683872910) (lf 765703206922960934) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104127639725) (lf 9002776796880513089548) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120409073901723) (lf 3178869) (lf 8707746001783609655338) (lf 120409073901723)) (node (lf 34638576115739) (lf 9150666016837537234984) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002018649834406084) (lf 135250735710278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 9002776797980024717326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 57727112241189) (lf 6641602564839673528336) (lf 909834883848290372) (lf 57727112241189)) (node (lf 17114325175) (lf 88520216551438) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 9076464691784659927048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 765693307895758868) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13691388045) (lf 3277083) (lf 1107967979624972310) (lf 13691388045)) (node (lf 792729753094504590) (lf 981871586225405980) (lf 1099008059236008044) (lf 792729753094504590)) (node (lf 1679437) (lf 81372518072340) (lf 1679437) (lf 1679437)) (node (lf 1712289) (lf 9076897037348888281096) (lf 1712289) (lf 1712289))) (node (node (lf 47830836387863) (lf 3539273) (lf 7748542328248197529636) (lf 47830836387863)) (node (lf 1499191) (lf 7600842271570151194654) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 93469293461546) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007367613317292) (lf 1098955282677547020) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 17044242358287) (lf 3342715) (lf 945849387216158762) (lf 17044242358287)) (node (lf 105015911276715) (lf 7379535393577343860780) (lf 105015911276715) (lf 105015911276715)) (node (lf 103366625961301253300994070) (lf 10805428328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 1098956382189174798) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828759099802173576) (lf 7822239221555506102288) (lf 9224480030123436720196) (lf 828759099802173576)) (node (lf 1564849) (lf 801729253485199368) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 8707556831907562078216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186097745982) (lf 909808493555925012) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1171593) (lf 3195139) (lf 9003074038853966594068) (lf 1171593)) (node (lf 33538124898341) (lf 6862900447727854010392) (lf 1099008059235991622) (lf 33538124898341)) (node (lf 1026937276964864197) (lf 765700456734605324) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353237) (lf 7453286321284087955464) (lf 16980353237) (lf 16980353237))) (node (node (lf 13892837519) (lf 3211559) (lf 882790196742488090) (lf 13892837519)) (node (lf 16174686381) (lf 927837185984806940) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 765700457674129434) (lf 114912724033677) (lf 114912724033677)) (node (lf 974919) (lf 8707529812508821061644) (lf 974919) (lf 974919))) (node (node (lf 48929945346069) (lf 3539285) (lf 882796791127900198) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 8855274911780210950174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972369477) (lf 1125997774183022642) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 6567707501054132387854) (lf 16443662515) (lf 16443662515))) (node (node (lf 270353) (lf 7600743184681767469072) (lf 97863917420594) (lf 270353)) (node (lf 8389107771) (lf 8043708253324154880046) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 7748263089678137262088) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 1125977980356378638) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 7231889371298733047830) (lf 40134926082057)) (node (lf 130303739125901) (lf 7600842268271616311320) (lf 1107996566927245386) (lf 130303739125901)) (node (lf 48933166948361) (lf 725160913396727822) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070879) (lf 1098953083654291464) (lf 14967070879) (lf 14967070879))) (node (node (lf 97316511015053) (lf 3195187) (lf 84669778165786) (lf 97316511015053)) (node (lf 133053390684339) (lf 1135009369000722460) (lf 133053390684339) (lf 133053390684339)) (node (lf 52232104534031) (lf 765702107411333156) (lf 52232104534031) (lf 52232104534031)) (node (lf 15772246187) (lf 8707601870102859120652) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969822190145161576596) (lf 3457383) (lf 9076743931454231822374) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 10805379142) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 738668411193950222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125356406538405) (lf 6862900443329807499280) (lf 1098976173398802482) (lf 125356406538405)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 639585921259388936) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 7231862348601457147924) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 42332338626565) (lf 3326229) (lf 1098960780235685910) (lf 42332338626565)) (node (lf 61026049810447) (lf 9298275989428408090648) (lf 1126015363751723090) (lf 61026049810447)) (node (lf 181424653697099) (lf 725162013311025172) (lf 181424653697099) (lf 181424653697099)) (node (lf 1056849) (lf 1062924286098735112) (lf 1056849) (lf 1056849))) (node (node (lf 10182836931263069331460) (lf 3506497) (lf 765702101304426532) (lf 10182836931263069331460)) (node (lf 134702322573477) (lf 8043537107742221467678) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 91270270205990) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091597) (lf 801717706465624076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14631256219) (lf 3375481) (lf 9224254835848416624682) (lf 14631256219)) (node (lf 32439015923739) (lf 7600842279266732589100) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 1062960573539254346) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 801718806379905038) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999397) (lf 7600833256674315042832) (lf 1062957271447568452) (lf 57728185999397)) (node (lf 9371806279240076607646) (lf 111061479989322) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733373595) (lf 7231799291609604079624) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 7453286327881157722132) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1171471) (lf 3391773) (lf 7453223280784909303834) (lf 1171471)) (node (lf 1450033) (lf 1144001175226662940) (lf 1108019656671527022) (lf 1450033)) (node (lf 42336231399437) (lf 1062938032678469652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 6272532573176966791180) (lf 1990891) (lf 1990891))) (node (node (lf 1252047977422454807) (lf 3260747) (lf 9224317882944665042980) (lf 1252047977422454807)) (node (lf 65424633258007) (lf 9371729702649489375262) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948497) (lf 93469293740074) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574767) (lf 945832894541742092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52228882915343) (lf 3441021) (lf 1098971775352242218) (lf 52228882915343)) (node (lf 138001528610987) (lf 7527172396562072010796) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804250415255) (lf 137449758998632) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028513516011702) (lf 909805197436993550) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1342104577880981547) (lf 7527172381168909221904) (lf 111058056986694) (lf 1342104577880981547)) (node (lf 1548449) (lf 74775448305672) (lf 1548449) (lf 1548449)) (node (lf 9224371956382669815962) (lf 738665112659066888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310257855) (lf 81371243003924) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1368207) (lf 3293443) (lf 9224470996535902896148) (lf 1368207)) (node (lf 59926403964941) (lf 7895918115857467949080) (lf 135247849963590) (lf 59926403964941)) (node (lf 125358554316997) (lf 88520081850380) (lf 125358554316997) (lf 125358554316997)) (node (lf 6376087631) (lf 7748515291257270468616) (lf 6376087631) (lf 6376087631))) (node (node (lf 1187857) (lf 3162411) (lf 945840589646643226) (lf 1187857)) (node (lf 1466419) (lf 1135006070465789980) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 84671052955674) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121098345) (lf 675616914617319436) (lf 8121098345) (lf 8121098345))) (node (node (lf 84626873552489231146975240) (lf 3391835) (lf 909818389160575014) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 7600959365160463040542) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 107762944901188) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 9002677718788222386190) (lf 16846315731) (lf 16846315731))) (node (node (lf 1351717) (lf 783705503086903312) (lf 909824988646293554) (lf 1351717)) (node (lf 8389107757) (lf 8043618184630142189620) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 9002641686692668473352) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140467) (lf 675621315348185108) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 10268844169) (lf 3211535) (lf 801723201742061590) (lf 10268844169)) (node (lf 103915460010125) (lf 9297969744653746339864) (lf 1107996566927294538) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 765700456868823054) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587343) (lf 909801898499457032) (lf 17114587343) (lf 17114587343))) (node (node (lf 6493974569610265067656) (lf 3326259) (lf 1062934181837635610) (lf 6493974569610265067656)) (node (lf 31339638579221) (lf 927853678659469340) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 909817295487451172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 747674508655378444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 32437673631771) (lf 3342701) (lf 1098969576328986662) (lf 32437673631771)) (node (lf 16711622825) (lf 9371927861033094037534) (lf 16711622825) (lf 16711622825)) (node (lf 117112149942421) (lf 129753177489478) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028021) (lf 7748380186566983991310) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1324087980348211239) (lf 7822131135164449013776) (lf 945863679390826564) (lf 1324087980348211239)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905995) (lf 7231790284410349322248) (lf 52232909905995) (lf 52232909905995)) (node (lf 2072701) (lf 7231871355800711905300) (lf 2072701) (lf 2072701)))) (node (node (node (lf 24740957888517) (lf 3408153) (lf 945838392502534166) (lf 24740957888517)) (node (lf 97318524510375) (lf 810734797835190300) (lf 1099008059235991656) (lf 97318524510375)) (node (lf 129206509478091) (lf 1157515274120101908) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827025) (lf 1125974681821446152) (lf 1827025) (lf 1827025))) (node (node (lf 117110136316053) (lf 3227973) (lf 882795693897973796) (lf 117110136316053)) (node (lf 134702591025301) (lf 7527046288075924013086) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965257) (lf 1062940782329954342) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 8707745985290935238668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129237069845) (lf 3473785) (lf 1062942977796128810) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 7527082324569524437036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65426915254295) (lf 1126010968322555978) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147447) (lf 882783599672721422) (lf 8121147447) (lf 8121147447))) (node (node (lf 89464347826477860678565896) (lf 9150359758868735950864) (lf 1126007667170279492) (lf 89464347826477860678565896)) (node (lf 499769) (lf 725160912994074632) (lf 499769) (lf 499769)) (node (lf 138003676356811) (lf 675614718278418440) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 9076599806370551054356) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 43433863667727) (lf 3522845) (lf 7748398207562563272730) (lf 43433863667727)) (node (lf 7583703087) (lf 1080956277062172700) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 1125988427461771284) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 639588119879991308) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985504407) (lf 3457357) (lf 6567806593440074252326) (lf 100615985504407)) (node (lf 101717107957927) (lf 8043591150937750011934) (lf 101717107957927) (lf 101717107957927)) (node (lf 1522266157846528083) (lf 93467146305578) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974385) (lf 76973196771340) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550765582) (lf 3359103) (lf 9003074050948594499626) (lf 86441664369572614550765582)) (node (lf 138001260109979) (lf 9150485875051465343020) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108007568621101266) (lf 134151224066158) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955258445950943320) (lf 8707809036785230168078) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102816082665643) (lf 7822347307946563190800) (lf 115455700910150) (lf 102816082665643)) (node (lf 9445588753034933305504) (lf 1062938031873163272) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 7231889363602151653384) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118423230) (lf 7748542319452104507412) (lf 1153061709118423230) (lf 1153061709118423230)))))))
set_option maxRecDepth 524288 in
private def p38929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99e133820e83bf0cac0ef53e3892201ba427c59f09c60a240cb86a5006602d421f884f27c3236c47753df819e181c9d5484d926221329eec28909c602c2971c5fd25c54f6e2838152a7b3179c23553d38a9a1072963c683258d4ede30693b70f9e2f164bd887d926221f2567c7110cf123464b988d095731a0433c4a77978a2b3c55c814514ed2f169e98b1d02822f129ebc6830cf60932445c40f095520b6416888aa7ab1a9c19592d9a5b21c229e9c143027e2cfa9e8c35d03f54f360c993cca79f165c0c9832d019e4f36093887702cd4e4e1d0860d0f964e4c3c053cb8d0a107a9e4c68508394f1e0ca860d019a4eda44dc94911354eae0ca93aaa78b0fa409288d310c3257443053c391a60fa29e0c195024e02d4463c86112ba212217ec96305fa20b446348c5930223129dfc1930282188c9a5d34b02d14ef64b08865926221929ddc27f0e114ee600f826ca76f0e840b553958e564e529dac881124d4ece32c884b90c2257449548299052212a9d8c71b0a2122064c08880a75f011c07e92fca75b19f420f53ab824e21dc0b552a38a024a8c152538ba716102a9d4c683036d4e9e172868301c201140db53998a9a4e629d2d3a108114e8e20693a1a716069a9cfc82d109d4e760f8801b03d94c9e0c99326928f10249c581a490ef21dc4ba885e8ddf20a44a346eb8dde19cc37548ed92be1d564a488ec8e9f1d5433a874ea73703242aa53998d02107a9cbc28909c61c229cac39b0f9d4e4e4ac897392ea25ca9c8c52f122625629c7c015081a23949c6c89503514e2e44988e3924a238a9c4c7230cf14e1e38a8678a70b20b4433538387120ae29c0c72305714dfe390837f05714df6282890d800224344a0881aa6f70dfc0a85379800200f4409882f92ca20ba9bbc5c50a050ede405863f0ce10c6e1db831b07d14dd6300861d26e12a4614981ab03d50e7e1cf839707262a421cfca85073e2ada9b9c3e90f06209c4695371a69605aa9b7c71d057124be32c892f0a614db637a936b8cb24b7c4bf8926a6d3070413953678a9a03924adc3cb12b52c7e58f85eea6cb1a140db53638e420ad2509c07d00f6284a9b0c28b04954d5e273863326ba4d5c338845d0b52107a99bc811266d1986330866307fd4d7e207861509451c3e408870ea6bb183c308841e98bf317c62e83fe946f287403c8a36a6b723441f45359847e06e29abc4e7098d2e4e22e84c6963f1434287871f0be52bae58f807d00f62baa58fcb1f00f22e4a99ed33d07d14d5635c8678a6a70c3c18a871d056d256e4ad82b70e3a071418a53518e321dca9a7c35905514d362c8934aa54320b4499495b83820c3a42cd2a110b1209e413895aa697196443b897512514c4e9898164915325d445453498c7e1332497c929122725d4489482b905624bc32c53478b9620729a2c4e708994d061cf9340a68706ac0f853418c121b041138485115624064988900a67f0fa496f933d919e25fe4c0897e90d721ac87bc96710b143ce87b85c721e523064ba88c0a677140c99cc14d121621b64aa886ca66f13cc38753358d5a1bb2999c54d05d10dce1b9830326631c8415c532f8d5a1ba2996c6850371304e6098c1107fd4cae27685a9262d4ca6207854e999b332c66683fea64f05ac992c2cd10f2230e4ae88c2a6471c6433c53218e264bca98fc1ab263b0ea417453038d5a4c0a98dc3a905260ffa98cc67f0d0a1282099c19b026506160cc8184a62f103c22753159f961a347e3531390fa0fa441588d698c7318463183fea62318643f14cd1999e33441ff530f87860e0a986c2db03c606da984c0e12612039a985c94111454c262d692fca60f0b540704c6798ca319c1ff530588ae4a2e94581faa60719f433c53018e4219e297fc19b0b6204e297ec19b02714bee1e28388a5f306641e38184907f20fc4b388f2a5ef116497ac8f512154bce35a8678a5e31adc33c52ef87424b72976c95510814bae12792e4a5d31c743428678a5cf1adc23652e58d6a4b92464c98111914b961be820ea5c7114c24052e188de11623f8c8030c561fc296fc8030fe14b76402860d07d205ac46892db92ea21da96cc3e9128e252446a52d78a7e144296ac71b0a2520760a6886f103a23dc22d52d3921625a64aa8968a5a308c403652cf8d0619e2966c71d0cf14b2e38e82b49233260448c52c98e3a1dda487c943120b260448248218a06243c39a882112a524e64b28938902b227c40a89390d8d4b1e17281b890b7250442d52c5a526116a40cc81900014b0e12881fc914f4a444364825904a229a960c8a5103f0004410881ea57f116c95ed28b03f94aee0b7814d010e21ac95cc967107d4ade38f867891eb255447a52b5802a06a244ac82511294ace248841ea563223444f52af91ba241a940c001250206a2434c15b0016052c06e886910a3259442852ad82b6052a955c2a72546140a954c925121d4a9e4a0890ca54b141415492a3921e249445e52a192ce22da94fc15b0016037294ec8b5111b2594446529b858a0a9a41bc965106d4a6629f80e6a52f250445d529588b24a4e00088f52523255440c528f802a0692946d28708114a2e45288f9924a23e2944c47508b14a1e47888dd92ca2372942c1a725070004940c88d12ca204a93fc011044211e40ad806891432554450489792ce225a93ec25303f9) (ReplayFast.packedGroup 6 0x14ec28854838d0214f420f54818d02106aa3fc53d0a1d51f638f8512816f02dc036547ba8aa1022a3cc005103551de277870ea8eb10ac20b547388b64bd428154218d225082a38c015000e006c70d541d8b8e5072421c843114951be17b9456a8db2434280546b80424152a34c5150a05101e2158406a8c31a64a305467904a07e23dcc32d11b11ede3dc86770f6d508e0e69422a8cb095c0fc54618d2e5182a31c007103d51863489124a8bf43dc07d545d91120fa2a2dc5b708b551662378515083d4a1e94384569bf700540038dfaa8af0b14152545591ba0002a29c2ef057151462db8458a89f086c0d4544d84a207e26b8c3431ae1512e95488f90b8e1164281944988de14549e554478872379a0f2c1e5036151160898005288703e442d881aa8830bdca1fc81f117a0a92a1bc00510450db61b69436a87b0b740f193a8a8770b1c152543989e20312a1bc37907fd50d62d980e4a8670b840dc54318f3e19e2a17c34303f550b649688b4a857126c20f5429879a0632a13c0a100cd40a610d94249ba7374c0049028a79f11d429093cea84b0764a11c0070349508634b941f8d164832a0ec45b25ea4c6aa0dc5c725ee4c6aa0cc81900022284446931383f606a41a19312a80b4aa44495401875a1f8a9ffc24f03f14ff60508003103220ec03353f9a53a06a255cc71315714fd61619280a7e70d5c9f8c2a703f64f8615d821103714f7e1d2824aa7ab20ac4c348b384ba22cc40953cf802610329dfc21f08f21b1a9ddc72106fe0ada9dbc501272b4abc20652cf8e264b3a42cc2a510b203e29c9c47908ad4dd60b68158a6e322fc47d532786860ae298dc5c70a094c4e15d82b6a5df1bbc49448678b3a219a143c28727a94b760c99370946f064c9894a1383264dd24c0c4e1280925d6402939290970654425496783264eda4b2c399264d257630093be92b70cc44ad495583264b724a8c59927bd253e30393ce9293284c51b494183264bba49dc59927c1011619e8044926f06549f844858c061212498c80527e924964039394924320249dd48db866e4c6a3c2c8070f091e0e40387828eff201c3bf4169832605a20b3c19302cd05960c9816482d7064c0b547ed90061fb23f7c8030fdd1fae40187ea815b065c05640af832e02ba3c0c8070f011f2640287c8816b065c05a40b1832e02c2381c8090e051c264048708824f06540934121832a0482091c1950245047e0ca811e824b065409247cb900a1f2a3e7c8050f9d1f1e40287c68f9b20143e6470590121c12465c8db119522b646d88ac90ff236c43f48cd92622482444c9311111208e4668822917f233445f4873919a21ca42bc8cd10ad20d6466883490e324944384855924a2152419c925106524ae4a4892a91ff252447f48b3929222ca48dc95d123524564ae891491d72574475491f92ea247a47ec97511f91a764c0869c923b260448e493592822542437c94110dd214e4a088529267255449d483b92aa20ea418c967106124b64b2894e8d3b24d434e492b926e1a7232cc9330cb124a64968658924f24ac32c48d79252196246ac9270cb10fa646b83e8902723541f4400190260002411c8230001205e40b800082f706440bd417d832205f2059c197016505fe0c8817e972718f4a00480b8c662e4a09cc80b0271203640693fc8897067422553e5833a4ffa9eec19b27c94e5e1d293f8a6bf065c9ee531f8c024fca988c809272d2a4619b8a90a61713b49af4811901a4c42407c337263d031e0ce80c68183067406040bf833a02fa062c19d0189030e0ce80c2831b06640c6418983320622386c8110e191c2e408870a8277066c09d4135833604d209bc19b026d1f8e40687e28f1b203c3c64801901620023c5c80f0f151e264078788830f06640c3418b8332062a3ffc80b0ffd1ff640587fc8ff7202c3fd47f990161fe23f0c80d0fc11f7e40687de8fbb20343ee47db901a1f6a469c1dd07d2234c44cc95d11314a8615484c903f535c63df87ba91b30fa432c92a111b1233e46783e891770fa446d88d8899f0aa40fe84c9a61622ea13ac4cf0cbe1322137c26f07de09d2457c981115d351e248824c9a7735c46a386891a7535c6349868d1ae12ed63588237041927ce5898bb500f627ca40dc81b0001505e0508084a82b16dc2354843924a210aa09c5e708d925ae4a0896aa8231f943ce540f8b96116a969c79d25a61412a06c14116e5502e5b89409950a016c4e84b8996e61e4c5c454078016019a4f2c9e513f601fc4dd49eba80e270c03f89eaa80f01ec03e8af2a5232bac4fc484182de021c000929110814f860c980cf0652049a433c127087a4f84433540580660a0c02c93c08e6f1cdc3a2867888970a5406141398c6a2002022c04502711126224866b08952e4e2728b92a80713b430886708e0f20243835401833604040c653ff89ea030a9fec7490c2e1f7a9fdc80d06761cfc3c453f983fe4d829fbc71d0a254fd61d087cca7d719f420d53b58cb6197c25348d18b4618e42738670890b100c26d8484863719649da817e84f30e6c40282790d820c6c46893eaa7e7064c1ca814302cd4fc62c980ef02454fbe0cb805b0c1605aa9f6c193073a01640b553eb900a181439787cea7d30b141648fd4914f00044538146a7cf1c542a0851090970cb42cf86591096048a9f2c5a7026d)) (q (ReplayFast.packedGroup 6 0x586642b88e4ac2f1454071561589d6584e31984ccac23044c06b560f892a090c038560d84620832b05c7dd0fc6196c30988010f793d4e7a9960b097212ec8c7560ba33e12d48cb560987aa190c0c556078c261f82b02c1e3067206c27abc20d041e08bc114826507193d4e7ab8f5109663d4ab00c2312c01580e3418aceac03082c106955d2ba557fe1478093018557f63208152abf710bc20455f9846208cc25555f78d6e57d61e983c9041d57ce2d785ab279157c635b83cb0786083aaf7c3d32b7957b63db87bd0e261f8aaebc6850d6e57440dc81b5041a0e8caeb55eb874e0832af4c6b72bc7578c23455e78c620ffc2d185a1279157964688639279216841ff55e38d0a4f2c235841b0b5218cc30784e707fd56c631895b0abc311dc20455df846619fc37655d384625424ae595d3037151ce2e29472abbb53943e555d5841a082c0da81b92ba20e8caea55db8e221e2aae9c3a32ba557661c08156abaf1adcad0820b2bab0f14ae9c28d071957460dc83370369573e0f481b6ab9b10e420455cb8462542419b81b8ab9316842c3487390e623eaae3c0a100755716279870ca317464c218918aab8718541ff44a9836a0ea40db44a58952199c25255c18eea1dec2d2878c906b20d44724d47891e351aadfc431081156f631f8800ab77044c01e52f58b8a4bd2adcc6330c72144aadbc5e528f956d612f8297041556cead08274ab63168c9ab54d58972116a97ac45b25ea14123b3c6b10cf10cd619a94d50f1a1d9ca7555af86d60832ad6c8f508ad56ae11b8070ab530cc4acf55a7841e567c10555a5879a042cad1c63d031920fe25c845b107e021aad0c6b70419567e14983a507195676295840aab3732540ad8c60ab3306641bd8150a60f066c9835597ab221032acac54f258e1542ac9c521081956469578502ab1f0e140a8558d803e342434d8cd2ab17066c07155898e46143aac3cd2f0d363362ac2c6e70dd20eac30c87deab0713a4148870cab031b9cabfc4ef0e1955f631e8186aaf71684abcc63907fd55de3d682b8aaeb1c8415b557388ea115aab8c3c70c6e053c0c4556f8d6611aaab6c3350f1953362d085070b05195632686530caa1e4c1da94ccaad715f438d850eaad30cfc3c655678c1a25cc96d88a90f9a05a41ae8224aacb03fc09b4327864e1cac3c043cf8c760f3c3b887fca9af123ca6b4a87875a1b8c3f049a5934a016c03189d2934b2a1c02e89a4aac716cc09b487790ee048a5a2c5b30f1929e65128b45019e29e2ab0c5e508d5557e24e841aaabb082c1e2820caab7199c332865b003e161c2c0871b297e556630886150a2152fe039806f052a0312a01c0e701c60ce497e4d3b9a7652fa1b6cd3b06d94d5e69d940291a334ec46848db9a764d5a338cd3b11b50ffe69d8670871b34ec1ff438b87160fac1c65557845a082aaaad4550815554e0b782f7160d55462379414aa9f155c2144ba3aa4a2cf254fcba3147e033c54f554d82822adaaa5d2a912a55016a028502a74300549d0840aaa931c8c2895547843e07e2507ca6d01da283aaa2ca6101de2822aa1c71f25e5550638c92f295832b04594813f176554fe2f48152aa7b2dc4544813f15bd547ea8f8a88aa77296c572814315b954e628385eeaa6f01ec03c9466aa6b1ad41c0820caa6705a4a98d35f105221eaa97c11511b154b6377895eaa571c8c15b4b4d92d222840fd86c10f352b561ae81fc93972b545a6807b139554a617a82a4aa4f14fc20f54e18d6a5382a92cbc3027e2b32a91c21b283154862e5835d257d547e0a08adeaa3b171c281551b802a1022a8cc827124d545e28f840aaa2b4a5c152528ba5161162a89c20d08d60d0c2db879aaa230aec073486b82de053443580faa5a71f9496948439086021aa87cb13160203c450b550d8f222c72a85c49108d1542611881b4aa0f1d5c3f6550583260e74031934aaa0705ec4168658aa0306ac12454ff802a1032a7ed2bd08ad53ee00192c0928f00544a354f9846e128aa7bd463112553d638894eaa9e70e045da5467a8ce115aa78d2c103f953be0b78086a74700549d154ed83964a3aa75c67b0cf153a635882370415539e33f8678a9cb25cc46b54e38b8a1412a70c381041d537e22e85eca9bb0dec10754db8d3633424c2c6ef13095366357849508d1535e3578468a9ab0cd43c554d3832e24a4493882910c202cc1f18126a9a3013c19e813aa99f1c7c2f48510991712cc22b4c89991632241ff54cd8f96532e4b9935aa993159c280548f88ea103422c8515291d531e96081faa98b145439a54c38bd251f2a60c81b10de0522a5fc3a905160ffa612cc2518460ffa653cca7194a0ffaa5ed2c103f152ee28f87349f87147c7e154b98b5a04daa5bc2970e1d52d625a8f7ca96710c46f6533da67a1fbaa58c2d705694cde342933705360a5c0da53cf802651549e754af8a2a52b62db8502889713c4225544ba89652ae45288bd27e552a6004947aa94f087c0335467a8ce23eaa52c40d2947145428854a180122062a4fc47508195276154949ba52e206a7dbd49b001200147db549b9be2004c6de5499849e2102a4bd283034952563dd87b5079e04e2a49c7bd0f660e9c3f1549187561f8aa47c5b70a21523617b82a8862f07ec26482a686270c5c1f68312a91716dc28894898a2a521ea2a840ca90b) (q (ReplayFast.packedGroup 6 0x19bc334819b0a2a181c074816b00a612ac200852d18da0bee2b28504859b52dc1fd819d0332063c1fb866907fa066c53789ad07660bec56687e30e4e2b2c39f873d153a03a45628391064a034c2cc8bd1267a29f4b738ac905124f0c43088c3024e0b34012819f03e14cf601882852c82049a565c66907ee0bec56687e10fc61c4c0cc8a6f076652dc33783fd15961c3c564933d0f425b341c88a9d0e8e19e2b66c19d135a0a242cf832d100e1c9c0c788bb12c61a7c3c253f7a59e07b299ec19d135a0ff433782fb159a52dc565832d0e1e2b2414488070cd20fdc3f087e30e26066453783b31712063c3de8a770d6a18bc3e28349117626243f5c7590fd91f1667e8cf70e0233e217dc19914de0ecca5b839705f62b2c3df832d0b3e1f143db8805033a26b4331818f0cde0ff41f8870f15920a2445d89630fd61e0c3ab88008fd70ff4337870f0d3e2b223e2c805033a26b40cc8a6f1712198c0c7866f07fa0fc46be87eb0ffa29dc31787c50e1e2b24144870126791f160cc8a6f0c5e20140ce89ad031e5b9c564828909c622ec46c89630f8a1e123f5c757171235f4402819d135a19b40cc818f0cde19a41fe870f1aee2b2438082890d4a1a9c35e86bf11762af453e8ac1151e26244b187eb0f025b341938a770e4e2b1454e880f081e153c38e82b90ee24fda17dc397100a1efc0cc8a6f076606744d694b7171219b41fd818f0cde0ff417d87b714ee35f4387878b0f1a35dc56487570e4e1c0414487eb130626244b988bb0f960c943028a9d19231d0c56242fb8cc60fc44008397100a1efc0cc8a6f076606744d694b71712063c33783fd03361d5c3b1876b0ed22a9c08780ed063e32443dd870f0d6a2b24641828906ae233c46282fa9713198c1f8878f0ffe2e22b78c19d033226dc1448b16956b066458c8141156955360cc954caddf06640cd8a0b0282285ab76d35f02b6048ab74cacb027e2ceab72c13f0c1a2cf2a5bc1990336288409f8a10977b201c196859f2a321e0a5c4c66907ee1e3c3f0819d033219bc53b96e10f2227d4b728bbd05060a245c494b7177d2ef6558866907ee1e3c3f08bc30c1a0e840cc8b150c5e0f04401818f0cde0ff45de88bb13124b7c3ab96e92dd71c3c5df56e9831e066c525819d13ea19b41fd84e311b2167c3c58bc0977b066458a862f0782066c525819d13ea200c33683fb031e0c7c196832517522f045cf96e7177e138c3c596c50eae1db45dd92df177a16349ea56e78cde0ff438756e5833229dc33483f70f1e1f84b7087910cde0ff438786f1177d5b8e076831f28ba05fab70c1990f2e1e4c5d1479183321e44aa6d54d16355b7e0ce83f707fa01bc12656dd9942303c23c8caaadb71a3434990faadb30a2c126436586ca0adab6bc363056d5b5610c81a4ada71a5434d868f24195b463188580ad9f0ce406f85ad02755b362cb87290f015b2e085863d03115b262c786250cb15b1e35b8468ad8b0cec3a1878cad870a5406345498b5a153a2a1c5430a920ffab60c48f08d55afe10d81faa5634ac40d456bd8e321ab43de4843908607f299cd62d0b924ce2b5dc46b09ca11b2b5cc6ad0e261f443dd56b79726169c08083ed026d5ad630884a6ad67087c23c928aad631c54a7355278d0a549a06ec81b10a64a5c06e8143054d56fe00495bead5f12e496256ad8a2a039ab55c37b2b415aa6a0985e704d319dc289426184d209841c656a7856e0cbc15c56a58922119ab51c2c303525a86153821106860832b4fc6b10cfe5752b4ec6b3292556a61e181b92b524ea2abdc4e50e3e556438f947d2af61442b4dc5210a0515d629a85750a195a6630b8619083d5a5ea6b863308d55a5635b83eb06ee57dcaf656938cde19a4250965cad230e040a8568f8d2630bab46c69b0d26007c670568b833628b40678a82a5a7159c969568986860a9a9dcc19d03320ff41f893b901394a962b392a4ad0f1a6c34b8ce4ad0b0fdc1fe82492cbd5a0e28f8c7aad0306641fb83f12b1d59fe34a8d42acfb302400f9632acf731242f38c38acf31a6c61e5677a73a0142b3ac34302a159ce3488cacace359acb37c69b0d263382b36cd190d263492b35cd432cd31a5466b56678d2a300254fc7c105922a7ab32c1cd128d598e1fd83f707fa0fc461285e7181d598664e843117c9597e0ce806cacbb067403753f9a7f20a9ab2dc6931889596600f9586acaf0b0c15356558d363272b29c2f519ad594638d8678ac6758cc60a564f87f60fdc1fe83f129b7536c677564d9892007c66d869b1a65592e0ce8199013a1174037564982ce05ec4408874ac8f0fec1fb83fd07e230942908c1aa73b0fec1fe939cac8b3274b21c6971961590643093c290ef0f641ed887702d558fe31783c102f958f61d087caac7708440d456398e2e0ad2b1bc3b107d158d628a82bb01d158ce34d8c1eac6310e42178bf4abff13acaff562f848606e2a9cc60f0c6254e2b16c5c90a09266e4e080ed133558ae25a95adab5a2062463c28909c61c1a2c4c32d0b3e049446380b28b0b162432e8584ac530cc414681c103dd589e1968780ac4b190c0c656238e46589415c92f9078e062c2bd9622ac4b1c8c1e695a50316588e31b851284831724281423b848208ec1c65621847208fc1c6561f8a024abe957840a901b0eac406561d8d664c8ab0dc5650a01) (ReplayFast.packedGroup 6 0xff41f885c10e1e200458b87570d3e2ef255bd385273e5bca2e0c1df07362ad40cc82cd14c61804b77861d0b82187c5898b0f0b3e0664531866307ee19a41f888010ffe1d5c3b789550d661eec33c87e30e8e1c9c3a28afb2c4e2c44066939092ab198c33784c48737222c0cc82cd03be32241cd8ab70c3a18845898acd14ed222e0cc82cd0cde0ff44048aca873706641668a6303be5bbc33683fb0b32164c2ce8b1116262c2c5668a772dce5bc4445878b0f1a5b143b6873d15f62c04aa6839b019a0c941dd8954991b0264139488b833206744db8a630cde19a4029805b11162c32644c199033a26dc33783fd1677138c5654ab783be06641668a630c02063c33783fd1056235c32c897b25b6244c9cf9385156e2b2e3878b16956f077c0cc82cd14c618040ce89b72dde2e2433683fb05122adc393878c956f06640ce89b714c60fdc334963d16361f8c39e873f16222bec19283992dea5bda166c1df2dde06740cc818f07ee19a40cd81410c46268c1668a7710065b9c55984e3156e1f843f195ed0e4e1acc5658ab50e7a1cfc5578a9b01d217ec2cc80d311ae31c448985c70a5d2b2e0ef81412dce2acc3118199059a29dc401819d1346138c33483f7156e1f8c39387e12bda1accb77832d0b3e1a7c0c78d550f0a16eca8c4ab783be0504b738ab3059a2e243c0c7b71afa36043808d76859b077c0a0866f07fa0b343878ab2859b077c0a0866307e220043ff87570e322cec55a82cd0bfe2adc3d08aca859b077cb77859f065a06740a089a309c60a2440482cd0c46063c1fb866907fa2ef446c882b0d4e258453d87810e4e1f8caa687bb073e0e6c35a950115352cee1f881412dde0fec0cc83f707fa066c3b58acd1542043c0768c8d191e1c046444acb87ee19a42ff85fb156e2abc39b87e2859b06740ef814113465bbc0cc83dd078205d40b883bd077229dc5498aa12dce1dac5598ab509c616240188acb14f5077e0ef866f07fa5bac0cd81df14960b345e0859f065a2cec558819d13ea066458a818f07ee19a41fe828909c65774a9287e10fc61c4cb7d96ed07320e740ae8161173e2dcc9e0874700622d1c0d592f304915bee0cd8a4b033a27d40cc8b1502ea05c41de83b90b122e3c5d496f9804a00c4b148b46addb5bb4271828911b20fa40af8163109a21949af816f02455bb614496ecabbb0a242cf832d07425774b76c17902ee05cc1f4884d10ca5bb2aeec3a10c1a138c144859f065a236432c817502e24e7c9af815b10950b3659d81df0336292c0ce89f503322c545c4866d2df60b34194831f064a2d1c5d48b9f2dce1dac5df8a7709c618bcab4819b14962ac40cc8b15031e1c9c3a1873f1776549430385992bb92cee0ef866f07fa2024b7542cd83be5bf4b7d82cd0336292c558819d13ea066458a8b890cda0fec0c783e926b621944b996f9168e00c449d8bbb16761e32b7cc1df2dfa5bec166819d13ea2e24b7396f909c62efab7ec199162a0f041dc8a770ed62ea2b7dc1df1562066458a83f70cd20e641d08b9f2df65492b7cc19b14962ac40cc8b150cda063c1f4935b10ca25ccab48b3b1776181c2cc80cf11b205cc0914bd190ca21342ce96f496771c9c39e95250c1a1f2a166c19d13ea0a24b738bbe83bf2e240ce8199031e52dc166813f072a270c0ef86470ca619342cc85930b3e2cd459b8b3b06be2b3453b96412d9a22ec1448bd0ad9b19b40cc8329064a2b5c57f87432ad1590633683fb033226244be87ed0eae1e24393873d2df12b3633183f10ed220021afc199075e0ed4584876b14ed077e0cc82cd027e06744e18395296e0fec0c783f706be2b5c018828506522b3453b96e7167220242719641075e2c243b58b3b0d4e5b349e080b5019203344248aff104e22643c281df0e4e067c17656cd86520a14018819907ee0ff4029805902b654ec093824d10c6067c44d81deac830ca4142803107d24cf442696cc959b52dc194819d033204fc4e1828500620e540c7866f07fa200c1da933d07d2056c42680b509c62b321afc199059a04fc0ce89c3296e2e240c783f70cd259041af83db063e0cb41928b0916762bfcb738b3909c61dac53b93f70eae1db459b86270fda261c41596e52df71cfc3f153f78cda0fec3c5476b8cc60fc43b5880086bf0b3409f819906be0ec41d783b515e62c2453b8acb83824fdc33183fd07e22b2a9fbc1c107f60fdc33483fd0fc21f8c3d093f6959720043ff826d0e321ad43dd435f859a04fc0ce8199138619bc1fe835f05122b321afc2cd027e59040cc8395171219b40c788bb12fa2b2c57f835f167655a4393873f2dca5be63e58b3c86bf0b3409f819915962bfca5b819d1386063cb208395278621841f4884d2dea5b9c59c887d119e232445d891712fa0fdc334835f0fc61c9c3a48b350c0e5bda565c18f059a04fcb20839527862184a5b80cd1596049ab7bc0cf024e4fbc298802728f50d7e1668395027e2e240cc83f707fa5b9459e89310f961cac35f872715fe54ec40781ab053e09240f9835eadeb00cc27096f3824e5b360ad80b4ac8306644048bd1adce2ce2565c199059a04fc33783fd15962024566c70f16712b2e1668199027e52dc0ce89c3004e208c48880331646009406682bb072a19b40c7866f11764f0c1f4891710c221f409193ef15822b2c98b8b349597)))) (q (q (ReplayFast.packedGroup 6 0x201c1f44179833a27d41f18b7300b20a0c0cd8a4b03322c5499e860d27122c042cf832d02f203244a0817110ed05e69c48b010e522eec3958b9f0336292c1968179033a27d41f18b7300b20a0c3938161267a077c35d866d07f60fdc33482ed0aaa067c207822717622f4445553898e4e4d0633683fb0f1905e6393866d07f62eccb30819d13ea13741f18b7300b20a0c39381610336292c0cc8b15267a19b41fd83f70cd21cac394859f065a2e7c5dd817901920bb42aa819f08024d020bcc60d100a25040bc92dc87c71c9c0b0819d13ea066c5258199162a4cf40ef866d07f60fdcaf68ba3100a18349c483e3050a0a245a38bbf0f1a1b6c5808bb30e56167c26e805b173e06ac17680c902d64b7443c817310c2048a9c4d5ed174618340ce89f503322c540ef86bb0cc619bcaee8bbf0db62ecc26e805b271220a447f80b1090601dc03d9518a71306744fa81df2bda2e8caee8bbf0db62ecc02d86cb0daa05840cd8a4b0cda0fec1fb866910f64fbc9e380c9019e2e7c1758bbb2712154aaeec805033a27d40cd8a4b03322c5499e866d07f6063caee96618f1a2c02af6c161033a27d40cd8a4b03be0fdc33486d90d9e1b8c3ef86df177e2ecc02d860b2bda21ec0b580c92cc203345cf566187f60fdc98082eaabdb06744fa84e30512077c35d86630cde20a447f86ef26be120c38280770972546622884cb176d058699e81df07be0f841ce8161073205741d08b73173e2f0c36c8bbf2a3206744fa84e30336292c33693c10b32167c5dd96c5160154665b98b9f033a27d40cd8a4b07f60ff4012803126862d1aa72c7cf09ba539296cc28909c64b62977c6d70f212cfe27192ef262123f626e805b11ae23f4241452f83324cf40ef96b92a321f1c0a08acb14ee1884401819d136e1804b778727031e066c39e873f01d22c4457d8599019e0c9429747c7a67a5464b7781df2d721c9c35d819d0332063c0cd89a314c62b2c3118a7710061f1c39e873f01d22abc54d85fb0b320c94069852f98fe172c2e48c710a5e1abc59f89171226302c9c288d70152049a3e3c19914c60f04311866d07f655343c885ff2bda1f1aa8cc1df2d721c9c99e86bb0cda0fec0cc8143028a2b2c53b87970c420ed4a8c8a75072e1f24af6c97112fe54963f6878b8eae1e2aa8cc1990336281439e873f01d229ac52f8b3981a631fa460c199267a077cb5c8acb14ee29bc1d994b70e4e063c1a596e106b61cf439f8ac5153a0c94069935b11820b2a564c199159204fc59c550d833229f409f8ad6aa0319bc1fe870c96034cf45808bc097474cf40cc8ba2a7230ed43f653738cda0fec1fb86690192033c06682eb0aa62e72428d29f10a200025d4c13f15392c060cc96e895434cf40cc8ba916020504550533d833205541664d8183be1ab43dd87bd0dbb1ab436e94309afb1eec3db87192b7932260ce89db00b62a3a5cbc01b17c928060ce8199165e280403c8b9697130c1c15c47b98b3e1ee25b7c6af167f12542354b3b8d5e19e2565c66307e21ffa445c0ed2c911f2e0198b6e8f8b0ca499e47a1803632523c0c6b51571077e0cc815503be0b361668cac8e8f08441064745acc2599239dc19d08de5b7403a92d12dbd1af60cc83f70cde19a41fe84a704962b7a32ac4b904ae519a2e0c32d0b3e4dca1cdc7ff064f0c9c3ca8793167d0c9ea868b14859b1a2465441df83be0b340a2819902865b9c5388b8907ee19a42e087e30f02077c16681450332050c1938a5f0cd20fdc3f18a75072e17fc1cd819d133a5b9c53884e3051220240cd8a051712198c0c7866f07fa0fc440087ff0e761c643dd88d712521acc35a897310521f3435e86bf14ce54ec253824900a606ac05a803114b10c9e166819903be05140a1866907ee1f8c53a83970bfe0e6c0ce899d2dce29c427182891012066c5028663031e0fc4192865510021d5c39d892711b2209c1d7832714c21dac539473b8332066c50285930b3e29b45668a728cab077c16681450332050c33483f70fc65b9c5388b8914ee1edc3788d808b830e6c0ef82cd028a06740cc8143133a5b9c53884e3051220240cd8a051712063c39385c114ea17fc1cb87cb12f620ac2cc85930b3e29ac5368a730e862b3452f8a77064a19522e0c39b03be0b340a2819d0332050c4ce96e714e2138c1448809033628140c783f70cd21f8438985c10e7e1d243a38a7314d619e4979832d0b3e17ec3d0882b14ee0ed41f483490f89170633483f70fc20e6c0ef82cd028a06740cc8143133a5b9c53882891012066c5028b89031e19bc1fe83f114be0e4419285c114ee57b41da86b30d6a0fa445d884d13121fbc37b8a5d04e201dc9af8053094e092c533805d2a7517060cc8a5f0cd20fdc3f08713033a2674271819b140a198c0c783f110021e843ab86790e6e1cec53580e914e617ec0698c77177a1c0463c439b83be0b340a281990286066c502866307ee19a41f8861d0c42187c5368a7714d220043ff87710ede255453086b30cf21eec3f187450e8e29ac52f80e90566034c1508c68859b06740cc866f07fa0b344db8b3b0cde0ff438781df2dde0e6c55a859f031e06641668a630c02222c2e08a770c4220ac4a5819d136e2c5c56586f1118d2b2e0cc82cd03be0e6c55a869f162d17060ef96ef07362ad40cc82cd14c61804331818f0cde) (q (ReplayFast.packedGroup 6 0x1ef4317872102fe5b8c0758311154d0e6e0cd80ad142229f41938b01065a167c1fb86690fbe1c9c1aad6270d161e12193c19b015a28440ef866d2ad25ae439f873d153a2b140748b3882f302c40af80ad1562066453783b3033a26b40ef866d07f6063c059884d02f20c9c580878902c24fecb5c8a9d17b20e441f44327833a02b44d6815f016621340588ab1033229bc1d9819b1422077c1fd818f07e2201c196858907d203ac076839307222a9c5478a9d06221b3c36f82ad0cf105e60ce80ad135a057c059884512fe2134558819914de0ecc0cd8a11267a1d5c0bc8b010b1203b40778173154e2b1c3f6877114ed05e605880ad1562066453783b303be063c0b0817907d20e4c1c88a8f153a1b3c36f81750ec619e20bcc0ad15624cf40ef81991012200c5ec8ac914ee1ab43cf86d30cf105860cd80ad14220c7c1928aa7153a1dac0ba40b182be02b4558933d033229bc1d9819d135a2e8c0b086450c1218145608ac5016205e453b87b7064e0e6c059884506aa25fca83439b833628440ce89ad0066009c55e947b06bf103c6944355816202b45588ba3072e20140cc8a6f0766066c50881df0d7619b41fd818f108e21344b983e90f920cb4393878916010c9e0cc80ad14de06744d686630cde01dc03d84cd158505e60cc933d174605843048ac1015a198c1f88179158656f43ff87191b0105e60568ba302c218145628199267a1824560864515620e5c402815f14de0ecc0cd8a11033a26b40c7807b2dc62a9c3b58b01065a204c41480b3004a00cc9958abc82c32e8c0b080b18f1e198c1f88199267a2e8c05680b1156105860568ab1072e20140af819914de0ecc0cd8a11267a077c35d866d07f6063c3e6897112f625f44bf88bb063e0cb41928aa716022a743b58a770c5e1fb441587570b3232443c4415f815a2ac40cc8a6f0766066c508819d135a4cf40ef86bb0cda063c32b864f09ba138c5608ac90db61b2436b8ba3073e057c3e6897d11760c7c1968aa7066a2c020afd33d0cc606641f8878f01631e4c3ff8a76815b4cf40ef86bb033a06640b094b7027e270c0bc832702be0f6c1aa83b106be2c042cf80b117465b94498897712f225f443088290736049c55b812502b6032c26c884101590e6e99e8161027e06640ce89c3296e05e4193815f07622bcc1d783b9161102c699e8161296e04fc0bc832702be0d7c580859f03320ed453b83b115e60ebc5848353033a270c1ca81df0d76198c0c7866f07362b2427183e32a761b8c36f8b2900b6182c329894b109a240441580b1090612dc03b845109962cba329c19d0332270c271866307fa0fc438486a715ae12f63ff88010382550413643e389c6016411288ab109a02d41dcc025006258a456b439b833206744e1866307e21b5c36986d9165201d43ff880100b6550460b4327833a066499e8161027e270c0ef8809100a2b2459e86d70db22ca403a805b179905e60ce8199267a058409f89c303be198c1f88283051254ec56486cb0db205e43ff8801044f1c643dd4179833a066499e8161027e270c1448ac903be0a0ca9d86db1652016c36c96e517461b543658395296e1aec1fd83f70f6e0c9c4988c3512f62ed4121887d1a0a4fbc9e383570cf2032457f8d170e2e0bb20afc199267a058409f8395296e063c1fb866902be191c32685930b32167c59b8b3516022b34b668a77117659043c796e10e7a1f7a0afc199267a058409f94b703be1aec0af831f065a0c945848b0115fe1dac53b817517465b94b70893112e225fc0bc8627166e1db49fb41798fda1d5c9fb417583be19b41fb866927f61cfcb5e87de82bf06740cc933d02c204fc4e18395296e19b40c7866f10264d6c1f486ef10ca2f44591817902ea089c46c860b02be181c56081270e522cd2113d33d02c2077c35d866f07fa089c382870d1591089e03b8199267a058409f86630cde12f42668b2e82eb063c0b0839526b605e445d897d102620a40ce8199267a04fc4e181df0d76198c1f881750162191402c805b2a762b043718ba30f9a1e3c1cd4179833a066499e8161027e270c1ca81df0d7613742718ac115921b5c36d8ba32a760164ab34175902623644148163016105860cd8a4b02f22c042cf8807044e05840ce89f503322c5499e818f2a022efc14484e32dda05d40b883bd077216245c796f9154105e633683fb0f1a4cf4b7e822702f205840ce89f50336292c0cc8b1503be1aec0c796b9159629dc4019501177e0a24b7688bb0c9a16644be8bbb0f9e1cf45e1422782f205840ce89f50336292c0cc8b15267a077c35d818f07ca0c7c196832515422c045cf876b14ee18bc113873f0e862e8c5dd860d0b32033c3e7896712f6016402d882b16e62b0427186db177d089e0cd8a4b065a2c0418f8aa10cda55b20bcc19b149619b43938179063e0cb4550956d160105e60ef83f70cd21c9c0bc8bc30fbe1ab40cd8a4b0cda089c06480cf177615542a9867d256d089e0ce89f507c62dcc14181610336292c99e818f044e194c326859f27da2c0443e96fd07d1089e0ce89f507c62dcc02c82830336292c99e866d033219bc4c08bb1044e193c305860727822b045dd8729804a4c5a113c19d13ea066c52583e316e60164141872702c2066458a933d0cda063c9f693ab10f221f40188861168e048cab481711602) (ReplayFast.packedGroup 6 0x9c55480ab0bfa17ec2de8aab28f60d7c55740ab815a4cf40cc8a63033a268cb7781df023e5ae45658a770782188c39380b1065a167c403818f01560be44b08963105622ec26e84e315562acc36d86d7073d0be62cf815f8eb2589a055c19d13464cf405696ef01a200c453d819914c6077c08f96b9159629dc1e086230162167c40386bb031e0a24141827d01562acc5428a9311aa20ac36c88c512f6553449282f881a3066499e81df023e5ae45658a77015a298c311819d13461c9c05896ef065a167c40386bb031e03441aa8ab302be0f841418a850db61b6455594e52a99057e0c796ef033a268c0cc8a630c460d5455983c102be13741a592ef15550d5614484e302bd034699e81df023e5ae405696ef0bfe17f42fd85bb0b7a16e4aa68aab155e357c6b58749091e4f9c54d8d2918fe0344a43411f815a4cf408f81412dde0e442fe85fb155e0ee40ef933d015a0e442ff954d023e05042fe8aab0bf62abc0ce89a32a022acc271828901625bbc196859f0d7606641dd807702de01ec0928aad10c60d543778a770de21c121dcc3b915550eee0ce89a309c60a24196859f0cda19a40598849109a21844a58127262203243528555081e2aa21dcc19d134619b4337802500664c5c5544391833a02b499e811f0282268ca808ab30c4602c4b77859f100e077c35d818f0d3e2cfa17cc0ad267a05040ce89a301625bbc19683fb07fa009401381ef2c52207c0dd8aa1117a03b415382f882bf057c32c939f01650d2e0ce89a30d76063c32784dd15561b6c36b839f2a9a22ec4be87cc823f02c499e80ad2dde0cb42cf81df0cda06740cc8669136e298c300811f15a600c41dc8a7707220d2c26e84e3161a2c5c36d86d72a761edc1ce8059186a25449d5849d27362c421dcc199023e2b4c0ce89b7016202b499e81df0cc60fc41dc84dd09c62c3458b88010ffe1b2436b822687735bbc0cc819d136e00c41428a63065a167c35d8ab7129a0b2ca808b1685971a9c988411f8cde0ff416580ad0332298c300819d136e02c499e96ef065a201c0ef86bb031e047c53b834b0722137427184d9161a2c5c58786db0dae560ca9d954d15d20e743e683bf29950e4699e80ad033229dc1a5862114c6180405896ef0b3e201c0ef86bb0cda198c1fd818f07ee19a41f8819b105625ec498954d0fbe1ab4b5e87bd0e421c7c9b9884b01d60c442c1950e86970fdc334878f0fbe1e4219ac03309c20c9e55b8658823f02b40cc8a630c0202c499e96ef065a167c40381df023e0664531819d136e19bc1fe83270e1a2c5a193c66307f6063c1fe83f109c6196455b88010ffe0094356871907c5047e0cc80ad03be198c1f8861d162620043ff876f0d5a539c9ce40b1815a4cf433683fb033202c40a0814316321e34056933d016205040a1866f07fa047c165c70d2de1047e39380b1267a02b40a1814103322c64297954d074218040ef86bb0f9e25c44bf96b9159629dc3c886210cda0fec08f83db2a49047e39380b1267a02b40a1814103322c64297954d074218040ef86bb0f9e25f4b5c8acb14ee200c08f818f11760b2c1dd8aa08597200c0cc866d031e0ff41f888bb077e2ba40e0826d0d620cd208fc0ad267a02c40a0819902862c640cd8a17033a26dc30081df0d760fec0c783f115a60ca41428031064e1c9cb5c8acb0a5e29dcaa688030f220e843e78c0712ee25f443088c3117624ec1dd8b1115421d0c57d80cd0596047c14f80eb00360c3a193d33d015a02c40a1819902824d0458c40b1815a4cf433683fb01621f1c3c641a58cc605e633784cc82ef06ec0cc83fd07e201dc12c827314b905d63cb939082c3003ca4340b183322ad40a28a72815b02b4058933d156206744d682892a022b220afc16f02ee4ecc09240b1833202b4537819b142206744d68ab1267a077c1fd83fd016205e403b816f00f62b0c1aa816107be0e4c1c88a8f153a05d4580859f02be04940128031268629f20afc1df015a02c40bc8077033229bc0ce89ad00f22a6403d8ac306aa2ac40b08391153a05d4580933d07262a3c36c8ac914ee06940bb815f07661aec42e886312fe1bbc1a587090d4e54320b0c199267a077c05680b102f201dc537819d135a01ec561835514ee200c0d2817702de2ac41d9819b142219b41fd818f064e0e6c5808161119e4f0c4bf88610fda04943ab85990f121cf4562439b8b3e0cb49e243558cc619bc1f887ff09961b74356846a864f0694056819914de06744d6817900f22a6499e817700ee02c455883b3033628440ef83fb031e0ff4012803114fa0c9c5808807065a233c9e1897f104e0e6c356834b0b1229da1a5c3fd07e21fb43ae9369154d0696056819914de4cf40588ab10766066c508818f07ee19a40d24179816202b4558933d033229bc1d9819b1422063c1fb866902f206963c7834b0fbe1c9c5658a7710062304580859f065a4f0c413835482f302c40568ab1267a066c508819d135a077c0bc80250062009c53e881f11260ee41c9834907222a3c0d28a9d0d9e2a440d58c3b04ce32da1dcc19b015a2844058819d135a05e40188a7d064e2c0419688071562066453780250766077c1fd818f07fa0fa49e18889104e0e6c35683b90b131e7c1f1d4e703e10ee60ef86ad015a2ac40cc8a6f0766066c508933d07f6063c1f88a772d7a))) (q (ReplayFast.packedGroup 6 0x2aa61998136954f03cc0788a148c9f006c3274aa187a2063254ec19b01c12a6614780c494bb297478f82c31eb12a467b486931f0d2a1e0e582ef039129f60d39515112129eeb2d8c4e94eb184c3ed4a6b82a217ca4bbca6b12ed29ce3468f8a94e3091411e838c94df18ccad584eb099929ae34986971f29299662986971889298e10883432b41297616282c91e2d29667b38a178d263e024d6d42d0e69268e4bc89709303171c1ab92aa92fb19d43bb87750b4e18ec2c0497b91c24a9cb0d49798d261a347c349779ee225ce3488f6c92e33da44b3c6891ed9258e7b7894d8d1a3e22498c8231225249618382b49227004c480c91111ca1404212840a8fe711b4b5d93488eb311b4b5d87590fe6133247ecf410d263cf2462c60f0c2a11aa461c7c106b61e6a460c82312224c6a45dc5c708b522b608880e49157044401e487786fa54aa433c5e50b1255ec236485f911a22d494d484d8b8e4a52425c8fb08b121261629528908b0dec15b47eb842201ca3e7c3590f8d1f361ab87c9a9364a6a3e3c21b25625afa3e2c19b01d230da3dcc55705de1df43bb479f841a55741c3475996de19d4339875908d51e463ca873486ab08d41aa477189260ffa3b5c5f101551d8e162835b0b924aaa3acc4932d391d0e2b2946c8e7f24342814739832e23f2395c1950f711ca635b95128e0b202459f439b832a0e6a2e0c1950b811b7e0cb87c48dbb182ca8246db832a219a143c807050d1b660ca8bbc8dab1354b6446d38d0656a2367c3c52ba51b36403884a86a713941a946cb8e2a51fa08fc27f023d1b2600696d48d4f123cb4b46578d025a62329c003284d193e010955a867f134c97141df867e077a056c59f01591926306963c8c0b1abcb6045fb8d024f4a2fbc2332d3d17d619995648b7b18c4a6645898d665582297c37b02b101160cd8044897b1adc235415f8cfe057a058c3c90161120e1e696ca889f16acb6243e38cfe58ba1efc3d52c490f761a08b4487b719f4aaf43d98682558a1e0c619150d0eee35b820e877316c4a68439f8d0a106a1cbc71729610e46004843908150d7e1d686170fc10d5635a95ae86a7199c33584e7083610643408552869717dc32d85f4864f1c7418482b48597166c352878284d7184c3ef4227851609aa0efc5ab0f19057e12181b4823f1be438340d19ed23e1c2598f7481631eb431a87fe815b0cb43c140ab8cc606641f881df267a047c53b80ab0ffe200435682268157066499e811f14ee02b405581450286077c0af80d10b86192432280b103362814196819d133a201c35d818f15961ab43cf86dd0cf2299c36f953b00ea017461084832b42240c60b8353064d057e3c78aca81a3066499e811f14ee02c405680ab0286066c0a28a050b3e06744ce880703be1aec331818f07e2057c1ec835f01a229d43e6897b1056137427184d914ce29c453486c91afa1ffa068c1df0162201c99e80ad0156050c0a28199033628142cf815f07b2047c53b83af14c20ec452e835f06aa22b41a983dd033a267435d8663031e0ff41f880d112521bbc1a58a67072254ec36c86df14e20b2c25e8a5887230174112434b8d76066436b86cd0dc60d2c538435f83320fdc33485ff0bfa17ec53a8a6714d61b3436e87370fbd0d2e0ce8199133a0ff41f882cb14b20704106826c82bf066499e811f14ee02c405680ab0286066c0a28a050b3e201c0ef866307e2057c1a5953b07260d542ff85fd14ea299c36e87fe86ab25f435d8199031e19643e680d114e90d2e0ce8199133a063c1a5865909ba138c53386db14e10d2e0cc834a82bf02c499e80ad0156050c0cc819b028a2814196819d133a201c0ef818f064e54ec0af834b8bfe17f453a86e314cd057e99e8199015a02ac0a2818f0162201c0a1819d133a066c502832d064e54ec08f8a7703be198c1f8815f14ea1b3c36f94310ffd0c9e1c982831175057e058933d015a02ac0a1819903360514502832d0b3e06744ce880703be1aec0c783970f9a22ec4bd8289050620ac538953b09ba1b6c533411f81624cf405680ab028606640cd8145140a0cb42cf819d133a201c0ef86bb031e1e5c31083b5023e29d42ff83970f9a25ec4be882b11761374271828314ce29c436d953a823f02ac1da80ad01624cf40a1819903360514502832d033a267440381df0d7619b40c7866f023e17f42fd8a6714d61b5c3718a712a760e4c96c86a514ca103c222411f83be4cf405680ab0286051406883b50c421e5c0588199033628142cf8807031e23544bf87ea81a306740cc899d09ba138c53386d714e102ae0588807015a4cf40ef86bb033a06640c796ef0b3e0cb408f87272d7202ac0a08601136e2b2c53b862101a200cc2708335064e20ac1f0828312f61f3ca9d86d92a9903460568199267a077c08f96b9015605045658a770c4206744db86010e4e02c4b77859f100e063c06884dd105625840af40d1815a4cf405581410332077c08f867b2d722b2c53b8621033a26dc300872701625bbc196859f100e2c3406883270db61b24a9d839d00b24eac0668afb12a219e439c8b10864f06640ce89b7031e2c5cb7884e3064d0be609385311226217a068c199161a2c2c0ce89b70b3e19b43378025004e51ec17c844f12b2103c4898b11019e14c2055c1df023e5ae499e80ad2dde06744d180d10066) (q (ReplayFast.packedGroup 6 0x5c82ba2c22f28655d0e333865f09da17c423357418ace4df2b9fc0091e815cf61c380aa82ff4b7c0bf882d13114fce2db84bc9217242c9f98910ae7708c49634241921a0902b9cc00f2bd95cde11881b88e9b1ad4107435f8ea20d7c3a653018d664c02979c72125e55cd635a92ceae670f244005601ac0208c4b2f5731845e0b8c0dc572f8972115a9f9c8a1117e4fcab96c7bf2e594ade35992b6ae5b0aec3a9572b89725c4293ed2c124f95ca6256846f2d8d5c9e8728683241d5c9616390eaae2f0844a9a51b1ae2e46c28dcc6890d1646e2b91c521072250dc472572188de12f2b8fc34305515c761d182eaae370bd4a4e5719801210e4a3d57178d2246b2797c25710853cb67978f2c91db1e0c476843cae2b05bc1ab8842893f0054b8a44998932127ab8ac2c90a564a7ab89c21b03f14a7e23b929eae23095c42055bb887256ea8b9d1730cf645dab87cf850cf63e22b86c1d92ab55c2e12b81fcae13084402c820b049e020248bc16b10fe245ab83d20b0cf6483ab82c5eb16dd21ce22c8873029956a6ad482a8ae070fbc12457018bd611aab7fc2bb09fa03a408880f6adfb4854344920a8e73182c39c5525903e5492b7dc21b2ded5be63449196adef095ca5e56f5829a03cc1544f2f8d123cbab79c86f02995bc6b6e91f2addf05bc99d56ed8d1238d2b70d6e108195baeb6a9122add3428434490a4adcf036c0788500adcb1a2488556e3a9fe5b86aa8850292cb05bc1ab881f1032229c45288bd10da543c15482a7029a087c4b256dd8d1247dab6bc6890d1e4352b6ac6890d1e4492b66c68922c15b2e1ad916692cb0bc42dc8964ad93086ca8756c588fe5b0611093fca513171c94456bd88ea5a8e009852b290d4bde23a92f6ad3f12d49625497839e525ab4cc2c715ad4c6e25a845aa4bf4c6c213845aa3b7476c340867d24bd5a5e32e818cab6b086c264c3572a1e132494d50fd896a210287cc6732b6a1c2a832d0f90cfe19ec87e502da05a1a0c832566586b207f2b30d0f10d0648d2830d0610cf6419289fc193032a035a89dd13b0cf644fa87cd0f90d06497a925d2470cf6492ab0cd2310cf648d297bc5c725ee547628f951ca53f4a7cb0c840cacb7003c76f4423a8f6208c2114edf885e51ea75bceb70cfe1a1476f4eb79d6219f475b56418d1a3bf2b1ec21f03f5559e0b79566a35746ac33d91aeac5f003410c9280a71b08849c6562784424a02364c1cf0d9146ce16491b29263148449856258a3e586aaf6c47f290d2046341867f0cea19cc2f59535070211ac1178810abbb11fca3d500f8a42147c80755d3aaa24df286fd0df0cfe1a148eb54ada90e208c2378911295a11aaaded0610cfe40b294ed29d054d56be291961a9fa30b141618fd09227148448955aba572020aad4c14d10e222f2ac1c35715ad55ee3469176aaf311bca4450978d26425a0f7c1ef036155a634d868d227d559e2b580faaacb044407a50b38d2642caab1c54f01d1558625d825702de210aaafc5eb08d9556e00882c3034d553634d869322794e6e003939a95930b0c5645529914a07eaa92c8a52899476e8ed867b23ad1f3e00882c30f9d513e00882c3289d546600896a2a8bf517c45b551586b64ce2a89c5b7255507a60f482db036152ee3e094baaa1f0d5c0fd550d822203e2a83c35903f50c7e07b80fb063e049aa82c431085e37daa80c6930d1a476286fd0df0cfa43e2a72c43903b2251a9e9d3d3240553469c891c0a99b1a2487454cb8d26494aa5bc2c701b53d8e34b8f6281bb03744888502a62311bc98854b18d1a38828e7c68d239d51fe2b288c092f710c428f897aa87310c4290897b92f6102aa18c68d1c9550b61be820ca84f171c39f541d8d1a376a9fdc68d1bd94fde2e392c4a7db1594a0e53d38d1247fa9e3c35d298d4f1634993c18d1a49229d9c1131455474e34991d2a7431a4c92b481190221eea9cdd28320514e4634491c4a713159cb1653738d1241529b4c521002a07640898439072220d401e53438d1248829a0c007002236fa99ec3070eed4c5e12994bca6230844977c09f00e14b8e90792d98d124872957cff30d123fda7c3c51f0a423fe27acc6930d1a40327a0d45507213c7e23684690b6e11bcacb4f178b8e243427f4d818d1a3d7253cc2c914f1324633a96d6980f196c332858097b308ac1064661871a19843368580893f127c1ff4bd18a9e562a5dec6670c2a52fa5ddc6750ce60dbc15c83cb041d2ea61b183a904192e8e036943900e52e7e1d4824897370cec3c64a6f892a29bca6c4b4584364a0259fc3390b4e4bf259ec43903b24e8259cc8bd25352cd61d1938096470ea455b83f5075203140364b198b421552419c83311252c5e23584690c6617c2589c30703912c4633384cc961b0ea41d195a09613071c15c4b01ac36002421892ae95ff13c42504afd8f821e6a499c1a90d8e24cc4474afb879634ea57cc43127412b5ea4d82a695a70d5ca634acd886251ea211c8fb0846115a565cf6f0a3e3d9a564c3570f8d2b163358ac3894252fa560c21125012af61e98774956f01cc278806c94bf0f0c1c6477189161dc20a0c141156e297c0a18afe956f05145d4414195362e7c0a08afa956b11b4b5d95789567196c32e8554955b199c335855494732e6c57c80ef14712aae31b818694772a9c57e80ed1475) (ReplayFast.packedGroup 6 0x99c0048013001e21cc5d382312cbe006c2fb8e2d1b8238ccb9d92f71c6d2e9e00d8d9290e75b941338009002a5f023acc873080a4cea267c267001e005400484cf2f82007ca56801b1b5a38046c9816f06ae2e9c71d87591c72159c17b945e8eb31acc99192cf0eb238da5d3c35702de099c00485c92dde053428f88712a3a38da267d4ad04ce002400a800f027a03ac14f84fb2256133c8818ebf21a237f41ab80171e7a05bca668585062644a42b382f72aa64be45d354cd86ae1accb0e92cf224e1d6628f933b0b6e1d62267c267001252b4347912322ba38c417a8357099d44aea56826700125334a758267002a1a3c79e910321a244ac0b783570b925bbc0a6851f10e2449ca8ec683295553ae34796fea99b484c891915d1c620d6c17a84cf802e133c1288f68a95b099c007801500125b9435b801f003637cc6c9823104164b6612f8ba2a2871a243459184a0231c4c35694ea9f971a24345914286475f948a04267a0224b641918fcb06860d6c1ab82670d125dd490f4267a422484c8ae856705ee1ad4ba482671ed14d0e8f9868b23f54b6680892d92eea1a3c89452d9aeea4842808d01110465d3448888fb06463f2ca8e928906ae5eb496c86892686485435a94f524394d0e91296d724354b6690596d7241d0c8e19196f0a51f1f443d95011adca40449478fcb06ae5f3a947d6e506465f2a808d6e506465f2c7e5834306b6402c35a826712e1402e9a192129f97171c46088192dea206a28dd7752022146c8bc432386465dd4bcb921092cb1a0c832896521b13db640b90f70a2a05bcb7582bb05425592637c43903b2571a4b3cfcb2e9e402a36fd177201e146e1ab96ea8a2f3d247c4974f29ea3e12191d6e50646259c36f881911423db428b86b30d5e146cbd689712dfa148428f89648a2f259c36f84fb251e0d5ca5685210a3e145cb75896518dd145e28b8f34a51f0c8c36f881911425b347b6d15d1ed20d5cb85920c9597214c06c496786461b7c56589670d661abc7b6974d26853db67a2974f1ed531be7fc94f51fe9259e19186df159631bc29089672d9a0d5c34496eb1fed31be41196e295974574ba7920b0f9a22b635794f5241d1b7e00f96e48a371a247b6922086475b94191851b2e9a1adc9f9851f0dbe4b64567868329991b7eb9395412425146e35b801f09f63cd49f98517ac062b2a191d6e5003e145c9f988190002205c40d97830a2a4bb444690f7252e1b7c127896702de210404084ad09b2065c97385b72de64df41a1834f068a1584ad08211251e4a0419181d305760a8428d80f5115a31ba36fc6b70776082c1a1821105522a1c94745179a723da40b793f31032000440b97830a2e4bb444690f71fe65bac1a1834f068a56841dd8211049e4a3c940808105421b7c07a57e58d2244f2ab2d56501c95f8e7a4974d22f55f8628f8240adff005c6fe56eb90364a5c42d851502de5bfab72d6d32dd5441eb729106afbf16dcb7957dd896a4fb2bedc69324f55d9640f9764aba7574ca3d57d98b924df2bebc4312e415f561ab82a711722284a8757d381ee044415d80e08e8f0d0c3a39280afa30aec4565721a6fa5c84a3d57558a3e5d52b7fd6f32dfe0a9abe7c01f1e895f3600d8e38af97007c7b257c9803636b2be3c51f27e5508e9419422aeab1adcbaa57c5803638cabe1c2c5130124ce10889328e9b093c3a647b98a3e0b1439985010f720a92b70c91111ca5b82be0c01b1be55d5600a82c52eaa5b8e48888e52dc55efe007971a9edb5bbc00f8f6caddf0d6c2e496eeaf7b006c71d57bb802a208a99ac7d126695ee62b1961eaf6f0aec94057b58d2e5ece3468f02ac3f0054b0f57018d665c02aafc6b32abd507ea0f921eaf631a4c89757af8d2645b2bd6d79b22c1517ea2f948caf571a2490857a98d16488abd3d2230d2248729f8c8a1252e4fc2bd2c5a10eed5e8e0db81b903c65882bd0d7a122be1adc8fa57a18d621abc8ac55918b8a56423ccc803100a1e62ac8d591293d46ee34b91baaf3f003c411510b8d26442abcec56526f95e6e344915cae5b4a5c4b5972d054d5e663449192af2f1a2490f579592de1e6ab96d72d0f3529be5378b6ea54b0bdc952579385ee159cba45461a8c244a4bc8c6950d32487abc7c6af0e1d5e3638e92f0af1741643489054af13489cbc3c69124415e163499240af07004c29093f2af0329cc7b8577f8b9247f29f9c823290e244423793f30a055df612192c6aef70b5c0dc5779853203128dcc63b0ff146c68dc91b0aeef5a2c5b155bb802656eabbac56705ee206c9be885b252e03ec0a2948c95ab095c56a577386b25dc612b94f0aeaf0d64bab53958a42004c234846d08de16dc9ca576fae8a4c341c65395a72a5a6abb6c5ef01555dae34a8cfcadaf1ac4a7a50fbadae434c34a90faaed3002440f576782de0532bb2d281117a5a82bb1c2c52ea946061ad9180adeb21b494b96f4aec32c8c175575f88ee0864945575d8f7e1bb23b5c3f10cd20fdc1c3876aaeb71714b575317ab0a06e28d0c21b262d467e8cf869123415d6631d87feaeaf526ca46510da2161a448865755912a22fc0d48a6394c60a9aba9c2bb25095d461ad948cae9305bcba4881aae9f4b04b64574d8b920d6cb79c16f2de6206aba5c00f103d146e28d851711b15d2642d80faae8f0d6c95d57218b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x320e1fd83f707fa0fc467a8c670a42521a640c66d0cd2066c54e80e305ca153a0fbc4012d2619b433483fd07e209b400e964b015660441a1930730261544c0a8c83302e07dc1298cd71bee2fa43828c80b02f350c6008c790e0a323a641c3fb07ee0ff41f88cef17d6320c3828c6683ef4b040fb581599b633d493e8d64b003007cc0083fd07e209c2b18d63117fa10c469b58138012004c5ef580d83320fdc1f884610d666032c00c01b30021a4c3448d36b00319bc33184cd080219b4223819d0332350c6008c4f08621ebe57587af2523278c03f89b88f5f06740cc92908da31b4423783f707fa092424a98008da31004337866908a2128425182370da21b843d7580f88b207ec535c5b7068602aa3d7c67908a2603c331819907ee19a41f898110f5e1c7c1c28a6a8f5f198c0cc86690bde17b43d78150b02306641fb83f10156054c1c1580f8cc606641fb866907e21c8439185ed301b02acc05c1530711602665a869b1979601e262809cb00b60146a18c450caa33bac02d64f28cf600c6278c3d04a612cca335803896a1954a33825119c160061088cbf19e6600400a801b002e3364a928c46b00332fc5fc8d2f0862251c0ec8d54afff04ac2a380e2affb15142a583fe85fb0bf43c157fb87920e22bfcc6150aa55fde0f182cf2feb5fd40db54358b5650d2bfac67505695fcebf38136afe316dc9f34b35860e2cd479e57ef8c6a5522bf6d5492eea168431c8586afd71f743f185d30c2e5dd2bf4c801027218ecaa457e78b4e16b428757e58e3a1dd47e097e38b4a2e6a492c71d124906b60d581ad0ea55f662d0861707fd5f5e1d587dea67f18ac40182890dea4cfaa40c5512902154abe9c3672ae95dfebe9909d2efe47c2be9d7d32412172c84f57d38b8e171485557d188a617f4be7c8d7123e173a4c2c6f50e0e26143f7429d802e0a72be5c4fd0b995e5e34281b48293171c0a4429d89ee0a72972c231040d43ce11490ef83ce06d2648c2ab02ad2bee29c95c294bf0cbc52f47d1865e3cdc57d92e48f6b1f4435696b90f6a18d430785ee975319cc5d48c90a0f7044428a80e4a0f31c5c15b4a3b8e465114a3c82ef10a60ad415d9552947328ec51c5077a1de41ec83c85c520ed43be87985cb0b9243babc8c6b706de099410757838d6e3d5abbac7230a215476462951cabbf1ac4aef57658c2211742f957218d6e082a373c67f0dcd44d616b868303654476ab5857d06120c9c00c96cf021d3f0eb90834a9f831c74183877a9f7f3f0488c911d0a463efa7e0d1351f863f0289ac52b0a4244d2ba1d35d0be15ceea9595752dfe5c862f886112d8d5bfea95957506955bd60a883cd05715bae11782d1041a19cc0dc561f83c2587ab71c72305695b5638e87210ff5587e114961f0ce606d214ec29d0185587e114825f0415574e38b82d7056a1b4c15b55c78e2a143c3409438ab871c54288556580de13ac04694beaaa7044c00280daaa9b1ba437283ad0c2e1f7aa8ec5a11569074e0e981a6aa2b183c2d0863107fd50e6a1c841caa0b50d43a854eb88ee1162a66c3c7070952b61c283c702a5517ead8848d11a211b2a1cc41f2b621442a16c51f2c3d505e20e841b0b42570a9d4c49108354cee8a88259220144ce128825722654abe2e496f2a53f4bb4a0b5235904645de28f96e0a25b0b949d4512b8d0645da878d6070ea5434e005929ea1a3139cba14705802650e20cbc1970e09219e3598866a0033d649574fbb8d365e427c5c68d2da93db6346954c9e7b1c6c4924f378d6a50b208fc4d7023d1a9e35786a6866b065c19a4e078026207a6fbc19b01c631824b3c33905d1259604385b706864dd2439c5b702b11d6607c97d105491b7e2f58156899f16dc90a8b6f1dd9099e133868d099e1b7c0048f3d0a2e006c00f8e3f1c0e1d646d944cf8dbe3cf428d85170012003c00d8bfd1b3217dc26746df9e7a145c133947f0dbe007c7ba46df84ce51fc28d85170aca05bc40b874321ee1454290851f01ee400491a811105ca039228dc2670d1a146c6fb851b0a2e099c2b2947f21e2007c7ba974d2e921d0c91c852120025bac1ab82a122d61ad4bb2451b84ce1a6c28b912d21a60054a3f451784ce1a3479e801b0dbe3cf428d801f0012004c28b82670aca36cc6e38e0702de0d5ca8a8f6d1cbe5894359869710e51b7e79e851b003e0024009800f0a2e099c2b286b7003636646d98dc72c1a05bcb9d83431cb63db4b12451b92ca3cf400f82672eea145c0cf881f0e86148428f851b29561a0c36f8f8892cb1adc79e801b04ce5dd428b85650e865c8428f843110e7396cb018e5c8a3745e47a497e322ee2594b0e45179e7a37dc13385652fb21a4c28b86b324d1145e79e887306ae099c00f87430a3e1484bba81f30a2e146c36f96eb29ea259c7dd45179f16145c79b48739e7a21cc6fbc0150012006c6fb48739e7a099c2b2801b003e21cc70397e308621accae9487384ce21cc290874290e73cf400f801b04ce15948689721086254144398dc6a1a3099c2b297d71b653db6484891121ee22fcbe982a69e7b099c346954d04cd21ce35b801527e63db4bb2475982de1d62267c0090026395c71f8dc725ee5cec72d426784ce002426796e510e637f479e8e010eb205bc00f8dac9e7b006cb724dfd803638b23acc3570b8e1d62439d6e5099e) (ReplayFast.packedGroup 6 0x4df2513c66d0cc619bc21984c7089a1eba4e3c8f928b500b64188816805306740cd8029138e009c5134029833a066c016802913254a2e237928a9a3f58c468f843317e1563eac78d2f2582350aac7c4b509763562a7cc69b1a85334e6698cd4a9db33843498cd69a2b0bd468a5467806e00d44c85423acf23112500c199152e01e453449e7ac9e2f8ca1182430cc619bc26293b907fa0fc41368211033a561ca338a011a8633846278c2f096a09444f34a01a8ce0ff41f8826d033a4b045008c3d1812094c4f3ca9700b6279a500c3fd07e209b40ce8a01152e279c02d9632a8cf519c62286551a85508e1fb83fd04960674037846f0cc619bc26293b90422508cc028cf2a847508c6a18d593006313aa11d5870caa519c6224b8d8e3e4bca573c66307ee19a41f8942293c32e344f0807b15cd251e33183f70cd20fc44a3549983320fdc1f8953f2b1d508e1c485f301554bce35694e694030fec1fb83fd07e2095c12c8cd093d706740cc89eb14014b0625984b9188937de94194249a8f31442958c3697c72f8c1fe83f72cba091a5f1c1f707fa0fdc1248247093a11bc1088be317e2006c68d8ceb002e310cc018d1899a71a6c68c4be383ee0ff41fb8249048e127465d800717c5320e33181990cd2054c0a883810bd92f8e0fb821108de0fdc1fe8249048e127468d8ceb1046207c47d88a5301d251e1c1976c90730fec1fb83fd07e2320a3a2c3f707fa351a193c15b114d07de193821108de07dc370c015033a066ca3d800108562234a76805083ef1004337866903ee57e4c04801b064f07dca7c84010cde19a4afc821108de0fdc1fe92c108ba0c9c12686e10e8a04f441c8be3128e007c3b38cd318324ff46204cd38cc64bcc3918fc2928f1d1409e83f707fa0934331894719724bcc7e187230ecd251e1fe80090e8a0fdc1268211128e334c3b387231a1d334e09e86630cd217c4979942319a5251e21c94db128d2f8e10881f7080219bc33495f929f24b0422e832707ee0ff412686e108de1d1441c813d0cc62fbc9798fc30e461004337866903ee57e41fb83fd049a1b843b3483990722f9c00a9498907311bc41c8be32ed2224ca128c2927fa312a5f1c009003e4a04a439801058614546fb483987f60fdc1fe83f118264ff461d87c5ad1a32f23a2c21107f606740cc83f707fa0fc45f187451826324c0a881ff013a4ff461d474584222f8c3e28c0f0e8a4ff461c4745803e1d123e2c6b7042206740cc941302a207fc04e87c500120fec1fb83fd07e23094b3d8653107220c46378d608f8b00240cd93951e3e1454bb4889303520aec07487c527fa302a5f1c6b70332066c5f38be5002a504c0a8959917f60d0c5f793951e3e2f7c28a80e905764fe2193d4f9258211740fb84010cde19a4afc846f0422198c0cc8327003e592c0ff815117c62f9c00a949917de4a0415d973a97c70024ac996928e8b32545f2874519250c9e5f181bb0046084419380092b27564cc00c0092845564e5668cbc864f08445f3801529322fbcbdb8327180a1a446005499a5020aec161959297c716dc35b980117ce2f745fa8be9002a00845f1980b17ca5bcc600834309765264107580b8d6e504cbce8bfab0030024b18947aad2700245668cd6acff0aec54e54f983ee1004337866929f21282960d2c103ed576eab184ccab272a745ef52c1a582558e00f95072a4b5a3466b55078d3659faa6dc1d903a232d2a26cc290d1a307a960c1a525cd1c5e336866903361c5c15787232ac5320e62493fd1849303660b8c19181a303c1ab96f298af0b9454e41f788de04340fb8c5729522f6c007947a8f5f06740cc87ae98af07dcb18444582a217c20fbc401021a0fdc1fe824b0dc6091c23781f7044e315ca44866d07f606740cd844500a206ac0d695db0e9d1116336866f0889315e086846f03ee089c3689487104614ac4728d4b2bf635ca368c01b080f0fec1fb83fd07e2541a113c013001e302a0fbc3fd07ee091c9d383fd07ee091c98381f7033a066c54e80e3101e1454203805083ef239400d81f72f3e30520fbc8e50d2a5e7c617410d8802084423783f103361b441219693301a60040868017044e07dc6418c57153a60640714c5788025a4c2f385e509f6005c1f883f707120fec1fe801929b6315c009881f114a4b0464a93d119cd4b06960944d18a94b069e895252cf5315e1fd819907ee0ff41f88c3718c631fc62b8c5904a20d740b78ae89907100400b83fb07ee0ff41f88c812582320cac980132a0f318c34d8c6c99070fec1fb83fd07e2319c0098c82a58333d46398013302d07de20082432d26005c0d2846c821b1b44c00840104865a4cc06821108de19b40cc83f70cd20fc40fb9811258211b405594370e3e54fc1c197752a92155434182d7056a4c8c08697eca86f02ac0cc83f707e2602a960c40104865a4c10883f707e2179c2f2838925821c8ca9581af0cf14b0620096930bca179c2db83fb07ee0ff41f892c119f233445f58c6719d2325c682943706b61a644b78afd1a06580c68052c1b026606c960950f2a0e32cac0dcc99278e345ac08c46f04221b4412184012d266034c0081f703364c1c54e80e3302260660d785090cf107de20081f71902604c6419817ab26336ca928c48ab27208c40c88e51142564c1fd83f707fa0fc461b944d18c5)) (q (ReplayFast.packedGroup 6 0x31623cec79d18fe29160ad852b155d22ce6938ceb193631ac163982902b62a6a202c4050993597460d4405ad0228bc336866900be15541fb83fb05d62cec4ea83f1070a1014b2e84c9186110160ce8c59181631fc632807506b2084420246ed93c2303460444c9986a2e7460b405f87ee0fc41c2819902a22cec51783f707e20e1402f965d1862306c61a8c17181e0d6405585b7148a22f44b6929b15fa3044616867f2955017e5738b3b0cd20fdc51787df07e20e1405585b71166349c6758c9b1a5260a402f8afd1a421abc2648cbb0cfe2a7437682bb04225f52264c219099122ce64383f707e20e1405585b7001e22cc6578d0106ae5bccb8d8c51003e338a459c00f190e27541fb83f1070a02ac2db83fb07fa22cc6828c9706b65efcb798adc9167003c64380ab0b6e60a4b8d88b32de61e7462a801f19cd22ce64a8b970f875da445e967f054d1e760078c8701565c6c2db9831080a017cb7988050f8608543ce974b190e063c45288bd03fa4d3c37d83bf05e222ca59dc3f707e20e1405585b7190e341c68b8ce93022326459d835d001e5bcc950d58d18812e761ac8b718a560b1c5ce4a2f93aa0fdc1f88385033205445174a47801e00340058cbb258e31aa517c3f707e20e140ce8a2f1676291c0378c16948f60a45238c0f3026326a523c19d148e29260378c1a948f0674523806f1869291e0ce8405042201d4a264a458b6e321c43897692ece2f6c00b8c08880b321c05585b703364f4495088a510e2053407680f3103e291452484050a0e291a59dcd0730263062517c3f707e20e1405585b7145e341c68b8ce91932003c1ae881f1a3e229463493d118ae086465c4a2f815616dc64383fb07ee0ff41f88a2f19d6341464b800f06b65bccb8d8add987e007c6684a2f95ce02ac2db9829145e326c659800f15ba1efc3cd881f12d92b76029871507ee0ff456e824704961a0c59d4add95ba32ac33d86af0dd928bec148ae7015616dc5b8940b1a524ab402f8a2f0f361abcbae405f92da25bc4388825029607ec02f881ea55b014c1fb83fd0422091c9e88c57114a31ac43892aca8172b9cc148b7100a60fdc1fe982f0d5e502cb588246a81760a405585b7033a1bb43df983130660864a055833ad62332ac18c79b2e9625b2c17c0ab0b6e003c02983f707fa092c56e8ad30432331468f92c718ed2dc602983f707fa19ec341824b145e2b746628219001e2b4a56ec47f043e2dc2517cc870332066c690821f25422b740768a2eb05b087c569582b990e30646078c17185e302460f83572ac160a61ab83591965609e5908502a8eb17c405584bd0711323e28a94748de71bcc3624c8793c2323c4f08693190d609633d8766b027604cb2e5823895a56b2bbdc6832ef560860ce866f0cd24b4425195deb03f1c34375581d8336585ab9dc1992e76054ac0dc00d25012a3602e8a8cb03300dc20558178b6e4faac09c1f72cbd04360ce92d1021960460cc8150b01f179c9f5580d8bca123cab7580b833a0fdc1fe867d27c60932994c7190eed32163368669265126e64f08c9b18865bcc642402f833a06640cd89b9005e2632a54c43908fe52a2c02c3810bd602aab43c01f2d0d3456390837d0571339668a8ce4b0070df49c0554f88de0e7a01dc02d0075536e60f800d1979337628a958897c733049838c7296ab12b4aa74b43897222ea54acc3b002230da0bbc17714473274636815b183d07460e894db19b927165a189c50066288a4feccd717c62fa20e8c1cd03a2330a4f2c5b726f926ae4d589d900c627f24e6c19d033227344f2980116aa016454a580180f201f4592576d802a069ab9dc5e70bd62752999ca9d2666038ab8fc00b1a3f4ab44368818821b597c086965c96ef4f8c55dc7af2cbd27860108aba84b3311466b8663033a066433783fd07e2350c13984cd04b2278255dcd1f2cd527de283810e934b06744d28abb13ee01645bb42a98bce207c45e82a8acf71ffc3b955378f5e01d2a89c00317e14fae0cc81529aab066c29f80e29a3f0084b374c01891e4faa154c2a505520d0c05585e518020b0c63f835b18b130061fd83f707fa0fc4666835b19252fae61b82c318752f8e2198cdc95f3147c57c4bd1a5362eae003949a928f1dacaa0961d128d2a5e9be881f0b6e22f4b8f80aa933f1a5c6b4417799ae350c331819d0cde0ff41f88c45099a09cc12c8177133e01ec54b4b218b6e054a581c15102a60d0ca894a278cda19a45e849d5ad021dae331876a8d7b19a433784a70f5e067423c845711f6289c10f89d52a6e1af2513cc650016208a500cd5b18e25a8c68d49cd833a06645008a271606018c4d8807f13992c0e0ce8199133e01fc4ce4a278332017403d805b14b528064eb805b1401275e0ce89d700c6269a4f3c663033219a4b3d47af87fa0fc4331866f098a2c0c1388be313ce006c108866d089a2eac3d78b211a3e1a1420d846f17d619545134beb97f235546974bab960629ea513cd431802289c6b74b2187fa0fc4581827113ce006c5f58cef144e33da581c01f13cd293638c92f2948306640cd8b03148228640798a4c96072c845d580ef16052c8607880ed16415a4e6858c71058e356ab3dc5ed02a559e63448c00ac9715942b58d68abf32fe40898c709a3f347cb188d189aab289c6aa55939a9e1a2c69b545b88a6) (q (ReplayFast.packedGroup 6 0x167419a4c7b8cc619a42f98bddaeea14540b04bcf8b964a525cbc5cb2de5279e02f81a502f2279cacc8cf3042a11dc0078adf0b6e06940bc805f2b3233cc10a8b8188ee1164bcf88fa95bf5224bba4179834a111402f819902f25664c0781530b6e341467a8c8713c2198c1fd83f707fa0fc43ff8cfd25a6340cb2786611f81296e33183f70cd20fc4a3a4179aac605e2264d6c7277105e60d284c9192e198c0bc96c68993085400781a5088a321c1fb83f109920e2461f97df015513266438215001e111402f86630cd212f42db85f12de6311468f881f186e224c34b930718a630ec34d8c3d00363cf45ee82bb2c7508560d2844500be33acacc965d1836087426484bd0b6e566410e82148993326c6948663033a06643348d1b0be6172c05589b91046206447d886d08b611640a584ad00c602740ff8c88842b1e844dc41a5834a085426449b1833a066441194f111f6093c22d84ad013921460ce819915be296c02d89b0888f01fca784215834a017c222821518860874a7882571a490876005800d18d64c1c65d4215803e005c66a8bf1000653c41298d24834b07cc222805f10a206943d78b97042a311c336866f002e34bc2238c8d17f108560f98ae70f5e003c23b94c7042a608c55f421588ee04f4007819d033212b410a93eb013a16dc12792bd29d50856a788bcf190e06740cc818f0336086410a821d18764c1c61b8c7b00b226545c089ba98f7321c0cc818f0336299c5068b81877a18b40be811528b92afe0ce89fb1702016455f4b97834a07cc3d78851088a198c3378077172e093c26389cc9707066c503805b146106962228851172e093c63d8851001e014c0f984450cc60fdc1fe83f1034a332c23486af0ffe313c1258c4d043e11fc5c086fd1705332e59c89cc993334ccc078c9c97bb3114336866f088e2f74646c431134906960d28c7b90a211145cb801f29da094ca7c4b97801e53c2428c44500be31e4428967d18f206745cb4c79833a004c00a806f18cf302c9838c1090a311140ce8851172f01d459cc211298d214640f88a503fa095c617444580be0d0c202952b05764e040cc83f70cd20ff40a8844505b2597498387df10a2091c59c8b9718f20c1c63d8c672c8931ee00a8c17250208845518cf898f306641a18151088a2144a8389d498cf0d74b178c34972f326c694835d19d52ce665b8ccb06ba324a551c66f07fa607a428c05f260e198c33480ab033210140a885f32cba54ac15d95a1042221445518c1b303632ea551cc79103e224c0d4980890a3198c33480ab033210140a888510be511163318669068602ac0cc805f080a05442f98445193634a41ae8ceb10a2334a222c6630cd20d0c055819900be10140a885f307fa0fc422296c707763234428c3bb038e4e02222c19d00de0d0c02f8405270206640a8844513aa0c1c1139645068610149c08307015654ac15d85b7190e21441ae8c7f186a056c527801f18a921461fd83f707fa0fc46338851182d293e0b794c090a3278433686630b0e562428a885093ab333c64a835d19cd11161a1819902a2111434d8d508f87325c1298cac888b5dac1ae9654880b02ac33181990cd2111202fc199080a59d44ea805f080a321c5518b39301e342c52787c319b25c6c007981318411f0e00d87c317f1293e6438d0b18e2004cb8d8cd9003e311c40f88bd291a0a9c6ae96932dae59746ab8c21003611fcafc8a4e9673017c20289d527d616dc59c8b9718f62cec6344c7b9906597460c800f0336585c9f94b97972e59745138c57173a31e6007801518212e760cd8823103e244445e85032c6a0a9a5cbcb3b16e331d43448c789677004c486c90d2d352ce602f8405190627549f5813d2cba2abe6438d0d0d6e598c007881f117a52341538d6905762abc54e8c72955f0b1c1618d672c063302551c9d515462abc004981315bb2f6c00d9632955f1014551845113aa27b423a8aaf2cba527460c4aaf80be597464383fb07ee19a41fe83f1183230b417b8c332dae1f7c6189821103e2ce46094a4f833606744ca81991436007c331866f00f6132c5274aa3880a2754007847713d92a6ec0b845893db605c94a49d5880a321c4f083fb033a0fc468389d5061e335417a981106865c6c0378c1b134227b402a8aa2934306740308057134127560ce801f1886275468d84051a3212d49f585b708b623ec411806f0036544c60d4a458cc619a427d85c50bda27aa517d29f1031275602f96c70f420692202c05f190e198c1fb866907e20e1c05585b70be65b1c1dd84ad049e10146838c9b1a520d6c95d88b398861e8600f8cd2880b0fc41fb838700be198c33480ab0be60eec12796c7095a321c2028c990f42003c42092a08f4306740378c188f3b0fdc1fe93d6880b0fc41fb838700be198c33480ab0be65b1c202879d2cba30d23cec3bb049e5b1c25680ab0b6e558cb2e8c87181e5d1c6044405801e0fc41fb83870cc619a405585f30776093c25684052ac630e440c92ed010a02845f287a107fa0fc40dd8272880b003c643824f095a2104202835b18aa007ca838ce6880b321cb8d81a5003e549202fc66d07f60fdc33483fd07e20e1451789d51676017c17585552d021014459879d1a0a325c6338d0106b629123cec19b30521e746578c7b02b62abc50580d315351e76c14879d16e2) (ReplayFast.packedGroup 6 0x321c40b90f725720004446816f179a11444f083fb07ee0ff41f885b70bca074c6068a4f2de630943908343069255d415c82bb05de2d140d392812e9203d419481f50aba15844a880810e72521a0e9cc0f182e321c40b90f725720004446816f13c216dc60696f30e420d0caba82b905760bbc0d3928101ea07d40188080821b5bcc42083430e990196032810d13ce017c10a81d3021a0fec0ce819907ee0ff41f887af00ea302c19a8c252c8e208c4889826866b017c0cc953e83a7043402f82150f5e29440ce807500be0fec0cc83f707fa0fc4a9f8151144e0d0c96381a5182630b40bcc21b298d043602f8199066a074c0328ca108ee05e40864335821a05e43d7810d00ca017c0cc847708fe32846ab81a52a7e289a111c2bb15ad0436032805f0f1e321c336818f0cd2043423b847f08f611f45eb8ca118e2355c10a87af02e2069441185551ab62444a67852b1aa61404b4d86290aba5f3a10ac19903a754fc641410daac604320b8c17110a105760cd815d14190436032805f021a085462c81d318e21ebc632882311f6146a10ac05f00ca0434b518823103223ec45082150f5e088c19a81a51a02146c50043358f5e20644508001106e0cd46798d57043e07e4a53807910a10cd63d7882311f60cd467c851b88ae116425685b7139a02ac1278445868653c219ac82311ca014ca4f93cf0d7a145425a94cf1a65088e3d78c97194232bc22b81a5095a32ac4e6821f27fd085602f806503a6208c4728ca92bf632720e9c1992d2104360cc8c39186e5a4462387af021a30fa0aec19d033628c402c8994821b208cb5188fb18a211640d285b7189a02ac10f8343298d019602f810d103221b4032956302ba085423b81d3044630dcb51973518a1088e23b8c872f3e239447d819902de05c4533885102b608cc63b928918e61c7ca474215990e31c4623815b03af05bc0a38a6b149d074e00088372f3e23940e98c3b186e311c93f94ff02b631346a38069042206920e9cc87033205bc0b88a6727fa056c5ef86e118b90576086815d08ee05e20aec05f021a01940ae9563190e19b4334819b1ab6311c0b7817110a205e423f8d57046632fc94082bb058a03a468588770a9d05e6c0e948682e7203c0284171833a06640b88a6700b226ea0b8c19d0332018c02e899c82bb558c643815d188e05bc0b881a5258e21446ab8221197d05c60298c5704221c4c643813d07ee0ff40cd824d197e4a0415d80e90a82354c3da851b06fa342a0aed56300a611dc0ae82110f3a315caa19563190e04f433186690bde02ac1a1837d02e2146c2e396f3188105c666088390dc22fea0aec4770e265d2c449979f11ca23ec0cd81a5258e521ca3d851501d20aec0ae8cc52512523c660415d8856321c0ce819903364a040d3822103963134028816f17fe286c01989ba80cb0434bcf88fb00be06643d7815d034a0194963817119e633e465b84770442547c22c4171a58e5e7c47d819902e211dca7585b70b8e547c9f38219198105c60cd8d57197e5ce4b1a962e80cb1ebc032817118e2355c0ad847f043e2a220b8d79f11f604f40cc83f707e211dca7585b72a3e02ac10c821f07065dec66240658f5e321c00088372f3e23ec0cc818f03362f4c6798c6519f211dc0ad97391512299c0328a0d0a4e14a422b8283044605cc0b884d92a5d05763d7810d0cda19a40ae855502f219b43348555033a31c46ad8a0102b614ac54689a882f35e7c47d813d07ee0fc423b94eb0b6e171c05583832eea31ccb518d6682bb562c086979f11ca017c33686690a2a153cb9c871f02ba53fc23b8cf31ab608643e694191a150576a438477197e4bcc6ab410d990e0674086815d0f5e294403a8c2103a605e460441d3827a308441188e507ee0fc44d885b70b8e02ac61183832eea14542058c29085e307a0d2c67b266905e6b958c2e82bb0434643805f033a558c0ae92d11842302441196f311f623942e38c230e3e4bcc0bc415d80be558c0868c8707f606740cc83f707fa0fc40cd9813179a30846048c13104605bcb798001103e239445385b70b86171c2dd888d117a02ac611837d18324a6c61893e718160b9c614815d0586556c0ec81d303ae28544d98951066a102a0bcd48f185904361a180ab104623ec2db98131842111422d405f80be08540bc8adf021a604c0d24b29988e172c62a41a5986a30840d2882311f6503c222cc2f0966307a086c179042a017c594810d034b004c00a8c66821b2ca402f81a5042a05e456f813d190e043425e85b7088a5bccb3e4b29b0260852086ca5b033a0fdc1f88c17071231e403a810d2a560844bdb8cb695bf05e40d2805f15be5664b2e8c1695bf05e44f3821494a30674a9b8c1693cf604c60741798cc619a40bc89e70be60854007805f14a232846598477252a171456f8ca494a305e44f3805f088a085463d8199003e198c33485f3001e321c0cd8c8916522f745e78d6b0b8e2942594c05f088a08540bc89e72cb231ea528d37d165203bc5284c8988ee561a63dc6630cd217cc0078c8718f611dc6508c4702de323445387230a26056c031855718e25d2498382ef197e0ad415d981a98f7003c1fd83f707fa0fc463d8c89194232cc6538ccb8b8a4a52644cc89191b321c6468d53172e35aa646cc872de64abc2e38d5e9913311c4268c48866b)))) (q (q (ReplayFast.packedGroup 6 0x19b4331819927d605442db83430056160402b89a1019600bc0778c851485032e0ce8aa500aa27c202bcc87033a06640cd80f3141e01544cd402b97f64aac5f74027864e015c013800b2899009e013805f279214543428199033600ac0658bfd17be35549838bfb17de1a2c602894701c20aec58140cb80be032c6aa8b708197321c4f0866d0cc61604113847d005f2784331866d0b02006c64383fb07e24c1c1878a41084a59aa015c05f1816355406540278332066c017802700562862065c3f107f60fdc1fe8c25190e278433686630b02307c2b280ca80af0c9c1a48057289901861638a3880af017c643866d033a0664337800b00ae103c030845d089a006c2518d5518d2087463044a3990e562c23ecc6d0aca31ca22ec9e10cda0fec33783f1061e006c22640618aae067c64393072b122f8c2b28c6c80af06740cc8061133a015c5334061833a0664030805513750d26a2682270016017c4f0866d0cc619bc2c0844d1aaa1b42065c19f190e27841fd819d03320fc40cd8a6d1382287c01380cb17b6319c00d8c19061e305417a8b06864f0d24006832718510d2666183278d1a536a113c19d0332270402a8a6c83ef06740cd967680bf017cb3681f72cbe19a4337805f09560c9c0cc847d0692603c9bd84050a2e19b40cd82270e2e19e433d854f01c5089eb368227064e11f4c07813d2cda017c237947b290e11742908d61085e326222ecc75085e31b21a4c34900be0c9c28b851b08ba16dcb36846f0336149c2518c19001e4e54acb961718d1128e0cc832708fa145c0a883430cd219bc02f84ab0a3616dcc07966d03ee321c9528529144e128c52394f5186514a60cc847d0a2e05441a1851b0b6e321c95286690cde017c255966d08de089c59d8c7d29ea5a0cacb452783320c9c23e815106865cecc07813d155e59b228dd3eb08f9145e193805f0d661adc23094368947066423e81510686054c2db8b9c88fb017cb3681f70cde19a423e965f0955035e089947910a6035a23ec05f08fa59b423784a3003659aa251cbf52e3234da23ec47d064e017c24a966d0946003cb4744a3864e1abc02f966d08de208c47295fb28f659b440f88bd103221b402f846f033658c4a4385150946358429080e318e9128e336832700be59b40fb8c8713c2198c25185870e3614442db85e5002e35dc625976706860d741068cf68947321cac4850f2b6e343c38d8d772ea235d223ed66d00be11bc64e8349181e003c76f8ca88693604cb36432780be59b4334866f3026128a10ec2f514c201544da40f5af3a321a032c21927f9017e0ce80651492321c032805f01ea5c0464d847d188605bc1a483f707fa0fc402985170b6e02ac25e8343048e0e0c983821d064e31aa28bcc8700ca017c07a9701193611f4621816f13c20fec0cc83f10a2e341c28d800317e2006c66a830f05ea2684582451b80ca11f4621805f01ea5c0464d8c8713720d5c67596c7095a043228bc06508fa310c02f80f52e02326c1a48211043a075c4dc815b068631ac98395752f6e32ea23ec0650f410d26032805f01ea5c0464d8c87069205bc459447b80b61156031898e81eb019407a88b2866b06740cd815d140e01744c540f580ca0cd464d80f500be321c0b783490f5e0df40558c8700ca0cd464d816f06921ebc10880f500be198c33485ef10ee0aecb2e8c1b043a00040eb888d02b631ac98381a919750d26032819d00ea05c460d433580be03d40cc937a81eb017c07a87af042a019407a87af2ac6310c6438663033a06643378c9b02de0d244dd8335015607fc57684c730010cd60328c9b190e558c621819d02de06641a489bb2cba306c5338055104623ec68d85b7066a11521a4cc8700ca03d43d795631886326c0b78d1b2cba306c23c8d21046632ec00688172572075c02d8083066b12e469241d7990e206c43781d681eb0194b2e8c1b1a0e06740cc83f707e205c407a8ceb066a0d2464d838306ae5024a9e434980ca346cb2e8c1b066a05c407a8ceb1a0e017c64383491a4e291c0d28d2108f2057407680ef152e526468e434980ca341c02f866d0cd2066c393834901c231ac2aa82c72eed0d2639383fb07ee0aec1758a270bd202ac1a18316866b01940b880f519d6017c1fd83f70432087c65d8d210cfe06940dc82eb171a289a0e9c063029503d6032805f190e558ca9a8c4302de326a032c065001e0024b2e8adc80cb017c64383f707fa0fc4032970101ea014c0e98335069205bc0b88247049611ec23e8383015616dc527815b1902321c634851718e511f603281d3066a0ff41fb80f500a6321c1a4816f02e2091c125867f2602017a23dc67f256e017a1a4c05f00ca16240e9805f00ca5c0464b833501ea1acc6438817257211a423584ad0b6e0d2465682572dee0214043821100ba03bc0ae434987e20fdc1fd83fd26fa329a19ac05f00ca5c0464383fb07ee0ff41f883352ade162464e85b72f3a329a19ac05f00ca1624b268065190e145c02f86b308d616244f0866d0cc6160419a85670aca353c6848d432cd21c647e083072aed0cd6032805f0d66279423541d380ca198c33795db2d8d03d602f80652e02321cc098c0f01ea12f4b6395630b6e12b40868c0881eb59f4b8089e107f60fdc1fe83f110462444ab785b70bca03d46068c252d36319a07acc0f182e) (q (ReplayFast.packedGroup 6 0x312462381d1909a5164a134177996632946508a451871046604c866307ee0fc408c80ab07121ffc01480ab00be5dd429e81d11aaa1c7496692f10406081402b965f2cde05da0e8c3072fca3cf208cc02901321c7433183f70cd20fc42f98119060e4bc49c141198052026433186690be61c74978811907e2198c02f86690be606749f18d5507fa09b40e881eb0d36288a0f5c3f107ee0e242db81eb00520fc41fb83892a560aec02f8d55004e206c42981f717ca07b462c41f7804e206c429966703da31fc1ae8c6483db009cb088c8683d7009c549881b0f8621bc0a541d187e20fdc1c48c8707f60ff40cd8c1518c62fa4acd89d50226282a08cc05f0132198c33485f3033a4f8c6aa8027002e04640bb881b10de1a6c02f819d0cc619a42f993e30b6e325460a959b13aa052a08dc48f0d5e1b9208cd78d00510266014871d00be321c1fd819d07ee0fc433986810d0a07449f1980b013235540f582ed0b6e54ac15a8f3d06860e24177820b049e04640fb80170822104cb63850f095a155c08d869b188a21ac64e411b990e325495d8c3c8233017c34283fb0d020fdc176867d07fa0fc408c811b0d1e325466f8cb519c6318c11082c92d1621a204cc05f0d0a0744c0586810ce600a438e89e10cc60fec1fb866907e2066c20285f114b60e249738411082a082c0fb80e301320bb415a83070045074633186690be607440f5c05f0d0a19f4340802907f606741fb8d552eea0bb420a84131e7a01bcb6f81f70232046c4d2868f13f9074633186690be602ac02f8685273a19b41fd86810f1a19f4014871d13c20fdc1fe83f103d6007c00b86610eee128c15585530f8a0fdc33487e307f60ff41f8819b03a21a3c66f8ce319ce2a7c63141d1833635cc5fe8c7503a229e20f5c6630cd217cc055834315ce017c33e8027103e208c4b688fb03d632846598ca50e76171422c41eb80be19f43408027191a31546268c5116522bf208dc05f07f61a141fe81ed07ee19a433e86810fc635cc6b68d7719522ff463a87c103a2056c540411980be0fec34283fd03da1a041fb82ed190e066c6058c29182a30446188bdb0592073c0898a24819708641108cf88053032c02f80290cda0fec340878d0cfa1a1433a8757004e198c1fb866907e204643c7876b070e1ffc6aa80ab0eea17cc177801b0552046a08cc3fb00be1a141fb868105d22a7400d83fd0cde017c33e870f07ee19a434087e307f61a141748c8707e2066c0f88119023607ac6628cc3198e2f9c62f8701058e044c51e41eb87fa19bc3878027190e066c16281eb043a35b45fe8c75022628fc51e86bf250108760ec967883d7009c64381990336289453e80ed15a1046e1fd83fd03e219bc3878c8703362fbc65c8d0f1a22344c63481d90e024eca08cc3fd0cde017c33e870f07ee19a434087e30cda0fec3c68685190e066c6648d7b1afe35cc601870103b228ac53f8b51169e046408d89748197558cb3780ca805300a4b3840cb93c20fec1f8830f190e3424b29825880ab116469740298cc60fdc33483f1128e1c6c02a92f12a8200a202ac05f128e1c6c33c8027033a0fdc1fe83f1070602ac02a93e30d5e1184231824b099209c4c1589cd187230fc626982d188101563d7965f00be251c1fb83f1070602ac38d867915ce1ab433796b50f521ebc6aa866307f6107ca41953905d61dec0dc84c50cde0fdc1f8838301565ad43d785b7004e007c0e386ed103227344508c39187630fc62696c9188100a62f9973c804f00a40f5802700aa017c1fd83f703364cca013c02900aa017c0ce802727c6198c3378227043a02ac1a4801f06fa597c19381ff098e27ac0658d55003641dc003845c844f0154013805f2cba1274acc9684843b00a4013805f033a4f8c33186690bde35540f5c01b043900a602a98090052004420340cb80aa017c0ce802727c60fec1fb83fd07e2032c0088cbf1926172c66640cb98e231642e58c7e8053009c1a4965f0196015402f819d27c6597433186690336355415785ef015607fc014845d01c6153464281f68053198c334805f033a009c9f18349055e35542f780ab094601541fd83fd004a07ac1138028894727841fd83f1061e11f61558a9c88bb198c334805f033a009c9f185ef01560d0c643819917f22fec5f2816f0b8e2bcc4e1807d1039089e23e8349004e597c331866900be06749f182af1aaa17bc05582032cba321c17a845d2b162a7420a822688fb015465a800717d1117602a8cb9000e2fba1a4c055004e017cb2e849d2d090c9e02f8055152a35546248c87033a31142b2802727c6311cb2e846f055e506c61c42af80be35546414227855e19e210ec055043a2f9c0088bde843b01541fd83f707fa0fc4003800518bd032eab1942280af198c0ce81990cde601a02ac02700be06749f192d1157500be3b6874a8057321c1fd819907ee0ff41f88cd9192a334467084b902de095c5774027864e009ca26802b0016000c3688bde8057017c64389e10cda198c1fd819d03320fc40cd8d55260e00ac188858300a900ae983805f1aaa1a144a38003005e00aa02ac057019603bcaa28055132500be0cd80e30a2a038415d930700be355464389e107f60fc4177830f00362fec5f782a5117a4aa4b0d8bf48057066c07080e30a2a0aec62b930700be35540018c8713c2) (ReplayFast.packedGroup 6 0x307c19a86dd00b6263a06cc02700ae206c429882311f607b42ab8029027a017c0ce819b1a6632646aa8d2f18da116423780611a125664ac487af0a2a01d406c847b183d0186488805f00ae089c1028c6d0aae08740308d330a46352c34081f703da00a433186690336096415d80d50586284465e85ed037208543d74259804e207c45e8029054e091e1a1981080c331b414f805f190e27841fd819907ee0fc40cd850f0d961c6c6a582eb06220182113c057040a31b4013881b10a607b42ab805f296e140c6a586cb1a6508761028c6d004e206c42981ed00be1454a5b85031a9614f4699420580be066c6aa8d3328d2038a0fbc029027a066c64c85030a2a038c28a8057190e00a409e8c990ace353c14f81ed004e017c1fd819907ee066c63685231a961a040fb943f01e62a9c51082e7159e11849e541f780ae321c014813d1932159c6a785231a961c4402f86810a2a07b40cd82bb01aa0b0c3a98a11197a17ac0dc83c1279507b602b8029027a009c643819b01e207b4acc8d0903ee3264411943f12220aec281851501a603a463641f780ae321c0f680292b32342407880271a5e0abc411881f18da244447d88bd2876352c970805f0d02107ca4185150a0634ca0f6c05f033a2ddc02b8cef190e03bc014813d004e017c1fb83fd183e07b464c88231032244445081f70496091c2479469279507de014980f00be06640b8848f1a7e087c0fd8ae5068617ac20241ed990e015c07780270f5e34bc0b8882308de212a0f5c0272526116c610405780ae00a4c07802726fa34ca02bc0570052009c0cc937d2a7e34ca0ebc82311f6111c22d40cb804e4df202bc02700ae34bc622882311f6563c22d4057805e017c6aa80cb00ad05de01388188197321c6368113002e2fd202bc02930220d0c0138c871a5e007c66b89b128860bd467795991a1100be33186690bda00ae9f58029804e321c4f0866d0cc60fdc33483f10052161c017802b0be602ac1c3954900ae353cbbf97411a65015e01496430cc619a4017802b0be600a433689e10b0e0fc41fb80ab070e5524643964b0686009c0cc819b191a032c5298b3700ae03b423e8bac81eb283c55240cb8056198c334802f0be600a433689e10b0e0fc41fb80ab070e55241a18027191a5a1c594405787e20fdc01786630cd200ac2f980ab070e00a433689e10b0e321c1fd81990336294c59b8ac701da2eb418a82ab003e2e940668c36805700a402f819d27c600ac65880571aaa353cb4680ca80af00a40158d4f196200bc6c180271ad2172407a402b80be06749f1802f004e321cb3986971aa2208c34c891119ae007c0158d55271234ca017c0292c8a558c017805f033a4f8c02b8697190e009c411802b122235546998567303a140202bcc8700ae05bc02f819d005e4f8c014866d13c2198c2c380270332353c61981d701963554b2597491382016c0508059164e30145718745260e006c672405780522992017c029005e5974237956314ca00a4013882311f6015c6ae8d4f023312d422b4057804e321c166881f117a075c41188fb0cc600a433689e10b0e1a5c697884d08b234cc2db81432a925234684402f8052591402f802f1aaa00a402b95630d2e032e0138c3318a631f40ad81d681330aec996405780be00bc6aa9563005500be01785150052009c64380571a9e34cc64e8d2f0ace3c5a02bc029190e592c013881b254e14044cf402f990e00a433689e10cc6161c0178057004e02640658cb11aba51fc6b440cb8d2e0266014959280af1c7c285402f805219b44f086630b0e19a458f402b804e327451181d7188900a601480570132032c02f8d550cc60fec1fb866f02321ad426281eb005e0bb40bb87b127020c1c015402f8ce61c74365853d0a221ec43d3802f270107ae331802900ae0264065866f0232131435a8f3d005505de04c80292eea046402b80ab0f56032c35a87af0ce61c740dc82ab089e1dd2015d50700550466014809900be35541fd83f702ee5dd4aa4853d0aae07ac08c41778052015c02f80991aaa032c33683fb07ee05dc365878d259a4d4434280b105da5bfa015c19d03320ff41f8826d013a00ac61e41778052015c04c805f1aaa0fec1fb8557023205dc0f5d2e905d905de55c805e823300a402b80990232032c0138c87033a06641fe83f12dc63cf443b82ef04da0274a1197492caa00aa08cc95501971794bba956f00be10549804099859a015c014802713c219b433186690132032c2f780ab06860df408c98148197026401480570d664c8c4f083fd07f60fc41fb866100be1c746b280270cda1a04342867d0f1a33046b1933d19b6468406540998052015c04c81eb02ee4c0402f819d27c6017c3428027103e224ca768695185e35bc3648cc683d7017c35989e10cda198c1fd830715721e342c0932882ef4c04065c05f033a4f8c342980b1e6e017c33e8685004e33dc60b8ccf196e032ca4b409980ae00a433186690bde02ac1be8343004e27843368663013233cc6ac927d19b204662c081188133198c33784c501560df49dc809882330c1c02f866d07f64b247e087ab15721e3204ccc8701560d0c01385c72de627841fd83f707fa0fc46278661258231142b28bc880af00a438e802700be198c1fb866f07e2026408c840506860e2496692f1040a015c2658177191a))) (q (ReplayFast.packedGroup 6 0x1326264822104324202264cead04363a9224cc61f09a65f4223ec47d0122024c56c447d95c2023c5ab447b84fe58da1f2c58b0cba19ac0ca855707ca03340678b6716b62d8c5ae8b690c3a050c2d588090cb2249c5b5887f270a209c475832d0d4a05a4165805308f604942b5843c87cb162c335847d07ca00942648b870932202406280c700a64b74314862515ca02445c244c9804a162c33581950c3a1324509865900a621fc063931f0f962742264c11110122dd45c581430b5603a40ab8c5a87cb162c0ca84c90c3a132c32c880907ca2dd40a193cc899721fc9c2931f024e0c945ad44c98b1619740ca8b7316ce2dec5c3832510124f34093813d027e218c9c2953b10521b540c58b8500ee02444ed84a3851202ca23ec58b032a201c196847d024e21944308961124e18745bd8b870d4a0b2c2b486da88fb201c3be85570b161974335802508f6014c96e8a130c5218945728499170a0244062447b832a0094063847b08fa1264300861d0946201c46b92db099203345ae8033139d132636680eb01de059c09e81892a75128e5bf803313bd12665bd803313b511f623e8b7d09c6274a23ec03309be277223dcb790066276222ec3f507f20baa22ac3390265111e29f83f0882b17a49bf8c912775056e005815b149d00ae88e857d0056053caa444138c6e18f4aa4441186f60ae2203c36902a11016115825f040d0ffe6f48e411c0637d472295b51c2d0ff638d8b8887f718e420d84e507810fde07080e30576145495143f187e2143a013c0272ba50fc601394388783009ca0b43b7804e5ff21cec0272fb10e36013951c870f009c55a4383804e571a1b6c0272f050d2601387d0866b009ca8a4327804e297a184c02728bd0bee01397a285eb009cbb742e7804e1262166c02710cd0b260138770855f009c53842a9804e150a141c0272c4109860138f568477009c11d4259804e17da123c02704c1089e01395b0843b009c3694215804e569a102c0272b3d07de01395e683db009caea41eb804e1b3a0cec0272bc9066e01395d68333009caf4418f804e578a0bbc0271a7505c6013836c81b3009c9ab40cb804e2342030c02711b5017e01383b680bb009c3384057804e0ffa02ac027071900be004897a80570c249b7402980d65b0a013c199033a009c014802b00de11bc0a985b7104623ec22c802b0052067402f806f08de4f8c03687af2b320664013882311f600bc40f88bd02a20d0c157823118e2595c65f402f80ba00a2015c029048e00bc23780550cd219bc2538057005e0154013882311f611bc01585b708b2009c67994f119e6198c33784c52772356412b8c4680af017c0138c87104623ec40f88bd0052566415786b100c20d0c02b8d0b291a0a9c6ae81172d25015e54d802880ab00a40cc967500be00bc2478029301e321c0fb8027103e22f423780cb2b321adc02a811701b23434a468d6880ab00a4c029599301e009c40f893d117a066402a8d0d1ac635ac6b387c125360a9c3638cc10576084402b81b8822f1a0456740cb80be00bc2478029301e009c64381f71046244440f88a5289a06640a985b705f6358cb1e8cf481571ab4991405d9536342a02acb21015500be014813d005e07b402a802b00ba02acb31405d80520174acc802f1832009c6438199184205440c783431812007cb8d8c14805f00a402e802f302e0152017d68d005d02ae6438565019500be08b802f0052045c2288c82805f00a40138c87005e0e04b8080ab1aa616dc9be856500a900be331866f005e1334b63411780525664013805f0332603c6aa93eb02a216dc1a1881f104605c445e88fb022e05dc0c78c71054e5a4c161853d279632fa0c7c02927d616dc02a80272d3d05de02a931b1a1505c60cc801f190e00a40a88343301e566401381711a165c6c66c417180524fac2db805f02ee23d40cc953f0cd20fdca4187df004e27b423c845b00524fac2db8055033205440ce84ad096602740ff8aa31af1045e01493eb0b6e06640a883432a7e017c6aa980f2b32009c6208c4718aa207c41188bd12da0a9c3cd88fb17d61efc22c95df08f2313202ed56314f6558c02e818f040a307c60b8bcd0052009c02f8c870cc606740cc866f0336603c6aa84c71842302c25a81eb103e208c2db88a511f6055422b834329e207ec03c8997134e05c408b839d09b625720c7c05d183e305c5e69563005204f4013805f190e198c0ce8199031e19bc0cd8215301e35543d784c71842302c25a8b2515c207ac4de8a6910320a0c1ce85fd25da05a40438a1d10fa095408a83e8842b0174102cc23183e03666438565004e2794015405daac600a402f89e10cda198c1fb866f07fa0364c07802b0b0216dc02e824b099a535a0b8c027190e03bc0aec82311ce10a202ec055004e321c0b8815d00ba03bc9be868d1ac10366331866f0f5e131cac780d882bb321c0b8815d01de06744d5415d833a066c0ae8455066907de02a81ed8b6e00aa02ec15d00ba2e0a06ccabf13ae017402d8a8a80c3604401440578d0a017a02ac029004e017c0ce81991046206448888a101b2015c684959919de01549f18c1f02a20d0c28181fb0a2a086410f8cbd1a7e123c9e54057804e208c030405580ae34bc64380d90ac21574013882311f607b45ea8029027a06740cd80550f5e116c237807509a6) (q (ReplayFast.packedGroup 6 0x10e021828500ae186c1d583ad009628b454183a716b60fcc1c783f507d6031400e801f011201cc9a98adb26562d6409f83b30e76222a26ec61b16b618f43188adb02820ee61d9817c80970fcc1fa804b25fe00740624285875a0eac54183a716b60fcc1c783f507d6196c33286190fae185c3098b5f16ce050c18d887910f6218441482850772012c32643b995062d8c51683b900e6031a1dcc025009a24ec5a0428595062d7c1dc8b5b16ce01d44e7805b09ba0a140748e9d0f2e1aae3ff8b6c850b0a14326c0e702750a16012804f016a0a145a043b981921cec09d83b9004a012c5a089cf00b6137414280b4863705a40b3805b01921cec4e7804b02750a762d485b10e7504961d683ab014603545b083a716b60ecc541813f07ea17e432686070c022d8c5b38633066a015c5b285ad0b5228b45ae80ef065a05ec4428861024a009401989cf011a0312051c3ad074e0eac5ad83b3150604fc1f5865f0cd6028c305860116be2d9c06c84f109de13945ae89cf16d22d84352807b02fa221c37788c70dea2db408ac7a30ffd028e26883ad074e0eac5ad8a83027e201c0c983f3071e1efc0b280a31106220496d88d502ce166c2c8859f01922d745b28a2d09da4f7414e8b5e814713443338b5b076604fc403819302fa028c96d88d70b3616445ae8b65019613d45b0807b139d028e5ad83b3027e05f40bd84d102ca1454403838f02d2059c064800b07b2207c51689530e56167c08a86dd014625844e784f709ea2da45ae86a50e6a1e120b2cb5b027e201c0c9838f16c6165c46b865925b620b40b380c907b21cea06ac3ad074e0eac5ad83b3150604fc4038193071e0fd40b28b650636035443a92db12fe220448e817d00ee01ec4e780c5004a1aac5b18597129e235c51684d500962d72355c3ad074e0eac5ad83b3150604fc19a839d16ce18ec5b6857b8f2e1fbc25c85ce86370eac1d6816516ca2a0c30386ab0b422d8a06ac3ab075a05945b283a716b60ecc541813f100e064c1f9838f02ce03242bd8b630e76165c9ee83d901d6035418d89ce8af70eac1d6816516ca0e9c5ad83b3150604fc40383f3071e185c19a85a1073a2d9c31d8b6d0dae167c51693dd01d615ec3b646d7875a0e9c1d58b5b0f2e0ecc541813f03260e3c1fa874509321fbc5af86f50ae32da436b870e82cb0eb41d383ab16b60ecc541813f100e064c1f9838f07ea16440b288810ae2235426b84d30ed51d4e3a98b5e8ae30fd41c783f307560eb454183a716b604fc1d98165110a246c2c883eb0c0e18045b18b670d5619742d685a9145a2d7407784210ae21d5c3ad8b6d0f461ff2355c3ad07562a0c3008b670bf21dc402b41658b22201c0c9817d02f601dc03d80eb01de273c51680c3018a0124029802500962d045ae86ab09aa108421e88e90eaa4b6c49481650c0e0324a5c8b628e8b064c4c1898725b62224415816902fa136402980770e891dc61d683a707562d6c1d98a83027e0e3c1fa86310c6a2d945b6875b0ee21fc44c1898725b622240be817b00ee01ec07580f301de273c5ac8a2d01862aa402980c902c91dc61d683ab07ea1bd43868b688edb05ec44192db1102201c0c9964902d203242a8876d11aa166c2cf8b5d145a103c09d8b5f0096016c4e7476d89aa134c5ae840f16bd0cae39e8788853b03ac1d683a707562d6c1d9817b11064b6c41688810cd613443338a8303260e3c305964902d2032402d89cf09ee13d42758b6916ba2d8440486d511aa2d942cd859d16d628b439e86e50afa154a0c5c13f02862b6c5b38637031503561c7888325b605a4029882d11020eb41d580d50a2a1cec06483f307ea0cac09d804b16ba16543b6865910120a745b4476d875a0eac1fa84db09be1dae5af876196d21d4e36b9476865719ac2d985b10b4e031c5b58b5d16ca01244038b410daa0cac5b088cf2bfe09ec5a943d996b60ecc09f819107e60e3c1fa817b02fa03ac03b813702660f649ee866b0b1616c45b58b6516ba201c0798b590ea6273c02480c31682014c19586ab02d221e443e887f104e0fa436a878304f62d843ab875b16a657bc5b64753900e2d6c1d9813f03220e3c03c84e116a6235c96d816901462364195895b16811d3626d88d725b605a4029805b0e8b030c4e7473b8e7628b40678b628e7703540668a328637064426c807b0c5a0c6a39cc3410b664bf2397c3c703191c5e02392fe8ddb18542768056805313c401446e58b660d043c446e18ec21fb236ec1950b3e20aa271c7690c762002251c4e309451b4e36e86d322be088476446dda1ce3acc10f90d68da7086c10c8eea824b03bc09246d18e3615e428946cf9e7e44cc88246c987460f1402a46c3a52e4a9c4b582a70a061cbc3cd46bf834e58d420546bda9ae19f4302806118011a5635b955f0bd60e046be4671ac3e01541ba836c8cdf14cc2d897e70cea10721c1c53d070519b6004800f1b1919a61fa83eb04e6081a331c4e700ad19861cc81648bfb17dc7098e15085e38622fbd18b086610e48c445c39fc63fc47cd8fd504ce3eaa2ddd02f206a158c818458384361b0a2b4c3b70839157610c800d2979155600a938b0351150e7de821f1d1114a65e281668a4f3ec4161908e8a37146c16191b28a373f6c16290168a2f142c76c83571d5d142e1ae83591d4d132e860821b2109) (ReplayFast.packedGroup 6 0x65c4a589cf0e06248437a8b5316c211f4aff8bb504e1030e2c581930b4a16cc5b28a2d0e76189c493865925ba218443f805302ce04f409f8adb031203ac09080250066031c4e7409381660eb41d5804316ba2a0c1d38b5b071e0fd430c86170c262d7c5b18b670b2a030a048c3ad0756010c5ae859b009602cc54183a716b60e3c1fa809100ae18643098b5f01862d9a048c3ad0756062c5b183a716b60ed40218b5d0b3602945b484df01662a0c0c9838f07ea0fac332822716ca169c516873b04f618ac3178b6115b602445ac875d0b8202b4144827f12b2273c5a992db0126029c0b3427b865a064c493872b25ba21841448053024e273c01280c6844f189c3ad882b130e25843f6877f0f1e1c9c3ed418b875a0eac0218b5d014a2da426f804b0c2e0e7402b8b650b5a189c3ad86d9145905f61d683ab00862d740528b6909be012c54183a7071e0fd41f5839d16ca16b41f28a2c82d704049ee40d5a3960d648a54091ab4a120c048813d139e00cc4a740c389b6064c0a18797093218843a68b610cb201dc43f882d077205a456d805b0122273a059c3ab075a20245b480a587ea1c3202fc0570fae1ffa025c3ad0756010c5ae8a83074e2d6c1c783f50cb61974326804b16be02cc052880910062da45b6864300be18d45b08b6702aa114c651978f08c902ce32e83ad07560fcc2ca859b16c62dac054c73d0f19029626d864d0c36064c3a6865900ee20b41dc8adb0c6e190c3208b6716da2d843cb97d080970eac1d683a716b62a0c326861b00862d740c9838f07ea11bc02589cf014a2b6c1d980a9131202cc061865909be15c2061c3ab075a0e9c5ad8a830c9a197432d8b5d10062db402f86350c762d840aa8b650842327a059c65d0c360eb41d383ab16b60fcc2ca859b0b1e2d8c5b58b65065618c431d875716ce2db43cb87ec81530e3c1fa887f105a05a41dc805300ee030a052c64d0c36064c31b86430c8218f45b38b6d16c22d943cb8803076a135436a858f1056232c43f898706c2059c0b486e1054a501c41b88b480970eac1d683a716b62a0c326861b00862d740c983f3071e138402580a5145a16740548adb0c6e190c320863d16ce2db45b08b650f2e200c1da8421124e20ac4758987087a1a2c3f640a98cba186c32d83b3015201ec5b0805f0c722db45b2880301de540a054c17d110e220441488d507ce02ca052c38f075a0eac54183a716b619340218b5d014a059c06483f30096138430d819307ea035456d83d9015205aa06ac65d0c3618dc321863d0bea2d9c5b68b6516b21e5c40183b50b1e4f5437040a989c2197430d865b032601ec1ec8b611102017c31c8b6d16ca200c2c788d4814b13845ad8a830c9a197430d865b032621d443f80a912fe247413d8adb00f62d8402f863916da2d94401858f0cb1012e5ad8a830c9a197430d8025006628b497e813b01d603240b38875015225fc440891d04f62b6c1d9817a80870eb41d58a83074e2d6c1f9838f050a010c4e7804b00ae193414e816702d20324029805b16be0294012813b0e76103c55987d9095502961c783ab075a0e9c5ad8a8303260a1402189cf0096015c326829d02ce05a402d8b5f014a186c1fa80d516da190c56d83b302fa05ae0c5888681ab0e3c1d583ad074e2d6c5418193050a010c4e7804b00ae193414e816702d2016c5af80a50c36200c0b586370c66089c56d8b6116ca58fc06a84d911022dac46a858d0b262d8c1cdca2d0e7a0f720b5c38f07560eb41d38b5b1506064c1428043139e012c02b864d053a059c0b4805b16be0294029861b16ce1e5c0b585cd0b9e0e6c2288b65276a4c2c31e87d90faa2d8c0aa8523219905ae1d683ab07ea248c9cf816a814b002c02980570c3602941d88adb0c6e190c31e8b6716da2d941da87970736248c46688cb130e0d84370943e8763015c30d83b300f62d84065805f0c662d945b68b6710061e5c1cd8923123a233441688d5130e05ec2af87ec873717342e784fd08a24c2c5b1429d96b62a0c02b864d0c3621d44bf8881123a02a413d8adb076601ec0bd8b610196017c3198b6516da2d9c3cb87ed0ace173213dc61b0c6e190c3208b6716da2d841da857a815321d448e888112fe21fc5ad8a830c9a186c0c984dd16ca0ee456d86370c8619045b38b6d16c2200c1da87970fda13642e6855b0cb1012e1d583ad0086273c54183a716b60e3c1fa83eb0cba162c2d785a30b620a745b58b65145a0cb4054807700964eac093805b10c62d7c0c5c82902d7128c2b840a9814e059c43c8861024624dc075818d15b5029e09e818a80970eac1d685b1145a16bc5b5832d100e168c5b28a83053a162c32e8193074e2d6c1c783f507d601dc025805b014e02a45af816b02ce4c7c09e813f16ce2b6c0c480eb0d9a18943138b6116da1e8cbb2416b90f221f496d886107d2235c49b83b10c4a2b6c5a9809b16c1012e14e816b10f620a49af95c516d1010e1d683ab1506064c1d38b5b071e0fd41f5804b145a010c32e858b0b5e168c14e8b6b16ca201c196827b004a031c062805302d621e443e887f10c224dc56d808f01222d4c5b0847b0c4a2da432c84d30ea509ee1968807279a4eac09e813f00a6062c56d80c7011e06240268b5301d62d041d8827b0735193609f814315b618dc5b3404387ea010c063801727c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c48180a511de100421d833f08422d9c5b28507290102961f5838f07560eb41d38b5b1506010c268805f16d213dc4e784ef16be016c30583f30cd613cc5ae80a3012613a45b0866703262ab42a8873d16d6201c32c86d50c3e2d942838b66812721fc9cf8169015e024603b80a680bf010c33584d1075a0eac5418193074e2d6c1f9880901222d9c300805f09e213b427289cf16ba2d8430f809316ca1b542c7842110fe249c98f88eb0192028c21d843d08021a94556873d16d5028e0128033027628b2049c3ad075602445b3804300be13945b0861f09da2d7427889cf074e2d6c54181430c022024335865f09a2199c0c983eb01264c7c06480a316d6166c352882b11aa252c48e88c70dea2db43ff878f0fa602942e640a3875a0e9c1d58b5b150602445b38093263e0324021805f09ca2d8430f84f1139e1804404866b09a2199c0c983f3071e0fac39e832b09c6154c3ab876516da15f41da86f52fe64cfc9b5811d1459024e1d683ab01222d9c021805f09ca2d8430f84ed16ba2a0c30088090cd613440c983a716b60fcc1f5887525b625fc46b859b16d60cac271875702ea2db202fc3ad074e0eac5ad8a8301222d9c0a18601008613441c783eb16be017c30e861f0c462d945b08adb09d6139c4e78b5d00b60a240b4953310f601dc4148b93016a00cc516405f875a0eac5af83a716b62a0c0488b670286180440480430cd613440c983f3071e017c5b580a315b602a404989cf00b602cc0b4934d16c9024e1f583ab075a0e9c5ad8a830086197c404809116ce024c5b68143032613d42758b5d16c2166c24c878f0ffd02ce404819300b605a4a9992db00ee235cb5b859f145902a6300819301924c7c96d88d70b36167c5ae93af1459024e1d683a707562d6c541809116ce050c30080430cd6199c1f983b50f2e18840498b6b0e7a0cac3ab87ed13064b6c48f931f0b9a0324052c4fb0aa5024e31083ad074e0eac5ad8797076a2a0c3008809008613440c983f3071e0fac0518adb01260324052898710561b742c88a2d02d62d92052c7ed0fde1d6c3ae86f50dee2d945ac8b6116a6026cad240938c421e5c1da81430c0213440c9931f015221d496d87ed1192235c3ab875d06c2167c5ac829f145a03fc188409190121454021866b0cce0eb41d58a83074e2d6c3df85b700be2dac048878f0faa1f4c3d18b6d076a02945af860b01262d942838553019202cc3158b6109d6139c4e7807516ba016c3528f011dee1cd4aa584fe81670eb41d383ab16b60ed40218a83071e028c56d80a90fda1d5c3ae85bd02162d62054c60b09a2064c4c1898725b620ac9f7859b139e13d45ae40a589a213c427684e5139e2d745b082890d4a18ac4c24091875a0eac02f8b6b0086197c268866707d6024427884ed09ca273c5ae8b610512166c35280a50fb61aec24487090bda250c27d850712322d9421086250ada1d5c3ad87fd16d902961d68043012213c432f86670fb202942f6853d00da1292052c09108c21cda048c3ad0756017c5b580430cd6197c3338a8307e60fac5af860b0122029428385ed0ffe2db405486470b36167c0518b5d145a4ebc56d40a98a0e010c335865f0afe0eb41d383ab16b60ed45418b5f0c16202402184d103261d5c39b846316c218ac9b640a58fb20eb41d58b6b0086197c1f58b650d56024e2c888090086134433383ad07562a0c0c983a716b60ed43ad8627044e4dac35286f516ba139c5b04091875a0eac5418b5f0c16017c5b588090dfe010c32f84d10cce064c1d38b5b07e60e3c1fa83eb0fb61aec04887fd16da0ed41438b4101261ba435886af0bda141c5b285910eb6189c051936b15b61bd437b8b6116a6026c13840939506182c33584d10cce19fc33e81f1155a153c064850701c22d9402485910c4e273c02d92dc81231bfc335865f0cce0244aa686750cfa153c283967a8123197c33386770d5e1ffc2f685070ee5017e021866b07e602a2025c4e516c1010e1d583ad15060fcc021860716c6012c5b585ab0151012e1d683a70756012c5b68a83008618045b3860716c60cd43058b5f0ca219142fc838f07ea0fac0928adb0c6e015c2d485ad145a1d841968b5d16ca1d6c5ad83b50d4a0b2c2e08957051209fc4bf89cf16a64b7c04786f504e256cc5b0404b875a0eac54180430c022d9c1f586350229010e1d683ab07d6012c0488b6d00be0eb41d5809116da010c5ae80a516d2137c0258a83074e0e3c1fa83eb012616942d98b65145a04541f24093875a0eac0498b630b1602445b6804316ba02945b484df009602cc541819307d62dac35281210cb2235443f891d018e2d943ff83ad07562a0c1d38b5b0f1e1e8c5b381432f95031e1d683ab15060e9c5ad838f07d6169c516873b01d24c7c06387a316cd04861d683ab01222db402583a707d61ffc40087a316ce18743118b6515b615dc0ab8188818f1ff41e790130eae1dbc05682b312b23f6496d835b02cd030e08a8b6681270eb41d5809116da012c1f5811502f902461d683ab014a2da4025804316ba024c02b80910b562dac352818a8123012c04980570b160eb41d5804316ba02945b484df01662a0c1d38b5b071e0fd41f580c316d61a9404886bb0faa031c3138b650b4e28b439d80e920261f9c3f480ad2a5a1c0a063c6bb03260fd41f5882b02ca) (ReplayFast.packedGroup 6 0xfa47968693215a42fc21d908287d30fa4349840f22e248b4927843b896a11d4a7e440f881e1086346925c881f103c3469232881f12d42e392f7257e460a1f4c3e90d263dda1f4c6931f1e3e0497b8f9286cf5e5ca8042b387a65b5458441c18d2247da09cc3d307ca0a2c02a83ad04760a0c9cb81772daa0acc18381c102721fec25486730f7509b61b3837d00aa09b41f2c2ff2fed0f6605095ab102d0d4e3908352879f10a427e845a87731ac4aab432787460c9a1dac63309ca015a1d9c2292bea01521d8c2d52fe90e9e42d92970eb108161e181b9036e0cc4102439d8b565e921cdc6b315710e3e35982a9081e177c2354361802656721a9c37d05130adc14482b8867f1c6c288850f0ba215cc02b42ad8a7e4b5c33b867508d60ab420e432b82de159499c431b8bce121c246853300ae0c260a982cb8c7a1904b5442ad881e1444286867706110aae23f95be853b2dbca6c8633092a300433e8353275a16a49ae8056853712e423b845685130cbc1dd95a12be205da143c2ab055a5252142c41b083a13941db427f84fe10bca59427fa88e428213dc1530e5e055a113c0e7003604ea0efc5b72949065e084815882d70834105837506d205aa0c5c3f507f20ba20c4c6890d2647fa0bfc43903b24e920bec5eb2bb105ee92982c521e905d687182c5240904de33a85e7026e144a0b5c25f00a905a624b807282cf1754a4241658a7e533a0a1c541299d04ee59f80e2826f19d433985e7024b0e3428841218b4e038a08fc5e50a210476319880b0832107c2738675098e045628785d10195042eaa4838d2ee900ae01596232239041e15b96a702ed0406390937f0692211207fc85d110205ea074c1072851031e317807f0dfa05fa061c4d70df2047c48784c0816b18341d081688167033433040af87d60fd413840a9a6c20a2c1f58270814f1f741d695ea814b3a942858eae814714dc20f8537012719d42884091874e015202fc7150a82143a025c29b2b8901262ca8403125d010e00c83de806b0eb41d583a707e60e3c1f58b5b1506064c02184d10cd600d45b1860700be012c4e784f709ea13ac2788b6916ba2d845af880908060244064873b026e04ec0578025009224a45a087550d5210fa048c3ad0756010c02589cf09ea2d7401a8b6309e22d7c20184f716d2202427583eb071e0fcc1d38b5b1506017c303865f09a2199c0c980910cb2249c43f891502ce4c7c296813d16ce13ec2f785f10f4e11a2048c3ad0756010c02589cf09d62d8432f83eb0151012e01a804307560eb454183a716b60fcc1c783eb0126012c325809116ba13b427384f316be2d845b4805b27de18ac312861f051221ec5b68b6516ce20a43d184e326be0f3c5b5807716b20c8405383af146d02461f5838f07e60eac1d683a716b6010c01a809300962a0c02f8b630c0e13443338091014e059c43c887b104e245447f86ef01462da414480a516c213945af805b08061214296853109021aec39385bf0fb62d9c3d186a116da1bc438340a58086197c1d583ad07d618ac312861f0c5a2db45b28b6715b61e8c27195a50ffa2dac5ac875706420b2a051c38f075a0eac541803516c6181c1d3804301260fac5ad8091014e059c43d88ff10f224541f9804b00be13a42778b6116be18ac30f805b08062db45b384850a621e8c35d872714e902461f5838f07e60eac1d683a716b6010c01a80930096197c5418077012202a45b0409189ca13a45af8b6900b654c49f7404b9506017c5b186070cbe13443338193012203a40518b6910124b7446a865900b6241443f8b5f02ce4c7c276813d027e029c5b38b5d15b601dc0c48101163e2d94228804b084212fa051c09f15062d8c30384d109e613bc5ae8b5f00ea100c02d92dd08323072048ca8300be2d8c303866b012204ec51680a310122f845b4803309e62d72051c66b09a2064c96e865900b621fc5af816709da029c5ae80770146534a048ca8316c6181c2688193004a02945b4880912521964414887f094602440b340a5813e2d8c54184f309de2d7420c8b5f00ea100c02d8e8e8127027c1f5838f07e62d6c541805f16c6181c33584d10326032439d8137027600940528b6909e613a42778b5d08322d845af8075080602bc02d8c1d01261962052c73b07e619ac064813b004a04dc07583eb071e2d6c02f8b630c0e13440c98809014a016c5af84ed09ca2d745b080af11aa24a444089190eaa0f6456d810116ca108421d85210add02be312862d16ca040456d40a5851220245b186070cbe13443338193012602d432c884725b605a409e813f0286029c56d8b6702022d9458f862509862d8202fcb630c0e19ac32385950b2e16642c68b5d16d628b45b284ed09ce13d427984e316be2d844e78b6916da0ed437a805f06364fbc09f80c902d62b6a02fc87512fe1e2c96f403580860eb41d5805f16d213cc5ae80350b3616741cd8b6a806b0eb41d58a830086017c5b484ef16be182c2748b6109ee273c32f84d103260e3c1f580a501924fbc43d887f105200d432c80a98c56187c0618b6c806b0eb41d58a830086017c5b484ef16be13dc4e7805b09e62d74268880707ce2dac05a873d03be00d45a040a5875a0eac541804300be2da42778b5f0c1613dc4e7805b09d22d842798b5d0cd6134433383a716b60fcc1c783eb0146)) (q (ReplayFast.packedGroup 6 0x4a0c398970f20ca476c00a8675102e206444b88a10e9a44ec0e682512eda06fc15d82ef25860ad415091aa8e9b5c1c39b88e511ce41948ed80150cea19cc2188649081611bc28a8469095a10a42ab850f249615943a2c02120c11cee72d867b1cad1cde83297bb23b51cc600f872ba2761c3e34d9706820f19d43398bbb020d1c2633a80150d93206441188f50b4f2394a47407b8b4e01ea048c3c5012116962d284f100f519a619b86c8889708d4334406b80d6112a371c3ad0dc65b62381c33902ed1bfe01f833325f9168e27880c0813b168c2c040298052027237ec67506660ce415a46f98d064e1a37bc06d00de084494546f5a1ca19fc90546ef8972095c95f46ed8cea19cca4946ebafa64d8c17f80548dcf11e410f93fc89ef05bc08984f728f10376002882301b91b8612b97148dbb126c20c46d98d2245e218bc21b062d1b5ea7b83e68dab1a2c8e446cd86ae5d9a35fc2c3253a556a355d0dd0cfe470a354c0071bad1a96a7b86508d43208c40d943f1222214cb73466da8f2214caa94661abee1ffa22ac6852d9e115416d92ff083900c64e2946713c600c451a42538cc2094c79d4661a676094412b911a849b0fe41f9824d0f3d04ee09d80e68a2f174402b43e7858a19421f0c7ff0e322002052c517014a3b141ad8ed28327064c1f383e126950a2e145828f00d919661ac87c103ed194e23b97188ca3076400381a68c9b1d04bf1446387de118a325c5472a09164e2f4859284c70cbc131464980122b321ecc00307b10ece11783b28a530c1cbf243a1874214a2323c3712de90efe89590d880971a1402543b5877e0ed2322c5e70559047e38f811e8c870054336421d85ca087208dc67d023518be00a840a8c5b0d8cb7543b58c220ed2315c5a90dd90bd6b0f82f48c4f1ddc31d877480970f6c24e824302be0f8c025932f0c4d0ee612f83b8809b13d402697788c4f5e5c9d6839f101a012c37544f38026044c27946258d26454219ac58f0669188e34990b68c431a4c841461d8d2642b230dc77b0eea301c2c7863d0b4a015a30cc6b72a15184e27a80c08c1b11e4665426f84de0a3caae82728b83170410c821b1d01182e10c82211e9504862d0812084a7094c7af45f9802a58aa2fad06d218e479413392528b234a6c16285911169094e1298f428b7717cc8cc93e921b50cb6346926682470cb409145438a86086410d8e968a53192430685288ad716ec2b591290aca44da2b5c5670ad644822f9c5f305860b147fc45f3ae4a3ee22f7c2c3287d167e5a489c9006628a207ac63b2e65031e1e9817680f71844318805680f3031c03d8b2b00f22e5203dc07b00fa2bc2063c9ff018e27a2079c949132e263403f899081e303d4aa280f301e228120bfc00902fd048e056859f277a048a0fbc9ad054d067629f872307e106660cc8487091a07dc0ce92e68bbf1c8c47d882511e2223410d93128bab18c42c386650be5041e1bd94dd020e08321e7c82311ce23ec1e789008b9f171cb57430186160c0402a413b8276143a232c6b30bca11922e0ce75043e3ce22dec67d091e535c353841f0836139c1db41e780aa0a0c0f381b083d719fc5da81eb29d116ce819868d205d0dde1bb80548b3b0dec15840d7800a035a0b5c3f3046a05aa01ec009105e223446e803d02221afa2cbc42b2a9d164e1c094e102b202542c94595844211e4329459387a2568a1dfc65d0cca537a076cfed20123f7c7d182671f65012626d86030091031e50189bf133227bc1df80ed018d164649687308b1f197c33585808aff121c02b438f8d66542c9d492b309ce0e3a2bdc7130d5a4a3a2bbc5db0cbe196ca0984670d5e12aa2b8c53d2b8515be3bb877507925d6224cc7c1093115b6183937e8abf5a240ab455b8ce619dc3a842f98b320be22a8cf3d060e0ae405897e48137190404d8aa08a5b1c6c3bb9589089e0ad2285c71f088d13fe21880090852116c2ab85b70816145428644fd8c7a1cba27bc85b01ed13ce016803889c74acc24884e18ce611a226fc6750a1d0646676869319f505260c9819102911376ab2846889b30b14a1f44d78c2a015a0cac1950322159440b90f701ed135616c963889a70b6449244c78b8e23e4954925e89872c8c17444c1916e0fdc87b950c897f05bc9a343dd87ba25f2254c2d51249128e3498db6893305bc58d4489801210fc00484858d1a1a4c72c4483a63206d2240c68b1c7111f672f868d1c7511ee1e183cd02a1118e36483d102a111863468e58887f5bb4718443b85c20152207c68d1cb50c5e1ac831687d3078c18081c887631a346cc43978d2e0d9e3468e5c86231a4c70542b3802600246e082918d26372a136c26d0026003c0048d8684db09b46df80031d1d09b600580051b21098e18883eb05d506260e181b082730f4cb6a83e502721ffcbac87fb0cba0c1c99e83970f1904e615980b107a609b43d582630fe604e41e982b304da0a3414887ab0f4a1b9c147837f01620d9c0e383b12f2e44d40c491c5242a48748fb96bd1fed0626bcb9135038e06c41d882bb00da0fa428a97750d12062480791c087d31a2480096e91dd2470486991f286cf0acc1be83d304da0a4409c87ab0f4a1b9c14691352daa098c1bf960901620d0c12783672fd25524288911d1e7a155c28a801b05aa1a4c3468e5920c628ec806436786ce) (q (ReplayFast.packedGroup 6 0x45248da835d21191b2e25a815c8a2f0c1c38e856d004237946eb8e25003e0ae470d8dab06860df4ab08dfe826b5f9c09a44eb8ee655b43bd44e98ec24f6219fc71b067e176c28844e787921ffa134c26927b113862db972c882f13a4a6b40cb8d0214f436580cb082d137e1ad82a684d7137c29f80cb0831046e33e86af0236181413586e8875b0eb428b806f09ea13ac270841a875b14cc29b9549070e5a940658784822b106420f84e7022909ae1d6826a89bf14fc26f841e8aa7196c32e8552814717440514061ad8e018425e47858ce6106a3bfc6852a110a2639182888efb13c454c45178a66145a3b8cff51ffa1f047fc476f8ede451cb65907c8edf1dbc3b2835d23351dbe844835921551db622e83a9049511b633b846c8ed74cb4ae8971c8ecb0d6c1ab91668ec319dc288429385264f7a3aec0cb2751195e32b87e08eb75e4402a4759a76a4f2a36ec057089a1b72049c53701261d6236ec5370db91d6629b942a8cc70f7c3db44418882015a232c57f0a6e1194331841a806b00d43f1438f8d020e3a3aac11301e515fe246857e8b4f23ec2d347538a460b1c410461b87be186a3a8c71b088d1d3634c8e288e8b002c00680031b791cee10f950e8a2f176c28b413faa7604fca064737801e5772305c60b001a000c6f8460b9d62001c6c845c18b8239dc3058f308e6307840f180548beb07840f1868305f60b8c02a45a9a0ae147c8274551881a4e3c46f82bb114250bca9544d985b241e2262d2b5271e224c28a88f928a25dd2211cecf1d72086c7844403883a5fe420d43af8bea46da08ac6750ce6100c26283af022a1442201c6752b710ebe46285a900ad0d8e12f836300a9073e20181cf075d100e33a867329ce073c26c840284a30aec17796e2844b147c2b3946c839f0944346868b084608940e786751dd63b547788ee70cf619f41838eef1db60ad428f801b05762cf46c9450f8a3e5ee2211c4230a1e5ecc77845258aae3372287c68b04a1108e211850f1dd619f476d450f8846590433e842d8d1a3b72211c2250036073c2878525002a08940108675060e3cf459a82b90576007c1a184230aa21cc4368842d30061cec3a2874d0e6e4a1477481d91b251d3673f8b3d1b091cde00a8737250a3b2c0ec8d8e8e8b3a8459e8d888e773aac59e8d8a8e6f0054ab092851dfe07646ce442d8cea089418382b9085a1cdcbfd85288e6f2eec3ff85288e63141c343c0b11f8115461128f3d08460c1c33a839d003e10b4010852917360f7c9ed87768a4b1454211c2250cea144421681cf0846143e76b868d1da9108e33a8550844b0944347868d1d7d073e211867d044a073c292850f002a1a1a292c1cf08e21492343c68f1d79149621182250cfa1a3476d41cf839e108c112867b0d1a3bba0e7c525044a143c34381cf03b22e9c75f46878a1e0b1494245f98d123bb2292c68d0449143e21182250cea19cca7384d98d1a3aca211c4230bf2366c003850e8847108c29284d9075d14961d785f91b36149415086a51df917e62fc8efc8a4b14942878efd08462f446cd85f98d1e006c7614525a936108c94d83ae8a1f100c75b868f08e23b0a1d7c3af080511c600d8488885b19ec3938423837e0ebe3468eea86cb5fac1d597d285a70b4c1b242519dd2100c77e867d1dba00540df869b1d820084750801f003639fc6cc802f1dee10b42118ef481f705bc2b280fa844b08942018efd0cfa3b7445e8015103d08962018efd0cfa3b7400a9283037e100ca2b82c5054e0ebc77e867d1dba30ac61392b52eda0a041c9831d26b622a411282511cfe06f400f8ec084a3100c77e867d1dba00540df82c50e4e207ca1f88932eda06f476080211dd23a8412884711de911ce162831684a310040cf80150d0e1aec128442d859a3c1409b8eab0ce610b428a948708de11a423584ad0b6e2104b79824f06860d741078eca885b19d4288850f0b6e155cb79974906860d6c21644719dd206fc201801510462444b128ef7026e3aac3e68ed7026e3aac33982cd02163c142db835d2de510b6a298ed688473bf433e8edd080600540df882311ca23ec48888e70d363b040108ea1003e589473f801b1dee12d427f8d98880719d43398efd29ce3ad2128c42308e611c40df86750ce6207c4118321112622f447388fb11ca3bdc2168c2718563bf4a738eb528ae4a6c1629281034e0bbc1d78393063a0a0446c88130962226c12884ff10920772190c8230a3e2402128c82311ca23ec47384ff1b320c840df882311ca10b440f88bd04a24a6c29243218cea1454201850f0aae0572128c67506860ae40df869b0d2e094419082c50a4b0064ade4321903e254ca1f82fd8e660ebc19082fc885b1494216840a84a3006c75d41bf837e5864398970f2e0e12d483291db002a17e4411825124961c3e1e78403120109460df96190e625c3cb8384b520ca476c00a882311ca23ec473870f227613fc12845f9837e5864398970f20ca17e48ed44f388de0054940866d0422100c97784f28e5719cc16196a1250106feb83869b037e006c89d41bf837e45cc83291db002a1cec387913b0e56492cb83864908de12f42db979d0e891cae0df91730e6e2394473906523b60054b83867508621924205846f0a2a5b1c5aa850e837f1cac0df825180361cea0e6d29d256906fe83291db002a) (ReplayFast.packedGroup 6 0x3d430b8b188b430d0c1fe4587aeea5724aa445778bce144428985a10b0e18e42bb49b7a6ea021a2bac5e70aea054c1658109059209a2498c013126126d635794f4936711bc9d6457d8afa4b524d8c8a111ea25924d6c5c50ddd26ae036808902a11f2e3e595ae8987038c19c84c29353000c51746c38d8623da4d3c359134b53ecb1e49a18196535c353811b082e007c266429d8b7a0a724cfc6810e2a111a4cec54d27591e1640f821f2a51138e248956527c652fca8584f50f09032e24780a301950eb6b6380e30cde15fa065c0cb29ad045624883ad022a138a24dc49b297d266e2e786229333406480e901120291e6e3448d9c84f30a9c13c879a932f095c2ae46d9a2861b6241ac4771069265624b83b692cb535425c825712ca5c2a041c46f10324bb40b796f308a64bbc041499386d2081a4c8c2f70ace206c3d3946c931f0b94073498d843207ea490c823103e000447d88a5106e24824c5c00f2bc124ee17b893a931311d4b97498788fe529a262c4770a2a1314bba82bb0b6e54ac1a1975e8df7003c4c346f194ee1bec3788af5173205145c848d1801e23424c3c477251a53aa4c2c23104de4b4203ecae9161e01f44db43cdac1206141e6877a93070b6c02a45ef802217ba3fcd1b92fde1fe2085c5e7021525fe00a8007003638724bdc2c309bd25d62f393e692d7076421c803c92c30b0c1ad8ad692bb0d5cbb8487790ee00140058d9c92b70a645d14959800a38823a6c0070e9921de74c80031b951d1643b8745000e00446c3495789721b82354c6a91ba5255643a8fb692a343840038e2a929f253c6d380151b55253e00380091e65252e4a58da7002236924a5c007000a3c524a4c949000e00346c249499b4e000c73a4947928e38a40078da0928f000c0048ee29287250c6d0800b1b9d250e00180051d3524ee0b7835b0b9656a249bc6850a15190e2a080e689c311d4270428785fe0c0c321805507560a1a496ce6b288a406a191cfcb064520fe12b883e92530764add49238e462342490d39308f2551c03e94a691db1c54c1244e1a50e102204cc8bd114a0d640fd82a7042202621ccc71527ce150433d84e081670e64059476b8d0a1daa232c53308c9166e2cd88ec906b003c41a406180c2106a08dc48f0235118e1f68462923b003c637436384ca0d8a375c5e702a5190e1b986ea809f013c89642698bce09a2051c48d0145182e321860a92371adc08546ff82061bfa334c0092b990cd628383348b6316c49d74629851a19a207fc62901de03fc49b49198b964b122f7c2f70bdd1b6636c9174922b172cb57490f820e19e2482d42902a11a7634e88ce92070d745cb48ff8cbe2b0a477c2df0e2d23a63458ef091bf207c43148dbae2e188a46bc2c30a422cf246ac5152a2103d63d980f50f75234641188fb08ee522ca75485f858a217a466d5232429232e34b923e91934b5c7e348b7870222dca7044fd8bd2530ca9f8157021213f2381c15702a2231c2db83d10a061c0cb0b48c781ce52bc0ab43a1958254d20cbc3810bd2065ca614069800220dc411893f08f20884363928100d20b141d048b782ae05442f18aa0916712e4455c5b7258915eeb5c80f50af5164eb89821b2561065e0cb8592915316dc08648a78daa470244bd4f1028a4b12445c8f9117522262e3969e910f1c84981484d88f2213241acc6f106a5732442d0112401220e7fc90111fe910aea8d94ff085614542da46e38956196c26646958bd65c041c094e12a6a1b8c34a83d30f6d220629082c3271d21fe55c85f290f74374133902a90f31a2487248778e8a36340028e8890eb00549a0474b8a421d2cb704747903e22f41628747253521ae2f2871f25ad068e0d182a690d318ecb4e486786ae595a137c26f0415217e42f81a890c7224c45e951890bb1794359810a90a300ac8b2484b84365392424c2bb0ca1211e00a821908ee154241cc5b706861bba416c219283116be00d83070e3a4b2c15c87c50676113c1b7836316260854339841d083e13b42d7844c905711bca4148298d2e4322413c6932195202e0e58b128a4f0b1429348078b6e4b5a401c56326f9200625a87fd8b8a4b123fdc6970fb11fce21883ce8fe314841c841f187de0f140f88b128fdf006c6f34623add21a3431147ed860e34523f4c5150cd91f763ee87d921511f9e34890a48fbf513c7da47dd8d221a5c85247d98d2643223ebc6b506ca21dc14398028e97225445f951885530aa43a547d5893a4eb23e9c71b0a7e55ac09d47d18c6a13aa3e5d2a728f11f1638e856f05711f0e162851f25551ed6290959086930d2468a47b188ea046230fc4b509fd030e30f80c28bbf086c23a80150bbd0d26390837d06920ada2efc5df0aa2116428a85b72ee9058623b81608f5f0b942fd92ff26cd1e9e28a83a68f4b072c455462f86b22f421e0c7770c4e008404ec58f013a0f02027c2e50bf6013c9b3461d87e64c22287c4310a1d174e218862e89cb187484e44d785b6573a221c5d315f511062218440819b139426b40b38166033499247a386b24512068c0d10f4648cc25a920c8f4712ec25c91f28f430b0c3cfc35915ad1e7631a877a8f2f0fbc1fa83848f170e8c1c2478984320034a6347738b8a172c8454761a376466a1c6c71b0a220e3496a46e98dd21d848c090808ec30d641ab90c48dd3)))) (q (q (ReplayFast.packedGroup 6 0x2f4490b4531803614c42dd45c3837e58722ddc3a1087e518c24f8823117a254c48888e529a2276431187192e021ee42378669241d14c60f9843f28c6224c24f86232e0227242378491284a4ff4774449f800e25743e6921c80c3018450043a1802a001c70d406180c221e20cbc87b20e9043612789cc80c304340308fc70586006c0a4c1491c01043608680610d6a21fc00d83a100221ad455c8196874337043528ff2832f065c3528747241d065e3a38e3682eb38dc352920e821b1ad4030801b021a05d47f18e1b28c6218a0bac2cd0036255435a817505861d2c71786a523fd05d6166817d032d0436030801b12aa1ad408688df1fc50436030810d0d6a381c431410d821a006c4aa8fef1e323a440ba881911ea0e5431194f31fea26247fb4395827a065e01085c282eb1ad438f87470d92220a086c01b0a620b0c086817523e238b4290866d151505d6161895502ea0e84311417588ee0b0c24f90d3072a14848088f671c5e5b04900410d832e043448e8f64821b1c7c16190d30a2a14442db849f021a16ec0ba90111c66274c90a45bb9c6e3dbc4e9921c8a633fbc78c8dc1106a3fca1cac5bb1ff2471c8fc92050a4211dc86988db110105d638f8f191eca0b0c08690111ed50436006938d0b4d0186086806115063d14764801b1c02001c54491630d0215341c7841f22b211bc0b1c81911ea5cbc8b041498d4a4572086c06115061c2400d8021029204347b38e7b1b5a3dbc45b80070d020e3c79581d11ec9043600d810d02fa05d41c78163000e38da0bac7811ddd058e1c786190922429c82b84ad115212f2086c01b0d6a04340038ab91c6d043635a84010192058c08688b70c46509c46085c70b1a05d452796f30c0e0e5429841638d6a2a620a4c6b50e8e01a6003843e80c30184006805315061c248ad80210036207c81c8e01112626448b2871926061b4ca12915c80c31ad40068a830e12018400d80690e8e05243c08f6e8293003435a8747004204342de817d0f02429c71b9057242e05bcb60972907b1043682691f91322045c8fd406995061c24030801b0d6a0034064878f0e8e04347b7901100d23daa086c0210d6a043431194e1049e2ae471b921d097226a2086c81911ea21b435a84010192509c4608149168605d42c685c7021a293c2b084af02c6351449748858b9e41520bacab920ad01860068f67003638bc44291f10b7a480411093fd250211bc0ba868100c1221635a800d10321d1c41d92050b2a221254ccab924092a0e3848a8300362a64a688a9d04ce03ac45b8622953f1a247744a9d802a00846ec800112d6414254dc0211d3d2a668df8a511c5e000454bc96b23fd24760068e2d23e600b6016891c952b0a6c9014a8d804221ae9b990508e131c24546886b133e47e48f98a93858a1a946fe4a8d8e120b348de8015003638b4000896b23e5065e0cb862295170084826470980421c2429f8a8a8bf317e47744a8b8e3e006c09d4a89a2ba1b5c700470980361c24541c01b2296380400a8001150325ac8ae47098e3e1ad4aa187091eb6386c8e280072d5e1d1c2db93e7238d1c2600a8a810e1200043a39825037e25ac71b4a81802a1c2400087471c6625ac0df4a7f8d2629f6346906294f71a347824a7990364a5c34996572029275e1ab96c913ae0a9a53bc011000e373a53ac431131529c619689d894db1a5c5344a6badb643a2534d7db244d296e34b8a5a909b282c9a14069909a01a2533c00d000e3652528c01514a1299600680071b25298600680071b2d297e00880071b89296e34992708d8f086c3634a538d261a5c8f34a51800e387a524c4b32725291e460842727ed29163468a438d2648ca520c015000e387251fc6931c8528f60df932294771f348f24a379fd247845649150946b2f44519c68d24c9245e24e899c8a63245c2984a318d221a5c8b04a2f898e22f2516c69724f526361ac898c94571a4c7664a299c0219a48ae4a278d26279a512c38507461872511d0cb20e251fc9204a1fadb621e250dc693207d28663499184942b1a4c81e4a138d26284634b9184941f1a4c82f4a0d8d2648b2505c697140f1a3491b4a058d2641724f4c69313d1280e349901a94035e648cb49ff8d2645c24fec6930d1a45d23efd0c50fbe42424ecc9d9283d27c634691d693df1f3c90a49eda40e27ae348920290f321e4874432d8d261a5c19649e38d26278a4f4c69720dd150e2a18fcd04423a2a4f3c68d235927968f48fe922a21f3c8f049e38d2e49524f0d14b23960c5c8e149df9b823fcc7e390291fe927768c8920922b63fc43e7920093b74004344921322ba482c3e7919293b31a44bd549d785863e724eac27f0811274e00296ae93a3093c4db49cf858e19b243dc02110f5273625c96af102e16dc95c89b6939317acb80860509221b4a4e2c5152aa521e6b6d88788a4b044ca2185250cd9270e18384108e831f143a0852893830c1c79e8fc1259a19343e244c38a7e130c94c49bf8b6e0e324dec6b7061126ee35b89b98bce0e321d6c53f055a04742ed83ac8237032c08d43098bce504cb5d830909991b8e25e92e72d761b8a353c2f72acd105e332865d0bd9046ea6b86a70236105c26646398c662c442f842a98d021c443c382a88c2f12cc9fb44ff91ce23ec47284fe8af70d6cbb340f58d5a1c7ca3e85110af6) (q (ReplayFast.packedGroup 6 0x9543cc934f1a7a38cc82982f105ee25ac34e417f9c021374237817f054b0aec98483f907e609245d1417f82fe457214ec2f70ace130415241cd9f8e1c0c7fa41798742452c06a8179238504c61d091cb1c763ff4000896b2425036e1d082c302621abc5b785b7039a09a406d879f22b5036e16185212d365b84955890710ae22541ac88dd01b6556cc0c8e0084d30b0c06a8e1b17560a9a0e6d209121a472a098c0c9026203244ed89ef22c105d614e84910d02107c2a6813102ea3f1c7fa87091b8105d614e86810922107c2a6813113ba145400882c300421a8482987cf207104c690d91671c763ff410d800727e9033600d8061005a059430c82690d6e0e548008341019a427c0b5802102ea0844115813106860dd40ff81cd00aa0aec070833d06660722098c3bb02ae05442f08aa0819b18641a083a10d6e0084311817506120aec07080e7261204c4066434187421adc84991bf004205d418482bb01c24c241a08333114e25f4567439587424f4c35b874b29a1033628a8f1f2aca03341da95fc84d309a400d8361072a0e8401080010da60aec2c88241152e38ba120d6ad048116468df974d20890d861d086d684d348248e582670042416a0b2c061005a402c0b285910c3a09a4357849527b2429c00d875284d3402c00d826907421ee4162875313c2179c1b085750ebb054c165827a86c30d84239c34302ad0d8694d8361117214ac4508ff52d7e3f1a134c6bd012611cc85340938922179c09b826901261d74b52461d803600b430e87c3892a5594a6c4771967a45723a9d07d0c5e379a30ec061005a05942c887c320161ee423980610ea600840c58ba304922e7c30e418b87f2062c9844753858a27841d089dd0a3e0d841a1835922be3f1c3e087530d7f16dc0ab4361858a4a6c0fb88bd0ee21f0442a88e30d7e0d8406d80371c651f0e00d84e288e741f423990a28f73485c71b91630e13001c381c35902f116460b28061005a1d942c8801b07420cdc5b785b72de61f2441a45918d7a006c19bc5bb0e1238045e89162861308449fc81a90686224c1dd92a90e0505d696c972082cb0184016900b02ca006c53780610c3205d49e98591058a112435b80a729a20c2485090a31bce09fc3e081d917422d2c586833705d1164690790a713765ea20bac61925c65d54a68416594de402c30c817500360d6c94d88b5111a22f4a3182c50b76059471887c12eda1a8c2c84175a41e471c00a801b02e918662488619003655923cdc2c50da514c68558ffd12ea4822016c53100591ca61ac87888daf0b0c369c81f250222f4531402d8da6006c21f86d71d924574016914a8daf21ec2fc86b70e8e1b5ca68802d115a276236bd4d1005a5b1490546d380361b4a247c48f13391b4e53289d92f5a1adc3a3811725c500b6006802c8d83099c7d04669800e000446e946312da3c3c77f8df70cd2084423786c10e5117ce3cd8d9880c3280443c806112e1127e4e69202888b48740cbc257088a27320b2ce1b17a2471a030c0610f72065c00d81650742127c2f9843f202221fa2f9c3a11102188a24fc165093e188c1d085f3241e48347188257139a0d0c5e845f3874217cc0ba82c50d4a5bb22f9ce1b0dae471a0b2c6d3093e17cc3118011000e37040b28e2e8be7127c311881f1046206444988a511f64bb44b28e35243a0f9c906449f893e10fa0cbc7b9032e47c48f985f3237a37f400a843903b21a947a0937905760b0c28a811101ca3fba2f9c38310c505d671b81751e820aecb5685f28f73212c460819700c25bc442588830f86188c00d9011087e518c4118819114a22f44a994d113b2244447d92ed12ca1c643dc921c8f870d5c80885c70dde47143e1921c9107220c31194711152470c90597c511ae1a947a088d51fe922a610d928105760b0c00d821b03e6207c41194c7112624441a188c713bd220ea3888a890ff518c41188831031212e43f867d109521fe030819710fe5bc2454c3570b8e5bccba788a890ff21fc46dc007003610fa43fc87f0c46006c411881f103210fc441c8fb114a4bb44b292152736483243fd74f2df9218e54991f8909702ac4ec46d387064f4a298c01b10fd065e03081971e6a14c47b78f690da639ec166838f00363d9c7ad8dad00423c841338f2b2e025c14237884b1ed51b4e10c85311ede3da41cd90111eb63dac23f94e52f9114c635985311cf60b3400d8f671b5a001c3698f5b0dc35eec8bb46d38d7a12447b597012e9e3caa298c00d0432217c1a183570dbe3caa0cbc0610a621b8487286d3059a0e3c00d90e321ba37cc244843928f611bcb8081968da707cc1cd90dd1d66404436990e68dc31acc87582cd0036438c37090dd091248d2370c8630d661244a8580212e0212b481590750dc243a2369c6d308fe006c9fe8df290c7218c16690e290c74394875886321ba147c759800f1e825f02431ceb303e6006c6f9888310c641d2441ceb3000625748744863ae02272443145318a620b349e9487f90fe17e2298c0610a62006c44148c1802a5342454c02120a500ee050803a9107220c35986230bd6557cb5d95fd0999220e1cd83a1110340444ae8ad30436485243fc219087e518c44988a5284a5194906487b802a003476d45318a620182431c46f27f920d601090568e1356d4b648e370c0f518c45245bb9c66) (ReplayFast.packedGroup 6 0x1ad41f88e6d138a41c206bc96100421d1c06b9278839b07348028889200507364b081cd0d6a4904109c88924ad07360108747039a1a0408b810d92c20b0c40f88bd00420a9c1a1820f049e04349909070839b25840e680d78586207c45e872b054e55041a1820f049e043483640cd829a033436b8fae819b1adc0a680210e8e033416683830c32084c80c881725720b0c4b090731e224a040b7970901ad033635b8747029a008436b90190d6e00b408b9005019a3e7a10bc3830e8e2532109c7471ce225846e6420d9ebe29d474141d79cda495c3f991e8839b490c444925882f348f48f2861f1cd10536349802c826312d4a07410d902e4ae487e85ef29de12ec91f40cdaf26280a016c02d143d01a6071896701cd00b60168a0080c315342fd80e711de038a016c971003604c4034802d00c20434066829b14c903360a68061005a01a40988179021a03340e6881f103622f40eb83590c5e531c15382bb041a0e64222420d8436190c2dd41d780d204c4030802d019a04340bc81cd22c2207c4a997732d5e1a442db916527ce1c6c8b18511058a2f4428a8790839b0184016813102f23804bb98e34829b01840168069026205e408680cd0ede188c0a68a650742267c29f87d5066d05362e58b97103621bc0a681d702ff008481c4179819a459c71d800702f205fc910419785024f0a0bfc007032d05e68b3876f02f10436066817f039a04347e38dc1000e5dcc7fb410d83760044161810d0042207c40d9281250a50fc45e885305020c74b2b913f06b20d1c1a88cf11c0240e440986a50bde24aa086c2c30022207c942943f117a072c177965703920d0c08641cd819a1dbc31185cb039a3f1c3778ff6839b00444b040cd819a084a0bfd16723fa38ec7fe800705864a040bc83430ede07d44e6922082f35dc4910413180d205e410b817f041a09a412a8007103e208c0e688e505760b1409880e70a2a150490b949f238d09560348179042e05fc1068255053704c41d0425582fe207c41181cd11f638d416294d52fe238da106c17f14ca0834000883704aa3bb42ca92150d6223b43a3921c84ab208c47d881f12a65abcb9785b708de0a6c12a82c50e8e2f4433b8795298a144214dc53f25ae19d420f4255904623ecb5785b727ce3bbc14d91c6841b29946c9882311f638d414d84b92e5e386c9c9846f0a7e4eb4719417f841a09548008007103e22f4161965702fe4a0212ac1bb17e62fdc6e080110586008440f9281250a50fc6ec88bd05020c741798e352cae1a241a388d2841b299440f881b117a21bc01082550c46400440f88bd11260b0caad9657250250fc0e5834304220bbc0e4820d049e1ac44e6921504423bb212ac5cb12f615ec7cd421782f201a40308e3b000e207c41188bd11f6239415282551de609a4010921b20b6085ca4783092395085e00386770e2a085a184c99f0fa64894a37922684ab001c00088370b2a095490d42a5800e208c47d806900c23ff416192810422095490d82211de64884b97827988de01ca12ac0070d6223b410bc7472449068e38a8541027504c61c184c280e31944419892880d3006c034404d809a01c2034c21700d204c4717915b000e5dcc9014131842e018401680690262084c12a8007074238046e08359004209e445288bd034607ea13cc5c511f24aa422c937708de145407380e308320ce438b42558b8a207cbad8823114a22f44b68d4122c2244447d9665269e0d649bb845904f2531a10bc061005a01a4098821322ce38ec9108007104623ec40f88a52e5e265ca32846f0fd63bca109c1bb23fa34b46988e2d1fde456400383590c5e207c0009773298e1e24a7891f9117a084c10b821b1dca095415391f5122e0af48de881312d600844959757209904c60668131054a00443d0915a854b0b0c00885c5103e208c40d943f25024a1496288bd1222214c18e8281095e12dcb2b9377227e0d641a383510a32147467888d8819b00448fe87a122b101a600d806900c203348058179054a4f4c2e2881f2eb6208c9be92c51a82351448888fb095e12dc13481cd0a06116490a82c50b1a180c23a892e854b4f4c53285c52eb6208c776891111f618349bb94eb08b2485428a89b3238909a61dc82371745073645e889303520a9c0bfc211068610145d140cd80360334161801102f205fc40f943f250a22f417781cb12f6595c0e486230686093c24f417f8b8a0b0c008817f2eb61a94906417fad5e38d20bcc02d2de1059616185230f8207dc41080db86861afa066c0612f7a0b0c06d402d803600b40b280cd00c205fc1348179053a0e841528715039a1504010813a854b13ec7fe853127ce1d942db80212de6416a134c16504d205e6357867b02f109a6030802d02ca03340bf8131054a179c14e82692b861454161843f167a482c3e7915c854b0b0c3b782a7117a22d4a31888d1c02513c719429d8d0214f49594131858604c20bfc01b0c320e840bf86d30576190c800417f8c320d820bccacf13b105d671986a5241504c671d80db8d4a484a066c01b019a0594016806102ea036c3e18131074205e40e6817f24021c0c8ad417f83760084184903902fe5d3433b907d054a40e414e916506820d0c0ab81510bc203a430d43419c020a9c54088b486130d64bb9882310360004a6394f112de4a5c10d82170426))) (q (ReplayFast.packedGroup 6 0x68406e820d12ba5b24109803d096a4b1409885b727ce13fc12a90111cd909564338dc8807b084c40f88a52d9225747218431039a257445e800124822b4c4b084df007a400a109c95d104623ec1098255096a4b1409885b70ae247a212ac38323a1084e40f88a52d9225740e684b5258a56b456985b708de08449f38571034a28da106c20d10465ebc25a869309fe382a106c82311f65ebc25a869322a220ac22b40dd805a03340658623034203744ae882311f6095410681310425083612a895d245a257441188fb0042083212ac81f114a5b244ae8255096a56b44448ad308de08440d2924e84ab207c45296c912ba0736808923a81bb037431141a1805a032c31180cd039a25743e6835704a900f60d0803c84ab28d473441cdaaf6207c0e68693103e22f4a2b82c5250a0c74940828125360d141a78191037633fc46788af04b643f4010903c839b224c70183e722d503763499171111245b2065c02d01ba073413482911046239406582a104aa209a150c9d508de1622065c001111a0a84065825586b25dcc34b94c704360952065d09b133e032c3ef42a18bca4f9c2b890951f525c346f2429184d2073406e802d10364a5c148929b06b21a4c16690ca85231a4c8634269839a0334310802c839b03740168823103e206c472886f04d2257414882a10ba6145415288a52d920084ae185b70d2e1b340e642a58c9211bc2c48431103e1f344ae88bd000249e4569896109be068401e90188543207c4ae82a1114a5b2434b838323ce26d48f042a1903e2294b64895d0f9a0cdc51d429192ba1182134c02d019a27f2076c1d90075037601680ed216603b406e802d0d26208c00088e527f6425c2e985211f5e25ac85b4255a19226d485f424d8c9203deaa8979c81db037401680cd01da27fc4ae93c081db008440f88bd114a09344ae87cd06ae5b2415382c304aa03b4133869701ee073683789b520d103de21882c30f9a00040e6803d03422b4a076c35712ba09a4823881f117a0d5c15382bb1036216c0b797930aca1d0c07b85150222039407689b51fcd09a640f88bd054e0aec0e682410d2e47b48f5868d0b85095640f88bd054e0b0c15e825504ce377a12ac2691bad0936010862504ce28520cbc51f0ba503ee8a9917f2d8a3b3a06ec02d019a008435e80dd032e03ec83f90b1273642ba07dc6bd0042188434980fb0d0209542a6824d083d095618486a5216d03ee349825501f60b14940821b217d03ee40c88a11036409c26585650e864a040fd851501f5095629392810436132c7d687cb20490936959846f0681065e6e88def1bc637ac411856504365bec48885012502531c40d8515049a03ee15083a681bb008435e80cd005a037403084010d7a032407d881f114a0d1c40f88bd114a1af40cb87cd06ae5b24153906b05765ab43a14197903e224c349918307ce45d207dc81b10b6207c45e88a505220a940b787430aca03ec17982f1032a03dc1348599058a1f3494d831f25024a145f6834510c2065a06ec81f114a224c01080dd04aa0aa417c895d2d92493a154c727103e22f445282a912ba0d5cb6489d7054e5d34161899885531a4c15440dd903e22f4452825501ba0d1e4ff87cd2d92494206ec0dd06ae5b2428d82a681bb3f44940821101ba124403940dd9fa2150c06e852322fe08842114255903e22f43498254868313249fe8df71d550cde35e926e86130b0c7d742f99f925c348b742a98d020aa41618fce8553207c45e86a509be1a5c8c386b3264645e2152ce052d923932148cdd52d923772134c81b10b605bcbce87430aca16e417c80f684ab372c4338e0a849b0b0c6e54217800e00346c48a612fba299a066c0cd02f7001c016869308c200b20bcc6730cee111a066c0cd021b25e401640cd8c4604340a680cd004200b40bd824d0346207c45e82171046239447d88e702f1093601086b70e8e068c35b881b10de216c166906d24f21a9c2bd89bf24ed05ee016814d021a05ea106ca2302625d3482e417b804229f49e082672a010436311814d019a00b408683ad133e207c45e882311f605ec3e9820d058a137c536420da47a04c493c417b933e1ad43a38a32821b00b40a680cd021a05ec2fd86810a9a107c27680210f02083438896d7089a199432e864b0552129c59187e0841b083492a925720be24ec916420d9112232a0bdc81f117a00840bd82c50e8e137c134417ba47a2224929410d829a0334010802d0d6e16f43a3810d0bf6153434092b30f02093438b80e2821b206c42d86d3057605ec836816f0aca1d0c83d80f6819b00b406680d78022001c14840cd804200b40a680cd01ae095478e82c31b6e3c9c7af8f771046192447284f30419035e066814d005a0954311882301ae043414dcdcb20063fa425a84fe842f0b143a384df05490436010821681af258414d82a5021a035a152c6770d6a1ac492091e90d9249ca14dc96100420a6c134810d903e22f43958acf02190a6e1d7874704d31ad4511925684ab00b436b8f58842f40147cf82671fd107367f586c1200d03360a6802d019a073431182550706085c35a8db71f2e3e4c1ad8bd084ab00847938f8128fe3dda0e6c0cd029a1b5c78e40cd829a00b40668623103e22f40e6838304aa4064162874709be1ad480e42558706206c42980210586258406b86730cee) (q (ReplayFast.packedGroup 6 0xaec52e80e70a2a00845808f28819b07cc3e180cc81f70194b80846f0d6603ec16281650dc236c421897bb11ca546a0b2c6b30bd65aecb80955f2c5e39e4b828493041a3d8a07dd70108de36e43248f6080cb06ec03286b7129a5d8c6c09177142d01967a38da91e9e065c7a14039806a00b4032803901f6207c45e869325360d648f4832124ad03ee01c8065006a00b407d8165037605ac4ff86b72ec623943498e4f031756fc23784dc82d75d5428f8197032238445f68901058a225445f92b5034e4a6ca2b828107260d4418e868d11a50596016803523a600b401a81650d6e18920b2c02d006a019401c80fb0e8e455c0b287c3229d059601e8035058a1f040b28fc500421374237818b12662e8a07dc1bb01f605ac0cb81a10d6e27fa0d0c1bb032e1d1c4ff419788620b1457c81970a3e00bc287942d03b223944708559117e24d494d82fd28ad05ae190879b1c0903ee0b580fb0d5e1adc15040fb81f60b143a38217097645420b5c2c52c4e10b207dc79b1bfd00e607d8065005a00d401e813d1046207c47288a500720684349816b0ba6494c28a864908de1484134825509b909a610d928103f60aec1ac80e7203d05ae3e182208073207c45280ff0d2605ac0ea8255007249644c68efa84ab1abc9374039807209340108ea283ab367c3948e7082d71aec10d8221298e5b141ac8f1081ff47b44c68ee081f700b4a65802d007a00d407d80ff005a00d40d08693230600f401686b702d61d2c80c806900421454580906c81ff39447068e270d6e05ac3a58dcd09ba01a4010846f0a2a37842b293b681f7532c207813d01f6068413486af04b600e621880a100760004411864903aa20bc473891308de00e423484ad07b226a421483bd01fd068634991e481f71aec0d080fb04aa11bc25e85b7053a5b1412d429daf3a00848244255ad82096a0d0c6930341019601e85eb00ca207c45e84732535085e12a8ec6841b1acc99193490dd9019601e970108de00d4016820d042e0194b8291e30c92398a032c29d00ca1924770429d8d66367c71386972cb628f47374217805a00f401a820d0bd6086c23994c6841b5c04237829d041a5c1434a8e0d0c92454a106c20d042e45fa14ec6bb041a55ec10bd7010926557c2f586b306aa0e04b4a87e31af90836b80846f0d2a085c70640cd9e9e3e4418b8f98806b0834066802d007a00d435e829d058a1a347c683171f090a767cc872909c63a1201ac1f30d6617acb808605091a12442e0868d1f120b1442f962f006a0d0c3dd86970e323a1a106c0cd005a00f41068693103e224c14e86bd054a0b1431783e70352086c93142a5903e22941529275131a138c78442a58436531c1ac9278853b207c44986930bd65c04302846f0922019414e82c50352086c783429dae02124478540cd821a00b435e80cd053a1e6c150c69322f90a7606684e3058a589c01682918d261a3477f40cd805a033401e42698d2649ba066c20d019a096c30c957a84b71a4c78540cd819a1a4c9324255935250fc942824f150d085e76796c122fd083610682170d7a088640f8893117a0884162929b03520d6410d8e66844339c43818e62842f08342f586052e0212443498e69058a58bc940821b1b3508362718693034239a416286d30d7a38220d0c001111a39a416286d3035208846c7414d896a10c427040ed805a05344f340dda8aa545a01ec02d007a289a066c43301d900f601680cd007a001c31180dd1292252c4a78da9034236bc1068db9122e267c6da8db12d92131c452420d86ae56d494d8db5117a1f54263853f1b6106861ab894f1292001c008800d0d7a36d4ada96c91b72228c12d838f04d1037601e8015019a00b40d080dd06ae083410b838310ea29049f384b50b6e20740b78254842f001c00a821714a2290401097dd1bad085e10b800700220a4448b8dc314be5f74010941c8523001c10984b505221a041ab821b2d924c14452846f11f2107c45d854d14bd084e0038a3e841b001c00a94b104260d5c0038011001a083433e829d253622f445c88f911425c2c150849d275a14fc6e542a1800e00343a28a670a1604c46d1429d9b3e373429f87d4841b001c00883ff096a083438d86971cde56d4732420d841a56d4b648dcd114a271c96b421386ae001c00a821704260a745288a411c4e28bc94d429d86ae19f424e93ad0a2a0a7405582a11ca238f472a929b26e204c2150c2a1096a2604a3982c51ce10a8672487631c890a7614e86971ca50a7634b8e472f8639ba109c21307fe0a4672697dd0042377210bc021042d084e35d95b52d920ffc72888a5096a222a0d0c0070022003400a80dd0342084ca58825b933e0a746c3421383420d5c0038011001a005412d829104261a0415086bd256615346e442a18e8a123c6cd4291852240447114291871e40446cd425b83420d5c00a96c91146096c10982698d0209a424893a921a252fa134c681000e00343a28a611b4615342e486972e5a1c446d0425b800e00541cd94b0823b389c6cf8dcd02f21244a85853f023a11aa109ca5112a20cac12a41a1800e06841ab8007002a084c3058e271c462dbc94d85b7117a21c4366825580421aa2109c6bd041b1a4c73041a1ab6a103a06ec007062100f601e810c81971a347a4403d819a00b406586231046207c47d88a5117a) (ReplayFast.packedGroup 6 0x1a4c0cb81a70d2e008483741a78e420054411952312221a34b1281bf2601065e1a98a128293012400a802d13b21c74010830725960ae415d834302923c840d381970f89069e183871d05720d0c96582bb002a1fb40b28f4482930c1c01081490f8a21ac183871d05720d0c96582bb002a065e0b283070e3a0ae4965833b032a006c700819722c6134c7e3936922b9065e00d8e01060e4b2c15d851f0ee10656bc886b7032d0526183871d05720d0c96582bb00361accb0e87ed002a05243e39771246a4a140df81d91c69050e348946a819b008482c4049828601248e98049028636040668021032a01240a181d5034e25fc0e6801b0d51069e00381a700590756016830700421c740ea856d0822006c15c8343239e12d40eb9047209626b481b41d78aca4bd434981d683ab188c8e786170b8e5e7482341cd896a159497a801b12a106560248143032a001c00d94b0834f006c28b4195805a050c02480cd032a068431281a5860e1c740c841a1860e1c74bc886b70f8a4b2c15c833b032f0d8c10a8b12832b0c1c38e835310324b2c15c88a105760d0c94281cb1626093c0fe862481af006c71440cd8286294c024c1430092006c0039431000e128c0168195019a065c183802125961f1406b844f0e72038a0cbc02d004215b4311800704265f74a0e40cd88a2001c0068693019906560038396809301249e2814282b300845074049803601240a18159005a0c1c38e89fd03234b2c15c818b857605ee1a1816482b30cb40a14049805a05ec0a18049031629cc016815914162004534418b8d2e050a024c0210c321af434b97810d6e1a4c52d89e91e1a0124735414391b6050a0bdc3071a2a16ba0a1c14312e1056635a872126062ae40ac41758c6e06320b2d4f1250a093c405414393b2050c016816502f64834000888d02e905ee183871d0d12457412b932729e105d6183801b2596212421f41658b5e53420a1c14329a200b40b28a8d0e4227642b6862326062334344972b23e505964ec83071a2a5eb20acc72106fa1ad468a94950606582c1d595748287050c0168159110e47020acc143005a0d4c0ac915c8287050c016888729a1050e0a1802d02b3006c39089d9060e4d8ca9182bb02e9050e01683532d9900d61ab9511054d00b601680352db5045e2b2962c821b1a348ee4035803600d207dd2ed136103de25a88230e1e58aa076c5370bca56dc4348464806b05ec01a40cd9c86138c6ce404981ee5b0201ac03501d900f621883cf0c92109ca2d403980423c8a01ac10d006a00f401680390092033440f88bd104612d42288693258a16dc9f3829b0586157a066c4b5115615c2024c035007200f401680490706033440f88bd01f61a4c346923906b2595c010900300be150411340fb903e224c1c180cd02861a4c0e6944f2005033638a81370bce19e49f386af059a07cc411869311ca279407d8460809300d401c80cd005a1a343498715007a04dc9789174807300b401e8035022e059401c84b5258a16dc9e084732ee100e60ac8823096a4b142e285bf2b5a11bc488872700721c3c0c58d2b00920084825418b8d024e640c580211f49056625a95ad08de4b142db8191007205620c8d6b9034a0d0c59c41598d26064425a95ad10461c3c96285bf127e24443938197009200840ac40498aca0654b0d80490d95065e40488050b06348a0c8c4b52b5a11bc41189110d02062c9cc80211f3d062e2b2961b191e1b2a0b2c117005a00d401e81650316208c40f8893032222f43498197141a19ec47286af159e1a5c8ea925b1ca60d642e982a72cae145415d80e72011065e92b8703249d064680888e5032247349158e3d0436513c2e9928111aa3ffa0c8c713127e17acb8086b308de1a340c89246831729140c58693103e22f441181970cf61abc56786970d26479c735824d004227a20cbc19724e647841ac8a791202235415341978d1a086ca63835924d1062e808869310462914389893f0bd6557cb8086b32d7611bc0c5419184361b1c6b894c68317133431f87b30f7e1b1c8f086491cc105960168117006a1a4c0b2868d031626d4521418b8d7a282a0b2c165031648ec939872909c63c1a0c5c39b2475059610d94c70d1a0d64934839b2465045e016811713fa00b401e8165278a12d434992c50b8a1a349344165896a205c95c94e1049e021c0b6838110e64b1208bc02d02ca291401689fd006a00b424286970d261a3400088dd0d6e1c9c9338acf022e06fc8ec82ab031619a20b5d1ef0c323c4a0b2c02d148a00b401e817d13f903fe14c806c806b00d408640398586207c40b92c5250222f495c85b7054e0d0c0fa89b6806b00b401a803d007203fa0acd0691bbe053482340ff805a1a4c5194035806a0336522802c807312d440f88bd25360d0c162943f05de4a140e5881725724b142db89d1039100d601e802d006a00e406680ff02b2179c5b78165059a208c11088e501f505962f38b6f059a47b438191e281ff03fc0acc2c50bce207c942943f117a072c177929b039200841a1815905962a8207fc0cd059a208c40f81d511ca229407f80fb8862179c2e9951b0a2a11bc27440cd8bce26f4509857d00cb1b4413d4039806a00f4016803900ca03ec0dd80cd1b02285c28f81971b760d6494d88bf120103366dc8f831f323d843948e85019a))))) (q (q (q (ReplayFast.packedGroup 6 0x95c82980070b2506460168039009204040a140cb84ae12e444b80ca8203105431183730e4605bc0a48101031a0c1c00d9381068606448e28e352606001c466419189723cba0c6d21f2fd2032a080c72302020c1c00d87ed0a5a38048a591610aae001cb5784f70b6e2322080c34922c9032e39184b904ae20fc42185b706865dd4a9587b70f7a1d243568364809300b401c804902860334015886a8137214481c4049ade20634075809b0092005401c802d0322032c2f3810b2eea1abc28a806522ca5fb490c846704360402065c1910e46065c065817b9e7a0c1c15d817b2701032e90f80cb2151065e8b28f3d166a0c1c15d9381250a0e240e583c51625064648d82890b6e179c1a196f321523cf418381910f89063604d8049005a00e43ab884d0eae03ac00a818d032e179cbba97ed2af2119a0cbc691244242949e3835d0432086c26796f2819720b4b7d80ca831b0054518891b05120dec2db83432de61f9a04dc049005a026c01c410188de154204dc09b059a47ec3f6818b22b1026e16681c0809300e4016804901360404545818d032b47240159044831b00e4016818d02fe04540108e9f20b641640cb800d1e7a408415d89a106ba1f1c829418d92360a2435b80210162270482c41018092050a04dc049005a00e442e8a8a809300b401c87230092026c08091bd23f6056679e8b35060e1f141c1833b05da14fc223864d2b110406075802d00720404bd68197031a05640ca4197805a179c03285e72eea4724bf6831b08cd065684990a91e7a0c1c15d938113420d0c3e390a28203246c14485b706860404b79818d801a001c00d8d93022a0e82080c289123602c42f3872321524bc479e83070e81026e016803900921d5c426875701d6026c2f3858708261baa04dc09b0eae1fe4b11818d001a001c3f7816f032a065c1ae810104ae1f9457b8b1d015e4bea0cbd1cb022a3bca0cad14b022a3b220c6ca3102b2424c852811504ae157475441598e46207ca9188a502b20864b7b93d1244105660658101a38a045477640cb903e2294b888ad5095a3bcca6c921a81371c8c48d82890d6e243c2db83430fce5bcc00680070036386c08a8d928093012404d830700361fb49c082cd068647dc8ac8e2d0c0e5c2a04dc85d23f501263ab885d109900e601c80491f021a4c02480391ecd012602480cb00720562024c101019600e404d8049002a00b4506818d0c46278c38e8307124a0ae420882bb06861a4c0b29170831b12d496285cb2741020e10880828203063406580390136012400a802d032a04040cb41a5817601b20cbc69313c6062c8b841018196012400a802d0202188c97590fc832b00b4917922d060e15b425d86232e2234548b4418d8d2e032e01c809b0092005401680cb031a481c8f89209060e1c749018915213e249420882b9057605ec8ad418d8072032c04d8049002a00b4010920723e2413c2b681972406188cb95915a819727ac01cc18d032a00e401086931e4d00e601c8195031a012400a85650196208c349891129c63e5a065c049032a1a5c0c6802d01961a4c0c58f94819706540c68197019500e60c6809b007206540c68049013600b40d28f7b003636bc382802f1e36134c7bc41a58d2e06560ca802d009200540d281a6832b0634024809b002a00b40ca81a70e3a0c1c00d92cb057636b47a284110c464fdc35280d0834f06347b8818d12e506560c6809b1ec906360248015031a03dc024802d034e065438e830705720d0c0e641a7831a026c0108a05013606340ca81a7005a0c1c38e82b9068600b4bc2832b0d26188c1bd916c834f00b43f697ae832b0634a10809b140d06360168049284206340ca81a7002a069400a88231222489c2e293772d36145428f8ffb01ce0b6491141a7805a0124a1081950e420054a0c9523105a08440c592191de2404400a92230a3e09e4a43418b802a062a0c6d4210092026c016819523f61c7400a818d23f5065e1a4802c832b052404d8049002a00b40ca916522b2458438e83072eb6173c15c916706fe188a0cac1490136012400a802d032a2a2c066871d00420c1c44284110c4506560a48049013600540168195032e487c8fd975b244d065e38e8307057210441a186232efe5bca0cac7ed0202487c4cd91fa82931d5c4ec409b8136296404d8049002a00b40a48697032a1a4c0d2925483170c1c998818b26c5065634b81950d2649540d09170832b0d4c4ff4149813600b40a489eb032a480c903871d060e249400d82b9057638bc1a1970b113e223432891fe832b481c0d0915a83230cec0ca41498136012400a802d02920d4c8ad9207060e4cc490183432ee105264f5809b813600b40248149002a0694196418d860e064204dc19702920124016809b0042006c0d08693207a382c382802f1f9e134c8c1409b832e0524024802d037e063400a81a7142620a4010809b0ac641ba0d3c823034e2444401969b0a0641bc80d851f060a135493b41bf8d2605220c6c0150d2606fa04dc0152f221adca6e96ab0136097c10885b70bc214140c68907080e223402a81a905fe0aec2ce41bf8aca03ac9be85b7034e1fec508809b8d6e5374297809b25cd069e2e48a2c832f0524024802d032e0c1c965933105760d0c0df81a6839b4b2c15d81bf802a05920d3c35313f9065e0a48049005a) (q (ReplayFast.packedGroup 6 0x11d423b81ce831b0a0c0da418bae8a43cc26b805482f7003c764416ba9b2583cb0a8b6e82cb1e9ca64415d85b610ea0adc239050605c40acc18102a1045634281148293038c22a80e6808f18cc1db8419008e038a0a1c37501c204b402a40c381861162098c1b926ca0a4c0ab411d86b258f208dc8f925521164a249376822b04541cf841f0a96110208ac48d090e11042b4410dabe61e32085ceef27fa38da080c22901f70dd402a40d780061832066c685289502ce19280b28077000c01d40cb94a6229a04dd50129a101c6333849a80cb3eec1914049803e001a01cc65b11fd00b6949972e805755f41e6401186d2112a006d0fb000f287c016803900920c1c9c08f3d0576006c01580070e46035c00684150ade004403285070276026c0388f208137001c4bc40719eb636b47b480711e310036024802d060e00e43919381013615bc79e80d7166a0cec0068b130396006c0038011129e5d4a04dc02d0072012406b80070fda026c016803900920c1c9c083431e7a0aec00d80070196253c0b240cb805a00e4024830727020d0c79e82bb0036001c39180110eea1eb40b292d71295026e7a686931e8901260038976802b197c2554007805a00e404d802b000e29fc024400d878a0d8c1c44007805a00e4075800d01363cf4183801b01ae0aec59f93810686001c20a87c50022019428380e310ea0592008c3832fc5001e01680390136003402486930036032c3118015019a00440038dcb0fa63892066c02d0072026c0bd800c81970c1c9c08f3d00362cd40f982cd0f8a0e2419d81f081370cb4024400d809200b401c8723001a0c1c04d80cb002a188c20889fc802b0054183938106863cf415d801b2de6208c94286930b6e23940e597751626145412785d321fa390a065c00d019a032a06bc30727021a1caa440cd805a00e41838723082227f402440cb8072026c13a802d001a3cf415d801b060e03ac02496230c4614b40b78557167e032c349916d1c1612d40038a1d02ba00dc94240cb8af20c1c9c08f3d0fda139c29483832a01026e0168039001a03ac04d85e700c9026e79e8307059a1f1419d81a12702006c59a81f107110036024802d00720334006809b0196284c39181070ece0054503869314b6053400d8e6a81972864075872306f6104406585572a92177448240cb8e46104417781070d26294c00d819d1259026e01c800d04ea0334024802d2c46188c04d801501960d2450c409b943205bc04d87f901f6155cac495490b6e040400397db01ae12d440e8b3306861e4ca95880d166104063fc816f10465bcc47d83432a5620340808131247e12ec59987931661040692296af24f503ee0b780eb0196001cbed80d7096a172c59685d5165d035e00d8e468197208c5058a6911f604c204dc6b51a2a0df4143825f041208b4065810c801b03340248039005a003408586b714310036024802d0072026c2ab95490b6e003400a8a1305120d0c06b400d805a00e404d85572a9216dcac480cd001a421c8aa81150a7e3b440ad8fd2801b00b401c82890686003406bd6f30fb9003600680070036035c08a8da0813700b401c8049019a026c00a8a1912360a242db83432de61f6204dc02d0092033407d8a13005a00e448d82890b6e0d0c04d81012de6001c00d80d713423992080d0990236430a04dc039005a0a241a1891b0b6e04043ee97672de6026c4388011000e25b400d80d715fa0e0c08e410182d6026c86740fb86a62862066c6970091032e1c187d681370034b1382512e91012601c802d029203ec0eb802d007205640a480fb0136032c0e680490972095ca908623019a00ac0e040fb82b205240658101009200b401c80eb034e188c07d921f22c23cf418387c50bbe050c9c0833b242a3bb40328371055e02c403680730b4a3f0207dc0eb002a03ec459806481f7459400d8e3901f652820acc1490196012401c802d02b206340c584b903ad06363918021037d062e0168039039a188ca0788f1111a008482c8f3d00360aec6ec865120a105660a480cb020200540248039005a062c31181592442487c2d08b96831700543918411121e0c1c35886c92431056625c87231046245442085a71246093c90d94e91de5050e42382190989032e08080150072012401684150c4605241a481430136062c20a862306e6487cbf480ca82870dcc0b7881f114a050c79e830705764e04942834303960724127884103fa12e48b04143831a4592080c049007200b40808159028606540cb809b03aa075e82a802b243d075639180cd1e7a2cd418387c507064e0419d834305da201c37741cda44e00ac82d41bf938641620cbc02d004216bc82c414382860566080802d00721c8c0a48197238a056490f4197809200e401681010292065c0d3862301d65e6c0df91c903830c1c9c0883900c906fe01680390e4605644ec41a7834e48848b0801b1206001c71a41a782de12e40d380072f7a172c25f883f06860ff48b241a789725c4448a9166832f1c8c0cb8411121e211417783070576472400d81791c7229dc2928ffa832f188c0cb91c50b5e487a0cbc4b9032e001cbde84bf06864e0418397cc832f2454b5791cb244e16dc79e83070f8a55242b897e28323006c71a4101807201240168723020206441a4809b019a00ac79e801b208a415415d93031bb2) (ReplayFast.packedGroup 6 0x197c13d85090a0e1dec7dd409f8a8214d4081815102a60e942ee80d905ce07ac115814301be05ca040c0fb001a03a40d184fd020e14d429d853f0a2a040c036807302722adc04f846f01c2128402b85dd02ae054c1d1816d034e53a412796d305da23f4040883d2572237447994ff0232445a07dc0e9020e14ec07d8073156e088424140fb83465b4c17680e909fa041c29a853b0206084411881110b6e177402b80bd061d03a60d184fd020e14d429d853f0206008c074803900ae2adc10880fb2da60bb411c8231047e23f408885b7029a06040a883430211060607e8181130603820a6d101221237e40a69102821307ec47e40fb820e14d429d853f034603a401c8057156e084401184fd0a82040c07d80e105764c7419783ed047a042419d800d0ffe1de412292b503521d346fd4245912623e47dd88fd28c2213406587b114b508f64fb815281f7040c09480fd02a20e940f5822b01f507ae1d29703070903a601184fd0a6a040c0f58237048a069c2ee85090a0e03a40c0847b02a20f243bd806481d308f4122823702060e1402a8151025203a4070833b0eee01920f5c07305ce17740c181528347001c00d81a30476090c1f78ba28347008400d800709fa041c2a085350a7614fc081803900ae2adc118823f06120fb423d9309101e0c4a083c103020e068c0b3c0070511041e14580e704624b4496382e1049a07ac039810702ce2bfa145c0e70576038c19c94cf02060c440398139011211bc0a8815306861e2c2db83ef17465b4c00f82ed08b223dc94b82a705150c461888315803e0a22188c0e701c60ce4188800703560a0c23d831388c60722188c311299e040c07383a9034e16dc10880e3004655ac07e815106865b4c17688fd221a07ee0fd88a511f20b5c22d4311a99e040c07383a9034e16dc10880e30036005c01f96d305da0c3e037846f11fa116447d88250526442c37b86550f464452184c38502e90c16073854901c1022607e806d027202245d192fd07de5a5a144d6d30511040eb69810305110bfe332865d05fb17b413d42f981fa054a14ac06f052a01ca0dfc15702a218dc2f686650c1e1844071806f01fa00fca014103820601220d1c0e701c60ce40d18069263a0e8c4d54111834e04440df4139807e01b2088c3f307d60a0c1708221036103e623d830f06660cbc07040eba242090407591290b0a15ac07c911306fe1c849bf86472d4e0c5207cc0eb053e0bdc18983f702221b9409c80f9175e43dc396890929910536004814c85e70a6497e42518b8e2e02120d569224d045e485811683af075c128422386b6088c12042b18a425552081c2d5020606dc07081b9067a0a0c1b8847b056105d60ab817502a10bc616d80e085db5ec488f42d785ae447c25c912485af12ec25a912e85a34aac8c4413185a20b5c38e852902620ae206bc0d71cf50b76357809085b319fc98b41398ace04e2150cdb31eba3df45808f24847719fc986823b054206d2169c0e701c216b42a7865b0bae054c07e827a859f1a5c4a142cb8966246209cc2f710b104c609c83c90e622c4a049c5e70706191430280930261041e342824d2b965cdc223810705d50b1684f8f67240646444ae915a858747c4b9191f2857b580402442a18cfe0a8214cc339067a06da131c4ab0531063e335865f0afe063a119d61f0c5a0f943ad41d58d0650f42fa818c83670f940f1943d07d24c340e48263036d0246b0f82330cfe5c84ad082bd0122078c0d982dd03a90af633f82332b02577a15bc2a921a90abe130836b06ed0aa6b69828c854b099c82a42a18e6208eca19429da72e5e5c314932c85375004a48932c823702642e2811a853311acb09846885274494a329102851b067c024828885174454349911284df1ac411b826f00d90a2614491250d1a44f2144cf8b0d26448a143c69328c109e62ba85e70eb9068e00b801d034509a64f3919684bf419c1ac903a84ab0f2c55e4251ae6e572cbb0424d8cee19d4b00422d8b6e230a076c68501d908a600181c083ef1f04163852b03ed01360af8243093a01341ed4227800a0702110c04100d9030e10f847900022064ad68939114223d436280c32a8d086e002800b1b25083671880031dd1079e3fa95c083b3079c1068dc483af08c4316821b0ce62eec10581d70516076210dc62d04625804ae595090cee01b414c805506de4b941e582b8843325bc57e42178d5e539a10acdc100063a42109d5f3173508360f3800b1b2d08269ae85ec83fb154c9da841e839b073436841f5800a36620ecc2cf00a9041e083837b0c5a572c20892e503b20f2c02a41f3800a386a0f8c055050643ba0f7cfc700163b220bdc17b2295077e0ef8ad683cf00140018e9281db0e0c38f980d01da047a098c5e702621db43b5815683bf4f84a63405f8d06017c2a082e5225a1c54325804501c90416385827509f1017e2a082e500be041407241d9845206d4146820683af5cdc1188ba90ce619d40d8955d04160ad419881e72c510756ac2870d2afe199cbeb95de839b197431887d08203083c080820a8383206c40c835927e106fe1fa83f305c208fc0f7410385aa19d415a82b707860b4c07081030dfa079c98441a7a95a055a0d0c2e126b1065e47188f9032d05ae0b594d9011a583a0cec00f2a8e20942d34197801e11dc0ef94ea832b))) (q (ReplayFast.packedGroup 6 0xfc2028c69713c60c84935404b8042007c0ba404784da208a021c1e10369010638c830b03cd00fe10d821480530bdc2b392a702c9008e09f953b150a0514547401782262b2ca3c4011a33646448c485c517023b52006c01d062a003403281030022005c014806d00de090c11f81a70c2200fc25080230bc24e9c1648305025e06ac02880e2807f184432f848b0bd9008e014806f001a040c00b806d047e069c30882390486004425085e105920484011812b030203840a88327021d008e014806d001a040c00b823f00460c241f6847b261206ac1894029807e00a400b8103001a0104088861100d613c40088065082e1284aca815f01c604e4bbc4041805213c400b800d0206006c06283ef07ea0084184403f805201ac96384f1002e0044006806502060b4c17082890042006c18483ef018900a614a8019018a197c335802900730084144401980360a2200bc017007e01ba00bc017003200e432d861104f500e623780390472084400b93a72da6006c12088fd003216cc008800d00ca0c1416d817102ae054436f85b702da0bb422c88f311ee23ec16b92b9254e2094043829304a65894367403f807208e400b80190206006c07c93a72da616cc0088065007e038c17880470a9e16ac0b8812102a2010c3bc80eb0d1a1a5c8a04039802e00640368073156e04e40f480410176038c0da8171008e1b7c98c40178022005c02586650cd652fc01c827b0bd61284121815f12b601b201cc04b0cd652fc33280170072056c0369779036a4c64266955e8097005c014803902b601cc55b80570c2a1844071808902a500e609482f080530044032940304f6183c2a782e5225a038419e9308802f0044032865b0cba178c0a981830c82500caaf854f2efa00e2008c6850342004400b8071005219742f1815702a60de40c182f301c20b6c141805501fe0632014c029076e015c071812b029100a624b806f09ea0e7a00bc6850342135c0f8837902ae17642f18441083a265420d40118d0a06840068103034e004427185e10229004600681030d0a06840d3804b00ca06fc20b8209070a18c431a83ed08f600449d3878d0ef21c949aa401182061a140d0800d00ca06fc1c283ef034e082432f83430b6e5b4ca5f80c508de005c073814905ca0084008401782061a140d0800d00ca06fc1c283ef034e082432f94bf08de031423d83ed0c6a18c41a185b72da6153400880212612084c3bc8a7080230bb412086f708b2441487f86c3221d0036032800d00220c5400b854b00ba05440a9838106ea00a42f6405d8022005c02e8183076e05a4118801c80bb0c54008800d00ca22dc0df83750e5e00a632f801d25a21a143bf818b2ef1007618a8166802f004408180e301ce0ce400b80fd0b62022403093c9046a01a200bc0e301ce0ce400883152da60034032815102a60e041b48375082e015414a822b092e01ec036813901625de43be86ff2f2e072410582b70cee1dec1434011801a019400e802901c6038400888b729c20d54a798381048e055c0a882df0bb2023c2a7806f0cd61282008c315002200a4071801d001a01945de8017046e00e417e401780ca00a4070801101c62ef4006801d05fe153c172804900e62adc13784a0802300a407080e3003a00340328017003600440df8375008e0bfc2a782df00aa08ac0d240478cb6183c13d40298512012400f961f046204e45d1401d803a0084023401d80520064006806501c6038402e822b046a08dc02a82df003a2ef4562854e80bb038c00c800d00da01cc55b8615094253a400e877c808f00a40068129008e0da402a829504562adc05b826f0942184417c404781fa0542014c37502b1003635b8029001a054c97396bb0c821332006c0290d6e00340a7820f17b258341e8800704e500362f085d700521adc0328103080e0034010801909ba138c16497ff024204ac182810f065e2614174400d8052022cb908231000e008c0a88375080e022cb90822b00aa0c640148231000e00340be94e92c0e08441a185e10bae16dc0328103019200940a1812d0576017419d82df01c6145419a80512d8e01bc05e804700ae162c04a824101024ad44478969012e44c457e9138812f501495a4095812e4e3c95a855509b6224449a869b0d321a3c2cd843d0db61ccc52b88eb14aa48146a48d4d20ae18242b0892680a301ac3158050811705441ba8343080e17842db802902fa01940818053027a03240ff806d00e60a3c2378491092a0b243be80550242009400d812f02860c6416f81e901f2038c15d833b001a14540458095012f1a6c16891be812b10ac9d188e511c21a6c0de88bf126a0a8c8c89195233652ec8cc408b8b160904040842b271e4e8c4708281126a1cd439986a303ba227444d886510fa257c09380b50f061d7c5044081a2324aac888402982fa1adc0328017003a137404083b5012a0544014808b03fe01b2014c0292e41025604a957107750206040815280cb040c03282cd0bce09e42ba815702a6005c1e38a250103025c9734065862a041c29a853b034603a4040806f017a015c2ee86d100c9020607d800d051a041c0748019010214d407d84fd00d6027c06c84fd0206037c1d294cc81bf055c0ba85dd07d60fbc173824881b303a408384fd01f60204035809f008614fc29d81a30032040c07c82370942) (q (ReplayFast.packedGroup 6 0xa2401092f900ae07fc101801d045e587c06c80b90686006c036802703ae02fc12c8015011601541d9836f0cf201c40998725002207f4086809d0ef10046023801080af009c06c806d05120074b0f81b92ba20e8c02a836f05d5009e144801b062a0074b0f80bd01b2015c0598289003a587ca1e80d300aa099400d8315017e036402b80b9004e0dd44d1801504ea0f1c1c1802100da04cc079808b0e2a02c4136881b10de0d0c0dc8a710eae15bc22795c300f216dc3119001019e052a069c0d92e620072058c0b107925d6428940b9864e0812013c057003a0a24a1e808b004e096400d8021062a0364036961f002a02e4171805506ea0f2415d834301a600461368ad7144e0042069c2bb0686034c388856f0ef6113c3ac809c81a703f40808ad701fe3d4c3fe919e8173007402b80d9037202ce1018acf14e1015e1448021003601b400e943d0266022c013872704b20c5406c961f002a02d433b8105042208bc118820100aa02fc538830b0392072c0d5835f0f0e015c30d815107ae1da405c8657035a14544d18275033e03cc06985f3016629fc74f40b3947203c408980b31d263a34b778e9c81a700ec21f868d01a2392c6f68ddb27da38fa01dd3fd0b2e00ea05cc0b9008f011c472826d04ea268c06f9001013603cc06b80d3293e03a472640b9869605043114057870603ac07c80b900ad0046008918e820b036400e8289036a070c103410391f62444bbf850308b247c2080c2cf007d03fe56b876081fb076440f8ad712da46a48d391a5233a1dcca0840fb90ee1a4c01f40f98da215e43ce40eb8e2a2bec221853921e103a64988e330f6a38ea06bc8e511f603a43f8852104ea129406880eb01ae0284b9c89fb08ee48c206bc2a101ad03ae4898ee881d303a473e8f6705563dfa074c0e908621a4c92787371df103a68f88a951dcd035e7b98f6b01ae3d9206cc01d0d0a026c00a80df0512006c244801d0cea036400f961f11a21b2405e81ce81bf2914b7840d98512006c00e868500da005406c809b200229141618e2c81b30074342809b00da0a2400e801b0d06007c244882311f603644d1882311ca12d49e98f87081a114c39f40d98512006c00e801f2c3e115c0ca80bd84622e8a036c01d0512587c036801b0462007c5d140bb800638ea036c28900420a2400e806d017602f4986943d01c20ccc1ee8a70817b0a2400d930900db007416d82e105ca0a2400e961f00aa0994538830b00da072433b8675035607b2036c289003a587c02a8265061657040e483c900d902ee144801d2c3e02ec0ae8289004202ec00e82f50cea1a14341801b01b2096400f961f002a112405c80bc81b314ec09d40bb8512006c01083ed01764c2205eca71039a015c29a97e70ae650d42da40bb803a0a24010801b07da099405d805f017a082c0da82070cee07141e4806a817b00741448265035607241858a70817719cc10581af261102e625280bf0892041204bd57d1556144a03bc685088d01aeae08a7080cb11dc943898a802b005414486b700ca01c403440658092019409b8069a78a4f4a00ac289009201a4035801500d2026a00ac04900ee0b7435b82bd0152005404b83ed00960a7405d40a9803e268a034c0490d6e02e404b80bd0cea02a406c82312c1a082c03481c7067615bc53840d9809202e405e80210cfe02a400f84010d6e1b8c2f085d70cc2098c33584fb00921a0c33a858f09d629c205ec01f009202e404b83ed0d6e02f4010817503fe07b205ec0490172025c05dc3e914e102e600f8049002a268a051c0a3055a05e429f85db01c619bc2bf826b08d102de00982b0812704dc049408981120402020c3ed008102d6130804881532044032403d89b2135410e8048800f007c0038925060e04c2004c0090079029e9598491118a2c5a04fc3e30ab61d3c96787e0812f19c41b4836c812b39bc1c18e2881231a5c85d408f8fd23802027c04f0f5d023613880a903c25e5a02ccab117622efc4fa8a4b17820164427408bac3e1ad41574089845e264a042c7c1043e205408e406d8356081a012d6d328f2214c00680252f2e06d40d886730cea1a0c15d845d2aa62e8c0368073003e02e40468fbf2826556498c408184ae12e4b7b802d2622021203dc68901850056044801480ef1adc04040158d6e024403d807700ca580403886b7002901ee03d80898d6e0194040d32314e101ee03d81990d6e063c0cd807700ca006c040865d089a29c4117961f159e0c04201930d0f1a0ecc3bc408795d64a444fc4081ae861334973407b8d6e0194038d65114e1005637186392d8e3f0c308801480cb0194035c685013501a60c4972080cb0a2400d82330cfe1a0c2448065059a01a43468a270d6e1a4c538862324ca49a492e838d10461f041ad85b72f2901a633f82890d6e019416690f90d06029c342801b08921224119819f00d201c403596f880e3429c13f90a3215642943e08701178d01ae35b882312de1a24538921d242a4884116838c80d31adc90990a12e4e464c37a835b104625bc53889bf15f90196032806923fe0a24032801b09121adc3418069246a483a034c065051208cc341819f00d201ac8d790b904ce0084816406b80ca01a4144801b09125f1a034c6932491019634693d30d120a2411980210c460a948cb4061827655e4039405d8e36) (ReplayFast.packedGroup 6 0x7dc8b1404780361c540ea86f9026a0f141e3845f01e5009e00a802d0bce11cc00e8015005a04dc144801b003e009401381de805b0054144801b053e007400f8025004e015416680110ede00b4a5f804708de16dc02e96f3134501768498de72e324282016c48b0059011e14f8015059a00443b782890036007400f8025004e52fc237805d0a2a018400a801d0512006c00f802500aa0b3440d9297291a521c02391c90ce60e32030c011290e452a02ec015059a004414f876f0512006c00e801f004a009c288833f0cea077c36c4053803617443278bbd0a1900b614f82cd00221dbc01280272aca119c2db80730422531c0088f452de641f2012c491073e52fc27a806e802b007414480550022009400a914b00363804008838322c61a140168fc70ea21b62016c011058e19b428a805d0db10056144800f003a009402a80151db6006c1c18eef0d0a364c0168ea900a63a4401f82c70cda070428a806080a73ba4342875111d100b6774868506ae077c345803f0ea23bc200ac289003a00b400a801f009a006402980110d7201c2029c383003a015438f893707e214540298e35243a273c7fb40538d12400471889cf241d005600c8289003a009400f8f5b005a005403c9093001a009c02981de80f301544ab91c4805b007401282a9011d0056144801b0512007401291bd003e38b43428015000a3fbc3a8884c804b0a24008802522b2458400d8011051200740078ec9003e3d1402a84891c025abc01685b708ea457c1f182bb288245748b2973f0e36528a012c00f004a3bb40078a9e80c3533c77940258512006c144801f00aa122440c88f5002a00944d1807b00c2032403c8401003a015414f80112d5e12e4b9597710b6e55cc3b790a30cfe02ac07a407b9c6a5cac6f34079a14a48341ab8ad301065c62030c02500aa122440b92b901023fdc852890315a64884108871f00c10096144801f0912205c95c800d00f200947fb80811e3101e671a80811b59009640b92b9000220bc144801d003e015414f8053298e084401281cb2b7648340408f6880a70d6423985b70bd24b1491084b91ee500568fb8f652ee22574bb984e523fa17a4239400f802a003c38f805311a25bc2029c2cd001d0056007828900f2012402991c5002a028c526801b256e470c70d91bd00061b9c03d40a385120124065805394e2003c38f807907e2145403b828901da0e0c00a805300aa293400d803f0152087c051920d23e65bdc06140a381465b72054ce33242e273c7fa40a3802a014c01f8289124202a203cc01d055201e4047c08b0d0a4e42045d0e50d0a470203cc015001e1c7c15480790dea087c23f920d059a47cc0cb819d127a1bca03cc2a900f2003c144867f01161a240c8408bae7e5c64329851508fe047c8fa401580225eb2007c05305520a2402a8011001e435c00a83151e8a022c1c1868522c6028c7e381ef058e51048b2871b07e2006c04740a38552004400790d700aa0a2400a83151e8a022c3428751261a14fc8b293c900364bfc70080e500060aeca20408b80a600448ac914b02f611dc0b140158022003c029801502f6452c144800111ba022c00d80a30aee19dc9ec846f1451028e2f3845113724ec4bd085152bd9022e008800f00a600540bd881f117a452c15490d700aa0a7c83e876f15ae523415d91650e36085c8af97390a2a14442db971f01ce3f1a00ac011001e0aa486b8289053e0e0c04991630ede006c700805700065a647e3400f85520a2414f8011002a022c87680a3001e472c049876f03be006c05d400f80aa005404582a921da0a7c008800f103e22f4059921b016a1dbca46806b244d02d635789b92f1102ce007821f15a6531c85583430163179c0ab40a38552022c8768015053e0044342867f026e472c90d876f001e1e12045c01505520a2402a83590092007c00d80a30d061a1433f81370116000c4d394c710321aac37a90a31ed621b4b8c816f00c6051a045ce1b1c6e022c71940a38512012402981c10452122401f80a31c35022e23f808480f31a245354015ade200540298289009201e433a871b0036022411484808113006c10681c080f301e404488d12381022603c868911a2471203cc28900920a24342801b045210fa00ac2a9051201548769787244e1c6c00a83830d0a006c03b83f1244a38ec7fe8515139d0056029801b002901b6320846c80d71abc33f965080af14fc94c845501c5015653f886a809725647f24047802203540ef4027856607cc7f14015a396484c71d86531de5004600a8289003a01b406c83150042006c01381d70022041402383ed03c60f9414c804b036e061415d832f0392093c100867900aa5504538405581f6207c45e8a710e36268c31180df20020d2c02a90fd02de10fcbbf811314410156311808914fe137c82d4047803a0044082822f0512006c18a961f01b201b401381d7017e008400a808b0266015405a82650cee015c17581b7038a011c035815100f202243118a7f06b6416a044ca1b208501e607d827500f202245138f510eaa3852044cfa71faa3f847ee82cb1fad01e680082751346188c079835b022611f2023c057008e0544035c3d500d5015e18182b8808f03ec13a8a710056268c311900100fa05bc53f903f2d32415a008c0d9003a0a240108057040607fc0d98089062a)))) (q (q (ReplayFast.packedGroup 6 0x14541cf846f003a0304254801126120b8401f961d1802268c00a80370ef21fdc398808d039100de4d182bb00920c04185804304220c2431180370bf2042c9fe8e011c2a38cc32c8e3a802b002c32e865f089a17ec14480490d0a300425480152c3a4c3498482e105e6043432d801107f65b4431e863b008e19dc3138153038a071c9878623001e00dc3788e34808f002cb688386807f002c0248685261a0434237865d0cbe12a400e8011276a08ec05583ef06161fdc3bc87752da218f433b800b009200cc38697ad05b2084440781c9049e054c0fc88250205007600e828914e21a140d0930d007e0084027810d001a0044254800b003e0134342804106160e2c3118015078219dc01b80a72efe1dbc1a58275176e2f045df869f01a100de00586930d1a289c9e289fd14fe045c934403380161a343498a27278a27f4934811b148900c64c08a44805b002c1a5977f0ede0162015c9fd2f59009e01396d3220d009e98a804909521b62012c6d50115003e0798087006200dc019859f00fe26ba005c00b004a28040078288804b0094005c03900150096144800f144d005638582970085003e53883071e7a04c4024400b851200b4238802b004e0a2414f800f0092002c00f8015005a00940068a910e3601dc02a8011229a42541ab956123b1009602383830d0a006c012404780361224025403f8e620632012c71b0cf2073400f80110ea20fc401285330d721b74020849705f60e7c22e84f504e20fa41418074805b003c346800f005a0a2402480150e360e0c00d868507e21a4c28a80550ea2396480689cf24c900b6016800f002227f40158289001e01243468693007e006c166881924ba3964934864903820d642378673282a2d3201fc00f0d261a340158289003e208c47d80d124ba55cc919402b8512005400780490016007c008804d003654044fe8489008d0056196800e8017003c00597b5002a00ac144800f0092002c00d80530e3e122401f8003059e549c2378697002202547398e65010a383a029c289001e012400a800b007e01dc167403f8d2e251a005c28900360054144800f009200fc34287510d1a002c0fa8e948017002c0018dc6807f0054244802daa02003a015c0150512003c024867f00561c6c33c801b091200b4349887702f23892016c00f002a000c148402b802a0a24007801b0d2e0d9c00197b2802b00540158a710512003c024881f00222934346869313fa0264934402b801e00aca8040158056003c40f88a5002a004401f8053005a1a348a6811d059a477a016c02b005a00fc8e7800e80a727c4007403f801e015c029803e80af003c00889fc80a70a240248685070600b440f88a5002a58f439d834300a61c7c16683f109ca14dc2f4801f02aa0a6c3314053801e207c45280150e760474016829f0512012434680112472024c85e402d802a003c016803f8d261082016c00f103223d414481bb002213ec52489fd103223d40008837103e24f4452811d043e11e4490963d2a8e1cec9c993bf00ce11641a684b10bfe09f412e85cd123e22c2015c02d0056003c346800111ba005434b8019007e1c6c0298e3f055648c2029c00f0d1a206447a84770d92322c92e402d8056003c00a8697005a003c346881911ea011c91b84771916499a023c289001e012433f868d149a07043499268805b003c346881911ea00448b58477191645d2015c01500560064007868d103e229401680471cae04741668e5e808f003c00088dd055610c434680190d2e00fc38d881910da0a7c008840b0c92145423785110b1216dc2f386e9216a074ca63403fa4c20aac72e402d8056003c3468289009219fc035802d0e3e070434b926c805b0a24007804900d600ac02a868d0802207c45e857701220d5ca46869324cd00ae00a8289003600ac38d8289001e012410b800111ba00443498e0b055645f2015c00f0d1a004434b9178804f1a340074015802a003c0088a2a802b0a24007804900aa009c38f801507061a1400d893707e2145412d86931b3a273c74c4015802a10b40074027802a003c40f842d0512003c024809914f50056007800111ba0a2402480150d1a009c21886971e0a3c0c38f8a4d1dfa1024364846f0b123bd2013c00f0512006c1d84015801e207c45e828900920d6415394c7057608440f28015086210bc6cc40158512003c024800111ba00540e0868d039e102423a8ef4802b10041448049103e22f41ac82a70576531c10881e508920a2414f800f00920d643c780550022070400f868d2f6a19d409b8e7f00560e2c755816f1615003e144801f001e009c1448e7b0036003c00880271d92005400e829f005a024c09b82cd1db63bcc24481c0805b003c013801d005a122401f80571db500b60078011004e3b2475483572ee23bb2013c015003a0a2402a829f0022006c0b5801f059a00940298027001a017c3b7838b0fb600b4030806d0912011c0ef867300ba16dc092851280bb01747b58f7312c6208c10c405dade6206485190ab169a0172036cf5b2386472c8498499238d0186008915f1e8a459c83e849922c5011e33a81de805b025c0c38aab00d9009e00a8289003600b42f380272aca119a013c015005a0a2400e801f053e006c01282cd02d60154008848b004e452c700915f1e8a459c7e3811301620d0c3cb80c5008e) (q (ReplayFast.packedGroup 6 0x4b12004c00b2789000e7b6868d0d26006c72c40018016006414480230912000c3468049003a000451380028003000c3468001001a00641448011001e002476e8e21229a0d5c019400980061a3434980191cb2006414484890002000c3468049033e00442188015148e002440f80dd2cc252ac8b5400980020054001843100320a24244868d0092067c008881f10460374480851500120efc11186d92c3a45ea00ac003086200642448823103e239420585150016000c349801122e2002645e80350001000e00593d3002a0a24004801f0002003400c8003005e12240168ed51c2a46c47a880a1103220ec012898723290096024867f015626d48cd97e12331000e0008015051201240068019033e003c1ab80251c363b6c00181df134a1aaa012c00b0002099c00c8289091200541ab80090092208c0ef86730d0600842d496e0802b002c14480010022003c8ad914b005a00548a34009801600041448011001e03240048027228e456c8a5801584ce05fa004c00b27a60024000800d0032003c2e38015005e00b476a8e150bee1bea00ac001001a0a2400780151db6099c54d401580020d5c00485c705120064024819f001e5acc00a8e1b0d56000c0ef401584a20002004c00b0002003c8de91f1005a463c133803920990006005800927a6188c0118015051201240088019091200243448025005238d421c800d102e000406e947b1062237423783912e02145401882e5225a1e940724031a2c63bbc91294a9045219fc90b40298012008c0068019051201240148d931c5a058428a851f131e38da014c0150032008c244800111ba1a2400491f7004610e4004800d131617e200ac0090512008c0068049002a47cc00591ff1dd2058428a851f131e483a00ac00b004a00248ff8289002200640118489053e003402480211046206c82880292422005433986b30061005600591ff2c0645dc907400980160064144802309120094006804900221a4c34680091cb210c400a90af1dee45bc91486490e6e11bc92397010cfe070492640158512012400c802309121a4c3468823120214544c780148013002c18a868d0032008c24480370012392c07b8db28013002c3468431001252d40324037801600343468023003236640048ef68067000c024819f134a437c0ef4025801e00940178693231a0a24024800f0952294a017c2890092003c8c484a9114d00960128a01005b002c144804909520084bc589ed05120124254803d2f4e147c00c8489005a1a2cb9f8e38805b0894908402580160064144848900921a34513801d807a12a4028400d8512008400c8289009200341f98036801b0a2400e802f001a0124012873114e200cc17d81b10cea08e401f402585120074017800d00920094016403385120094024402d8512012400f800d006619d40dc821114e212a40164033803a0fbc144802f006629c401fc00b06020f741ce80e480670a24024801f001a06dc0dc8211038a0ad4016402f8cca01240ea82e50a8e0faca1a809e803b00341448049003a00f49638211003e00b600c8011001e026c31189a30056122456996f704d100761448049001a0074070802585760b54005800f002200640118489004a00b4311958322b6099cac19038805b002c2fe919101ba4662012c00b00321224008800f0d1a00942fe91a301ba46ba012c0252076560c8114025801600948578ded005e42e2012c00b04ce560c8b74023801e026a00ec00b00320a24024819f0022003c97e82f3008a50f4b028333042207241ee824f0db207e4452881f0912294c012401580164924906832124c9003e00c8a710512012400a801f001d00562a6898e801f0a24010800b005a003c14480490d0a4c34086801509524bfc04e93290ef21ddc1ef867707c20fac1f783d307920724ae2801d05b2203c984401d809212a400e80110496002c00e801101c605442a5862b0be22c5c311803300461dbcbbf85f91766018c558402d85120124342930d061a00b401bc2e1261100c6024915d23260224909402d80160a24024830b09521a14986800f061a4bfc00a801101c60edc016961d06124342016c00b002a0a240248685261a003c18692ff01c60edc268830b0e624d942548301008615149a2823b0a960a6c3158515057605dc13b9337013a50a4177801d0c2604343ab819f2da60044064802d0412289418480310d261a3401b80f3007e011c025804d13960ca40ed889b1132257c4a280ad0e0e2f2a026c00b0d1a109c2b280ef07b2392a025c25f2081011e346807d13e6109c0778123177100fe00580a51d423bdc2b289f28063002c3b7977f17662c545e18b47171e2ac44fa8a4b077a0ca402d8940805b002c024868526a24c8c3d587a902aa188c01685f9087e000c16281d1287e463a016c00b278a27f40188a26801f002c14480490d0a4c3400a84a9003a0e7c9e482850b46151401682ef06160c34a1482f326120b841808731008605dc4d1800f010e10fc212868d1c320fdc725402d80160a24024839f002a4f241db84ef0a8a15fc008801d0d0a168c986810d0952100401c82f30b024c24994877904120f7c13d838b007e07240d580330c4600b4011403f8092070c0639796806f002c7aa8f8d1efa3d2408d8f74802b0a24010828900921a14986865d0cbe11342fd810d2792) (ReplayFast.packedGroup 3 0x8442fc803b087d0006005828900921a14010801103665874055801b00022c8c17181fd021a0274994401580160a2400780490d0a1c64010801100365874006800900060c2c3fa861b07ae0d0c1bc81df0c4600140668e2c8023002c38c80490d0a02ac00d8011061601043fa8255078a1dec3c3858f089a5b449e4873d0f6d004600880af00921a143988271011a0fe40c6400f801e000c805400f8512006c0068003087e0a240248685044e0022006c0110055002600090008007002400180110d1a1a4c000900d051229c4015800512620124003881f013646b434280992956077c93486232c3a007c91980d101b6))) (q (ReplayFast.packedGroup 2 0x180428081c103be15841a697cf11b205840c9400b80320072002c00b00d10006005800327a6026c144801f00120a2400d8049001e007400289a3002a0004177943f05764d940e58010803b000c21f401185120124342801b00060072000c28900921a1401080110036000c0e481cb0e62000400ed32d05f6) (q (ReplayFast.packedGroup 1 0x29c414480210006002c4358001001200142908013001a0a24024819f0006099cb9f866d002e51e469a8d39058e0afc16080b7121a4a9cb938435086e) (ReplayFast.packedGroup 0 0x18001000a5b92000c001140100160038a708003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38929 : (runProg 6 (evenMask 217) (s38929,get4 s38929 0) p38929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h78 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s38929 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z3262 u119 119),(R Z7266 u116 116),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1072,Z4878,(R Z7777 u99 99),Z1072⟩,⟨Z1712,(R Z6014 u119 119),Z1712,Z1712⟩,⟨(R u48 Z2352 48),(R Z6820 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3460,Z7429,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),(R Z5086 u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨(R u113 Z2556 113),Z6896,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z545,Z3677,Z7568,Z545⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6482,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2841,(R Z7024 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z762,Z3881,Z7681,Z762⟩,⟨Z1512,Z5473,Z1512,Z1512⟩,⟨(R Z2237 u99 99),(R Z6698 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3075,(R Z7154 u119 119),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3326,(R Z7298 u99 99),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1114,Z4932,(R (R Z7793 u99 99) u119 119),Z1114⟩,⟨Z1770,Z6070,Z1770,Z1770⟩,⟨(R u48 Z2404 48),(R Z6842 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z354,Z3521,(R (R Z7455 u99 99) u116 116),Z354⟩,⟨Z1255,(R Z5127 u78 78),Z1255,Z1255⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u51 Z2634 51),(R Z6926 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z587,Z3739,(R Z7598 u99 99),Z587⟩,⟨(R u32 Z1420 32),Z5271,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2145,Z6550,Z2145,Z2145⟩,⟨(R u113 Z2937 113),(R Z7059 u99 99),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z894,(R Z4756 u78 78),Z7710,Z894⟩,⟨(R u32 Z1535 32),Z5615,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6729,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3133,Z7185,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3385,(R Z7347 u116 116),(R u67 Z173 67)⟩,⟨Z1139,Z4992,(R Z7814 u119 119),Z1139⟩,⟨Z1857,Z6126,Z1857,Z1857⟩,⟨(R u112 Z2436 112),Z6858,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z401,Z3564,Z7480,Z401⟩,⟨Z1313,(R Z5160 u78 78),Z1313,Z1313⟩,⟨Z2002,Z6374,Z2002,Z2002⟩,⟨Z2754,(R Z6965 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z622,Z3823,(R Z7621 u116 116),Z622⟩,⟨(R u96 Z1458 96),Z5314,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2172,(R (R Z6585 u99 99) u119 119),Z2172,Z2172⟩,⟨Z2987,(R Z7103 u119 119),Z2987,Z2987⟩⟩,⟨⟨Z967,Z4778,(R (R Z7735 u99 99) u116 116),Z967⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2308,(R Z6755 u99 99),Z2308,Z2308⟩,⟨Z3163,Z7220,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z265,Z3434,(R Z7383 u116 116),Z265⟩,⟨Z1177,(R Z5061 u78 78),(R Z7835 u116 116),Z1177⟩,⟨Z1905,Z6182,Z1905,Z1905⟩,⟨(R u112 Z2475 112),(R Z6874 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z3637,Z7530,(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1350,Z5214,Z1350,Z1350⟩,⟨(R u48 Z2048 48),(R Z6434 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2779,Z6998,Z2779,Z2779⟩⟩,⟨⟨Z679,Z3863,(R (R Z7656 u99 99) u119 119),Z679⟩,⟨Z1489,Z5435,Z1489,Z1489⟩,⟨Z2202,(R Z6630 u116 116),Z2202,Z2202⟩,⟨Z3018,Z7134,Z3018,Z3018⟩⟩,⟨⟨Z1016,Z4814,(R Z7759 u119 119),Z1016⟩,⟨(R u32 Z1633 32),Z5963,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2336,Z6776,Z2336,Z2336⟩,⟨Z3208,Z7247,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u48 (R u32 Z3284 32) 48),Z7276,(R u1 Z39 1)⟩,⟨(R Z1090 u81 81),(R Z4909 u78 78),(R Z7781 u99 99),(R Z1090 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6030,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6824,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u67 Z331 67),Z3465,(R Z7435 u99 99),(R u67 Z331 67)⟩,⟨(R u32 Z1221 32),(R Z5093 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1953,(R Z6270 u116 116),Z1953,Z1953⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6903,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨(R u67 Z556 67),Z3699,Z7573,(R u67 Z556 67)⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨Z2115,(R Z6498 u99 99),Z2115,Z2115⟩,⟨Z2866,Z7028,Z2866,Z2866⟩⟩,⟨⟨Z773,Z3886,(R Z7688 u99 99),Z773⟩,⟨Z1516,Z5501,Z1516,Z1516⟩,⟨(R Z2241 u99 99),Z6715,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3101,(R Z7160 u116 116),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z153,Z3335,Z7310,Z153⟩,⟨Z1122,Z4944,(R Z7797 u116 116),Z1122⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6078 u116 116),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2408 48),Z6846,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z366,Z3528,(R Z7459 u99 99),Z366⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5138 u78 78),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1975,(R Z6326 u116 116),Z1975,Z1975⟩,⟨Z2647,(R Z6937 u99 99),Z2647,Z2647⟩⟩,⟨⟨Z594,Z3759,(R Z7603 u99 99),Z594⟩,⟨(R u32 Z1430 32),Z5280,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,Z6566,Z2154,Z2154⟩,⟨Z2958,Z7065,Z2958,Z2958⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4761 u78 78),Z7717,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1556 96),Z5658,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6736,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,Z7192,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z184,Z3394,Z7359,Z184⟩,⟨Z1143,Z5006,(R (R Z7819 u116 116) u119 119),Z1143⟩,⟨(R (R Z1867 u99 99) u116 116),Z6142,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u48 Z2458 48),Z6862,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z459,Z3589,(R Z7484 u119 119),Z459⟩,⟨Z1327,(R Z5183 u78 78),Z1327,Z1327⟩,⟨(R (R Z2026 u99 99) u119 119),Z6390,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2763,(R Z6973 u99 99),Z2763,Z2763⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3830,Z7638,(R (R Z640 u5 5) u9 9)⟩,⟨Z1474,Z5374,Z1474,Z1474⟩,⟨Z2179,(R Z6589 u99 99),Z2179,Z2179⟩,⟨Z2991,(R Z7112 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4791,(R Z7739 u99 99),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1602 96),Z5823,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z6759,Z2314,Z2314⟩,⟨Z3180,Z7231,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3441,(R Z7388 u119 119),(R Z272 u5 5)⟩,⟨Z1188,(R Z5065 u78 78),(R (R Z7839 u116 116) u119 119),Z1188⟩,⟨(R (R Z1920 u69 69) u97 97),Z6190,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6878 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3653,(R (R Z7535 u99 99) u119 119),(R (R Z511 u66 66) u78 78)⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨(R u112 Z2064 112),Z6450,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2783,(R (R Z7003 u99 99) u116 116),Z2783,Z2783⟩⟩,⟨⟨Z695,Z3869,Z7660,Z695⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨Z2206,Z6646,Z2206,Z2206⟩,⟨Z3031,(R (R Z7139 u99 99) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z1029,Z4819,(R Z7765 u119 119),Z1029⟩,⟨(R u32 Z1642 32),Z5978,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z6785,Z2340,Z2340⟩,⟨Z3225,(R Z7253 u119 119),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u112 (R u96 Z3310 96) 112),(R Z7281 u116 116),(R u1 Z43 1)⟩,⟨Z1095,(R Z4916 u78 78),(R (R Z7785 u99 99) u116 116),Z1095⟩,⟨Z1750,Z6046,Z1750,Z1750⟩,⟨(R u112 Z2376 112),Z6828,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z335,Z3493,Z7443,Z335⟩,⟨(R u96 Z1236 96),(R Z5100 u78 78),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1957,Z6290,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6908 u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z565,Z3706,Z7578,Z565⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨(R (R Z2134 u73 73) u97 97),Z6514,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z7035,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4737,(R Z7698 u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1520 32),Z5538,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z6721,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z7164,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z158,Z3352,Z7325,Z158⟩,⟨Z1127,Z4957,(R Z7803 u116 116),Z1127⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨(R u112 Z2428 112),(R (R Z6850 u99 99) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z377,Z3538,Z7469,Z377⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z5143 u78 78),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1988,Z6342,Z1988,Z1988⟩,⟨(R u113 Z2714 113),Z6949,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z607,Z3763,Z7613,Z607⟩,⟨(R u96 Z1444 96),Z5290,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2162,(R Z6571 u99 99),Z2162,Z2162⟩,⟨(R (R Z2968 u50 50) u57 57),Z7083,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4769,(R Z7721 u116 116),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1574 32),Z5712,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),Z6741,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,Z7199,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3412,(R (R Z7364 u99 99) u116 116),(R Z193 u66 66)⟩,⟨Z1160,Z5024,Z7824,Z1160⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R u48 Z2463 48),Z6866,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z473,Z3615,(R Z7492 u99 99),Z473⟩,⟨Z1338,Z5195,Z1338,Z1338⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,⟨Z2770,Z6980,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z3847,(R Z7648 u119 119),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1479,Z5413,Z1479,Z1479⟩,⟨Z2184,(R Z6598 u99 99),Z2184,Z2184⟩,⟨Z2996,(R Z7119 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z999,Z4802,(R Z7744 u119 119),Z999⟩,⟨(R u96 Z1606 96),Z5887,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,Z6764,Z2326,Z2326⟩,⟨Z3189,Z7235,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3447,(R Z7394 u119 119),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1198 u119 119),(R Z5069 u78 78),(R Z7844 u119 119),(R Z1198 u119 119)⟩,⟨Z1925,Z6202,Z1925,Z1925⟩,⟨(R u112 Z2487 112),Z6882,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z522,Z3661,(R Z7540 u116 116),Z522⟩,⟨Z1363,Z5228,Z1363,Z1363⟩,⟨(R u112 Z2071 112),(R Z6459 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2792 51),(R Z7007 u99 99),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z736,Z3873,(R Z7669 u119 119),Z736⟩,⟨Z1504,Z5455,Z1504,Z1504⟩,⟨Z2214,(R (R Z6660 u116 116) u119 119),Z2214,Z2214⟩,⟨Z3044,(R Z7143 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z1041 u116 116),Z4843,(R Z7769 u99 99),(R Z1041 u116 116)⟩,⟨(R u96 Z1646 96),Z5990,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,Z6796,Z2344,Z2344⟩,⟨Z3236,(R Z7258 u99 99),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3321,(R Z7287 u119 119),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1101,Z4927,(R Z7789 u99 99),Z1101⟩,⟨(R (R Z1760 u66 66) u97 97),Z6058,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2388 112),(R Z6833 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3510,Z7451,(R u67 Z345 67)⟩,⟨(R u96 Z1244 96),(R Z5110 u78 78),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1966,Z6306,Z1966,Z1966⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6913 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z573,Z3716,Z7590,Z573⟩,⟨Z1413,Z5265,Z1413,Z1413⟩,⟨Z2140,(R Z6534 u99 99),Z2140,Z2140⟩,⟨(R u113 Z2930 113),(R Z7044 u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4744,(R Z7702 u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1531 32),Z5577,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),(R Z6725 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7171,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3373,(R Z7334 u99 99),(R Z163 u3 3)⟩,⟨Z1133,Z4979,(R Z7807 u116 116),Z1133⟩,⟨Z1834,Z6110,Z1834,Z1834⟩,⟨(R u112 Z2432 112),(R Z6854 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z383,Z3557,(R Z7476 u116 116),Z383⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z5147 u78 78),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1993,Z6358,Z1993,Z1993⟩,⟨(R Z2731 u119 119),Z6956,(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z616,Z3810,Z7617,Z616⟩,⟨(R u96 Z1451 96),Z5303,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2168,(R (R Z6579 u99 99) u116 116),Z2168,Z2168⟩,⟨Z2982,Z7090,Z2982,Z2982⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4774,(R Z7728 u119 119),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1578 32),Z5729,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2302,Z6745,Z2302,Z2302⟩,⟨Z3155,(R Z7206 u99 99),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z261,Z3424,(R Z7368 u99 99),Z261⟩,⟨Z1167,(R Z5057 u78 78),Z7831,Z1167⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6174,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R (R Z6870 u116 116) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z481 u9 9),Z3619,(R Z7506 u116 116),(R Z481 u9 9)⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨(R u48 Z2039 48),Z6418,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2775,Z6991,Z2775,Z2775⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3859,(R Z7652 u99 99),(R (R Z670 u69 69) u73 73)⟩,⟨Z1484,Z5431,Z1484,Z1484⟩,⟨Z2191,(R Z6614 u119 119),Z2191,Z2191⟩,⟨(R u51 Z3004 51),Z7125,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z1005,Z4807,(R (R Z7755 u116 116) u119 119),Z1005⟩,⟨(R u32 Z1627 32),Z5951,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2331,(R Z6770 u99 99),Z2331,Z2331⟩,⟨Z3202,(R Z7242 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z308,Z3454,Z7404,Z308⟩,⟨(R u32 Z1203 32),(R Z5075 u78 78),(R Z7850 u119 119),(R u32 Z1203 32)⟩,⟨Z1934,(R Z6218 u119 119),Z1934,Z1934⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6891,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3668,(R Z7552 u116 116),(R (R Z536 u3 3) u9 9)⟩,⟨Z1381,Z5235,Z1381,Z1381⟩,⟨Z2079,Z6474,Z2079,Z2079⟩,⟨Z2797,(R Z7018 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z740,Z3877,(R Z7676 u116 116),Z740⟩,⟨Z1508,Z5467,Z1508,Z1508⟩,⟨Z2227,(R Z6674 u119 119),Z2227,Z2227⟩,⟨(R Z3050 u115 115),Z7149,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4860,(R Z7773 u99 99),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1652 96),Z5998,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2348,Z6806,Z2348,Z2348⟩,⟨(R Z3258 u119 119),(R Z7262 u99 99),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R u48 (R u32 Z3274 32) 48),(R Z7268 u119 119),(R u1 Z36 1)⟩,⟨Z1077,Z4888,(R (R Z7778 u99 99) u119 119),Z1077⟩,⟨Z1723,Z6018,Z1723,Z1723⟩,⟨(R u48 Z2359 48),Z6821,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3462,(R Z7430 u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),(R Z5089 u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨(R u113 Z2557 113),(R Z6897 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u67 Z546 67),Z3679,(R Z7569 u99 99),(R u67 Z546 67)⟩,⟨Z1397,Z5248,Z1397,Z1397⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6486,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2861,(R Z7025 u116 116),Z2861,Z2861⟩⟩,⟨⟨Z763,Z3882,(R Z7682 u119 119),Z763⟩,⟨Z1513,Z5480,Z1513,Z1513⟩,⟨Z2238,Z6710,Z2238,Z2238⟩,⟨Z3077,Z7155,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3327,(R Z7301 u116 116),(R (R u67 Z139 67) u99 99)⟩,⟨Z1115,Z4938,(R Z7794 u99 99),Z1115⟩,⟨(R u51 Z1771 51),Z6074,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2405 48),Z6843,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z356,Z3522,(R Z7456 u99 99),Z356⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5129 u78 78),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1972,Z6319,Z1972,Z1972⟩,⟨(R u51 Z2637 51),Z6929,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z588,Z3741,(R (R Z7599 u99 99) u116 116),Z588⟩,⟨(R u32 Z1424 32),Z5272,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2146,Z6551,Z2146,Z2146⟩,⟨(R u113 Z2939 113),Z7060,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z900,(R Z4757 u78 78),(R Z7712 u116 116),Z900⟩,⟨(R u96 Z1546 96),Z5636,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6730,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3134,Z7186,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3388,(R Z7349 u119 119),(R u67 Z174 67)⟩,⟨Z1140,Z4993,Z7816,Z1140⟩,⟨Z1859,Z6130,Z1859,Z1859⟩,⟨(R u112 Z2437 112),(R Z6859 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z403,Z3566,Z7481,Z403⟩,⟨Z1315,(R Z5167 u78 78),Z1315,Z1315⟩,⟨Z2007,(R Z6378 u116 116),Z2007,Z2007⟩,⟨(R (R Z2756 u50 50) u53 53),Z6966,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z628,Z3826,(R Z7628 u119 119),Z628⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2176,(R (R Z6586 u99 99) u119 119),Z2176,Z2176⟩,⟨Z2988,Z7108,Z2988,Z2988⟩⟩,⟨⟨(R u67 Z968 67),Z4779,(R Z7736 u99 99),(R u67 Z968 67)⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,Z6756,Z2310,Z2310⟩,⟨Z3165,Z7224,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z267,Z3436,(R (R Z7384 u116 116) u119 119),Z267⟩,⟨Z1180,(R Z5062 u78 78),(R Z7836 u116 116),Z1180⟩,⟨Z1911,Z6184,Z1911,Z1911⟩,⟨(R u112 Z2476 112),Z6875,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z3639,(R Z7532 u99 99),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1351,Z5216,Z1351,Z1351⟩,⟨(R u48 Z2050 48),Z6438,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2780,Z6999,Z2780,Z2780⟩⟩,⟨⟨Z680,Z3864,(R Z7657 u99 99),Z680⟩,⟨Z1497,Z5436,Z1497,Z1497⟩,⟨Z2203,Z6634,Z2203,Z2203⟩,⟨Z3026,Z7135,Z3026,Z3026⟩⟩,⟨⟨Z1017,Z4816,Z7760,Z1017⟩,⟨(R u32 Z1636 32),Z5966,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2337,Z6781,Z2337,Z2337⟩,⟨Z3210,(R Z7248 u99 99),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u112 (R u96 Z3300 96) 112),(R Z7278 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1091 u69 69) u81 81),(R Z4910 u78 78),(R (R Z7782 u99 99) u116 116),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6034,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z6825 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u67 Z332 67),Z3467,Z7437,(R u67 Z332 67)⟩,⟨(R u96 Z1229 96),(R Z5094 u78 78),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1954,(R Z6272 u116 116),Z1954,Z1954⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6905,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z557,Z3701,(R Z7574 u119 119),Z557⟩,⟨Z1404,Z5258,Z1404,Z1404⟩,⟨(R Z2130 u97 97),Z6502,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7031 u119 119),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z774,(R Z4733 u78 78),(R Z7691 u116 116),Z774⟩,⟨Z1517,Z5503,Z1517,Z1517⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨(R Z3103 u116 116),(R Z7161 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨Z154,Z3337,(R Z7311 u99 99),Z154⟩,⟨Z1124,Z4948,Z7798,Z1124⟩,⟨Z1818,(R Z6079 u116 116),Z1818,Z1818⟩,⟨(R u48 Z2409 48),Z6847,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z372,Z3533,(R Z7460 u99 99),Z372⟩,⟨Z1281,(R Z5139 u78 78),Z1281,Z1281⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨Z2648,(R Z6940 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z595,Z3760,(R Z7604 u99 99),Z595⟩,⟨(R u32 Z1431 32),Z5285,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2156,Z6567,Z2156,Z2156⟩,⟨Z2959,(R Z7073 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z920,(R Z4762 u78 78),(R Z7718 u116 116),Z920⟩,⟨(R u96 Z1558 96),Z5666,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6738,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,(R Z7193 u99 99),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z185,Z3395,Z7361,Z185⟩,⟨Z1145,Z5007,(R Z7820 u116 116),Z1145⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6146 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u48 Z2459 48),(R Z6863 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z470,Z3596,(R Z7485 u119 119),Z470⟩,⟨Z1330,(R Z5184 u78 78),Z1330,Z1330⟩,⟨(R Z2027 u119 119),Z6398,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2764,(R Z6976 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3831,(R Z7643 u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨Z1476,Z5380,Z1476,Z1476⟩,⟨Z2180,(R Z6590 u99 99),Z2180,Z2180⟩,⟨Z2993,Z7113,Z2993,Z2993⟩⟩,⟨⟨Z989,Z4793,(R Z7740 u99 99),Z989⟩,⟨(R u96 Z1603 96),Z5857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,(R Z6760 u119 119),Z2315,Z2315⟩,⟨Z3181,(R Z7232 u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z289,Z3443,Z7389,Z289⟩,⟨Z1195,(R Z5066 u78 78),(R Z7840 u116 116),Z1195⟩,⟨(R (R Z1922 u69 69) u97 97),Z6194,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6879 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z512,Z3654,(R Z7536 u99 99),Z512⟩,⟨Z1356,Z5225,Z1356,Z1356⟩,⟨(R u112 Z2065 112),Z6454,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2784,(R Z7004 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z697,Z3870,(R Z7661 u116 116),Z697⟩,⟨Z1501,Z5440,Z1501,Z1501⟩,⟨Z2209,Z6650,Z2209,Z2209⟩,⟨Z3032,(R Z7140 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z1036,Z4821,Z7766,Z1036⟩,⟨(R u96 Z1643 96),Z5982,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z6786,Z2341,Z2341⟩,⟨Z3233,Z7254,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3317,(R Z7282 u116 116),(R u1 Z44 1)⟩,⟨Z1096,Z4923,(R (R Z7786 u99 99) u116 116),Z1096⟩,⟨Z1752,Z6048,Z1752,Z1752⟩,⟨(R u112 Z2377 112),Z6829,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z336,Z3495,(R Z7444 u99 99),Z336⟩,⟨(R u96 Z1238 96),(R Z5104 u78 78),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6910,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z567,Z3708,(R Z7579 u99 99),Z567⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6518 u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z7036,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4739,(R (R Z7699 u99 99) u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1521 32),Z5543,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),(R Z6722 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R Z7167 u119 119),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z159,Z3357,(R Z7326 u116 116),Z159⟩,⟨Z1128,Z4959,(R (R Z7804 u116 116) u119 119),Z1128⟩,⟨Z1828,Z6094,Z1828,Z1828⟩,⟨(R u112 Z2429 112),(R Z6851 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z378,Z3540,(R Z7470 u119 119),Z378⟩,⟨(R Z1302 u81 81),(R Z5144 u78 78),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1989,Z6346,Z1989,Z1989⟩,⟨(R u113 Z2724 113),(R Z6950 u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z612,Z3764,(R Z7614 u119 119),Z612⟩,⟨(R u96 Z1445 96),Z5291,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2164,(R Z6574 u99 99),Z2164,Z2164⟩,⟨(R (R Z2970 u50 50) u57 57),Z7085,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z4771,Z7724,(R Z931 u81 81)⟩,⟨(R u32 Z1575 32),Z5720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z6742 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3152,Z7200,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z247,Z3417,(R Z7365 u99 99),Z247⟩,⟨Z1161,Z5042,(R Z7827 u119 119),Z1161⟩,⟨Z1873,Z6162,Z1873,Z1873⟩,⟨(R u48 Z2466 48),Z6867,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z475,Z3616,(R Z7495 u116 116),Z475⟩,⟨Z1339,Z5197,Z1339,Z1339⟩,⟨(R u48 Z2032 48),Z6406,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2771,Z6981,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z3848,Z7649,(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1480,Z5418,Z1480,Z1480⟩,⟨Z2185,Z6602,Z2185,Z2185⟩,⟨Z2997,Z7120,Z2997,Z2997⟩⟩,⟨⟨Z1002,Z4803,(R Z7750 u119 119),Z1002⟩,⟨(R u96 Z1607 96),Z5907,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z6765,Z2327,Z2327⟩,⟨Z3191,Z7236,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3449,Z7396,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R Z1199 u119 119),(R Z5070 u78 78),(R Z7845 u119 119),(R Z1199 u119 119)⟩,⟨Z1929,Z6206,Z1929,Z1929⟩,⟨(R u113 Z2507 113),Z6883,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z531,Z3663,Z7545,Z531⟩,⟨Z1372,Z5230,Z1372,Z1372⟩,⟨(R u112 Z2073 112),Z6462,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z2794 51),(R Z7008 u99 99),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z737,Z3874,(R Z7673 u116 116),Z737⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨Z2218,(R Z6662 u116 116),Z2218,Z2218⟩,⟨(R Z3046 u115 115),(R Z7144 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z1042,Z4853,(R (R Z7770 u99 99) u116 116),Z1042⟩,⟨(R u96 Z1648 96),(R Z5993 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,(R Z6797 u99 99),Z2345,Z2345⟩,⟨Z3249,(R (R Z7259 u99 99) u116 116),Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3323,(R Z7288 u119 119),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1102,Z4928,(R Z7790 u99 99),Z1102⟩,⟨(R (R Z1761 u66 66) u97 97),Z6062,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2401,(R Z6839 u99 99),Z2401,Z2401⟩⟩,⟨⟨Z346,Z3512,Z7452,Z346⟩,⟨(R u96 Z1245 96),(R Z5116 u78 78),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6915,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z574,Z3719,(R Z7593 u119 119),Z574⟩,⟨(R u32 Z1414 32),Z5266,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2141,Z6538,Z2141,Z2141⟩,⟨(R u113 Z2933 113),Z7045,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4745,(R Z7704 u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1532 32),Z5592,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6726,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7179 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3375,(R Z7337 u116 116),(R Z164 u3 3)⟩,⟨Z1134,Z4985,(R Z7808 u119 119),Z1134⟩,⟨Z1840,Z6114,Z1840,Z1840⟩,⟨(R u112 Z2433 112),(R Z6855 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z391,Z3559,(R Z7477 u116 116),Z391⟩,⟨Z1307,(R Z5148 u78 78),Z1307,Z1307⟩,⟨Z1996,Z6362,Z1996,Z1996⟩,⟨Z2734,Z6960,Z2734,Z2734⟩⟩,⟨⟨Z617,Z3813,(R Z7618 u116 116),Z617⟩,⟨(R u96 Z1452 96),Z5304,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2169,(R (R Z6580 u99 99) u116 116),Z2169,Z2169⟩,⟨Z2983,Z7097,Z2983,Z2983⟩⟩,⟨⟨Z936,Z4775,Z7732,Z936⟩,⟨(R u32 Z1579 32),Z5733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2304,Z6747,Z2304,Z2304⟩,⟨Z3156,(R Z7209 u116 116),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z262,Z3427,(R Z7369 u99 99),Z262⟩,⟨Z1170,(R Z5058 u78 78),Z7832,Z1170⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6175,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2472 112),(R Z6871 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z483 u9 9),Z3620,(R Z7513 u99 99),(R Z483 u9 9)⟩,⟨Z1347,Z5209,Z1347,Z1347⟩,⟨(R u48 Z2041 48),Z6422,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2776,(R Z6992 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z676,Z3860,(R Z7653 u99 99),Z676⟩,⟨Z1485,Z5432,Z1485,Z1485⟩,⟨Z2192,Z6618,Z2192,Z2192⟩,⟨Z3005,(R Z7128 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z1011,Z4808,(R Z7756 u116 116),Z1011⟩,⟨(R u32 Z1628 32),Z5954,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,(R Z6773 u116 116),Z2332,Z2332⟩,⟨Z3205,Z7243,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z309,Z3455,Z7410,Z309⟩,⟨(R u32 Z1206 32),(R Z5077 u78 78),(R Z7851 u119 119),(R u32 Z1206 32)⟩,⟨Z1937,Z6222,Z1937,Z1937⟩,⟨(R u113 Z2553 113),(R Z6892 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3670,(R (R Z7553 u116 116) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨Z1383,Z5236,Z1383,Z1383⟩,⟨Z2083,(R Z6477 u119 119),Z2083,Z2083⟩,⟨(R u51 Z2805 51),Z7019,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z747,Z3878,(R Z7677 u116 116),Z747⟩,⟨Z1509,Z5468,Z1509,Z1509⟩,⟨Z2228,Z6678,Z2228,Z2228⟩,⟨(R Z3051 u115 115),Z7150,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4868,(R Z7774 u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1653 96),Z6002,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),Z6808,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3259 u119 119),(R Z7263 u99 99),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R u48 (R u32 Z3280 32) 48),(R Z7274 u119 119),(R u1 Z37 1)⟩,⟨Z1083,(R Z4904 u78 78),(R Z7779 u99 99),Z1083⟩,⟨Z1730,Z6022,Z1730,Z1730⟩,⟨(R u48 Z2360 48),Z6822,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3463,Z7431,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),(R Z5091 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1950,Z6254,Z1950,Z1950⟩,⟨(R u113 Z2558 113),Z6898,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u67 Z547 67),Z3680,Z7571,(R u67 Z547 67)⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6490,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2864,(R Z7026 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z771,Z3884,(R Z7683 u119 119),Z771⟩,⟨Z1514,Z5483,Z1514,Z1514⟩,⟨(R Z2239 u99 99),Z6713,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3078,(R Z7158 u116 116),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z7302,Z141⟩,⟨Z1119,Z4939,(R Z7795 u99 99),Z1119⟩,⟨(R u51 Z1773 51),Z6076,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2406 48),(R Z6844 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z357,Z3524,(R (R Z7457 u99 99) u119 119),Z357⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5132 u78 78),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1973,Z6322,Z1973,Z1973⟩,⟨Z2645,Z6934,Z2645,Z2645⟩⟩,⟨⟨Z590,Z3756,(R (R Z7601 u99 99) u119 119),Z590⟩,⟨(R u32 Z1425 32),Z5277,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,(R Z6554 u119 119),Z2150,Z2150⟩,⟨Z2942,(R Z7062 u116 116),Z2942,Z2942⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4758 u78 78),(R Z7714 u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1547 96),Z5638,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6731,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3135,Z7187,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3392,(R Z7353 u99 99),(R u67 Z175 67)⟩,⟨Z1141,Z5003,Z7817,Z1141⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6134 u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u48 Z2456 48),Z6860,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z404,Z3572,Z7482,Z404⟩,⟨Z1316,(R Z5173 u78 78),Z1316,Z1316⟩,⟨(R (R Z2024 u99 99) u119 119),Z6382,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6971,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z634,Z3828,(R Z7629 u119 119),Z634⟩,⟨Z1472,Z5345,Z1472,Z1472⟩,⟨Z2177,(R (R Z6587 u99 99) u119 119),Z2177,Z2177⟩,⟨Z2989,(R Z7109 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u67 Z970 67),Z4785,(R (R Z7737 u99 99) u119 119),(R u67 Z970 67)⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z6757,Z2312,Z2312⟩,⟨Z3175,Z7228,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3437,(R Z7385 u116 116),(R Z269 u5 5)⟩,⟨Z1185,(R Z5063 u78 78),(R (R Z7837 u116 116) u119 119),Z1185⟩,⟨(R Z1918 u97 97),Z6186,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2477 112),Z6876,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3641,(R (R Z7533 u99 99) u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨(R u112 Z2058 112),Z6442,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2781,(R Z7001 u99 99),Z2781,Z2781⟩⟩,⟨⟨Z692,Z3866,(R Z7658 u99 99),Z692⟩,⟨Z1498,Z5437,Z1498,Z1498⟩,⟨Z2204,(R Z6638 u119 119),Z2204,Z2204⟩,⟨Z3028,(R Z7137 u99 99),Z3028,Z3028⟩⟩,⟨⟨Z1018,Z4817,(R Z7763 u119 119),Z1018⟩,⟨(R u32 Z1638 32),Z5970,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2338,Z6783,Z2338,Z2338⟩,⟨Z3222,(R Z7251 u116 116),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u112 (R u96 Z3306 96) 112),(R (R Z7279 u116 116) u119 119),(R u1 Z41 1)⟩,⟨(R (R Z1093 u69 69) u81 81),(R Z4912 u78 78),(R (R (R Z7783 u99 99) u116 116) u119 119),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6038,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6826,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u67 Z333 67),Z3488,Z7439,(R u67 Z333 67)⟩,⟨(R u96 Z1232 96),(R Z5095 u78 78),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1955,Z6274,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6906,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u67 Z558 67),Z3703,Z7576,(R u67 Z558 67)⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨(R (R Z2131 u73 73) u97 97),Z6506,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7032 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z775,Z4734,(R Z7693 u119 119),Z775⟩,⟨Z1518,Z5524,Z1518,Z1518⟩,⟨(R u48 Z2243 48),Z6717,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3104 u116 116),(R Z7162 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨Z155,Z3339,(R Z7314 u116 116),Z155⟩,⟨Z1125,Z4953,(R Z7799 u119 119),Z1125⟩,⟨Z1820,Z6082,Z1820,Z1820⟩,⟨(R u48 Z2410 48),(R Z6848 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z374,Z3534,(R Z7464 u119 119),Z374⟩,⟨Z1284,(R Z5140 u78 78),Z1284,Z1284⟩,⟨Z1977,(R Z6334 u119 119),Z1977,Z1977⟩,⟨(R u113 Z2712 113),Z6941,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z605,Z3761,(R Z7606 u116 116),Z605⟩,⟨(R u32 Z1432 32),Z5286,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2158,(R Z6569 u99 99),Z2158,Z2158⟩,⟨Z2962,(R Z7076 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z922,(R Z4763 u78 78),(R (R Z7719 u116 116) u119 119),Z922⟩,⟨(R u96 Z1560 96),Z5693,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R Z6739 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z7197,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z186,Z3397,(R Z7362 u99 99),Z186⟩,⟨Z1147,Z5015,(R Z7822 u116 116),Z1147⟩,⟨(R (R Z1869 u99 99) u116 116),Z6150,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u48 Z2461 48),Z6864,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z471,Z3613,Z7487,Z471⟩,⟨Z1333,(R Z5185 u78 78),Z1333,Z1333⟩,⟨(R (R Z2028 u99 99) u119 119),Z6400,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2768,(R Z6978 u119 119),Z2768,Z2768⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3832,(R Z7646 u116 116),(R (R Z644 u5 5) u9 9)⟩,⟨Z1477,Z5391,Z1477,Z1477⟩,⟨Z2182,(R Z6591 u99 99),Z2182,Z2182⟩,⟨Z2994,(R Z7114 u119 119),Z2994,Z2994⟩⟩,⟨⟨Z992,Z4799,Z7741,Z992⟩,⟨(R u96 Z1604 96),Z5879,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,Z6761,Z2318,Z2318⟩,⟨Z3182,Z7233,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3445,(R Z7392 u119 119),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R Z1196 u119 119),(R Z5067 u78 78),(R Z7842 u116 116),(R Z1196 u119 119)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6198 u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6880 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z518,Z3656,(R Z7538 u99 99),Z518⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨(R u112 Z2067 112),(R Z6457 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2785,(R (R Z7005 u99 99) u119 119),Z2785,Z2785⟩⟩,⟨⟨Z724,Z3871,(R Z7663 u119 119),Z724⟩,⟨Z1502,Z5442,Z1502,Z1502⟩,⟨Z2210,(R Z6654 u116 116),Z2210,Z2210⟩,⟨Z3035,(R (R Z7141 u99 99) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z1037 u116 116),Z4840,Z7767,(R Z1037 u116 116)⟩,⟨(R u96 Z1644 96),Z5983,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,(R Z6787 u116 116),Z2342,Z2342⟩,⟨Z3234,Z7255,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3318,(R Z7283 u119 119),(R u1 Z45 1)⟩,⟨Z1098,Z4924,(R (R Z7787 u99 99) u119 119),Z1098⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u112 Z2385 112),(R Z6830 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u67 Z343 67),Z3496,(R Z7447 u116 116),(R u67 Z343 67)⟩,⟨(R u96 Z1241 96),(R Z5106 u78 78),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1960,Z6298,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6911 u116 116),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z568,Z3710,(R Z7584 u119 119),Z568⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2136,Z6526,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z7039,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4742,(R Z7700 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1522 32),Z5559,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z6723,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,(R Z7168 u119 119),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z160,Z3359,Z7330,Z160⟩,⟨Z1129,Z4969,(R Z7805 u116 116),Z1129⟩,⟨Z1831,Z6098,Z1831,Z1831⟩,⟨(R u112 Z2430 112),(R (R Z6852 u99 99) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z379,Z3553,(R Z7474 u116 116),Z379⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z5145 u78 78),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z6953 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z613,Z3784,Z7615,Z613⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2166,(R (R Z6577 u99 99) u116 116),Z2166,Z2166⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7086 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4772,Z7726,(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1576 32),Z5726,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2292,Z6743,Z2292,Z2292⟩,⟨Z3153,Z7201,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z258,Z3418,(R (R Z7366 u99 99) u119 119),Z258⟩,⟨Z1162,Z5044,(R Z7828 u119 119),Z1162⟩,⟨(R (R Z1893 u5 5) u33 33),Z6166,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u48 Z2467 48),Z6868,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z478,Z3617,(R Z7497 u119 119),Z478⟩,⟨Z1341,Z5202,Z1341,Z1341⟩,⟨(R u48 Z2035 48),Z6410,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2773,(R Z6983 u99 99),Z2773,Z2773⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3854,Z7650,(R (R Z668 u69 69) u78 78)⟩,⟨Z1482,Z5422,Z1482,Z1482⟩,⟨Z2188,(R Z6606 u116 116),Z2188,Z2188⟩,⟨Z2998,(R Z7122 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z1003,Z4804,Z7752,Z1003⟩,⟨(R u96 Z1608 96),(R Z5919 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2328,Z6767,Z2328,Z2328⟩,⟨Z3193,(R Z7239 u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z3451,(R Z7402 u99 99),(R (R Z299 u66 66) u78 78)⟩,⟨(R Z1200 u119 119),(R Z5071 u78 78),Z7847,(R Z1200 u119 119)⟩,⟨Z1930,(R Z6210 u116 116),Z1930,Z1930⟩,⟨(R u113 Z2508 113),Z6887,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3665,(R Z7548 u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨Z1374,Z5231,Z1374,Z1374⟩,⟨(R u112 Z2074 112),Z6466,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2795,(R Z7010 u116 116),Z2795,Z2795⟩⟩,⟨⟨Z738,Z3875,(R (R Z7674 u116 116) u119 119),Z738⟩,⟨Z1506,Z5460,Z1506,Z1506⟩,⟨Z2219,(R Z6666 u116 116),Z2219,Z2219⟩,⟨(R Z3047 u115 115),(R Z7146 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1044,Z4854,(R Z7771 u99 99),Z1044⟩,⟨(R u96 Z1649 96),(R Z5994 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,Z6798,Z2346,Z2346⟩,⟨Z3250,(R Z7260 u99 99),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3324,(R Z7289 u119 119),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1103,Z4929,(R (R Z7791 u99 99) u119 119),Z1103⟩,⟨(R (R Z1762 u66 66) u97 97),Z6063,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2402 48),Z6840,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3514,(R Z7453 u99 99),(R Z350 u69 69)⟩,⟨(R u96 Z1247 96),(R Z5122 u78 78),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1969,(R Z6314 u99 99),Z1969,Z1969⟩,⟨(R u51 Z2600 51),Z6916,(R u51 Z2600 51),(R u51 Z2600 51)⟩⟩,⟨⟨Z581,Z3733,Z7594,Z581⟩,⟨(R u32 Z1418 32),Z5267,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2143,Z6542,Z2143,Z2143⟩,⟨(R u113 Z2934 113),(R Z7049 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4751 u78 78),Z7705,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1533 32),Z5601,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),(R Z6727 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7183,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3382,(R Z7339 u119 119),(R Z165 u3 3)⟩,⟨Z1137,Z4987,(R Z7812 u119 119),Z1137⟩,⟨Z1843,Z6118,Z1843,Z1843⟩,⟨(R u112 Z2434 112),Z6856,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z392,Z3560,(R Z7478 u116 116),Z392⟩,⟨Z1309,(R Z5152 u78 78),Z1309,Z1309⟩,⟨Z1997,(R Z6366 u99 99),Z1997,Z1997⟩,⟨Z2748,Z6961,Z2748,Z2748⟩⟩,⟨⟨Z618,Z3816,(R (R Z7619 u116 116) u119 119),Z618⟩,⟨(R u96 Z1456 96),Z5305,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2170,(R Z6581 u99 99),Z2170,Z2170⟩,⟨Z2984,(R Z7098 u99 99),Z2984,Z2984⟩⟩,⟨⟨(R u51 Z945 51),Z4776,(R Z7733 u99 99),(R u51 Z945 51)⟩,⟨(R u32 Z1580 32),Z5738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,Z6750,Z2305,Z2305⟩,⟨Z3157,Z7210,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z263,Z3432,(R Z7373 u119 119),Z263⟩,⟨Z1173,(R Z5059 u78 78),(R (R Z7833 u116 116) u119 119),Z1173⟩,⟨Z1899,Z6178,Z1899,Z1899⟩,⟨(R u112 Z2473 112),(R Z6872 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z484 u9 9),Z3632,(R Z7522 u99 99),(R Z484 u9 9)⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨(R u48 Z2045 48),(R Z6426 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2777,(R Z6995 u116 116),Z2777,Z2777⟩⟩,⟨⟨Z677,Z3861,(R (R Z7654 u99 99) u116 116),Z677⟩,⟨Z1486,Z5433,Z1486,Z1486⟩,⟨Z2193,Z6622,Z2193,Z2193⟩,⟨Z3006,(R Z7131 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z1014,Z4809,(R Z7757 u116 116),Z1014⟩,⟨(R u32 Z1629 32),Z5958,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,Z6774,Z2334,Z2334⟩,⟨Z3206,(R Z7244 u119 119),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z310,Z3456,(R Z7425 u99 99),Z310⟩,⟨(R u32 Z1209 32),(R Z5083 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1942,Z6226,Z1942,Z1942⟩,⟨(R u113 Z2554 113),Z6894,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u67 Z543 67),Z3672,(R Z7554 u116 116),(R u67 Z543 67)⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨Z2084,(R Z6478 u119 119),Z2084,Z2084⟩,⟨Z2807,(R Z7022 u116 116),Z2807,Z2807⟩⟩,⟨⟨Z748,Z3879,(R Z7678 u119 119),Z748⟩,⟨Z1510,Z5469,Z1510,Z1510⟩,⟨Z2231,Z6686,Z2231,Z2231⟩,⟨Z3052,(R Z7152 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4870,(R Z7775 u99 99),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1655 96),(R Z6006 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R Z6809 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z7264 u99 99),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R u48 (R u32 Z3283 32) 48),Z7275,(R u1 Z38 1)⟩,⟨(R (R Z1089 u69 69) u81 81),(R Z4906 u78 78),(R Z7780 u99 99),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6026,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),(R Z6823 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3464,Z7432,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),(R Z5092 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1951,(R Z6258 u99 99),Z1951,Z1951⟩,⟨(R Z2574 u116 116),Z6899,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u67 Z555 67),Z3697,(R Z7572 u116 116),(R u67 Z555 67)⟩,⟨Z1401,Z5252,Z1401,Z1401⟩,⟨Z2110,Z6494,Z2110,Z2110⟩,⟨Z2865,(R Z7027 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z772,Z3885,(R Z7684 u119 119),Z772⟩,⟨Z1515,Z5499,Z1515,Z1515⟩,⟨(R Z2240 u99 99),Z6714,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3081,(R (R Z7159 u116 116) u119 119),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z152,Z3333,Z7304,Z152⟩,⟨Z1121,Z4940,(R Z7796 u99 99),Z1121⟩,⟨(R u51 Z1782 51),(R Z6077 u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2407 48),Z6845,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z365,Z3525,(R Z7458 u99 99),Z365⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5133 u78 78),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1974,Z6324,Z1974,Z1974⟩,⟨Z2646,Z6935,Z2646,Z2646⟩⟩,⟨⟨Z591,Z3758,(R Z7602 u99 99),Z591⟩,⟨(R u32 Z1426 32),Z5279,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,Z6558,Z2151,Z2151⟩,⟨Z2946,(R Z7064 u119 119),Z2946,Z2946⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4760 u78 78),Z7716,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1549 96),Z5657,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z6734,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3139,Z7191,Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3393,(R Z7358 u119 119),(R u67 Z176 67)⟩,⟨Z1142,Z5005,(R Z7818 u116 116),Z1142⟩,⟨(R Z1866 u99 99),Z6138,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2457 48),Z6861,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z405,Z3579,(R Z7483 u119 119),Z405⟩,⟨Z1317,(R Z5178 u78 78),Z1317,Z1317⟩,⟨(R Z2025 u99 99),(R Z6386 u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6972,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3829,(R Z7634 u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨Z1473,Z5368,Z1473,Z1473⟩,⟨Z2178,(R (R Z6588 u99 99) u119 119),Z2178,Z2178⟩,⟨Z2990,Z7111,Z2990,Z2990⟩⟩,⟨⟨(R u67 Z979 67),Z4787,(R Z7738 u99 99),(R u67 Z979 67)⟩,⟨(R u96 Z1601 96),Z5784,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,(R Z6758 u116 116),Z2313,Z2313⟩,⟨Z3179,(R Z7229 u99 99),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3439,(R Z7387 u116 116),(R Z270 u5 5)⟩,⟨Z1186,(R Z5064 u78 78),(R (R Z7838 u116 116) u119 119),Z1186⟩,⟨(R (R Z1919 u69 69) u97 97),Z6188,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2478 112),Z6877,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z3651,(R Z7534 u99 99),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1354,Z5223,Z1354,Z1354⟩,⟨(R u112 Z2061 112),Z6446,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2782,(R Z7002 u99 99),Z2782,Z2782⟩⟩,⟨⟨Z694,Z3868,(R Z7659 u99 99),Z694⟩,⟨Z1499,Z5438,Z1499,Z1499⟩,⟨Z2205,Z6642,Z2205,Z2205⟩,⟨Z3029,(R Z7138 u99 99),Z3029,Z3029⟩⟩,⟨⟨Z1027,Z4818,(R Z7764 u119 119),Z1027⟩,⟨(R u32 Z1640 32),Z5974,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2339,(R Z6784 u99 99),Z2339,Z2339⟩,⟨Z3223,Z7252,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u112 (R u96 Z3309 96) 112),(R Z7280 u116 116),(R u1 Z42 1)⟩,⟨(R (R Z1094 u69 69) u81 81),(R Z4915 u78 78),(R (R Z7784 u99 99) u116 116),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1749,Z6042,Z1749,Z1749⟩,⟨(R u112 Z2375 112),Z6827,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z334,Z3491,Z7441,Z334⟩,⟨(R u96 Z1235 96),(R Z5097 u78 78),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1956,(R Z6278 u119 119),Z1956,Z1956⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6907,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R Z561 u73 73),Z3704,Z7577,(R Z561 u73 73)⟩,⟨Z1407,Z5260,Z1407,Z1407⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6510 u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2892 u116 116),(R Z7033 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z777,Z4736,(R Z7697 u99 99),Z777⟩,⟨Z1519,Z5537,Z1519,Z1519⟩,⟨(R u48 Z2247 48),Z6719,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,(R Z7163 u119 119),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z156,Z3351,(R Z7323 u99 99),Z156⟩,⟨Z1126,Z4955,Z7801,Z1126⟩,⟨Z1821,(R Z6086 u119 119),Z1821,Z1821⟩,⟨(R u48 Z2411 48),(R Z6849 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z375,Z3536,(R Z7468 u116 116),Z375⟩,⟨Z1287,(R Z5141 u78 78),Z1287,Z1287⟩,⟨Z1981,Z6338,Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6945,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z606,Z3762,(R Z7608 u119 119),Z606⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2159,(R Z6570 u99 99),Z2159,Z2159⟩,⟨Z2965,(R Z7078 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z927,Z4768,(R Z7720 u116 116),Z927⟩,⟨(R u32 Z1573 32),Z5695,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z6740,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3150,(R Z7198 u119 119),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z187,Z3399,(R Z7363 u99 99),Z187⟩,⟨Z1148,Z5021,(R Z7823 u119 119),Z1148⟩,⟨(R Z1870 u116 116),(R Z6154 u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2462 48),(R Z6865 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z472,Z3614,Z7488,Z472⟩,⟨Z1335,(R Z5186 u78 78),Z1335,Z1335⟩,⟨(R (R Z2029 u99 99) u119 119),Z6402,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2769,Z6979,Z2769,Z2769⟩⟩,⟨⟨Z660,Z3842,Z7647,Z660⟩,⟨Z1478,Z5412,Z1478,Z1478⟩,⟨Z2183,(R Z6594 u99 99),Z2183,Z2183⟩,⟨Z2995,Z7115,Z2995,Z2995⟩⟩,⟨⟨Z993,Z4800,(R Z7742 u116 116),Z993⟩,⟨(R u96 Z1605 96),Z5883,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2319,Z6762,Z2319,Z2319⟩,⟨Z3184,(R Z7234 u119 119),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3446,(R Z7393 u119 119),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R Z1197 u119 119),(R Z5068 u78 78),(R Z7843 u119 119),(R Z1197 u119 119)⟩,⟨Z1924,(R Z6199 u99 99),Z1924,Z1924⟩,⟨(R u112 Z2485 112),Z6881,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z519,Z3660,Z7539,Z519⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨(R u112 Z2070 112),(R Z6458 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2786,(R Z7006 u99 99),Z2786,Z2786⟩⟩,⟨⟨Z735,Z3872,(R Z7667 u116 116),Z735⟩,⟨Z1503,Z5454,Z1503,Z1503⟩,⟨Z2211,(R (R Z6658 u116 116) u119 119),Z2211,Z2211⟩,⟨Z3037,(R Z7142 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z1040 u116 116),Z4842,Z7768,(R Z1040 u116 116)⟩,⟨(R u96 Z1645 96),Z5986,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,Z6788,Z2343,Z2343⟩,⟨Z3235,(R Z7257 u99 99),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3319,Z7284,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1100,Z4926,(R Z7788 u99 99),Z1100⟩,⟨(R Z1759 u97 97),Z6054,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2386 112),Z6831,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3500,(R Z7449 u119 119),(R u67 Z344 67)⟩,⟨(R u96 Z1242 96),(R Z5107 u78 78),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1963,Z6302,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6912,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z569,Z3715,(R Z7588 u99 99),Z569⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨Z2138,Z6530,Z2138,Z2138⟩,⟨(R u113 Z2928 113),Z7042,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4743,(R (R Z7701 u99 99) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1523 32),Z5561,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z6724,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7169 u119 119),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z161,Z3372,Z7333,Z161⟩,⟨Z1131,Z4971,(R Z7806 u116 116),Z1131⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨(R u112 Z2431 112),(R Z6853 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z382,Z3555,(R (R Z7475 u116 116) u119 119),Z382⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z5146 u78 78),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1992,Z6354,Z1992,Z1992⟩,⟨(R u113 Z2726 113),Z6954,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z614,Z3789,Z7616,Z614⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2167,(R (R Z6578 u99 99) u116 116),Z2167,Z2167⟩,⟨Z2978,(R Z7089 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4773,(R Z7727 u119 119),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R Z6744 u119 119),Z2295,Z2295⟩,⟨Z3154,Z7205,Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z260,Z3420,(R Z7367 u99 99),Z260⟩,⟨Z1164,Z5054,(R Z7829 u119 119),Z1164⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6170,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2468 48),(R Z6869 u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z480 u9 9),Z3618,(R Z7503 u99 99),(R Z480 u9 9)⟩,⟨Z1342,Z5203,Z1342,Z1342⟩,⟨(R u48 Z2038 48),(R Z6414 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2774,(R Z6986 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z3858,Z7651,(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1483,Z5423,Z1483,Z1483⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨Z2999,(R Z7124 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z1004,Z4805,(R Z7754 u116 116),Z1004⟩,⟨Z1624,Z5923,Z1624,Z1624⟩,⟨Z2330,Z6769,Z2330,Z2330⟩,⟨Z3194,Z7240,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z300,Z3452,Z7403,Z300⟩,⟨Z1201,(R Z5072 u78 78),(R Z7849 u119 119),Z1201⟩,⟨Z1931,Z6214,Z1931,Z1931⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3666,Z7551,(R (R Z534 u3 3) u9 9)⟩,⟨Z1376,Z5234,Z1376,Z1376⟩,⟨(R u112 Z2076 112),(R Z6470 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2796,(R Z7016 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z739,Z3876,(R Z7675 u116 116),Z739⟩,⟨Z1507,Z5464,Z1507,Z1507⟩,⟨Z2225,(R Z6670 u116 116),Z2225,Z2225⟩,⟨(R Z3049 u115 115),(R Z7148 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4859,(R (R Z7772 u99 99) u119 119),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1650 96),(R Z5995 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,(R Z6800 u116 116),Z2347,Z2347⟩,⟨Z3256,(R (R Z7261 u99 99) u119 119),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3325,Z7291,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1105,Z4931,(R (R Z7792 u99 99) u119 119),Z1105⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6066 u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2403 48),Z6841,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z353,Z3517,(R Z7454 u99 99),Z353⟩,⟨Z1254,(R Z5125 u78 78),Z1254,Z1254⟩,⟨Z1970,(R Z6315 u99 99),Z1970,Z1970⟩,⟨(R u51 Z2633 51),(R Z6923 u99 99),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z586,Z3735,(R Z7597 u99 99),Z586⟩,⟨(R u32 Z1419 32),Z5269,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,(R Z6546 u116 116),Z2144,Z2144⟩,⟨(R u113 Z2936 113),Z7050,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z883,(R Z4754 u78 78),(R Z7708 u119 119),Z883⟩,⟨(R u32 Z1534 32),Z5603,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6728,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3132,(R Z7184 u119 119),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3384,(R Z7344 u99 99),(R u67 Z172 67)⟩,⟨Z1138,Z4989,(R Z7813 u119 119),Z1138⟩,⟨Z1844,Z6122,Z1844,Z1844⟩,⟨(R u112 Z2435 112),(R Z6857 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z400,Z3561,(R Z7479 u119 119),Z400⟩,⟨Z1310,(R Z5157 u78 78),Z1310,Z1310⟩,⟨Z1999,Z6370,Z1999,Z1999⟩,⟨Z2749,(R Z6962 u99 99),Z2749,Z2749⟩⟩,⟨⟨Z621,Z3817,(R Z7620 u116 116),Z621⟩,⟨(R u96 Z1457 96),Z5306,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2171,(R Z6582 u99 99),Z2171,Z2171⟩,⟨Z2985,Z7100,Z2985,Z2985⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4777,(R Z7734 u99 99),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2306,Z6754,Z2306,Z2306⟩,⟨Z3158,Z7217,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z264,Z3433,(R Z7379 u119 119),Z264⟩,⟨Z1175,(R Z5060 u78 78),(R Z7834 u116 116),Z1175⟩,⟨Z1900,Z6180,Z1900,Z1900⟩,⟨(R u112 Z2474 112),(R Z6873 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z501,Z3635,(R Z7525 u116 116),Z501⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨(R u48 Z2047 48),Z6430,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2778,Z6996,Z2778,Z2778⟩⟩,⟨⟨Z678,Z3862,(R Z7655 u99 99),Z678⟩,⟨Z1488,Z5434,Z1488,Z1488⟩,⟨Z2199,Z6626,Z2199,Z2199⟩,⟨(R u51 Z3008 51),(R Z7133 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z1015,Z4810,(R Z7758 u116 116),Z1015⟩,⟨(R u32 Z1632 32),Z5962,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2335,(R Z6775 u119 119),Z2335,Z2335⟩,⟨Z3207,Z7246,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z320,Z3458,Z7427,Z320⟩,⟨(R u32 Z1210 32),(R Z5084 u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1943,Z6230,Z1943,Z1943⟩,⟨(R u113 Z2555 113),(R Z6895 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z544,Z3675,Z7567,Z544⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6479 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2840,(R (R Z7023 u116 116) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z749,Z3880,Z7679,Z749⟩,⟨Z1511,Z5470,Z1511,Z1511⟩,⟨(R Z2236 u99 99),(R Z6690 u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3073,Z7153,Z3073,Z3073⟩⟩,⟨⟨Z1070,Z4876,(R (R Z7776 u99 99) u116 116),Z1070⟩,⟨(R u96 Z1658 96),Z6010,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z6819,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3261 u119 119),Z7265,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38929 ok38929)
