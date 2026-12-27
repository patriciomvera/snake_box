import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s19174 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026973210245202010) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 111055640641550) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 1071972167417954386) (lf 1794139) (lf 1794139)) (lf 3162479)) (node (node (lf 7527046280383705464964) (lf 725164212334313492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107379) (lf 115455969345550) (lf 12685107379) (lf 12685107379)) (lf 9445732885817342951584) (lf 8855148807692109463576)) (node (node (lf 84628054252200188107210760) (lf 1157533967294447658) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459212463857270853) (lf 1071947978161569814) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 17047716026) (lf 7379481342685233922078)) (node (node (lf 100617059377319) (lf 7453376393276635529224) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 115454224400420) (lf 131405532717255) (lf 131405532717255)) (lf 3260709) (lf 8855364991469339918380))) (node (node (node (lf 581655) (lf 747686057956655112) (lf 581655) (lf 581655)) (node (lf 16174686377) (lf 91262015537166) (lf 16174686377) (lf 16174686377)) (lf 14698504347) (lf 3375485)) (node (node (lf 82209907429036952849055752) (lf 141299189956630) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 7305604288900155785236) (lf 4094074925) (lf 4094074925)) (lf 69826572574767) (lf 6715326497336932417564)) (node (node (lf 8043492070650799079562) (lf 17247862852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259986953) (lf 108856349327382) (lf 57729259986953) (lf 57729259986953)) (lf 1056893) (lf 9297996769550045495326)) (node (node (lf 96768366002312) (lf 76973061816332) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448521) (lf 801731997700866086) (lf 14027448521) (lf 14027448521)) (lf 3195187) (lf 9298239972726016966702))) (node (node (node (lf 110512261243017) (lf 141296640294924) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661720085) (lf 1071947978161569806) (lf 33538661720085) (lf 33538661720085)) (lf 14832738461) (lf 7379400270195359711248)) (node (node (lf 46732801155093) (lf 1157516374034399258) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 891794097328144404) (lf 4228341807) (lf 4228341807)) (lf 111225898279995991998988336) (lf 7822203199355556839452)) (node (node (lf 8117414157133615939732) (lf 141303216980076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113813212455051) (lf 115455969345558) (lf 113813212455051) (lf 113813212455051)) (lf 3547567) (lf 9372026940224896368670)) (node (node (lf 59926403964965) (lf 7305676342096147333132) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860996235410) (lf 945847188461338662) (lf 119860996235410) (lf 119860996235410)) (lf 3227973) (lf 8855392020763685584954))) (node (node (node (lf 42334217707533) (lf 17247535118) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 108856349327374) (lf 3825639449) (lf 3825639449)) (lf 17114587295) (lf 7379508356586416799760)) (node (node (lf 117108525670533) (lf 141298653020196) (lf 117108525670533) (lf 117108525670533)) (node (lf 516153) (lf 97859890610198) (lf 516153) (lf 516153)) (lf 2072757) (lf 8043735265026314502172)) (node (node (lf 1318945) (lf 747672307484508168) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 909811792090791962) (lf 121509793849485) (lf 121509793849485)) (lf 3424537) (lf 9372026945722454507560)) (node (node (lf 61026049810447) (lf 765693303332175886) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564384979) (lf 909824988512075826) (lf 14564384979) (lf 14564384979)) (lf 3359067) (lf 8855365009061525962828)))) (node (node (node (node (lf 9463472261) (lf 9372081032898448162936) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 130849265860622) (lf 3288702993) (lf 3288702993)) (lf 52232909840411) (lf 3342703)) (node (node (lf 2080514063) (lf 141297177133076) (lf 2080514063) (lf 2080514063)) (node (lf 105015911276715) (lf 747678904554274836) (lf 105015911276715) (lf 105015911276715)) (lf 66527500509225) (lf 7379508360984463310872)) (node (node (lf 7969822190145161560200) (lf 1157555957527330858) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1630279) (lf 909820588183601174) (lf 1630279) (lf 1630279)) (lf 1711438235534458972) (lf 7527082316872943042590)) (node (node (lf 12215238823) (lf 8781541966586139164680) (lf 12215238823) (lf 12215238823)) (node (lf 1071971074416656582) (lf 108858631045156) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3309863) (lf 9371927868729675431980))) (node (node (node (lf 2751602697) (lf 88519813693448) (lf 2751602697) (lf 2751602697)) (node (lf 3959857203) (lf 108856349065230) (lf 3959857203) (lf 3959857203)) (lf 6241869853) (lf 3473789)) (node (node (lf 936845490254913672) (lf 141300532297750) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107757) (lf 6272640663966070390804) (lf 8389107757) (lf 8389107757)) (lf 1648386740367253550) (lf 7895918118056491204636)) (node (node (lf 8043618172539877081226) (lf 141300532576326) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99135754527527676485877768) (lf 7248314390) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2105597) (lf 7600977379558972555294)) (node (node (lf 1400875) (lf 891789696731103244) (lf 1400875) (lf 1400875)) (node (lf 16174948553) (lf 801732000116785190) (lf 16174948553) (lf 16174948553)) (lf 3424565) (lf 8855355988668131672116))) (node (node (node (lf 900812294652502148) (lf 88521021014030) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12148170901) (lf 909820588183601166) (lf 12148170901) (lf 12148170901)) (lf 6376087583) (lf 9371648630159615164432)) (node (node (lf 1243039680132481045) (lf 88521021358106) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341879) (lf 747682203089190934) (lf 8523341879) (lf 8523341879)) (lf 140753663541456) (lf 6863008536317934354460)) (node (node (lf 34636696870935) (lf 693629111150690312) (lf 34636696870935) (lf 34636696870935)) (node (lf 119860459298954) (lf 891797393312612378) (lf 119860459298954) (lf 119860459298954)) (lf 3293453) (lf 9371720700947792756776)) (node (node (lf 97318390292621) (lf 891789696731480076) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7748434245155675324458) (lf 48933972254741) (lf 48933972254741)) (lf 3162439) (lf 9371927876426256826426))) (node (node (node (lf 112710479093899) (lf 141300800765966) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639513) (lf 7248314382) (lf 8120639513) (lf 8120639513)) (lf 729121) (lf 9371864802941729341456)) (node (node (lf 7822230218758660702340) (lf 141300532297764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564833) (lf 115454224138262) (lf 1564833) (lf 1564833)) (lf 17114800343) (lf 9150566931048665137180)) (node (node (lf 270353) (lf 909801896485765128) (lf 270353) (lf 270353)) (node (lf 990906280989769868) (lf 8781596019677272358938) (lf 990906280989769868) (lf 990906280989769868)) (lf 3244315) (lf 7527055302971760164908)) (node (node (lf 97318524510375) (lf 909808493555515406) (lf 97318524510375) (lf 97318524510375)) (node (lf 999917878962176198) (lf 1071965570347876420) (lf 999917878962176198) (lf 999917878962176198)) (lf 3408225) (lf 9298239989218691383372)))) (node (node (node (node (lf 122889) (lf 17247830049) (lf 122889) (lf 122889)) (node (lf 7583703057) (lf 801725399422943246) (lf 7583703057) (lf 7583703057)) (lf 14832853203) (lf 3252619)) (node (node (lf 43432789811215) (lf 88521021014038) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816351084699) (lf 891794094777614356) (lf 102816351084699) (lf 102816351084699)) (lf 62129722466349) (lf 7822320290746845429784)) (node (node (lf 50031738724379) (lf 141299190431794) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 1071950177184858134) (lf 118211393167559) (lf 118211393167559)) (lf 2072797) (lf 7379517371482252951582)) (node (node (lf 57728185999397) (lf 76968229978124) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465225) (lf 115455969345572) (lf 5436465225) (lf 5436465225)) (lf 3162411) (lf 8043618181331607306286))) (node (node (node (lf 22541666230281) (lf 141296639524876) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617462112403) (lf 765703198936973326) (lf 100617462112403) (lf 100617462112403)) (lf 8389369933) (lf 3383707)) (node (node (lf 14161191059) (lf 141301337702422) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 6567806583544469602324) (lf 12685107357) (lf 12685107357)) (lf 140203773255855) (lf 9297870667660967264284)) (node (node (lf 51129237069845) (lf 141300801011786) (lf 51129237069845) (lf 51129237069845)) (node (lf 972891882211819656) (lf 108858631045142) (lf 972891882211819656) (lf 972891882211819656)) (lf 3219847) (lf 8043735266125826129950)) (node (node (lf 163831125229611) (lf 891789696731217932) (lf 163831125229611) (lf 163831125229611)) (node (lf 6107603027) (lf 945847186716393510) (lf 6107603027) (lf 6107603027)) (lf 3408193) (lf 8855401024664405458996))) (node (node (node (lf 13624254603) (lf 91270269943822) (lf 13624254603) (lf 13624254603)) (node (lf 12416639155) (lf 1071950177184858126) (lf 12416639155) (lf 12416639155)) (lf 14967070935) (lf 8043492064049366286352)) (node (node (lf 117108257235091) (lf 1157536165243994138) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325103) (lf 891797393312530454) (lf 12819325103) (lf 12819325103)) (lf 679987) (lf 8043618171436002656284)) (node (node (lf 52231030431771) (lf 801715503818194952) (lf 52231030431771) (lf 52231030431771)) (node (lf 42336231399437) (lf 7453232287984164061210) (lf 42336231399437) (lf 42336231399437)) (lf 3457297) (lf 9371729708147047514152)) (node (node (lf 846773498580123788) (lf 891789699281633292) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14564368595) (lf 891806191687614506) (lf 14564368595) (lf 14564368595)) (lf 3244363) (lf 9298077857433082495048))) (node (node (node (lf 112710479126669) (lf 141301337702414) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622761) (lf 108858631045134) (lf 12416622761) (lf 12416622761)) (lf 1826977) (lf 5829873772398985314328)) (node (node (lf 30238650343447) (lf 141303216980004) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105533) (lf 765703198936973334) (lf 2105533) (lf 2105533)) (lf 17047683286) (lf 9372062967922403770396)) (node (node (lf 1319057) (lf 6272640657369000624136) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 909818389160312868) (lf 61028197556295) (lf 61028197556295)) (lf 3391773) (lf 9297942734051098345516)) (node (node (lf 131403384971431) (lf 1071938082556772366) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385241) (lf 945864780378947654) (lf 5973385241) (lf 5973385241)) (lf 3539297) (lf 9298239990318203011150)))) (node (node (node (node (lf 188431) (lf 725160912994074632) (lf 188431) (lf 188431)) (node (lf 16174686383) (lf 945840589646282766) (lf 16174686383) (lf 16174686383)) (lf 14967070923) (lf 3506553)) (node (node (lf 1187857) (lf 93469293232150) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 81371108392980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1639371844329504812) (lf 9372026936926361485336)) (node (node (lf 1270064576834289691) (lf 141300800766020) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14362984647) (lf 945853783786012694) (lf 14362984647) (lf 14362984647)) (lf 14093889002892771967038) (lf 7896044219945569435678)) (node (node (lf 97318121824393) (lf 76970377461772) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965257) (lf 7748398214159633039398) (lf 7583965257) (lf 7583965257)) (lf 3326251) (lf 8855355985369596788782))) (node (node (node (lf 110512261111941) (lf 747686058225090572) (lf 110512261111941) (lf 110512261111941)) (node (lf 102266662445202) (lf 909818389160312846) (lf 102266662445202) (lf 102266662445202)) (lf 14832853197) (lf 7379382255796850196496)) (node (node (lf 945853788618653843) (lf 17247862806) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16980091061) (lf 7453286327881157722132) (lf 16980091061) (lf 16980091061)) (lf 139654017433774) (lf 9371702679952213475356)) (node (node (lf 85837127663781805736280076) (lf 141301337915474) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181424653697099) (lf 111057654333462) (lf 181424653697099) (lf 181424653697099)) (lf 3416479) (lf 9150566932148176764958)) (node (node (lf 102266259726474) (lf 7305658327697637818380) (lf 102266259726474) (lf 102266259726474)) (node (lf 118211795902611) (lf 891803992932794406) (lf 118211795902611) (lf 118211795902611)) (lf 3522881) (lf 9372080995515052818484))) (node (node (node (lf 909820593553113227) (lf 141298653020174) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 12819292327) (lf 945853783786012686) (lf 12819292327) (lf 12819292327)) (lf 14967038159) (lf 7822194185559232315408)) (node (node (lf 99516339658901) (lf 88521021685786) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292319) (lf 84669643309078) (lf 12819292319) (lf 12819292319)) (lf 2040021) (lf 9371783744745506291740)) (node (node (lf 122056529404058) (lf 74773770125320) (lf 122056529404058) (lf 122056529404058)) (node (lf 59929625468997) (lf 6567806586843004485658) (lf 59929625468997) (lf 59929625468997)) (lf 3293461) (lf 8855355982071061905448)) (node (node (lf 26941189349391) (lf 81365337014286) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 909824986230325298) (lf 1761367) (lf 1761367)) (lf 3162451) (lf 9371900862525073948744))) (node (node (node (lf 112711552835717) (lf 17247862798) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439015923739) (lf 111057654333454) (lf 32439015923739) (lf 32439015923739)) (lf 2105561) (lf 8043483061248158040088)) (node (node (lf 5838725143) (lf 891803994342080550) (lf 5838725143) (lf 5838725143)) (node (lf 1450145) (lf 909818389160312854) (lf 1450145) (lf 1450145)) (lf 1693423836756377656) (lf 6862963501421172195358)) (node (node (lf 160532187676709) (lf 7305676339897124077576) (lf 160532187676709) (lf 160532187676709)) (node (lf 61028197523471) (lf 909824986230177828) (lf 61028197523471) (lf 61028197523471)) (lf 3359007) (lf 9371846803936382615596)) (node (node (lf 1071953480082866342) (lf 93461307113486) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16711885015) (lf 945866979402203210) (lf 16711885015) (lf 16711885015)) (lf 3195245) (lf 9298239993616737894484))))) (node (node (node (node (node (lf 1204357) (lf 9298276037806919712880) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 115454224023566) (lf 3288719377) (lf 3288719377)) (lf 51133398278219) (lf 3211631)) (node (node (lf 7527046286980976582794) (lf 1157509776561881108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103916399583387) (lf 1071972167417741326) (lf 103916399583387) (lf 103916399583387)) (lf 66528037642313) (lf 7379454317788934766616)) (node (node (lf 84628054252200188107194376) (lf 1157536166317735978) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178125984563269) (lf 801734195516096534) (lf 178125984563269) (lf 178125984563269)) (lf 16913219770) (lf 8043564129339985739806)) (node (node (lf 100067236446375) (lf 7748524298456525225992) (lf 100067236446375) (lf 100067236446375)) (node (lf 131406606491847) (lf 6979878948) (lf 131406606491847) (lf 131406606491847)) (lf 3309861) (lf 9298086849239174463532))) (node (node (node (lf 581671) (lf 88519813398536) (lf 581671) (lf 581671)) (node (lf 1466419) (lf 93461307228174) (lf 1466419) (lf 1466419)) (lf 8191345281055680184474) (lf 3391869)) (node (node (lf 97316510998665) (lf 10805084182) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074909) (lf 7453178241490100633620) (lf 4094074909) (lf 4094074909)) (lf 62129856700463) (lf 6862900449926877265948)) (node (node (lf 8043618172539944263826) (lf 141303216980036) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 57729796874309) (lf 111055641018390) (lf 57729796874309) (lf 57729796874309)) (lf 1056889) (lf 9371783745845017919518)) (node (node (lf 101166412513416) (lf 76968230043660) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948559) (lf 7305712385186817523750) (lf 16174948559) (lf 16174948559)) (lf 3277107) (lf 9372026949020989390894))) (node (node (node (lf 756688309946753156) (lf 88520618311694) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11363464596172608782356) (lf 801734195516096526) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16980353181) (lf 7526974222785304559632)) (node (node (lf 46732801187861) (lf 765700457674129434) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 7748542319452104507412) (lf 4228341791) (lf 4228341791)) (lf 111225898279995991730552880) (lf 9371729701549977747484)) (node (node (lf 8117414157133615939724) (lf 6124949611188743929864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410282221707) (lf 1071972167417741334) (lf 120410282221707) (lf 120410282221707)) (lf 3383707) (lf 9372080983420424912926)) (node (node (lf 59926403964941) (lf 7748398199865981878284) (lf 59926403964941) (lf 59926403964941)) (node (lf 119861130453138) (lf 8781596026274342125606) (lf 119861130453138) (lf 119861130453138)) (lf 3260741) (lf 8855419042361449857082))) (node (node (node (lf 42334217805837) (lf 108862456250382) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 111055641018382) (lf 8120639541) (lf 8120639541)) (lf 778321) (lf 8855247882485865283600)) (node (node (lf 6641530511650192507012) (lf 141299189956644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 96718788214909369626001440) (lf 4563697686) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980287669) (lf 8855392004271011168284)) (node (node (lf 270367) (lf 801715503818260488) (lf 270367) (lf 270367)) (node (lf 120960239378634) (lf 7453376403172240179226) (lf 120960239378634) (lf 120960239378634)) (lf 3490073) (lf 9372062974519473537064)) (node (node (lf 61026049777679) (lf 801722100888010766) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384967) (lf 909835981346619460) (lf 14564384967) (lf 14564384967)) (lf 3539291) (lf 9298086866831360507980)))) (node (node (node (node (lf 10000343173) (lf 10805583886) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 84664811470862) (lf 7583703085) (lf 7583703085)) (lf 50033349713947) (lf 3408241)) (node (node (lf 3154255887) (lf 88520619032596) (lf 3154255887) (lf 3154255887)) (node (lf 12819325107) (lf 765693303332192276) (lf 12819325107) (lf 12819325107)) (lf 1621357445551554600) (lf 7379517368183718068248)) (node (node (lf 1269787) (lf 141299190104114) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 945849385739436054) (lf 5302198343) (lf 5302198343)) (lf 1711438235534458940) (lf 8043591150937750011934)) (node (node (lf 1384489) (lf 7748542312855034740744) (lf 1384489) (lf 1384489)) (node (lf 1071978771065200842) (lf 108858899480612) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3408169) (lf 9372026947921477763116))) (node (node (node (lf 4899086345) (lf 141296371826696) (lf 4899086345) (lf 4899086345)) (node (lf 3959873587) (lf 111055640756238) (lf 3959873587) (lf 3959873587)) (lf 6241820749) (lf 3506557)) (node (node (lf 7674638256168252833928) (lf 111061479538710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 6567788569145960087572) (lf 8389107741) (lf 8389107741)) (lf 1648379043718479918) (lf 8043492070646436053020)) (node (node (lf 1286173) (lf 141300532609094) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 130849266237462) (lf 114912455614601) (lf 114912455614601)) (lf 2105593) (lf 9371864810638310735902)) (node (node (lf 1342104577880981547) (lf 945832893064855564) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399313) (lf 801732000385220646) (lf 14027399313) (lf 14027399313)) (lf 3359035) (lf 9371864822732938641460))) (node (node (node (lf 900812294652559497) (lf 141297579147278) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 846777897163571348) (lf 945849385739436046) (lf 846777897163571348) (lf 846777897163571348)) (lf 8523604055) (lf 6346391609265000529936)) (node (node (lf 1243039680132513813) (lf 891801247240732698) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228243487) (lf 765696601867108374) (lf 4228243487) (lf 4228243487)) (lf 140753663541424) (lf 7379517370382741323804)) (node (node (lf 52228882915351) (lf 74769206722568) (lf 52228882915351) (lf 52228882915351)) (node (lf 119860593516682) (lf 6272640667264605274138) (lf 119860593516682) (lf 119860593516682)) (lf 3326221) (lf 7822203205952626606120)) (node (node (lf 103915460059277) (lf 945832893065232396) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995510293) (lf 891806189405896746) (lf 51132995510293) (lf 51132995510293)) (lf 3211591) (lf 9372026955618059157562))) (node (node (node (lf 112711552835723) (lf 115454224113678) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639157) (lf 130849266237454) (lf 12416639157) (lf 12416639157)) (lf 106390194915959185433296928) (lf 8855391997673941401616)) (node (node (lf 7822230220957683957892) (lf 141300800765988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105535) (lf 6979616790) (lf 2105535) (lf 2105535)) (lf 17114800311) (lf 9298140883638609985564)) (node (node (lf 1319071) (lf 945830694041600008) (lf 1319071) (lf 1319071)) (node (lf 120960038027404) (lf 765703198936973348) (lf 120960038027404) (lf 120960038027404)) (lf 3277083) (lf 7600842279266732589100)) (node (node (lf 131403519221931) (lf 945837291111350286) (lf 131403519221931) (lf 131403519221931)) (node (lf 5973401625) (lf 945866977925742660) (lf 5973401625) (lf 5973401625)) (lf 3440993) (lf 9372026965513663807564)))) (node (node (node (node (lf 188425) (lf 17247862817) (lf 188425) (lf 188425)) (node (lf 11879702701) (lf 84666958954510) (lf 11879702701) (lf 11879702701)) (lf 14832853195) (lf 3408249)) (node (node (lf 43433863553039) (lf 10804822038) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824107) (lf 909808493555531796) (lf 12550824107) (lf 12550824107)) (lf 68726792233005) (lf 7896107267041817853976)) (node (node (lf 50031738740763) (lf 1157555958064201778) (lf 50031738740763) (lf 50031738740763)) (node (lf 117661570236615) (lf 97861098684438) (lf 117661570236615) (lf 117661570236615)) (lf 2072765) (lf 8043600158137004769310)) (node (node (lf 57727112224777) (lf 747674506507698188) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 6567806593440074252326) (lf 7583965263) (lf 7583965263)) (lf 3195179) (lf 7600959373956556062766))) (node (node (node (lf 40133852274697) (lf 88520081457164) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619585683) (lf 801731996492808206) (lf 102816619585683) (lf 102816619585683)) (lf 6241755165) (lf 3506559)) (node (node (lf 12013756563) (lf 10805379094) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 7305676346494193844244) (lf 16980091067) (lf 16980091067)) (lf 139654084813006) (lf 9371657643955939688476)) (node (node (lf 51129237069837) (lf 141300801044554) (lf 51129237069837) (lf 51129237069837)) (node (lf 118761216090248) (lf 108858899480598) (lf 118761216090248) (lf 118761216090248)) (lf 3252619) (lf 8855392005370522796062)) (node (node (lf 102816082665643) (lf 945832893064970252) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 7453376409769309945894) (lf 6107619411) (lf 6107619411)) (lf 3440961) (lf 8855419039062914973748))) (node (node (node (lf 11476885643) (lf 91268122460174) (lf 11476885643) (lf 11476885643)) (node (lf 12416639143) (lf 97861098684430) (lf 12416639143) (lf 12416639143)) (lf 14967070927) (lf 6641602564839673528336)) (node (node (lf 99516339626131) (lf 1157540563290570778) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325087) (lf 909811792090447894) (lf 12819325087) (lf 12819325087)) (lf 2072825) (lf 8855274910680699322396)) (node (node (lf 34636696838159) (lf 74771354206216) (lf 34636696838159) (lf 34636696838159)) (node (lf 59928551710733) (lf 7748380193164053757978) (lf 59928551710733) (lf 59928551710733)) (lf 3490065) (lf 9371756729744811786280)) (node (node (lf 103365704237196) (lf 7748542315054057996300) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832804051) (lf 891806191956049962) (lf 14832804051) (lf 14832804051)) (lf 3260747) (lf 9371864833728054919240))) (node (node (node (lf 112711552868493) (lf 10805379086) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622745) (lf 108858899480590) (lf 12416622745) (lf 12416622745)) (lf 1810641) (lf 6862891440528599253016)) (node (node (lf 47830836387863) (lf 801731996492808225) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 801731996492808214) (lf 1515697) (lf 1515697)) (lf 17047683254) (lf 9372080982320913285148)) (node (node (lf 29140078370853) (lf 6567788562548890320904) (lf 29140078370853) (lf 29140078370853)) (node (lf 43435743043599) (lf 945847186716147748) (lf 43435743043599) (lf 43435743043599)) (lf 3440925) (lf 9371729710346070769708)) (node (node (lf 131404458746027) (lf 84664140349454) (lf 131404458746027) (lf 131404458746027)) (node (lf 8120901657) (lf 945864780647383110) (lf 8120901657) (lf 8120901657)) (lf 3178857) (lf 9372026966613175435342)))) (node (node (node (node (lf 319503) (lf 88519813021704) (lf 319503) (lf 319503)) (node (lf 11879686313) (lf 84669374873614) (lf 11879686313) (lf 11879686313)) (lf 14698569931) (lf 3539321)) (node (node (lf 82208726765350394861289480) (lf 93467145748502) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124085) (lf 1071938082556788756) (lf 4094124085) (lf 4094124085)) (lf 1639378441399271468) (lf 9372080980121890029592)) (node (node (lf 120407060603027) (lf 141301337702468) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 97863514603542) (lf 1646665) (lf 1646665)) (lf 2089199) (lf 8043618172535514284062)) (node (node (lf 101716168335497) (lf 891789696731037708) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416017) (lf 765703203097755686) (lf 5436416017) (lf 5436416017)) (lf 3359023) (lf 9371864819434403758126))) (node (node (node (lf 92919001391241) (lf 765700456734605324) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266796662930) (lf 945847186716147726) (lf 102266796662930) (lf 102266796662930)) (lf 14832853149) (lf 5829873768000938803216)) (node (node (lf 1220629) (lf 130852689133590) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 891794094777991188) (lf 12684992669) (lf 12684992669)) (lf 1974385) (lf 7527046286976412385308)) (node (node (lf 85837127663781805736230924) (lf 1157555960211685458) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 181425459003467) (lf 111057922768918) (lf 181425459003467) (lf 181425459003467)) (lf 3449251) (lf 9298140884738121613342)) (node (node (lf 1417261) (lf 7748380185467472363532) (lf 1417261) (lf 1417261)) (node (lf 120410953375891) (lf 8781541983078813581350) (lf 120410953375891) (lf 120410953375891)) (lf 3547567) (lf 8043618185729653817398))) (node (node (node (lf 1155085) (lf 97867339808782) (lf 1155085) (lf 1155085)) (node (lf 855785096552530086) (lf 97863514603534) (lf 855785096552530086) (lf 855785096552530086)) (lf 14967038111) (lf 8043555114444149587984)) (node (node (lf 117108525703317) (lf 141297579819034) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226783) (lf 1071941381091704854) (lf 12819226783) (lf 12819226783)) (lf 2039989) (lf 9371846795140289593372)) (node (node (lf 999903581619609754) (lf 74774038560776) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 51132458639373) (lf 7305676349792728727578) (lf 51132458639373) (lf 51132458639373)) (lf 3326229) (lf 9371864816135868874792)) (node (node (lf 25841409253391) (lf 693635708220506126) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 891810589734125618) (lf 48934106587207) (lf 48934106587207)) (lf 3277139) (lf 9372026963314640552008))) (node (node (node (lf 112711552966797) (lf 130852689133582) (lf 112711552966797) (lf 112711552966797)) (node (lf 11584834534455804051498) (lf 111057922768910) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1777825) (lf 6862900447727854010392)) (node (node (lf 13745439023113) (lf 1157533967026012198) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105521) (lf 945847186716147734) (lf 2105521) (lf 2105521)) (lf 13872528070709319761976) (lf 7527046288075924013086)) (node (node (lf 1368103) (lf 765686710691774472) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 945853783786012708) (lf 114912858300615) (lf 114912858300615)) (lf 3178789) (lf 7600977387255553949740)) (node (node (lf 1071961176731410602) (lf 97859890495502) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14564384921) (lf 945866979670638666) (lf 14564384921) (lf 14564384921)) (lf 3244397) (lf 9372026969911710318676))))) (node (node (node (node (node (lf 1204363) (lf 9372063014101892137072) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 6979502094) (lf 7583703087) (lf 7583703087)) (lf 51133398212635) (lf 3285391)) (node (node (lf 7527046286980775231620) (lf 801729254290505748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685107371) (lf 693635708220522516) (lf 12685107371) (lf 12685107371)) (lf 66528037642281) (lf 7527046284777389129752)) (node (node (lf 972878685320454292) (lf 141298653528106) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 178126521434181) (lf 93463052107798) (lf 178126521434181) (lf 178126521434181)) (lf 17047437498) (lf 6862999530218191224862)) (node (node (lf 11678318759) (lf 891787499989942280) (lf 11678318759) (lf 11678318759)) (node (lf 8781650092566125297862) (lf 7248314404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326245) (lf 9371873825534146887724))) (node (node (node (lf 1122313) (lf 891801246032773128) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 97859890610190) (lf 32439284441139) (lf 32439284441139)) (lf 6241869909) (lf 3416479)) (node (node (lf 114908697043081) (lf 17247535126) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 693635713455046676) (lf 8389107765) (lf 8389107765)) (lf 69826438094895) (lf 7379409283991684235292)) (node (node (lf 8043618172539944263818) (lf 1157536168196784198) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57730333745221) (lf 115454224400406) (lf 57730333745221) (lf 57730333745221)) (lf 1056881) (lf 7822320294045380313118)) (node (node (lf 828759099802173576) (lf 747674506507763724) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448465) (lf 7453286337776762372134) (lf 14027448465) (lf 14027448465)) (lf 3309875) (lf 9372080992216517935150))) (node (node (node (lf 900803498022609028) (lf 10804707342) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416622771) (lf 93463052107790) (lf 12416622771) (lf 12416622771)) (lf 6376087639) (lf 7822122127965194256400)) (node (node (lf 1243022086335823893) (lf 1157518573057687578) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341883) (lf 909808495569223700) (lf 8523341883) (lf 8523341883)) (lf 111225898279994892218925104) (lf 7527082315773431414812)) (node (node (lf 8117414157133615890572) (lf 666607512983814152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119860593524939) (lf 7248609302) (lf 119860593524939) (lf 119860593524939)) (lf 3178765) (lf 6420241649148895789096)) (node (node (lf 59926672416805) (lf 7453286323483111211020) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 7305712387385840779306) (lf 1744981) (lf 1744981)) (lf 3293509) (lf 9150566947541339553850))) (node (node (node (lf 1207006484530069517) (lf 141300532297742) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541145) (lf 115454224400398) (lf 3825541145) (lf 3825541145)) (lf 761945) (lf 8043618164838932889616)) (node (node (lf 7822122132367603810436) (lf 10805084196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 108856349065238) (lf 1564861) (lf 1564861)) (lf 1745077) (lf 9371900838335818137628)) (node (node (lf 270365) (lf 74771354271752) (lf 270365) (lf 270365)) (node (lf 990906280989769868) (lf 7748524308352129875994) (lf 990906280989769868) (lf 990906280989769868)) (lf 3522841) (lf 9372080988917983051816)) (node (node (lf 91277957943850287122169894) (lf 81368424022030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134471) (lf 945864778902454340) (lf 14430134471) (lf 14430134471)) (lf 3318163) (lf 8855392030659290234956)))) (node (node (node (node (lf 10000375941) (lf 88520619204628) (lf 10000375941) (lf 10000375941)) (node (lf 3288670225) (lf 747682203089190926) (lf 3288670225) (lf 3288670225)) (lf 12765570287955624935450) (lf 3482023)) (node (node (lf 5301739535) (lf 141297177165844) (lf 5301739535) (lf 5301739535)) (node (lf 12819325099) (lf 801722100888027156) (lf 12819325099) (lf 12819325099)) (lf 68727060930637) (lf 7379535382582227583000)) (node (node (lf 32437673631771) (lf 1157536166854606898) (lf 32437673631771) (lf 32437673631771)) (node (lf 5839118407) (lf 93465468026902) (lf 5839118407) (lf 5839118407)) (lf 1711438235534327868) (lf 8855247890182446678046)) (node (node (lf 22542605918217) (lf 666609712007069708) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978771065200838) (lf 1071965570347876388) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 3506473) (lf 9372062976718496792620))) (node (node (node (lf 4899151881) (lf 141296371859464) (lf 4899151881) (lf 4899151881)) (node (lf 1378133375436881971) (lf 115454224138254) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 8389369941) (lf 3539325)) (node (node (lf 10403094675) (lf 141300800765974) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 7305658332095684329492) (lf 12685107381) (lf 12685107381)) (lf 140203907735759) (lf 8855148809891132719132)) (node (node (lf 15944730714125) (lf 1157555959406379078) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125705) (lf 909835981346619414) (lf 119310502125705) (lf 119310502125705)) (lf 2105585) (lf 8043708244528061857822)) (node (node (lf 163830319906859) (lf 76973061881868) (lf 163830319906859) (lf 163830319906859)) (node (lf 1728595) (lf 8781451911086266007590) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 8855364995867386429492))) (node (node (node (lf 10403029131) (lf 10804822030) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 93465468026894) (lf 1499191) (lf 1499191)) (lf 8523604047) (lf 6862900443329807499280)) (node (node (lf 86321931657363) (lf 1157533966220705818) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523341855) (lf 801725399422943254) (lf 8523341855) (lf 8523341855)) (lf 1153054011731607728) (lf 7822239228152575868956)) (node (node (lf 34636696870927) (lf 747672307484442632) (lf 34636696870927) (lf 34636696870927)) (node (lf 1679437) (lf 6567788572444494970906) (lf 1679437) (lf 1679437)) (lf 3408145) (lf 8855220874082240544808)) (node (node (lf 103365905588394) (lf 7453376395475658784780) (lf 103365905588394) (lf 103365905588394)) (node (lf 12544200349672429731860) (lf 7453376411968333201450) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3490121) (lf 9372080998813587701818))) (node (node (node (lf 95117487743109) (lf 115459526115342) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639145) (lf 909835981346619406) (lf 12416639145) (lf 12416639145)) (lf 1827025) (lf 9372026932528314974224)) (node (node (lf 7822230220957885309060) (lf 17247830052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548465) (lf 7248052246) (lf 1548465) (lf 1548465)) (lf 16711868599) (lf 9371927859933582409756)) (node (node (lf 1319069) (lf 74774038626312) (lf 1319069) (lf 1319069)) (node (lf 120960239378572) (lf 801731996492808228) (lf 120960239378572) (lf 120960239378572)) (lf 3293467) (lf 7822203208151649861676)) (node (node (lf 131403519221927) (lf 81370839941134) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973385289) (lf 1071972167417741380) (lf 5973385289) (lf 5973385289)) (lf 3490145) (lf 9372062994310682837068)))) (node (node (node (node (lf 319497) (lf 725156514947497992) (lf 319497) (lf 319497)) (node (lf 11879702697) (lf 891797393312530446) (lf 11879702697) (lf 11879702697)) (lf 14832853147) (lf 3424633)) (node (node (lf 3154370575) (lf 91270269943830) (lf 3154370575) (lf 3154370575)) (node (lf 12550824091) (lf 945837291111366676) (lf 12550824091) (lf 12550824091)) (lf 1639378441600868428) (lf 8043681219631762702360)) (node (node (lf 1270064574955225115) (lf 108862456250436) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 13826064583) (lf 891810587452260374) (lf 13826064583) (lf 13826064583)) (lf 2089087) (lf 7527109338470707314718)) (node (node (lf 89462576903014139050622984) (lf 765688905285615628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436465169) (lf 765703200681836582) (lf 5436465169) (lf 5436465169)) (lf 3244331) (lf 8855337970971087274030))) (node (node (node (lf 40134926016521) (lf 725164211797442572) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266796671155) (lf 91264028819470) (lf 102266796671155) (lf 102266796671155)) (lf 8389369885) (lf 3539327)) (node (node (lf 14161240211) (lf 17247830038) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 765693307493105684) (lf 12685058221) (lf 12685058221)) (lf 139654084812974) (lf 7379454319987958022172)) (node (node (lf 85837127537679366701088780) (lf 1157555959674814538) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 1071965570347876374) (lf 1663051) (lf 1663051)) (lf 3318163) (lf 8043744273325080887326)) (node (node (lf 95669055742090) (lf 6272640659568023879692) (lf 95669055742090) (lf 95669055742090)) (node (lf 1522266157846528083) (lf 7748524314949199642662) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3473729) (lf 9298239976024551850036))) (node (node (node (lf 13624369291) (lf 141298384551950) (lf 13624369291) (lf 13624369291)) (node (lf 105015642841255) (lf 891810587452260366) (lf 105015642841255) (lf 105015642841255)) (lf 17114587355) (lf 6862963493724590800912)) (node (node (lf 117108525670547) (lf 88521021653018) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325179) (lf 945840589646282774) (lf 17114325179) (lf 17114325179)) (lf 16980582613) (lf 9150422815860589019164)) (node (node (lf 86441664369572614550798350) (lf 891787497707782152) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928820162629) (lf 747682207786909722) (lf 59928820162629) (lf 59928820162629)) (lf 3522833) (lf 8043618178033072422952)) (node (node (lf 103365905588364) (lf 945832894810177548) (lf 103365905588364) (lf 103365905588364)) (node (lf 14295916693) (lf 8781541985277836836906) (lf 14295916693) (lf 14295916693)) (lf 3293515) (lf 8855365006862502707272))) (node (node (node (lf 95118293049477) (lf 17247830030) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622825) (lf 1071965570347876366) (lf 16711622825) (lf 16711622825)) (lf 2105565) (lf 7379400274593406222360)) (node (node (lf 3691192343) (lf 801732001794506790) (lf 3691192343) (lf 3691192343)) (node (lf 1515681) (lf 91264028819478) (lf 1515681) (lf 1515681)) (lf 16644751542) (lf 7379454321087469649950)) (node (node (lf 160531650773029) (lf 7305658325498614562824) (lf 160531650773029) (lf 160531650773029)) (node (lf 61028197556239) (lf 891806189405683748) (lf 61028197556239) (lf 61028197556239)) (lf 3490077) (lf 7527172396562072010796)) (node (node (lf 855780697969082534) (lf 2416099342) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14564384981) (lf 8781596043866528170054) (lf 14564384981) (lf 14564384981)) (lf 3211625) (lf 9372081009808703979598)))) (node (node (node (node (lf 581647) (lf 725164211529007112) (lf 581647) (lf 581647)) (node (lf 11879686289) (lf 84669643309070) (lf 11879686289) (lf 11879686289)) (lf 120410684874907) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 141298653020182) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 6125012668180596998164) (lf 4094124061) (lf 4094124061)) (lf 1957999) (lf 6346391615862070296604)) (node (node (lf 120409073868947) (lf 10805379140) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259987013) (lf 97863783038998) (lf 57729259987013) (lf 57729259987013)) (lf 2105473) (lf 8855274911780210950174)) (node (node (lf 828759099802173576) (lf 909804095508955148) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7583965201) (lf 765703203366191142) (lf 7583965201) (lf 7583965201)) (lf 3457327) (lf 8855392014166615818286))) (node (node (node (lf 110511187435657) (lf 1157518572118163468) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 91266444738574) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 6346382602065745772560)) (node (node (lf 29139004497941) (lf 88521021095962) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 7748524305053594992660) (lf 16980091053) (lf 16980091053)) (lf 62129856946281) (lf 9371720694350722990108)) (node (node (lf 86322065875085) (lf 17247862888) (lf 86322065875085) (lf 86322065875085)) (node (lf 181425459019851) (lf 1071967769371164694) (lf 181425459019851) (lf 181425459019851)) (lf 3482023) (lf 9371927861033094037534)) (node (node (lf 59926672416811) (lf 747674510937079820) (lf 59926672416811) (lf 59926672416811)) (node (lf 119861130461395) (lf 7748542329347709157414) (lf 119861130461395) (lf 119861130461395)) (lf 3178821) (lf 9372080996614564446262))) (node (node (node (lf 24740957921293) (lf 141299189956622) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 97863783038990) (lf 3825655833) (lf 3825655833)) (lf 17114587343) (lf 9371720687753653223440)) (node (node (lf 117108257235077) (lf 1071945232335880218) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325167) (lf 91262015537174) (lf 17114325167) (lf 17114325167)) (lf 16711852213) (lf 7822338307344378200092)) (node (node (lf 999903581619609754) (lf 1071931485486956552) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 59928551661581) (lf 7305712378589747757082) (lf 59928551661581) (lf 59928551661581)) (lf 3375385) (lf 8855364989270316662824)) (node (node (lf 61026049810471) (lf 81366276538382) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232641470535) (lf 8781541989675883348018) (lf 52232641470535) (lf 52232641470535)) (lf 3391829) (lf 9372062992111659581512))) (node (node (node (lf 6346382602072256233604) (lf 130850541649934) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11584834534455804051482) (lf 1071967769371164686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 2105553) (lf 7379409281792660979736)) (node (node (lf 48929945346069) (lf 141298385125414) (lf 48929945346069) (lf 48929945346069)) (node (lf 2105505) (lf 91266444738582) (lf 2105505) (lf 2105505)) (lf 13872528070709319761976) (lf 8043555122140730982430)) (node (node (lf 3154452519) (lf 7453286321284087955464) (lf 3154452519) (lf 3154452519)) (node (lf 131405666967751) (lf 108856349327396) (lf 131405666967751) (lf 131405666967751)) (lf 3195173) (lf 8855355984270085161004)) (node (node (lf 1071961176731410598) (lf 4563582990) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564368585) (lf 8781596046065551425610) (lf 14564368585) (lf 14564368585)) (lf 3309933) (lf 9372081013107238862932))))) (node (node (node (node (node (lf 9799024772) (lf 9372081028500401651824) (lf 9799024772) (lf 9799024772)) (node (lf 3288703017) (lf 7247937550) (lf 3288703017) (lf 3288703017)) (lf 52232909905947) (lf 3309935)) (node (node (lf 7527046286980976582788) (lf 891801246838079508) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107355) (lf 81366276554772) (lf 12685107355) (lf 12685107355)) (lf 62129453998121) (lf 7379481339386699038744)) (node (node (lf 972878685320454280) (lf 141298653560874) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 178126521466949) (lf 891806189405683734) (lf 178126521466949) (lf 178126521466949)) (lf 2072701) (lf 7379508364282998194206)) (node (node (lf 12215189671) (lf 891787500258377736) (lf 12215189671) (lf 12215189671)) (node (lf 999913480378728646) (lf 945864778902454308) (lf 999913480378728646) (lf 999913480378728646)) (lf 3211559) (lf 9371900847131911159852))) (node (node (node (lf 1677860873) (lf 1157536164036034568) (lf 1677860873) (lf 1677860873)) (node (lf 3691421747) (lf 4563697678) (lf 3691421747) (lf 3691421747)) (lf 8389369947) (lf 3441021)) (node (node (lf 936845490254913676) (lf 108862456250390) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4094009373) (lf 891794094777729044) (lf 4094009373) (lf 4094009373)) (lf 1648386740367253582) (lf 7822131141761518780444)) (node (node (lf 8043618171440365453450) (lf 108862456528966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259970569) (lf 6979878934) (lf 57729259970569) (lf 57729259970569)) (lf 2105599) (lf 9298059819944828796958)) (node (node (lf 101166882300040) (lf 801717702841516044) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432137) (lf 7748434242956652068902) (lf 14027432137) (lf 14027432137)) (lf 3326259) (lf 8043618184630142189620))) (node (node (node (lf 900812294115631236) (lf 17247158286) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12685058227) (lf 891806189405683726) (lf 12685058227) (lf 12685058227)) (lf 8523604059) (lf 8043483056850111528976)) (node (node (lf 1243039678521868309) (lf 1157522971104264218) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228309023) (lf 84664811470870) (lf 4228309023) (lf 4228309023)) (lf 132507191877809) (lf 8043591149838238384156)) (node (node (lf 17044242358287) (lf 74768267198472) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263389532298) (lf 747682203089272858) (lf 113263389532298) (lf 113263389532298)) (lf 3244301) (lf 8855211866882985787432)) (node (node (lf 59926403915789) (lf 801717706734059532) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 7453286339975785627690) (lf 46734814781461) (lf 46734814781461)) (lf 3342661) (lf 9298140900131284402234))) (node (node (node (lf 1207006484530167821) (lf 111061479538702) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639529) (lf 6979878926) (lf 8120639529) (lf 8120639529)) (lf 1056857) (lf 7822320286348798918672)) (node (node (lf 7822230220957885309074) (lf 17247535140) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564849) (lf 111055640756246) (lf 1564849) (lf 1564849)) (lf 138555109834932) (lf 8855419025868775440412)) (node (node (lf 270361) (lf 891787497707847688) (lf 270361) (lf 270361)) (node (lf 114362968260748) (lf 7748542322750639390746) (lf 114362968260748) (lf 114362968260748)) (lf 3162395) (lf 7379481350381815316524)) (node (node (lf 91277957943850287122137102) (lf 891794094777597966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967038151) (lf 108858899480644) (lf 14967038151) (lf 14967038151)) (lf 3375457) (lf 9150666036628746534988)))) (node (node (node (node (lf 81373256810629) (lf 141300800765985) (lf 81373256810629) (lf 81373256810629)) (node (lf 7583703081) (lf 765696601867108366) (lf 7583703081) (lf 7583703081)) (lf 121510733439179) (lf 3539313)) (node (node (lf 25840603766799) (lf 1071945231933227028) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325083) (lf 81368424038420) (lf 12819325083) (lf 12819325083)) (lf 68727060930605) (lf 8043618169236979400728)) (node (node (lf 50029859676187) (lf 141299190399026) (lf 50029859676187) (lf 50029859676187)) (node (lf 1468220762757857351) (lf 93465736462358) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 14020102025498287898684) (lf 6863008537417445982238)) (node (node (lf 57727112241189) (lf 76967290454028) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998051014) (lf 945866977925742628) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3522857) (lf 9372080991117006307372))) (node (node (node (lf 4899282953) (lf 88520081391628) (lf 4899282953) (lf 4899282953)) (node (lf 102816619602099) (lf 7248052238) (lf 102816619602099) (lf 102816619602099)) (lf 6241820701) (lf 3359103)) (node (node (lf 12013707411) (lf 115459526115350) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 7748380189865518874644) (lf 12685107373) (lf 12685107373)) (lf 140203907735727) (lf 9150296715071022415900)) (node (node (lf 33537051025429) (lf 1157540566511796298) (lf 33537051025429) (lf 33537051025429)) (node (lf 118761216090310) (lf 945864778902454294) (lf 118761216090310) (lf 118761216090310)) (lf 3187075) (lf 8855364983772758523934)) (node (node (lf 163831125213227) (lf 801717702841630732) (lf 163831125213227) (lf 163831125213227)) (node (lf 5839167571) (lf 891803990382641190) (lf 5839167571) (lf 5839167571)) (lf 3375425) (lf 8855392017465150701620))) (node (node (node (lf 11476770955) (lf 91262015512590) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 93465736462350) (lf 101717107957927) (lf 101717107957927)) (lf 8523603999) (lf 7379409277394614468624)) (node (node (lf 99516071190675) (lf 909815645750247450) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325111) (lf 84666958954518) (lf 12819325111) (lf 12819325111)) (lf 140753663295664) (lf 7822257242551085383708)) (node (node (lf 52228882915343) (lf 765686706262360072) (lf 52228882915343) (lf 52228882915343)) (node (lf 59928551710789) (lf 7305658335394219212826) (lf 59928551710789) (lf 59928551710789)) (lf 3440913) (lf 9297942731852075089960)) (node (node (lf 96768634470540) (lf 7748524300655548481548) (lf 96768634470540) (lf 96768634470540)) (node (lf 12544200349672429617172) (lf 7748524317148222898218) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3162443) (lf 8855355999663247949896))) (node (node (node (lf 95118293082253) (lf 115457378631694) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 945864778902454286) (lf 12416639129) (lf 12416639129)) (lf 2105567) (lf 9372080975723843518480)) (node (node (lf 2080579607) (lf 17247862820) (lf 2080579607) (lf 2080579607)) (node (lf 1548449) (lf 130849265975318) (lf 1548449) (lf 1548449)) (lf 17114521783) (lf 9372026939125384740892)) (node (node (lf 1319065) (lf 6125012661583527231496) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 891803990382395428) (lf 1695823) (lf 1695823)) (lf 3375389) (lf 8855220876281263800364)) (node (node (lf 105015105904807) (lf 81371108376590) (lf 105015105904807) (lf 105015105904807)) (node (lf 8120901717) (lf 7748542346939895201862) (lf 8120901717) (lf 8120901717)) (lf 3514795) (lf 9372081008709192351820)))) (node (node (node (node (lf 581641) (lf 88519812956168) (lf 581641) (lf 581641)) (node (lf 11879702673) (lf 909811792090447886) (lf 11879702673) (lf 11879702673)) (lf 14967070931) (lf 3449251)) (node (node (lf 5301854223) (lf 141298384551958) (lf 5301854223) (lf 5301854223)) (node (lf 12550758555) (lf 81370839957524) (lf 12550758555) (lf 12550758555)) (lf 1639378441600868396) (lf 9371864807339775852568)) (node (node (lf 1270064576834273307) (lf 141300532297796) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 14362935495) (lf 909824986230177814) (lf 14362935495) (lf 14362935495)) (lf 1720445434923302974) (lf 7822257243650597011486)) (node (node (lf 89464347826477860678582280) (lf 801717702841450508) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965261) (lf 7305676356389798494246) (lf 7583965261) (lf 7583965261)) (lf 3309867) (lf 9371846805035894243374))) (node (node (node (lf 40134926082057) (lf 141296639705100) (lf 40134926082057) (lf 40134926082057)) (node (lf 100067639189650) (lf 891803990382395406) (lf 100067639189650) (lf 100067639189650)) (lf 14832853205) (lf 6346364587667236257808)) (node (node (lf 14161436819) (lf 10805411862) (lf 14161436819) (lf 14161436819)) (node (lf 12685058205) (lf 7305712375291212873748) (lf 12685058205) (lf 12685058205)) (lf 131957436039342) (lf 8043537106642709839900)) (node (node (lf 85837127663781805736280084) (lf 141301337882706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486237360290627659) (lf 945866977925742614) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3350935) (lf 8855419026968287068190)) (node (node (lf 102266125508746) (lf 6567788564747913576460) (lf 102266125508746) (lf 102266125508746)) (node (lf 120410953392339) (lf 891803992664358950) (lf 120410953392339) (lf 120410953392339)) (lf 3506497) (lf 9372026952319524274228))) (node (node (node (lf 13624500363) (lf 93469293232142) (lf 13624500363) (lf 13624500363)) (node (lf 12282388647) (lf 909824986230177806) (lf 12282388647) (lf 12282388647)) (lf 14967070879) (lf 7527046280379342618640)) (node (node (lf 117110136283283) (lf 141297579786266) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292335) (lf 84669374873622) (lf 12819292335) (lf 12819292335)) (lf 16980582581) (lf 9297996768450533867548)) (node (node (lf 104464343359642) (lf 945830694041534472) (lf 104464343359642) (lf 104464343359642)) (node (lf 44535388872717) (lf 8781397861293667696666) (lf 44535388872717) (lf 44535388872717)) (lf 3277077) (lf 9371846801737359360040)) (node (node (lf 1433647) (lf 8781596011980690964492) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 7748542331546732412970) (lf 990910679573217428) (lf 990910679573217428)) (lf 3342667) (lf 9371873840927309676616))) (node (node (node (lf 112710479093893) (lf 10805411854) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 945866977925742606) (lf 1531963) (lf 1531963)) (lf 1810593) (lf 7822122132363240767512)) (node (node (lf 3691241495) (lf 891803990382395425) (lf 3691241495) (lf 3691241495)) (node (lf 2105529) (lf 891803990382395414) (lf 2105529) (lf 2105529)) (lf 17047404726) (lf 8043537107742221467678)) (node (node (lf 160532187643941) (lf 7748380183268449107976) (lf 160532187643941) (lf 160532187643941)) (node (lf 61029271330887) (lf 891810587452260388) (lf 61029271330887) (lf 61029271330887)) (lf 3522845) (lf 8855337969871575646252)) (node (node (lf 8781505959783715651750) (lf 91262015422478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384969) (lf 1071965570348187718) (lf 14564384969) (lf 14564384969)) (lf 3178861) (lf 8855419056655101018196)))) (node (node (node (node (lf 319511) (lf 88519813136392) (lf 319511) (lf 319511)) (node (lf 16174686381) (lf 1071941381091704846) (lf 16174686381) (lf 16174686381)) (lf 14698569883) (lf 3219847)) (node (node (lf 82209907429036952849072136) (lf 97867339808790) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 6272586620770541846548) (lf 8389107771) (lf 8389107771)) (lf 69826572574799) (lf 6641539521041959993372)) (node (node (lf 6862900449933387776138) (lf 17247830084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 40136939708425) (lf 1071954575231434774) (lf 40136939708425) (lf 40136939708425)) (lf 1056895) (lf 9150422816960100646942)) (node (node (lf 101166882300070) (lf 945832893064790028) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027448525) (lf 8781415882289246978086) (lf 14027448525) (lf 14027448525)) (lf 3162419) (lf 9150666020136072118318))) (node (node (node (lf 110512261177481) (lf 1157536164304470028) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 91266713174030) (lf 29140480991253) (lf 29140480991253)) (lf 14832803997) (lf 6862891436130552741904)) (node (node (lf 46731190542357) (lf 747686059164614682) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 891794097059708948) (lf 4228341815) (lf 4228341815)) (lf 62129722695729) (lf 7379481341585722294300)) (node (node (lf 8117288054694580748428) (lf 141303216980072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410416455883) (lf 115455700910102) (lf 120410416455883) (lf 120410416455883)) (lf 3514795) (lf 9298239963929923944478)) (node (node (lf 24741897609229) (lf 747674511205515276) (lf 24741897609229) (lf 24741897609229)) (node (lf 117661972979858) (lf 945847188192903206) (lf 117661972979858) (lf 117661972979858)) (lf 3195205) (lf 8043735281518988918842))) (node (node (node (lf 42333143965709) (lf 10805084174) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 1071954575231434766) (lf 3825639465) (lf 3825639465)) (lf 14966972575) (lf 9371729694952907980816)) (node (node (lf 99516339626117) (lf 1157555956453589018) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325151) (lf 93461307228182) (lf 17114325151) (lf 17114325151)) (lf 2072789) (lf 9371864809538799108124)) (node (node (lf 122058542678175) (lf 7305577260705321746440) (lf 122058542678175) (lf 122058542678175)) (node (lf 114912724082829) (lf 7453286331179692605466) (lf 114912724082829) (lf 114912724082829)) (lf 3408153) (lf 9298239969427482083368)) (node (node (lf 34637770743823) (lf 747678904554258446) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311441748167) (lf 7748542335944778924082) (lf 119311441748167) (lf 119311441748167)) (lf 3424597) (lf 9372081006510169096264))) (node (node (node (lf 7526974222789667537028) (lf 88520618328084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916399648939) (lf 115455700910094) (lf 103916399648939) (lf 103916399648939)) (lf 1712289) (lf 8043492068447412797464)) (node (node (lf 84628054252200188107210772) (lf 141298653233194) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9445588753034933305504) (lf 91266713174038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17047716058) (lf 9371720695450234617886)) (node (node (lf 1324087980348211239) (lf 891787497708224520) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 122609439695047) (lf 111055641018404) (lf 122609439695047) (lf 122609439695047)) (lf 3227941) (lf 9371864818334892130348)) (node (node (lf 1071961176664260774) (lf 108856348950542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885001) (lf 1071972167417921618) (lf 16711885001) (lf 16711885001)) (lf 3342701) (lf 9372026971011221946454))))))
set_option maxRecDepth 524288 in
private def p19174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a484310542098c28785a904851fae0268c328fa70bec17881d518a601fa3d5c3d50eff14ac293847908de30323adc93909a22442334c52d0a52149c3ef848d0fb5035629685290a4e035433488068eaf134448d472b80da0bec17b82f105d61da4395474d89121d82395c2fb05ee069c23e8479066614ac29485270aaa1cac24688090fbe1a6c01bc765090600da395c47d08f20ccc2958527127a248441683270fba036e242875681b314ac29480db01b2139a36fc5290a4e14ac404852d100e11f423c83330fbe120c019882a8bd711ac27e879f0bd519a6248878e81ab14b429380d48aab14b42958527100a1a643b087db091200de01b882a81ab1234249878a81a714ac29480d501a6139a2a0c3030a17310c0bb406f8a821552036c52b0a4e1fb429687eb05f60bc428581d50efe1d6c242806f186e002403687d3105600d4334406f80de142c34bcc53000d01be29585270fda14b43f5877f0eb61214408820f04ce0bc417d850b03aa016c29487ef08de0bf4175800310ea1eac05d80ad11ae22d40ad872b02921d3436f806f019a19a40218697006220aa3d5c52b0a4e1fb429687eb0efe1d6c242890f11da0bdc178888904961eaa43ac52b0a4e1fb429687eb0efe1d6c242846f05fa0bac05988748eff142c17d85270a561fb429687eb08de0bf417b82eb034e1dfc3e98483187621d646b88b502b61cac0a38874987714ac29387ed0a5a1fac28582fb05ee069c3bf87d3090623b417881d50012314c00380ad01662224125890f0f5708fc3d5477f85e20bec0ea852700b6009429587ed0a5a1fac28e803f008219a434b816904220e7405083f304d231742a7450b8a4e14ac3f685290fde14b43f5847505fa0bec17b82f10efe123c49e8483090a1f4c3ad81a7004a00fc01c866918a21b7c2858c3f187a30ec0a1450b8a5a149c3f58669073a14a43f7877f091e204c154820b0a3a016c050854d0a72188c2854c5f88fa0bf417d80a9010d15ce30b857298bb14ec30a84f898b711f417e82fb007e02aa62cc0b5000d315e1818c55988605d2312c5710c4a157a629c2fb05e2075402781cc98a304ac0dd848f00ba021c420478d8a5a14ac2948527101220143c6848d00e61fb22c7c5410b1d01e603c8006989f01540034c4d8c26312e31286228bbb0f342ee861298930c1c623c5c7188b14c40bc4c438b0617162f285c48b5316a430b86268acb15042b24c418a56149c2794c3f920e21040df88ee987b11d417e82f1028a02b40a14c3b80a6001a317c2950c5d30e6483894103ba23f261bc47d08f200241994c358a4e11742404c3385d611bc0ae4c27809a0202317c0b30475179e23585170c5e179a092c2b702da034c08d8140824704940028122899f14b41d484ce982b11bc23882fe982714b42674c058b620b8a473c4bd095523962a085f08f3f14ec30a45dd8c4a17722f6c53f0bda11aa317c6310c5d1e6e29c861309f115a630885688ee3239c47282fe84ab0a2c12a82348ed305bc083847905fd055e0b581568ebb0b3c14c474586721d140d7410782de041a3a8c16b05a6055a3a6c2ab0ba11d1e1ea83c089ef146c27b45ab8c6216aa2fbc2930371146628f85188ba3148421a82e3027616c431285708b7b148429284968b3316442cac61d0bed161e3a2833a8b0b14b429485270f4a1e8c246879a8a6f14dc2cc41f7984e07dc29485270a020a4c0bd852d05f60bac0fa84b483630cf43a281b08a6b18442e841f78a52149c27f85290a4e14d42808277184e0a4c0fb8909128224fc4788c15031e0704299c59502ea14cc2bf45318a6e16120fbc47508de108c17882fb039a0bdc0bd819f05d607dc13b852d0a6216f4473875111fe30cc48f45318a56149c4838c13127a23bc0ee8593031e13cc298824d0b0d16f629685270b7a23b448281c103ba1dcc3b8876f093e1da419f876a8b7b0bdc17d817b033e09dc296852b0a52149c25e8747180a07740d887710f3e164427984890a5e08bc2de84e7078a0c023a3c52d0a52149c3a6875f0ec21d1c25284930eba0cfc3ac4c33838212f43a34c31838230be0bc8c2d8f421642615c12d022d176e30285da985307740d64c2782f6309229ac17b0a52149c20d85010a6a0a4c612c52b0a4e0bdc175825b09e5032e09680ca9847167c3d0c61d0af5151630e85448b4718142d147718a5a14a43d087708a6b09dc29a8c24980f307418147458b2e17562f285d48a6b10043a28c05180e165c29a85d5184e308c3a84c2791d6063c4984c2386760cf41a78c228ea3239c0c7891e8e9f0d3c19d474582f60bac17d81f70a5a14a429382f705e207340cf8c2703ba301c3a6874f0ea21d142cb849f091e14d449985d50679309e17b82fb02f6067c17581f70a5a241c48284bd0e9a078c42c45878b0e05fa612c93504ee10044a08909184a0cec1a78922984b175429a85971829308e1b88c19125530861a78c1f86760c1c60ec5cf183718742de4c198a56149c1f284f08f4314b4294849109261e823b8c771091a1dba60bc1c706a604b40334c15980e06bc0e088f09827241c603894098230d3c18345cb8c3e172a607c6110b2930361f484f09817007c01188a8981314b429381f10969301e0ee81b0980b24140c788e08987095c27943998732083c24384c2980711f423c8311065d) (ReplayFast.packedGroup 6 0x14a4293852d100e0aac21a816508f20bf417b803d01561a6408280bb026e15d429f862b01e500f6293852d05d611bc03482fd02b61d040a580dd0ff608cc34c80bf007908ce296852701ba1fec175846f00d20bf40ad8741029611e417b8105017600f206ec5270a5a0bf423c82f701561a6408285270a5a02ac34c80dd04660d0c09a42338466001a055c5270a5a14a4403852b100a14741f98269055610d405542338a4e14b4175846f00d20bf40ad8741021a1f2c0a58529100e0aac21a852b100a1474119841b017202ec01e87fb01ae03443db869904c60fcc055c50d0f36188a01ec5290a4e14b440382ab086a0594019852b100a147423e82fd05f60fbc28686230c4e18ac29c853b0a7e157c2f485df0aea11ac1e783dd06ae01b419f87f3072a0e4433687db0156316c01e80250ec21a641338102876f0edc1eb423384663102121c057000d04f623e847505f60bc4029805503a20da406a806c80d301a429c86230a52149c296880701e70aac21a851d0a1901a6293852d02ca00cc295880508fa0bf417d855f00d21a641f9826902020094055866d00621d8417d82f7034d01a6293852d00d21edc23c82fd05f60bdc17882eb020a1da4067800b026a143c00340698abe149c296852b100a01a434c80f307de1fec09e803308f20bf417b810501ba04d4104c4fd000d04f623c82fd05ee034408240f38a4e14b4295880504c6184c28e84f880d3098c0b283f3017a03fa019c5290a4e14b4403852b100a03cc3db820900661a6413483f300b6147427c86130a7215c412186ef00d2013409e8007016a14f2121c167086a02f41ee4069841211d417e82f10282090c034813481e703cc26084c38a56149c26144c18ac6155423e847905ee0bc419980250496149c295852d100a00cc34c83f302ce147405d84c08aab082401980490aa9158e2b180bb0a4e14b4295880500661a641f981670a3a0bec17b84c10ae700940d3456385ee0bc41254561809a001a2a8c6170ac1082617d82f70012069c0048033041114f6295852908f211d41eb84e68a5f0034056800684b716cc17141db85fa1faa079c0f303b614bc003825b0a7a14ac294847908ea139c1eb80b7184914f617b82f1049608c4620425b85ee0bac057825b188114be01982fb05ee00240ce8209986e15520edc04d03ee2152079c2090a4e14b4019869908fa11e423782fd05f60bdc175815f0e8203cc0a387ff1882096c29781db000e00240ce80a90aaa19b4198809106221fca0edc04f009a23140ed88c08a5f14b4293847505fa0bc411880af01661edc0a08883017a1bba104c8970036211a103c8ad117211f423a88a506c60d3c03641db8a5a149c17d82eb03b607d43d1419582ce040c05081538ac2185c2a7410982ce185430c853b0a7e153c2d98563013a0b8c0a980fe820f11f423a83630269036623c82fd05ee0034004810880670bec17b82f105d61da40048033000e0bf417b8479020a14a429580d1019e139a019c2fd05ee11e408280bb0a4e14b423782eb02be1d0401980d90ddd00ce0b1804d009e009402d85290a4e14b4403852b100a147417d82f105d610d415583dd0ae214e42c585b1020e1e2c019876104ce081c17182cb05861e8c62087cb03ea1d740bd822f032a05cc3db40338a4e14b4020803b0fb619b41048032820f013c17d82f1039900ce2968527073605942a6847905ee02840128033020e1a62287c47d08ea13f4028836289fb14b4293847d08ea0bf417d82f106ca0d0c02a83411002029c0a18c330fe619b437787410122043c42544c184d213e40818619086717bc2b1442b925224c41b8893e87bb0aac09d43cd81620efa1bbc90f09a224da06dc52d0a4e036c241874c81b714b429380db0fb5090e0698006840b14f42a841e58c6215e209ac0bb00da14b429585290a4e147423e847908de1cac005824309ce08f409a8921102623bc49e81e512560cbc18e87d90fba1f6c3ef842b07de0e5c24281770af614bc2e482050ef21a5c0588c0c840b082c154850f0c46189c29c853b0bd2182c2ef846b09820f341bb83dd061d079609a8c190b5104d612185290a56139c395800b004a02ec036852708de0bf417d82f105d603540dd869703aa073462980ad01a6033c02d807f02b61e342ec8163040a12340f2869b0de61ff41f88269020610cc2b085730269081629685290a4e201c3fd86ef0d3210c41f782ab04d2040c312813a83cb058c0d4806d01aa14a4293851d091a1a6c37987fd07e209a4081810d0aba158c3e685430a7e07dc0d9859b0c32161427e8205059612f40f245d98a5a14a42938743091a1d022d4c2430a5214ac27382490eb5090e2d487ab04860f541e2872b001601b4295852705f60bc43a480d503761a5c62981d5039a02b406980d100fe30243c684f107b217640248c03068e19a43a9834f0ead1d4e175846f05fa056c296852710d224c449a88d1115a051c25e87408cd3242c1a7890c8bb301b406a81bb08fa11bc0c5803f062a19a41c5834908021d4c1da84d10bb2238c297857b02e91d4e175846f05fa056c2968527126e22c446988710906051c3a0474987aa1d6a2d4c243049202bc150c257046d090e395800b017601b429585290a4e147417d82f7184a088c12480af0d2e03540cf893d11fa23bc0c787630eca)) (q (ReplayFast.packedGroup 6 0x5a404d44c58a4613e2050c1690141040e0b3810281ff059c07f410182ce0402260c5210a1912962dd8576890717bc2e6446d8b5a169a235c5ad0ab510c62d6854a883b17942b643fb8bca15621eec5e50a910f3e306859c877318c42f043a78c0a15aa1ccc6050aad0e5e30885fa872318442a3438f8c3e17d21c4c61d0be50de62f8846a868717a423542e38b6e0b8a0aac5b505c503660b18154813f05a404f407580ea0362031c16f00c500ee0b4803a815305c4054414182da0502053c171014d04fe0b6813e828705b40a1415f82d6057a1a0c52d09990bf629684ca85cf14b4264427d8a4a0e620acc16b02b105760b5815c80e705bc039412588760492131c057069508260a28900840f0b8c23588e50b7107fe171827d0b5616ba0fcc2e30b7616e20fbc38f08da0e220edc1f905ce07fa0a2c1f70a5a14a429382fd08fa11bc175820712521dfc27f841f083623341c288a902be21940a2814703b61cba103c021003a211a06ec29701b907de6048c0b10aa007447d41db925a12f449541958a52149c20d84fe82b710840fb414582b60514496415b86ea0de4492414586e624d206dc52d0a4e036a09ec48d00d904ee0df81ae826b187c301410992820dc449541078ede127c3b54105863a0c0a076c587035d039e25284a30065024e04880930e050386036852d0a521f8424f877b091e1f8a06dc7930fae12843ea40d981c20aec05540d789560ce4068c5d50c0d033e1d38439090102ae0b68144813b03b400180e680e709bc031406b81621d1a031c3fb02090106006804f000d00f62f78552807708441ce809c806f14a4293852b0082018c01b803d00761e3c34b83b909e100ee2938529007a13943dc8063006e010403582fd08ea0bc4039803b028201360268c5880e714a4293852b101211f423c82fb05ee069c199876501b602aa01dc063006e06ec23e847500e60d8c028807d0a52149c379803d09ca1ee4035852b101200cc06787df090623b44448173017a1d9401d869a807b018c01b803c819f018c01b85290a4e14ac4048033007e00f43b284e5090a1ee4055c17311d901ce0dd85290a4e14ac40480330fde317c0438491127a120c24287df007e1d92031c06b0a52149c17e847505e204f410481450f1e1fbc05580630de500de29485270a56202401982fb05ee30dc06c80090fbe1a6c0d38036807b0104178806b05ee14a429584e7049602dc00385290a4e0bc403582f70a56139c12582fd08f200f402881db020a081c3a1869b01e2140411787bc808301ac29485270a562024019847d08f211d417b82f107ae1ff4273824b00e6120c24287df0eca0ccc020803f004a1a6c3378039042200cc1ce85290a4e14ac404826907de01ac17e847505e200f402d8195017e1bcc0a0804d0166001a039c889123e0f1c49b406b820e04f409a80bb0a52149c295880900660bf423782eb00b60034035807300f619bc3798211073a04ec003815b0e8603443fe84e707de033c34d82690dbe00940ca40d180660e7410880bb0a52149c29588090a3a035c06887b90d36098c15183f3021213e209dc13500d614ba083c03d02760144083433f88fa11d41b1413b807a035400680bb00b614a4293851d000e034c05880af067e1e3c35e82ab02ca10d409d85750a7e18ac286433f8eb614a429382eb08de0bf40ad8033091e1d0c19f84d111a622c40a38870867f14a429382eb08de0bf40ad8033091e1d0c46388a1028e217206ac04d0a5d00f601e8209026902ae055806c80c3092c273403d88ea04f417882fd028a00f410482fd05e211d40a2806d01aa210406a8939111a149c23c847507ae24841e386e500c61e1a01ec13d00c200f423782fd05d602d4104806d01aa21044908351126610740af81208467228426888b0841718ac2f7857480c3082409a813d006601b41cb847505e20bf40a1852b0a52149c28e80d50466210437886f30d7a018421885090416192431185390c16131424284830d72316c36d420988fa11d41b640f381e61bb436c81130d6503ce1048723021e1f2206ec5290a4e140201ec47505e20bf401e814308fa0bec17580a7027a0cfc02b80f306860d0406e81fb072211d417882fd028600cc2948527079e1bcc24786bc879f0bf4619847d05f6029c01985290a4e0f3c247866f0f4a1fd402e809310610f3e01985270f0a1dcc37f87890946043c46f439185f60bac0fd847d05fa029c2938907108221e44a081e10cbe1b0c02e877281e701b406a80f2867f11f417d82fd014e11d417881430a4e0da4036813501aa08cc42080610c9108ce46d8841025a2232104c111021a1cf209ec2fb05e2075206ec52d0a4e12ca01ec47d08ea0bf417d82f1027a015402980a7007a051406e806d01e7149c17d82f110820744030864900c61972030c05f00c21af206ec47500aa11f41b4403d88fa11d406e403381e600cc293852d007a1bbc61e82f108ea0bf40a282090a5614a406f80e109cd03ce293852d05fa00cc23a82f1007a1bbc09a814481570354420403d807a14b4293847905fa0bdc0558699020e041206ec365026901a60058006807b149c296803d00d2108440040698a5a149c034846f05d60bf4224815f0e8101a601e810b066a14a4293852d100e0aac21a851d081a17842a186210a1900f6294852709fe) (ReplayFast.packedGroup 6 0x36a019c03311e201b4491403381c212f401940e191da01b448f403385f60bdc23e815b08ea0d8c06a813d0a5a11bc17882eb006603841a7877111fe07041c581fb0bea041a06ac15b08fa11bc17d82f1023a0732036c47d02b611d41b1834f0a5614a406a84e7047a08cc03680370316149c0bb85830afe17541cb80e7093e180c19b40e781c206ec24c40d5806e062c1e2813d01aa23c448481c118aa304206ac0d5078a0d3c23e815b08ea0d8c13380e081ab0bdc01b82fb034e11e423a82f1039a07540848009009a0352070c2fb02b614b423e846f05d604f41c581fb01c2039c3cc426788fa056c23a8363069e01b424f8577182106ae23e846f063a157c495413d82b611f4237811d8abe0512084c15b0c26051201bc109027a00dc11984bd023a0d3c48f417382b60cfa01bc173006e056c294847d08ea11bc1b1838b0fc505ce1198109027a12f401b811d091e123423e815b08ea0d8c03684a10b0a24142948527070904f608e847d02b611d41b1803703560424296852b0a52149c17d82f109fe13c460c84c301ba187c1a781cd06ee1f9c3ac87e10efa12241888630823b06ac0ad8c190c4900de119815b0a5a14a423e847506c600dc036811d093e1fa201bc47d08ea08cc01b8375021211e4237834f0bdd0476119810908fa056c23a8363027a00dc1ba836f035614b4294852705f60bdc17882eb0eb20c5418d811d0ee20c0c2e085350c09047623e815b08ea0d8c296852b0fce11e4237811d060617ba08ec2670b820e5c24c82a902e61ea427287e5085a0fbc2608c4d098900de119836f035604240ad852d0a52203c475811d006e127c226875f062a0c6c48c852d0a5211f40ad847506c61fa41aa83590a56200c133842b078a139418287b50b8205cc1cb8496885714a4295852d100614743fc83ef041317b430c84c4823b0424119815b08fa11d41b1811d027b127c09e411d82b623ac23e847506c60dbc0d581090a5a24c41048493038e1d6441f8193104e002408e420982b614a429382fb05e208240e6838581ba13fa104c15b123211f423a836303560424296877d06ba20fc18a8c37023b056c294852708ea11bc27f85011832047421141ab8212056c119852d0a52149c23e847905f60bc40a281cd09fe14042008277070a039c2488209038206ac2cb85d508560dc419d834f122d08260a2890306e20822248c8eb06e223a21c2c2f105f605140e6815b08fa11bc1c281090a5a14a423a860b0f061fc424883630fc5182e17882fb028a07340ad847d08de0e14084823308ea1854249860a8c2b0bc417d8145039a056c23e846f070a0424119852d08ea1e04246860b86c60382215c32f0856182c25e87768213056c4998615028a042448381b103ae061461c461582b6306449c84d10c3e2442261c15b1832246c30f8614846725040ad893508fa11d44918363069e08cc0ad865d1832134430f89128467248c4a0847d08f20bec1788145065e18740e686310ee906561cb849882b714a429384ff032a056c11984c3112e006442a423384661a64268801910e11a6600c885c8cdf015c0db407980f20752336c3bb063119a602b81b88cbf073403e465d983224ea324c5a711cd18c629685290f9e123c3e845f585f60bc40e685f48c4b189430fc5290a4e11d4237861e8abf0e2c18a43438abe0d0a312c625125d189e61f862711c2070c41b46278382071c41e40d581aa0f5a312c4d1121906c6294852709fe140420082770361188e1818c1b0b2103760a28c1908ea11bc06e84228c430604279461f8a0213fc14a84228b0b161419c461d927e0c744964617988e0c0a30ac4d11215184e294852708ea11bc308c4ff1832108a08ec11d0ac114ce29981ae87270e4c62583428c1b014c14b81b88bf714b429385fa8c1724c4492831d1231181619d8603880213fa2fdc5f5020e1dca2fac0e70a5a149c3c084a10f0917ce18e8c5681b714b429380db01ce1e5424f87968be3076c0fd8215030d057616d815c8bdf217c43084808bd3107c05a83c08bcb0dc419c45e183ae12aa2efc31b062d176645a88b305fd174621885d68b9b13042e4cc4b180916ee1a7830706760f1420083c08b730ad410982fe8b6f138c28145b588ee11fc0b6817106c601fa2d9c3a30629156e193855a8b6314d419d45af838601922d6c31b07b20c5a2c2c5850bad16a605b823a8b4f06b4043c5370c11020e043800101051436283851509fd105e18d850c8823104420b84808b3b12f4245459b8862171a2c5c319062e0dbc18d8587980e0ce22c2c537035915ee0f081ac89470ce425184988af3100419e4577983a0ce22bac1c102f115c628384948adb09340c581868ad7141c24d4563850e0a3c17f455f9896130216cc2d902bd156e1a783028ab3092428445578746155a286c50d0629155e1108c128aab0d3c1e383068aa7064c0ba454b87b215261b78318899b06bc0bc82770999151e20085028a870f742cb453f862a14f618d83028a7706240c381d7031614e629981ac8a5f144428145218b06165c28bc175097f06b41e7c18b03ae06120dec4bf037a12620f3c1e7079e0552287c3190a1b0dbc19c4509852a13f6059823889f70d4c19c44f9890e1262266c23d0471132e0b285d08993148c27d413982ca04e209bc165026d05a628f85168137))) (q (q (ReplayFast.packedGroup 6 0xfa40b880270ca1148e1f482f502e205ac0b0816d05f205bc3558647058616e4375852309ae1354363809d0dc20a6c13080c107e2203407c86b705021b9c108825b0aa215cc08140f98062083407c81028a4705b42dc86eb02d61aac16183e908fe0be43748c130dce148c14d84e10d8d148e0b681710c8e08441f982690a4605840fc861b092d16e628385028b670584104457782e205ac32682110e39158e0b5816d0e3e043c36a40e182d605b407044c582d605b40b78673021e19ea21cc2ab04d20fcc108843900de15940fc814d029212ce01d812d01fd10e630d84c487f3043421a873a87d305ac0b6816f0cfe043433c42b98a4609a41f985ea850311fc17c8c1282ab027c102815481c303843904275919e20d41a988d884e3095c28d84f709e609c41fc828104aa08dc00180b7015e06240c381ed04ea042460a806302e20fa421c8491008a0c44259428184ae146c26d84f284e30a0413882b90469157e002841b05d60ef421e855787fa0472061c0c3060d154e17c82ef02da05c432f454f842607522a6c27f047200140db4543837e05d2246c529091914b60f084aa8a5701ec0554529862e0e8418c4527985e06ba28ec2b50495142e1a4839f0695122e19381930aa6122c1c7857c89cf0f1407542fb837609dc0db4173873e05cc1e182fb078113960df80cb02f20e642c044b784a2091411a44a184ae06221dbc51b09650dde0f884b6854f05c40b7800900890676059837681eb0f9418c409b88f611c423f84770bde0f1c436402982e205b40b780290c8218e404d80bf017a199c2728660813703d4006809b10fd03e62a8825a813700a40b8816b0c9e05bc0778638805303d4006802900122064009887e811f0aac260402981ea023c0b7816b0cfa05b433a800900060004014811f0d1a043404d40298002000c006800902de05ac33e816d0cea00a40908695021e026e40e8013112100a60b7816b0cfa05b433a809b01861a441db8693033a1a0c07c80291035067617a82f9034d063640b80131089026e17a82ef05f205bc344824b045e026c449881b034e05bc341818d030e225204dc16f0d1605ac07b867c811f03d4004808f104603ec451408f81ea0024047809b006203d4004881a813703d400484a1033a02f405f83050b8e14c40bc82a7011e0834018816b01de006439287070136138c2a687271896132621a84c0833b03d4004808f006205ac0b6819d0d49130e264879f0a9d0676077881a811f128417a816b02da0be427386a50d6a067404781810d9603c4013881a811f05b40b586a50d7e023c40b80fb1089128640f80fb112503d60b8816b0a3a193c26180f50e22128428586f503021c04045882e8a3b128407788328a1705c40b7818b0062012c40a44a182e205ac0b786390cfa130c07a84a10d161a1c0c0804b0d0600a440a40f5906605ac0b780f701ea19f2273c0bf017a0372261c17102de20e40cf804b002a20521dbc47b08ee0eda0cfc2f505f2067a250c08f105d127e193831d104909c61408500814f0e9405341d384e209ac0c3402d87f61714064802d0609073e0e782ed03a5054e13483f30202054c04f41a584da08540c081a4892f09a4262446188c2057a249c189030e08dc11d82d1042a09c4123810887fb0ff41fa83168923133c2d98c12891f11ac2e344898912296a246c333062d122625e8a5c890304d42fc40a7842e029a16ac2dd05aa19a223ec2d7059e19a210cc4b309720864609447986d6098c228c3150632033e22880ce88eb12f424c447386a20c0a237c1d7036911a61a88577060d116e14b812681571104055444d886217fa1b5c057068d0d9e1b5847306cd10e613a81a6885b114c22c83c28857106c1e142af83720abc0da441183d208840c2440f881e0472067c3f7019d0fbe14281b6870b06141c281b88753015c3348185070b06d4167826d07090b4e169815e870b086c157810886ef05ac0b68291023d0cfe1d482e685ff116c0ac42fb87ea0bde22c811c85e312d425c855703090bae20d834885530d3c19c426785760502119c46508ce11a416285cc843b070c2d78543035906c620d8349000a0f020d5c43b087e0f020b9c439087a0f020adc08500fe08740544033806616e20a2c033082104f60198562819f00cc067411d80661202084c03305fd041e298817481cf0dbc1a540e1821e1b5a06ec50b0609036e22782cd0bcd035622782cd040d034e05a841f0241024634e86fd02221be2036c6fb0cae0244047858480c30a5c0db404d8012013201fc7c7021a1baa019c15b006621a40ad8033003222b2019c5270a5a00cc259836f096a075c0d8803f10b2006444e403f8a4e14a427f815b01b900de2ca85ce806700cc23e8479065e0bc417d8061039a00cc01b82f7034e00fc01c81730636062c0ad80d301aa309c313806c81ab11d40ad846f0a4e14a430840d3926a25044788923121207041a78c5680c3051460c815b0a52149c23a846f00c2014c21184fe80c30bdc01b82fb00c2067c29585270c4206d2030c03700660bdc17d81a7007e00e40b9852b0a5211e423a82f103aa1a5c3e980d30282013405983d700c100ce06a813d02b600cc4818933126a23ac0e0806d88fa11bc17d82eb071607ec2fd403382b604f40198921127a250423e846f05f60bac0d5838b03f6) (ReplayFast.packedGroup 6 0x186029806080eb10fc03a409180ae0d22037c4830b1900fe1bc806f013d00f6028834880770cbc022402787ca0f0a012c16d004e05ac091802511b200f446181c11179009e01e82ef05f20734048805b007e00940b5816d024600f4461802702e2020c32a865b0c7a0d34161844908520a7409c856f03ca0ee406c840d007600c446e4091807e00940b5816d024600f446188d902e20bbc23f847705f220d40e881c301220da413a8656812305ac0b68123004a00fc01e82f905de074446c88c3106a070c0b886550cb618f414e8429004e11240b78637066a10342f184a5026e02f405f86530b6e196201fc16b02da048c012802701122122014c331005100f601e816b02da048c012809102e223640dd8083106a071c45e403d82d605b40918025117a140c048816b02da048c01288d9007e233c01e817102de141c24d85fd0bfe171429888c918220c0c0ba8179078a0c6c0c5823d0096027440e8881006a030c3214091807e017623f847706c500fe0b5816d024600941318057069200fc46c88dd069a19bc0dd866903ae0dbc46a84bd11ce120424c403f80ae0d241a6866f037619a4131816b02da048c012838103e2232c45f88bd119223540c785f2807b233c46c834f119100ee1ba81e10b0900c628d8504804f141428d816b004e05b4091802500622362013c027004a05ac0b681230b7211fc17c8c1302d61cfc0b7868102da138426f870d013a02f4440403191ba12f446a402782da05ac01281230b721ac40b6816b02de19c427084df0d3e1a9c04e80c111010096282851b006205b40128027022605c40b581110c760a04356839d042214940b7867102c200ec3588427053e130431585ed07e20fac1f986a70d521abc26e84e90d3e03cc130823280771384018816d004a009c089816b02220a04356816d02d61a7c0b8863b073a05bc338816109be134c353809d0d5e1094060888b057212f44474031804a009c089816d02d604440b78671088a111c35480f309de1a8428184df09c21a9c34f809d046a03041128884804f05c40b5847f05f200c4326803d004a1314013856307e609a401d816b02da00c4351842902c2082401280270ac605ac0b680310d4610a4262840707e605ac0b686a30a06138426f8705092e1c5c05e85dc804f00ec0b58031004a05b401f805d004e1114223871909d203ca01dc16b006211fc17c8525007501760b5803102da1a8c01284c507e20fac38b871909d203cc140857700ba137427684d50e0a1c3c07082a5017a098416484ca80bb05ac0b8864d02da1a8c23f847700b6017c1b68714807f05ac0b8864d08fe0be401ec39d0077304c38e4027804a05ac0b680310d4610a40b085ed06f218ac2b2802502d605b401886a3085213140b581710c9a05b4351808f0e42135426b87170e0a098401340318a0a05b4012810f08fe0be40188c130da500c628d8025021e00ec2b18031004a13141f9826902e205b4087863f073a149422485b280770ba40b6810f098a0bd417782f909d61b2407888b7117612f42ec403182da109c21286d709be1b3a012c05d08fe0be4049816f00ba1a3c04887c507e609a407c816d0da205c4332816b0e360584108839d087200fc012803b054613843d3402582de1a3c0b8866502d61c6c0a6814905960b1c0a987910f76009401881a50ea900ee050839d0422081c1718131026600f4219803b028e03fa050c21102a2053c0a582e3007a10cc259409181f201740b7868f02da05c4332816b0e360284048825d04c21eec3d3828109d61f0c079839d089e05bc347816d0da205ac38d816109ba135c3df803f085e0fc41a140f980ba11fc17c85250127304c3e1409180ba03e4050809102e219941408093073a1f0a07cc16b0e3605b416682c701e613ac3dd40a182da0174368816b0e360a8c15587a709ae00fa049c16f0d1e05b4368816b0e3605841718c050866312c04987bf085e0fc405f8207029603fa049c4d5099200fa048c1710cca084414087c280bb05c40b5816107d2148c086829d0ca20174233846507e20fcc39887390122024c05081f904221732050c16b04c21374385409382d618b426a85ee812305ac0b682bf058a1c4c27580f280bb05ac291810d02e2194414e83e902c205b408186f700620834132816901e6024c39b8525073a03e415f871309d61ce4242805d0986028202ec16b02da0bbc17c805b00ba075404840f984ca083401882e301f200f42f5409382e205ac328816108fe0be41a084ad04b61cb4381839501260b04405815482d30fa4132817102d60434328820d00620a740b0847f05f2147c16280f903f20b8c0968635007a0284231839d0a321cdc24e8340820705ac291810d02e219441f4816102da179c08182e104ba09a413087130e721c2c1408737073a13ac07984ed0e6a112c0b486330bda135c1fc41038a4604340b5810305820afc38187130302067a12dc47f05f212bc1a041038a4604340b8816b0ca211fc17c8103040608443818737068212bc28241038a4604340b581030e160fa40b8865102c2179c14e825b0aa207e431685f509c6009c398410382c2148c08685e7053a096c2a883e9017a15cc0814027817e009c08145f58a460a74086816b07f217be260873a8bd704b405045e782d614942e6c2810e6d15ce291816b021a)) (q (ReplayFast.packedGroup 6 0x281c0e38a0502d208fc0bc85830b8a10ec0cb431d95aa02cc58c430f838e3112038c02100e20b1217bca95015a2b52162c01d14050b0e4d580b7134d09ee05880ad143109861ae81c700cd01c60108071032f00744fe406f80de065a08ac1c706f101c62688071015e0084063c01d13f501c603880c7004204540598261078e09ec18e83050b82171c1c88c0f0a62008c1628ac705862bb2162c1bf0a8606b40c581d7030a2bfc1628ac884f72bac01181bf058e2bf2130c11500e2031c01084d106c206fc17b411580e2031c01084d1022a098418e83050b82171c6078531004609ea161c12d03860b0a162c12d05870d74033427b95c22c745798543079e02fa130c02109a22c6a08ac4d1078e00744f1407180e2134401080c7134e268c4d681c100460b1c4d240c789a20aec0108445078e111c18e83050b7e17042e385c30b9615a423585db003a005c08a80c7020327ec05989f2818f0ecc09680cb1856031c14d82610201045600282c5061d040609683db0766040408a8c2b0aba0b0c2d5827a888f00745024445803a276215dc071004200744c741b7857606da0f5c00503d50e76594839d168910f625f854284fb09f40cb858f0c1d0e7618e839c88770d74082421b973a071c4da41eb83e207ac0da81850436075221cc23f02f2308c116443388360d2c217c36f066110a600c8b12884f0084579442580422bfa206c0211601101e11f817687d710841f543f9847e096a1f9c34b0a160e3422e84ff09a613c21f5c061052e06ec281850705410f66210834a84b709e407fc1c10a4d00ee00280ff000609a40f8816f02e211ec01d825a87a30704290429d88420d2c210829c877302cc56743a1847e15d21b0ca87015e2b82038c309003a01c21afc279035d09a613481f104a6062214ec60d052e12c4282426d87fe13d212dc185031209b40d3416380422bea038c00500e2218c0b18a6f053a0d841af825a853b01c40b18a6f000a0baa0b1c26500e2134452a415b864e064c62b411b808a010c18d818b18ad02a614e849880e30e840b180b105c500f60018005007a0d1c1dc83a50152056c176811b00e1058e0b1835f06c2099400283a107a2299442f825a87a30d7c1b0834d059e0fcc1f483eb020a171c29885bf0b960c74001800502f206ec03e83f906960dbc187802107b20f4450143f988360f7a1f9c35f06c2001453f887304b7106c1a5825b07a30ef426c83d107e330d427843ef836e061c13b824d04590fae11f83e193d600840b4416382c602c417183a184ca13441f440cd88260472052c003000a02941d080cd00fd058e1f0803d0042058a1f4c02113f50f8601e8265075a0f7e21080b88773000c00283b9010201fc15d82be8743000c05283a100890ee60018005007a046c03f43a980422b9a1cec3c7060906560ca85c0872b007c55642cd897a0b321c2c4bd0382122a1bcc499090e05d210cc51b04310da625e849903760d0e14981b686832c140e082c700462bd2198c4bd094e14541a484ff069a15c217bc023058e2a2216fc2c716010b562ff8498859b0d241a683070b7e170409a8397094e143424a4265859a02dc17b82d504ca02cc05782c905be008453989e7142a29b42058555069e16c42e042df800a211416f82e185c217da132c00505920b54132885f14d2095c0c482e1054a2912132c0b704ca0bde53782e38042280a132c00504ca218c539825703120b841528a4685c3095c14981ef046a06dc25b803284cb0b6c132802105bf281c15789f8858f095c29d4265863a02cc0578003000a0b7c2df8105060a0d341e3803d068e210c2298413058e09941c642df871e00845038845058e095c50481870316167216dc02114090b5651482cf804227d2166ca61046300844fe4103800a040c14985f7048a136c11881b709e60b5401942c9859228dc165c01f13fd0b26010802313ed0b161b782c4858f07c4134824f03110b161a5840107690afe0a0807b057d01c60a08071057f10ec01e41c983961532081c2930bee08d408181c905ae07f20e4c1c9036d0ad615681b682670144099811d06f60d1a13fc27f056a06da15cc37f02650ace193819301b901f60b6817100f90abe12b82a5838214ea151c2b5055a19ba150c17909360a761cb857e85230b5c019428188020eec2a4833c84eb13bc28284ff05661d72134c00503d607c407f818903720b3c084413386be04ca132c05106be0d1c1d2807f04ce02020f2c3bb0696142c0f2425b80a20eec1f0834906c2096a128c2cf04a109761ef83fd077d096e028834b0a160bda128c2d1031108ce08482530421089628d84fe8423066c0c3420988ae05620afc2db02bd07e62e3830683e7013c09c41eb83e20aba0f2c4590719074605b82a0834b102c19d41a3870206861a58451068d06761958314830310dc21e834882d302c44ec41638836280a0aac41b05d605cc1a54153886e04720a8c29109f9053e0588040829b28041a78a06826304c4525413983960fba099c361023904c60e08a8082230d341a4410380a203fc0dc866f046a07cc0e58251021103fe0e481eb0369035628f80d481f30b5c0af40db82c6036a079c385031103860f7818481b30ea40c4408f886a023a060c1a305e6068205fc1c3035902f60f884b881430aec295409d85be1182049c0530339) (q (ReplayFast.packedGroup 6 0x2e41b983c7000a104414e82cd097a0d0c14982090f821ccc089810d0fee1b8c2098266859b21cc170429d90f60b82066c29d057202741e3800507b6006450d8849143e004c23c894906de0dec1bf844b019a0b321cac4e10a010a7615c809d078e134400280b3053a006442d8a5f08f2296c1b7833188420b3215cc33109a2027415c83c7003209940388395073f0e7c00f8bbb16de26e425e845986ba071c211c195060d0e7e00f8bb6872b01c4002886305c10e2e46582e1003e2d3a198c03b00e20064180c01f146d0ae61e380bb075a02e4038800517b60a745ee8421059a0dbc131429d800a0a72050c34f081606942e785d31836176c18085ad0769027604e82b9015e028215cc09d09a20cc2052c5010a22108a04ec09d069e12cc0528019057202bc1c581a50b9e0de40e089e087170ae405980af014a2a7c0e0801f058e2a7215cc09d069e134425980a5057200641c580ad072a06942e783790382290a1cac34f09a22d640e083790b9e007c19d82a9169a10041b7853b04ea0c621c5c4d10966027405282b9069e2ac40e083790b22173c00f81af06760aa4555827708020dbc29d850509de0c6215cc34f00e20ae40d285cf06f2070455980af17890de660d83030b2a1e841bc40a5813a0d3c2598005095e06942e787a11836165418180a5068606ec1bc40a5872a02741a784af034a173c60d830306360c5418b84590b2a1e8425981150026007c00c833509a212744cb84c712a20e2c1cf80a4898f07ac51944af803212bc05780b313b512be00c84d1093a02b4508449d803213444f1439589a201c400284b1015e0e5215cc4af16ba02bc550409d89a2027405782b90663006451242b9893a027405784b305720cc4261c4d109890cc626883310032007c519433189a20f6c00284c30032290c42d81c103420dbc1bd837f0662062c0c281d70c910cc625e848b12a2216c00281750afa15fc09a83970896033419842b9813a02bc26882b9098b006452b42b9803e027405784d10572006451942b98966127404e83db015e134426184bd09a2001400c885b08f203cc1b7837b06fe075c4738601002616544a8844b023a104c1a482b9069a265c0e384988987006452f44bf8032284224ec09d015e0f7e26884b0813b027405041338896048e15c8419082604ca04ec09d09a2048c00f83df0032277a1efc3ad021602e400c82af13c1048e09180b30032276a091c01913c5028600c89dc813b007c1d6809d0172001400c89df10860b8204ec4d1075a001408580b3093a0f7c14b806106921414050809d02450e5644382e1072912ce25980af09a212e600c8a5a896700644f644b180e2006452a44a786860a4c25344af815a02cc55b44ad852e0184253c503037615aa252c5e103090ae61a582b90691112e1f1832d062d07ae001800504d216d40f543db800a0f3e1c081a308fe08621bbc26907020be4248837686bf07041af43b9800600141c081a3068e11dc1cec47f0aa60db201dc26903d611fc01d4181800a06042ab4373800a06041fe83d6829b102c3a740c795d202dc5704071818e0084038814d016e2d02186c3cf016e1292038c021018e2ca4063802106e60534059807116762b641ce85c10b8614d42ed830c86e705340578a98861b0f1c20583b5061a0cf20a6c14d16390d061a08a8c818f01c418480c7077202dc05780b300422ba45438ae7158e102c1ed833d06760dcc1a9826513450f6e2e78c1b0aaa2b8a1dcc0c7029a0f6a1a0c0ad1599087e10f82fc818f008406383b90682228c002802305c22bd21dcc14d0042031c589431d87722c4a080c31d016a02dc56640c7829a0c24225834f018e02dc08084a7167e0f3c082801d0b8209941c88c171355129e06380af069e102c19d85cf183615540828a96818f053406344a5879e02c45464101829a0074080449d893a02bc0598aa2893b2d7c0568ab8876f0edc10c84c7099d125e05a8b24891f2c2c0588a8a890b2bec0588a88832f2cfc0588a96829b00840a6819688c7219c1348a7c841308243a8809d0a09104620882fc84d309a40f5414d8042053400e89f487c31344233430b958e02d457442f789a20bda0a6c14d07c201c426880210616118a241cb3f016a2b5a185c1c10742160c2bf85c50baa303c1af8167069e0c2c1544167966e02d4569416582ca059c06243e189a20534038802109020bdc13c846503820d3c24142f787c202c417b4483835e1d142cb85c506170c2c1814481952602c459b446b958a02c45fc4467950e02c45744465953202c45a0414d829a0084231c01d140d10ee5a080b515b10f86542810b016a0bda0a6c14d003a0b1601089f8829b0b140a6834f003a008c010843b020a17144fa844f13ed0b1626882c507c111862eb833887c300741f044578196123c1834447825a1b121d4c3dd0b05053621d84d1088e053403880211611053603883a9029a008c038845180422be20a6c071089e17140828021003a0532227c23f0b060bec2b68406888f111c162c0b10589111e0388446889701c400e844980422802223c02115250bee00285830b4a05e417d822c888b007401089f28877007416d43db80422b82038c071059f007416742c580420b121e7cb19015e2a521d9c59b00cd0aee11481ae80e3008403880b7018e01c415d8021003a) (ReplayFast.packedGroup 6 0x75c0c8820701aa1494254887c86470c8c1aa830288b30014439895903420dfc1bd8181081f0f94225840f07790fe605889ed07f227a44ef80b1000a07ac4f880ff81fe035a1fcc0b110860fce1f2822a84cf0d7c55a40ff86de03d2066c3890162039c07f8019019a01c41a7826707e610bc52343a9838e305c1d4817887e72afc1fc8bd084cf01c422c8013146e01c4002844f07ba218c4aa8c17133604e40f2c1fd01e503fe00c80cd003202c403881e504f203fc11f89e683cb00640388a47003201c41338a37000a00ec0f2841b07e5116603889e687130e2404e801914b10e2600f80e7013a11641da8389096602741a78019085e292c26484c281af12f41a780d70672075c2e781b503760de2264c4bd069e001451d886d01e6075c06b836f062a0c6c18185bf0b8204d429a839709520cec24a85150802141c27f44c3947621b41348a8287130ed404e84b3013a006453b809d000a0f6c51d886d15060e24525813106be004c2c8895706f2112c1ae8123133d0e26002886d03420dfc1bd836f01e6075c47386010712044c4ab832703261672089c1e90226112c1428513023a104c281442f86be07041bc859087bf0dd45fa40e7803e027403880e707be2d4c5a788bf16aa0f9418b831906360dbc1158b51069e161a115c42f0631084e0e082130456149a1efc09d016a09ee00c8a3a81cf0f7c07380191439039e1ef80e704f6006450880b1069e130c26481c109960e842c185c507ca177c18144cb869e2a941bc83e50b9e143a264c0b113b6283c1f2844f062e171429e44c380e2285213dc3df013a02e400c827a87bf027405a83df0967006454044af8b06105e2e285d5082e0c0a192c32507920c121efc0b501ce027400c83df14b11276298853707150f7e00c834f015a02d419a809d07be070429d824d13d6084e0e0823f074210e4150858304ee141c2ea821287bf02b405a809d13d608fc52580b500c207ac53f8a83037612f405481788427151c19d40e781ce0f7c04e8019042602ec05c8a17000a212424e44a3878a0f941de449d83420f94217c52906fe157a1efc0710223006450a40e781ce0f7c05a809d093a006452c8a81047e02d40888a4b074215f42bf8135072e29dc05a800504aa21b454181a1084210ba088c0b5000a29dc210811107d5039e04e801901cd127605a8459813a0fde00c8a7e87bf02d41dac09d00e20a2e00c8a6e84ab0ddc1dc4213943202c44ed40e7815a02d44f5409d81ce027400c821281cf02740738125803228ba073c45907be02740738019143a102c60f835101ce027422c83df076a006450e840b183e0d341fb80af0006001452789a1058e095c13881bb031217c404282e5051609540a081250a5d11661da80af013a0f1c00c89ee876b02741da43f7813a0ed400f8019147e001443b82e087bf027405983b580320b321d9c3e707060c621cfc421069107f60f4811281cf039c00c81fd013a29ea0fec09d145e02740fe82cd013a001452788770026256c2258123134206fc1638213803e28fa0fec09d073e001443b81a3068617dc1708213020607f4172854e873f0274166c4d114b90866142852e81cf006404e80cd80e229ca04ec0cd069e02742aa85c10a6a06941cb8c0f00e2039c1cf80b3059a0aa400f801306de2d3c5a3896f062a070419581ad0432128c5ab42cd859a0e7e073809d019a15542e083970a6a303c1a784d100e20e7c154801f00260dbc5b68ba312e60c540e0832b035a08642518bac81cf03341a7809d0aaa170429a81a50b8e14c4607801901ce02cc1d9838b14150ece07382cd816603341a7809d0aaa170429a81a5059a006450740e7819a0d3c04e85550b8214d40d285c30bb6171c2988c0f059a00641e384d101ce0cdc200839f0552004c1b78319062a0fdc512885b12a207041f3832b035e047413b852e873f134416680191485039e03880e716ee0e2e0e08516819b033400c82cd071628ac52481c1058e0eca1c5c0cd09850b3600c82cd069e02742aa85c10a6a06942e185db072e0f1c05d84d1075a01c4002839f01720e2c19b8401094d0e7e05984b1095a100419bc3370a960ed2166c4d1013a033405d83ad059a02e41cf83b3803e28e21cfc00510ce0b82166c0b314ad099e0388a6c8467071c180411383de08ca073cbc501662d6a066c11301ce02cc04e83c7000a006413380cd14162134009894b0896048c4c881c3060103360898019013a039c13383c703820334166801f06020b1c4c9430186ba04b41d98306859b02cc16382b9803e2832066c113003203340738267000a000c2a981c1003e004c00282c702662532133c0cd077202741e380051446294442b8a4d002612f44a7844b024611644ca411381ce02cc066809d078e01c400c82650226099c5a48b8916ea26c45c6812d097a0d740e182b884cf02cc038826717a22f545ad89c1057f12f4096835d038e0ae624c844d00cd099e03882af073d044e03882710601039e1d6809d017602e406683c709a200141ef83b90032297c52d842101ce0cc2066c09d078e033400c83ad0176042c05c82b906e600141ed811304ce0b3425e8343052617dc1048213092207f43e0873305ca04342a782bf0dc50b36002887302060a761a185f70a9e084c17281fc84cf007c5204113875a042c1ed809d0176))))) (q (q (q (ReplayFast.packedGroup 6 0x4d429680f786de068201ec09d112600141a6835d007a268a06ec0c7021602ec1d680b9013a001444989f505c2006c56e40c781020274063403d826600f2051cb1f016e2d0a04bcb17016e2cda040c09d01020bdc2688081013a120c21d8081013a03740b3834f014608fc04b80f7016a084c58540978102027406e8167069e028c11f80ff00c20a5c0dd8179054215fc28383970a02126428d84bd012d03fe040809d01ba059c1a780f781fe2b5206ec0a3047e020404e800501ba02d44578a030346108404b80f706920d2c25e8b0b069a0dbc29681c106f2180207bc42107d60d3404840dd91220fcc56a40a389a2028a064c00503962b9a051c081013a0c2a04bcadb016a2d0a040c0a30102025c19a809d000a13442328197069e04bc21785830b12123c064848503d608b406b837502b903260c7817702ea089c0dd846f02fd028e040809d07c102060858223017602e407b8125012e08fc13c8527037e06ec04e825b168a06a40018005116e26b41f28317063214a42c5831b06de0d3406e80810316063c0c98aff12da03240c281870146038416b838303f503de07b8125013a2c3c5a2810b044602ec05c809d116e025c00283e5062e0c642c5831b06de0d444d6813901ba063c0c98aff03ca25b206ec23f080e03742c183c50baa15e41de4125813a03dc57640a1878e028207bc097069e162c05d810b044603161f280b8812f13440628097013a1192062c097018a02ec04e810b044602e445b83f2818b027459d409789a2031407b8097013a057404e8197091e00141dc8467045a0d7c21781e1097a164c1a68135068e0dbc25540c589a203dc04b809d0176042c11180c5047e096c05c889907e503160628ae881ef027407b8097013a2b9c11f825b1611025e2688169024a025c085809d02ba02740f38484845b2d0c0588a9a83cf0274111800503ce02c4457847901e60dfc1bd8113040f00444b541e7817221fc1f9416989a2025c04e801b02bb05a45014125812e027407bc4d10901025e08582230176025c05c40d5800a05ac23c80f306fe057204bc22d040e02ec0858223013a001406281e7047e08d407b80d5049a0ddc2088125012e093a12ac411012d093e45d83f2812f12f43868097012a239a126c23f000a180430487a108da101c0bc818b03760fba11ac89507e508b6103809d0176042c111800515ce2be4455823f01aa0524079826903d2280459e8491167212f438680110112025c4b486630f5a07f409c80a6840f042c11180bb0172027400d8a0103cf21141f941cb9126068c577412591660fca062c89307e5027606281cb013a0314092409d83ce055c04e41e783ce02740628019145621341f941e7818a072e0388019145107161b7853e8323166424c409d818a0274098c019145904561498234818b007c0c88131013a031400c8115016e292c51d8a81037b04bc1e84191826202740628019003e045405b800515020d3c09784c30bfa0da453f4115816602bc05b807104ca2d9455e89cf06a22fc45f98c1707220f742bf85c10bfa04541814131803e02740628191003206f405b8a4b147604c416341bd816e2a042618a77016e001451d886d14fe03640d084bd03ae0dbc25586010f4206cc4cf835d038e0de20d9c0d903d207bc0de81bb039606cc0bc8109047a093c11a41bd800a0d0a0c8c0c5016e0ed20b2c1c10359039e1a88456819b06fc07340c5818a00640668a5c81cf0d4420b8520819b007c06680e7003205940628389016207141a784170b06165c2fe8a4303820e2c0de817502f206bc0d684990b7a23cc555819104820b0425e81e6838b071400c80c514ad0716073801902ca03141c480050772033442d8a4314be0704244801f146606841b781c5071605d42c9818b026a12920e2c57d0afe04d41cb843282cb007c062801914ba039c0628019071203340b284c7038a0d3c20b86070bfa0014519885b14be03cc24480d703ae12541b784a90a0e0c6428a83bb09fd07161c480c501ce0064262816590b60fca073c0c50961033625c80c5803e0312064c31707fa0cb41ff83bd12f613d41408279049a174c2d1822c818b03341c48019018a21dc009895b07ca112c2948319028a0ef41e984d907e103160738389019a006406280c881c304740a283d307790326064823f04b603845248157869e03fe1f2858a81c3215c1f940c98162027407080c908d60d3c20b859704cd0386058800513da2784217834d05d503264f089e9069e10ba062c389019a00641fc823f0192031407080fe825f0d3c20b40ff800a28e452080ff1479038651c834f082e0bec12683e509ed031606480e70712033400c83f9047e02c40858005089e07ac1fd85c50baa104409783250646038425e80d5029203143864149800a074c125851d0569038622785c50baa0384231412f94f203866088281094503261c480cd0032032442883f281930334073838900320fe405880f7019103560b5815703de03ca064c44f0b8a0fec009825508b210441928323018a004c11f810b01aa062c07080c902ae12f438640f78546074c12540d5880e15f41c780c90b3a0c6c1f28316819300144ae887b034203cc1bf837b10f6044a062c23f02ca00140a4814b01ee03bc06480c5079604bc086822d087216842cf81bb038a04d43d081b5080e) (ReplayFast.packedGroup 6 0x16c23d847f005107360b8816d001201fa07bc37501ed072600a885081a70bbc174841b004a0a640e480d28397059c04141c985de0ba402a8057053105a60e48169122907260b4891d0642208a0e2c02310a106e6268886c81a705ac0b680d282ff05fc42841a385de073203cc34d00f206ec0d18196836f007c41041b39036004442241a38006046c44980191099068600d8019112901e60b3805d00ae0bbc17c8078832f063400880191035064600c883282ff007c422417d8022006c4104169893e20a418f892682cf0bbc17c81cc823705c40b7811a82bb0d4460f415784ae05260c382150311051e1ea80ea82870144003414184d60d0c14885f68273013c13f81c881d306440d640e381c603a421f8142826b095c249413380ae0a240f781b882630024003411f80a606dc08f412595e200845cb411986a20cea08ac4530239037e285844106d901de03b80df0155044e115842a821b125c567410380aa0e7a080c05507b103fe005897481db07041a780ec81ef102c19e40dd828e046206dc351037e03b206bc351135903262628b16815302a40ba40c7838205d40be81ac8177007c00d8a02813b171c2eb809c817307c407940a380362802050c27b15f50276154834f038902560988ae8807b134455b403b80e2027401e803b012a2a4405780a0812b2cbc0588a90807700f404e8071007602540598ad0812b01c404e803d00760254050c4d11629025656880b5165d00ee01e809d00e22ccc038809d007600f405b8b2f078e2b9404a8b0703820c044d4826500360b1c57b409580e200ec01e809d016e2cbc1e388a7000a0b841a18af70376006c1328301135100ee038803b007a027458a408589a22fba040c40b184100ee01e809d00e22cc401e809d00e22ccc08580bb007a02740388ae5047e096c583808115ee00ec1268149166a27fc1048254810301c400d89fe807b02740408085007a0d0405780b3150900f604a80af010a027454c80af010a027401e89d900362a24057887f000a0b841578a8a812b020404e8b1d0102027458d8081013a025458b83db163e0014040809d113e00f44fd801b15e606841bd837f06de037430086090f4214dc008838b12c62c0c08980f2812b020404e889f010a0c3401e800508160d3c19d85cf18360de42ad81bb038e07044b189a7160604e40da81fd15e6006c4fd4085813a021405080b315b20284059809d010a2b5c042809d014202cc0408101014603241d683db15b627cc4488005012a006c1708ac8814702840598081013a021408083c7007a00141a785550b82171c2e18c0f0a6a0e5c29885db066e10042538acb03820e2c0ba818f159102860508081013a2c72050c081013a2c6c0428081013a028458b8101078e0014566889f03462c7c07b83308143020404e808502020d3c2aa85c30bb60f1c2e08535066e10042e38531072e0d3c01e8081013a2b342568b03038206f40ba818f15e5025e0ee8538810b025c05c803d013a028c04280110142031c00288b7161e25b4163844b037e048c4d640a18146006c04b809d15fd02160508097013a031c06b8aff078e025c05c810b017600f404e8b3b0816307c1a68351135a2c3c0018005058e095c13881bb031217c404282e505ba0b440a084430a01035e00d80a2818f028c04b80b9013a006c0638afe81ab095c08a40c7813a001445b82e08147025c04e8a068143025c05c80b7013a2d0204bc097017200f404e8a050142006c57e82af1619028604e800500362bf445982e0812f00f405c80b7021602841ed8097013a028c06380951622070400d82de812b0f6c05d8373078e000c0028095069606841a384130739025604e803d097a006c06a836f06fe0dec0ac82e70e660254044879d11ce19ac30386010c12085c2e287a10a6e07ec1918325060e0e2c16e83591136036c3fd40d583b62bc40e081e10eda087c3ce40c7814602e405083db013a001400d80c7160222ec17040c7807a028c00d80b9016e042c05083db01760dcc04b83c7097a031c20880d50e6603fc23c80d901ae029c044866a81ff05b43718293021a1f0206bc47901b20dbc0eb88e70c021e840d940c7813a001444a8343020606ec18089a4814700f405c80a107b6025c1e3809d000a211450484bd014627e40e083010916263c099894681470274422800505c20d0c08181bb0602263a050c0a3007a025c05080b9013a031c58481c1058e006c57c40c79156001400d82e115f1028e04b80a1013a280204bc0b9016e027459f809d0102001405c80b7115e025c0d180a3140600f425e801b15f606841b780c7161607040f085a70a59031e00281a106de00f4040809d01b2075c47386070c020f743d081b3058604b41304097817202dc04e8b3f007a02740408097016e031c0518a0300362bec0de81eb1615031e01e809d0102025c09785fd069e02dc00284bd0932070458580d706ea280a05cc081013a2c7408580bb0172001406380ff0cda0d2a07fc09d0102227c4fd837f06f60604008840f12c5037625e889f0a5a239c58181d703c603cc57940c7875a020404e8157012d00f6040809d06c200f404e8aec807b020404e803d018d032656980b3162d031e56380b315c100f604e8aeb018e02841e3809d15ce037406484bd01760274002889313ea2b7c01e83070b7e)) (q (ReplayFast.packedGroup 6 0x28d40f3c01f13f9079600c8a5283ab00ec0e8c42914a5021e0e08086839b0dd404341cb803e2c4a0e4c4150449071601d8a8f003227920dcc23f09c902961d9851b014a00c20dbc03b164e0064533409b862a001418c834b01360d1a045c39b011506d61a781c1183e304420185c10b8e303c1cb8531035e06b424d817502f20b04100829f0982097c2e440b9800a02e20c9c193037e07044d041b3935a007c4df41078556023c21a8106834f006c4fa41a38a06115428041a189a228ca0cfc45308260dec02f411f83a2095c08f419b84b2094c02e4199848a091c02e419788360d120c9c991038628ba067c3e5019d0646243827c810f07842bd808711cd01d60298075000d027e2a28c1b00ce0c1c09584e680ef0adc03b408b8056080c045809e831b170429a85e48303006c4a74113822613c208fc5a9029206240e9811e82ff095c317417d88be057a084c383021105ce00f894682e3255c0b7c4d112a105b61f2804481a70144069416b80a20272090c35d0386126a019c293047200cc11d40ab8252048415880aa82d30dd41a88338806709ac334866f08fa00ca024c0570139010e024804307560cba06bc34f01ad01d602985e9083e018414b8075024d059e19381930a81058602a842108b505561ea85e8808b01141e1415388360f020a5c22f07290516029862f004a05420a0c51b096904f617282ed03f504de1ea83cc826b04d40918bd3038e270209acb8b1362070c5ba4123838206fc4e8411f855a0b4402e411d838e0d4c054c4bd0151046e21082970a0504561f383188227135427f403d807a2af2084c37d00bd041e105813681fb06fc4df40fb837e10f2079c283023d00e618b8187000e00e4136848c81e306640cd805c81df08ec11b8251055a0172012c0250281039601281348173009405c40e3804a07f2070c02501c10366012818081a7009409140cf804a044a04ec02502a9026e01280ce812700940b94083804a11e203fc02501b101f601280f2806700940194079804a0512036c0250279017e012811c80bb00940844045804a0c642298529077e09740a9403f80121582014c025086e0f5c1f28529022a0c62012c029004a067c23f847706da014402e8196805311fc23b8363004b009408d80250032017c081884900da00a402d805f020600940b8816b02c205b417c82e902de01e400080051016011443684d110b601f404180e500fe210c0fa812d0c8a19dc35386dd0d8203f407d814b06ae0d6c101803e810711ec177847702de0f5c12480e280ff00940b5816d02de0394421812d0cee1a9c07882570d9901f60b6816f078a026c0728842808b11c40b8847f02de034c20d842b068a05fc138838d062201140c6407980be0bac436805f068e009403682f905d2134403c838110b607ec00f809280f301e4012406d80be11c423f809100ae0dac20d807f10da134442d81a70bee0e3443181f1038900a603e805f00a2073401482f902e205b40d1808280530144036809d02d200a204ec47b08fe0ccc0be405f804a0064433805f10ee009400c8013102e05bc0b880010086062c00f8851109a00844318867013a041c24e8167009e20ba02fc0250032004c40b884d05de0be40b781cd105e0d440ea8877038e1a14077805e820f071c083809c82cf05c40b681cb1075017e0b8816b02da1bec34e805f0c95046e00c885e81271284428407f8032009203ec191105d01e60108862804b01e4455802511460d3c45b407980f220cc01288a306ba22da012c07d004a22ac23f8477108a01fc45d8093003a046c453800107020db41a34093912601fc45d884500fa20cc01288ab037e226402b81a1037606fc44c81f1036901fe42280251156024c0eb81e11132015c03f81b50376046e00888931036046c451410f837e06b2049c07d106622dc0498597017e226401288ab00fe090c01d88a2812722dc422807d10660f740498893011a071c0324093916e0be403e883305ea0bbc17485d911ce12f430085950932071c449407f908a0094455807d10660bd417780111036002c449887f00fe227c125823f01260794448409382da11fc23b812d06da1b1203fc0111036002c43f88a31126024c448810f00fe0f1c457407f804a22ac008881b1126228c005887f0126224408783c500fa0bbc17c807f04ee0754337410f80fa20cc11988b680ff000c008881b001621fc03e88330126224409688930782100408b85670a8a019c0e388b680fb0094455807980a2228c02e81b280db05c40b6807c80bb002403c81cc804b05c40b68335004a059c036805d010501b603f8335004a059c44c817102d611fc23b884506ca01b203fc833004a22640e188b6804b0cd417a816b02da0bbc23f847700fe10040128293052e227c448840b115e01ac43f889304960d8c11f86c5021e1c2203fc33b0b9e22dc19a82f502e205b4177847f08ee0be417485d91126228c1b183790376071c041883280fb01fc03cc07900f9069e1a1817d08f60bbc23f82f903aa0ccc0e68079033f217c00c88a282fb0bbc17c817d034e0d0c12b8187033e07520d3c31707ca069c0f383e5003206e20d3c89f0032216a0cfc2f505f20a9c0d3417d82e205bc0cf804b02fa06dc40d417d82e205bc0cf804b02fa07220f3c4d1115d079614b84210049078e149823a8053) (q (ReplayFast.packedGroup 6 0x4da04bc3a3070d016605d8059000e006c04b80a3009e04c4012811a8147079c051814d0b9e175c3d08537003e031c4fc40a3803e281a04bc01f1401016604b80590036007c4c74059819e028c05d800700b2006c06dc01f03e90166205810b003600540a482770526036c02c8069129d028e00380a2819f001c00d80cf13d6267c53b813f04662a0209fc13f1502305c2e88118827f1014204835110d621bc1e48a81182e071c1c883dd0a8a15fc2fe85cf02f212640ab84fb048204fa067c01f0036001c067899d131a0f1c04089a0819f05bc2058351019e27620b7c00713d20f1c1198a7a819f0f1c60f4007800e0242049c01f13e9003600c8ae8800f001c00681030842040405d80b5012500360068007004607bc00d80cf142905860028048823700540b7407b8206058403d8060800701540598002800f134400340ad815a01a2003c0070202108402a8181039602cc08d4181807604042108055023604a600d801f13f5046e14a811b08ba141208dc62f052a0b6409440078302082a001c003000d03c6306806101e2046a09acb8b026a0c020c7c01f15c906060068091803e069a006c023001900ce1ea8152801b02440c98091001a089c01d803303010246048822b02f7112c069409182f608ac0b6800d046e02441138181802a006c0b740c189a2265a048c227045600340bd816d046e024404bc01f003627f2048c05702da00ec034844b01220d3400d80c1012e27c2060c3c709a2265c1198a5c812f26344f689ef031e02a2006c1810456025c069816d044e05ec0ed844b018200340c9c01b002a254a006c16d0036003400a895c801b014400d803b01a6077400a800707fa2564006818f128a0f1c3a54181812e0604004803b0489025e11d822b02da007c00d81931412025c50242458036291211dc22b048a063c00d8a4502da2654527835d0475091600d8a4c830300540c0423b932a29440548a4e846f015c14e423586fe106413140a9838e02a2115c01b0595089e113822b017508be00f8a02845b071c23a4203837e080c0bc422b883600140138005009205ac115801b148d08ae00d8a71133606fc04b4227844e05b4067801b1505089e113801b14dd089e112801b14e9089620d800502a6087e26f8224822306fc2664045808a04420dbc03b01c90116022803b036e039426884bf1599063614280ee808b011450c801915a904160c68104808b0114088cacf0032284a022c045088a044456841e3809e04c2012c02503c5085608282130b8d06de10581b71591084e0e085310a6e0aec0bc4097831e025a105c01f003627ca101cc2d185108061a88416804b0a4c0128238833b2d840ce803b04060394100420396a2007c569420189a22d7a0cecad3033a00845b1419d96c22d9c022c3e500760112084c05f021206720fec4d114dd07d626889fa83df006c50c41eb8032291a0eac12d16c9073654084bd14fd07160358aba835706ac4ea81bf172106ae0e181ab136502461b5819f012104362eb810c836f006415c41b39496006458540bf86ba02fa0cac35d032906ae0e381c1138506560ca830283330064532416d87020edc18a40bf8c4602fa0acc1bf0a6214dc28b4157869e126a0a4c2490471050e2cb859107ba17143d08065060600d40ba413f87261302074c0050859018e00580ea80970cac18a83a50096011c074800b00c501de03b89d1004226b209ec00502d901de002807702da275203bc4d1138e03540d940038006000414a85090206108403b81268273015405a809c8267107c01340fb8b06165c07d411d86a212bc2a140098012050a089c1ab027d04362e385ba81eb0b4409e829881e30af42a740ef81e20612074c00504de09cc11b40e1838603a206ac2570292001407781d3046d00de01b8474818b006458a40b7802627ea04dc0b7003e026a05bc0b713ee00544a340b78036006405b40a3803e028a05cc2ff02b2117c18c40b78022258204dc0190026253203cc4d1179d001600280d5075a031401d80190219001601d80c5000a01e400c8b0480f3031401d809b01aa02dc0ea80c50162071401d823f04b600645944005826606a400280c5007602e403c40d5818a006c06a803b023a031205ccb2b01722c1206ac13301a9037613c80dc81ab0354002803b09a207541388b2a81ab00ec0998b2480f3006c57a400581c20014062803b00320044592896507ca03d4225852900f100160db80c50076001404dc01915c50016099800500762ca2002c4d10226038401d800503aa04cc04d8b0500fa07a40f7819901a903461ba80f701a2239a04dc0c50076070404381cd06de026c591413380320312089c0c50076044c08ec01915e9044e00d80c481c3031401d807100322c8206cc4d117c9031601d807114c203640ea84d114ca02d405880c513fa0c5c29483190026254c196807981c201e422e81130779036601d807114c2289c06c8a63036e29a40998a3504ae055c1388189030e29ac0c5811d13320a945228139052607bc25b805c826700ec0f340d9807603640678a6481b300ec0f581f501b208f453482af01aa291206cc03b03d607d406c8a45055e29a206cc1eb03ea06dc01d8005079e29ac04d837b06fe036403e82e7026607a453484bd03321ebc1d783b10f621ecc1f1819e83eb13440ea41eb8076) (ReplayFast.packedGroup 6 0x112c071819f0432017a007c07f03d2090c02b8039001d009e01e802700fa04f40514027807a027c008813d00fa009a01ec033007a012405e403d806600f4020810b14c10106019803d010a010205ec03d01ed0216042823f017a25545388167069e29ca05ec0110032259a020c03d008102160838a6c8083279c008895e807b00f4020406187be29ba020c1e3133600644d4403d8082018404280d900f600f42688bf517e207545f9835d038e09842268474810b07c40c6866880c3010406c80bd008a183403082970376038c07985130a06068c20080f9030e062c0ba85830baa046404240bd810a02f411f80e7078e0ea45f940bd89a22af2020c05b00ea01240208113017a2aec11f812d01e22f8c02d81d306ce2f9c28e81c706a61aea078cbe300b60d9c5f383530d8902f6024811b022a08f405e80f1023b0064599411b93ce29b411f80f114e5045602080bd022a08fc00c8a90822b0d4403a805b02260124078805b15820d9c22340f1861e0432056c4d1015900ce01980f1021f13440d940f1806603c408780ef022a03bc00c801302e1045608a84d11405045600884d112d503be077803e821f043c07bc0f703f9043e00582430109042e008897e821300444c1410780222602078c07d006603c4268828a81ef0044268898281e3134459740e9827a01045e6813916b5010603a80448067010409e80bd00662f3205ec13d009229b4033c01916590106020813d00ce291c09e809780322c1a033c335027a019c28d81f1017a0504074809680cf01d4104805b066a04f40fb806713fe2cd4590837502d20d442e7854506ce2ccc39481c701120192033c13d01e2002c00c8a6114e60d440e3810d086214c40338179025608f40a340f1827a00640098954808304f40208b07029e26a2020c13d03d604f40208019133503961b8846881c309e40b740db84260432069c34f020903462ff8474819b05641a8846080530564014406d850e01b40cd8210815b2f240298bd6812b02b45bd4091812204f416780cd0122047c04a40918122042c0488b81036e0252048c09101a6036c04a815704ae03940bf8189007601140eb8b85144e03445c140db812a2dc40db8b7e81a7001c0ab80d5012903360c78b6e812b025409e82cf019328a400c8ae4812b03dc04a403981a607cc1f18005033600e2056c053171d02962688b8680f701ec078407d89a2014e19a8223007e014a03bc97700262bea029c053002204f40098a0280a704f44b5801912ad00fe04f805316f20054002809f00a601dc5e380a5033a00fc4e28b79027a2f7c5d28be117b206fc0ac83d106ba171c2ff83dd0936019c18383c7020d01de04f805316f201dc00a8ba480ef0294029807d0339014e04f812900a600ec04f80a5063a00ec0f2405380a60294022803f013e01dc5d088f511e628cc5b689b7037e04741a884170b06165c0bc810f035e097c0ec81df053607fa03bc03f03a201dc0568a25037a2972056c0cd026501de4d781bd138d014e052804500ee027c06d844b00a60ecc08482970191014e029807d1465014e02980ad007e01f45d089b715562eb41e3837508d1036e04f80bb94860064581409f8176027c268813d002a2e3a04fc4d1014a02ec0ce813d177a04f45f58b8f01c22f5c04f8bfd08960ecc08485110391027e09e803b007e29dc09e89d3037e00ec2bd85910f4205e411e823f1586002c06d809e81c304f45f5803b00f902ee070813d09a202ea070c4d100ed032620a803080ef029409e8045012a04f40508005007e01dc03ec05300fa038c079815f02fa045203bc13d00ee066406681b280ef04f44e589c3037a01da052c0e1014a0322070c4d1014a04f453b8019166d030625e80e0814b0294060811b09a2289400d8b6c823704f4085c0bb16e5030600a80c109a2046a060c015027a0282052c0a5018203de2688136818304f404a40a58216072c09e81a709a20304052818d0386006416681bd1485030601d84d10182006458f8b1b01ee173c58e8595069e06f423a81911605030601d84d114be296c52e834f025e06f425e85fd148612640f181c70181069e0e5810b027a069c052818d036606f40d541a7827a00ec0ee834f025e06f42fe81b303c6069c0f38019168608b44d541e7950608b44cf41dd827a06aa0e5c1cb09a207420e5c13d03330664592418d851a06320e1cb03037a2c720c6c1f1031906ae2598b40834f04f459f813d07ed064e0e181c716d503be02b806880bb01740f680ee8323078c0e389a68303006458e4173835206aa0a4c20f032102be057814882df14cc0e08165837e01da0abca21027f006456e4137944a04ce00c8ae0823728cc00c8af2816f02dc4a8801912c502de00880b6822313445164075816a01d206dc35d17f5033e11f83c7056502ce0df83511891009e268898a8047165c2c18110802b006c0138045002a02d4117801b004e011400a80b301b50056011801b004e011400a82cb003e04cc50140c7847a312200ac4d10252006c00f8027008a18bc284814513f20054504851b02950056284823d002a077410180c7134200fc4ad40c798620592013c005004d028e2688a7680b3006459740278046005400d81730036009c16580a300b1009e00d8059004e0b2a014c35103f1009e01383e5089600a41df40a387ca)))) (q (q (ReplayFast.packedGroup 6 0x4600884d112e5017600f8af480a70cd401f807d00a5011e01088f711f20f1c5b78145172e06d45dc4041803e2a2201bc065027a00c2009c03300822aa45b58b9b06a2016c1d684d1172615645ce801300722d2c5cf8037034901060198351078e307c20584d116962e4c5ce85090326031c02e4013973a01845ca8b99069e01045a5814d0816173c2e98c1b074e155455480af04922bc413b8013022e25c4183812b00c50106284851b029618ba01dc01f15fd008e10080228073086c0e080fc8067007c57c401d803a0002010c4d11745007e00c801f000328d40108a370066000451c4033806628ec03381a0800300040348992800300a451f816d14820d740e38a3d097a02a423a815b007601040c585fd129a000402b831b008e0f7401c8a3080d3014401d4067806628ec03389df015e15640138277141a28c4014840b01da28fa033c03314760f1c4278853005228fc04081b5141a0514518403b8076019c4ef80690135019e033894d002627da033c0290076019c004899280cf00cc51d83c709a228cc0018a0d046628fa031c3c500c500ce09e803280cb04f400a800d0065018601d8b9480bf2ee40e389b880bb00345b5405982f600fa024caf7002625d2019ca37004300844fb4031803a006457b4017802e00cc024803100a725cc0088a3280632eb45d0813d174e00ec01880ef136e2aac1e38bab038e0d7421184bd175101260198043884e2e8a019c033027a010c019804909a2013609e805317790126019800500f60124268813d17622f045578bbf00ee2d4c01882bf13750126019813d000a03bc2688076806701240198451176500ce0198161009900ce268803302c50126024840d177501260248af7003228da026c4d117690126212804901a6008457a404980422bf2021c4d11785005600a8028807b06fc29c4039813216ba018c009007d00a6014800d01262882014c00d003604fa013c293015d003606a800d059e005e01e8039002e00a4013841f006201b41798042804f00e4014851b009208940268027001a01140028449058a01e402f404d804e08c4006404983e20bc2014c039004e005c0068049016a013409c80750bd20f14118844900b200a406d89a080b3294407289948093009c006823100920164224805d05b6017c1a7821480bf0084503405d949a29440698a4e80b300340248017004e08c403881e30892008450480d7020a2812024c00d002e009c01c803300e20024038842b08360b1413a82a502ca14ea021c28f00b900e6013800d00720fa2020c1c7032900f601383e9001900e6006802709a20b8a00bc027001a008400b8946806701c40244027803a0032007c1c706ba0192006c00f001a04da007c00d00720034007803314ba07040138a53037a295c0b68a5f14b612f424589510012265c0ac835d01a100ce006800f007a0cd4019403d830200f401f801112f900f60b68005016e002401e80191626269c1ae805f163500f600c8b1e805b0d7402f400d801a032401e800d001e01042688a6f005a02c405a89e7008a08fc12d8a72805b13445378a6d008601142f48155078a279c530823f0166266c0268955005a160c1d08a72808729cc03c8a6080830014030800d001e13440338041008601ac026805880d7042420f821f0bd1010e0228059008601e408e4043808a2f9c1af85970b222c8420e87a101ba0e8420081c48083019c2688061001a003c0358041009a010a020c00f001a13440338045008200645984041808201cc5f48bf700f30d7c29b810c80e70dd400c8087166501ae0088989130a0dd4043898680cf00f4006806680bb0a1c02e4061807a003400784d100c2273c4e689c901b62742030c00f001a00f40df806701f60f7400c8b2106a20334046806480bf0784060404397e201065fa8bf300c2021a01ec00d001e00f451480050082266c0b581fc80831344537841b0272054c0358a15078a06e44f3403d800a003c006803d008205ac0524041835226c45be84d1170e106c09c815300d62d241e28135154d00f6006800f09a200f40b58009021100f60d4812300b2106c09c842b04ea14ea006c005027a003401e84d100a629da01ec00d027a003c0b684d1145a2a0c53281cd150229fc0e0848b12ae00244cf815906ba0b52006c13d001e003404f84d100a600f2006c13d09a20034268816d027a010c004805f17da2ffc4eb81bf180201041e8835d16d205642e2830301c217fc27c405f827a1344021800902da06a40b981cf008215ec29d85910f4205e40ba818b030a03d416b81fb042e08a432a808901721be202ac1bf028615ea021c13d0032081a020c009189e1084080810300aa0104005837f05a602aa020c4210206015406f8126807b00444c540278076294a007c00f004e00e60628a54804f003c05d8027006700fc05b4027807202da007c005001e032409e8111027a009c048816d00322bba013c4d10129003e00780270066025c5234033827a02b2013c00f0066009c5e58ab3047e0cd45e8803d12f200244e08079013a054c21580e900020f141fa80cb073216042e18177060e0c140c5834d0636010c0cb804700e6029c0c1403d847e059c15980cf069a0f140d88bce804f04f4087400f807a009c019808300fe003c22580e3033e0a1428985028073020c1bd807f046a) (ReplayFast.packedGroup 4 0x945558973001600c200dc57f02f205d412f835d0b820c0c24c802f0291004e00b800f173205b4009401980262e62003c00f007200dc184801b06ba07842bd802d00aa00f410e80bf0b2e1644106839b0b8a1e84183817907da097c03783288003001c006800f0072073c0b684d10002076c00c84bd03c200fc3b7833f0ecd00660038019160100fe193831b000e003c01c816d097a0784043802d0ede0dbc4db894305ce0bf4110804b062500de003801f801e007c578402b80a2010c006809a804f0f1c0204021847a09dc012401d802a2eb200dc00d0001005e09e8011801a006c164400f801a0074007801700660084008804500ba01041e380810075003e013800e804725cc0ad8ba880230514007c017001e000401f8011004300dc050400f80ba003c5568037176a005c0198bb9078e02040238b4e801f005c0198baf001e0d3c5dc400f802e00cc0108b4f006e2ebc00789b9009e010c024400f976a06942e78c1b0816057423983c516de016c3d085451772017c130800f02f204ac015823d01fe00c2010c021006e2ed426881511745008601b8bb50492008200bc161002d00160028022808700140984031800a03aa012c0050471005e00b800d0141005e006800500ae009401484d1002e05b40214009800a002200dc01b0061)) (q (ReplayFast.packedGroup 3 0xd3c0138c488017004400481c1000a13444db8059005600cc1a780228013005c00289bb00122e9c0088059009a05b44bb8bc3070a2efa004c017000a26ec0058033001201da005c1c1000e04bc00840078b06165c0bc8021035d001602d800b0022001c019800f000a014a007c017001e0062005c00f0016004c092400b86ba003c0c9800b0722303c1cb85af04c206b409d81210932075c25d801b0c2e023c31482050115006e13b823d045200940a0801c8017003c0c9800b0035004e0078013173d002e2ff85370bfa0f741ae85c1060e0f1400781930afe05e411e830302ea16bc09d821304c200d413b812b0186) (q (ReplayFast.packedGroup 1 0x34014803b00ba007c0e080090016000c0008033008a05342ea8006800300240028011005600044de400380161564005800903821424001823d0066) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19174 : (runProg 6 (evenMask 217) (s19174,get4 s19174 0) p19174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h71 h75 h114 h115 h118 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s19174 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5865,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1206 32),(R (R Z7060 u71 71) u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2295,(R Z7823 u118 118),Z2295,Z2295⟩,Z3818⟩,⟨⟨Z296,Z6174,Z296,Z296⟩,⟨(R u125 Z1499 125),(R (R Z7153 u71 71) u118 118),(R u125 Z1499 125),(R u125 Z1499 125)⟩,(R u112 Z2487 112),Z4933⟩,⟨⟨Z590,Z6460,Z590,Z590⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7328 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u125 (R (R Z3153 u117 117) u121 121) 125),Z5225⟩,⟨⟨Z967,Z6848,Z967,Z967⟩,⟨Z2015,(R (R Z7524 u82 82) u98 98),Z2015,Z2015⟩,Z3493,Z5484⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5978,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1245 96),(R (R Z7082 u71 71) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u125 Z2341 125),Z3873⟩,⟨⟨Z379,(R Z6252 u75 75),Z379,Z379⟩,⟨(R u32 Z1530 32),Z7193,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2796,Z5061⟩,⟨⟨Z666,(R (R Z6552 u98 98) u118 118),Z666,Z666⟩,⟨Z1828,(R (R Z7353 u75 75) u98 98),Z1828,Z1828⟩,(R u48 (R u32 Z3280 32) 48),Z5266⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z6896 u71 71) u118 118),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u112 Z2061 112),(R Z7578 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3555,Z5582⟩⟩,⟨⟨⟨Z187,(R Z6084 u118 118),Z187,Z187⟩,⟨Z1324,(R Z7103 u71 71),Z1324,Z1324⟩,(R u112 Z2389 112),Z4758⟩,⟨⟨Z475,Z6300,Z475,Z475⟩,⟨(R u32 Z1574 32),(R Z7260 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2864,Z5108⟩,⟨⟨Z720,(R Z6676 u118 118),Z720,Z720⟩,⟨Z1901,(R (R Z7378 u75 75) u118 118),Z1901,Z1901⟩,Z3339,Z5309⟩,⟨⟨Z1102,Z6973,Z1102,Z1102⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7613 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3635,Z5734⟩⟩,⟨⟨⟨Z263,(R (R Z6132 u71 71) u98 98),Z263,Z263⟩,⟨(R u32 Z1425 32),(R (R Z7128 u71 71) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2437 112),Z4828⟩,⟨⟨Z503,(R Z6356 u82 82),Z503,Z503⟩,⟨(R u32 Z1628 32),(R (R Z7309 u75 75) u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u122 (R u114 Z2990 114) 122),Z5173⟩,⟨⟨Z777,(R Z6766 u75 75),Z777,Z777⟩,⟨Z1959,(R Z7445 u98 98),Z1959,Z1959⟩,Z3434,Z5414⟩,⟨⟨Z1164,(R Z7041 u71 71),Z1164,Z1164⟩,⟨(R u123 Z2218 123),(R Z7707 u118 118),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3733,Z5792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5872,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1215 32),(R (R Z7064 u71 71) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2310,Z3825⟩,⟨⟨(R u3 Z305 3),(R Z6212 u116 116),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1503,(R Z7175 u75 75),Z1503,Z1503⟩,Z2648,Z4981⟩,⟨⟨Z617,Z6480,Z617,Z617⟩,⟨Z1765,(R Z7335 u75 75),Z1765,Z1765⟩,(R (R Z3179 u58 58) u61 61),Z5238⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6852,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z2026 u71 71),(R (R Z7533 u82 82) u116 116),(R Z2026 u71 71),(R Z2026 u71 71)⟩,Z3505,Z5502⟩⟩,⟨⟨⟨(R u3 Z147 3),(R Z6006 u116 116),(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u57 Z1261 57),(R (R Z7086 u71 71) u82 82),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u48 Z2352 48),Z3877⟩,⟨⟨(R Z404 u71 71),(R Z6260 u75 75),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1534 32),Z7215,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2809 u51 51) u53 53),Z5067⟩,⟨⟨Z670,(R Z6580 u116 116),Z670,Z670⟩,⟨Z1843,(R (R (R Z7357 u75 75) u98 98) u118 118),Z1843,Z1843⟩,(R u112 (R u96 Z3306 96) 112),Z5277⟩,⟨⟨Z1042,(R Z6923 u75 75),Z1042,Z1042⟩,⟨(R u112 Z2073 112),(R Z7582 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3566,Z5621⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6110 u71 71),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u122 Z1343 122),(R Z7110 u71 71),(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u48 Z2405 48),Z4767⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6310 u98 98),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7294 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2887 u116 116) u118 118),Z5127⟩,⟨⟨Z736,(R Z6733 u71 71),Z736,Z736⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7402 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3378,Z5326⟩,⟨⟨Z1124,(R Z6992 u98 98),Z1124,Z1124⟩,⟨Z2151,Z7636,Z2151,Z2151⟩,Z3642,Z5746⟩⟩,⟨⟨⟨Z282,(R Z6140 u71 71),Z282,Z282⟩,⟨(R u32 Z1432 32),(R (R (R Z7132 u71 71) u98 98) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2467 48),Z4875⟩,⟨⟨Z509,(R Z6368 u82 82),Z509,Z509⟩,⟨(R u96 Z1646 96),(R (R Z7313 u75 75) u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u123 Z3031 123),Z5184⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6771 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1974 u118 118),Z7470,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3445,Z5422⟩,⟨⟨Z1175,(R Z7045 u71 71),Z1175,Z1175⟩,⟨(R Z2237 u75 75),(R Z7737 u98 98),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3759,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z5930 u116 116),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1221 32),(R Z7071 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u125 Z2327 125),Z3854⟩,⟨⟨Z309,(R Z6234 u75 75),Z309,Z309⟩,⟨Z1509,(R Z7179 u75 75),Z1509,Z1509⟩,Z2750,Z5014⟩,⟨⟨Z628,(R Z6516 u118 118),Z628,Z628⟩,⟨Z1796,(R Z7339 u75 75),Z1796,Z1796⟩,(R u125 (R u122 Z3190 122) 125),Z5248⟩,⟨⟨Z1004,(R (R Z6887 u71 71) u82 82),Z1004,Z1004⟩,⟨(R u48 Z2035 48),(R (R Z7547 u82 82) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3517,Z5537⟩⟩,⟨⟨⟨Z158,(R Z6032 u71 71),Z158,Z158⟩,⟨Z1283,(R Z7095 u71 71),Z1283,Z1283⟩,(R u48 Z2362 48),Z3881⟩,⟨⟨(R u65 Z441 65),(R Z6268 u75 75),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1548 96),Z7227,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2833,Z5071⟩,⟨⟨Z678,(R Z6608 u116 116),Z678,Z678⟩,⟨(R Z1866 u98 98),(R (R Z7364 u75 75) u116 116),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3320,Z5293⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6950 u82 82),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u57 Z2089 57),(R Z7590 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3615,Z5639⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6118 u71 71),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u123 Z1390 123),(R Z7114 u71 71),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2428 112),Z4779⟩,⟨⟨Z489,Z6320,Z489,Z489⟩,⟨(R u96 Z1600 96),(R Z7298 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u57 (R u49 Z2913 49) 57),Z5143⟩,⟨⟨Z740,(R Z6737 u71 71),Z740,Z740⟩,⟨Z1931,Z7415,Z1931,Z1931⟩,Z3395,Z5339⟩,⟨⟨(R Z1145 u118 118),(R Z7004 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u122 Z2165 122),(R Z7654 u116 116),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3665,Z5759⟩⟩,⟨⟨⟨Z288,(R Z6144 u71 71),Z288,Z288⟩,⟨(R u96 Z1450 96),(R (R Z7139 u71 71) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2476 112),Z4904⟩,⟨⟨Z518,(R Z6388 u82 82),Z518,Z518⟩,⟨(R u96 Z1651 96),(R Z7320 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5191⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6806,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,(R Z7493 u82 82),Z1989,Z1989⟩,Z3452,Z5429⟩,⟨⟨Z1187,(R Z7049 u71 71),Z1187,Z1187⟩,⟨(R u48 Z2255 48),(R Z7776 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3764,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5962,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1236 96),(R Z7075 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u125 Z2335 125),Z3863⟩,⟨⟨Z353,(R Z6246 u75 75),Z353,Z353⟩,⟨Z1513,(R (R Z7183 u75 75) u118 118),Z1513,Z1513⟩,(R (R Z2757 u50 50) u53 53),Z5053⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6540 u98 98),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7346 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z3236 u59 59),Z5262⟩,⟨⟨Z1021,(R (R Z6891 u71 71) u98 98),Z1021,Z1021⟩,⟨(R u48 Z2047 48),Z7571,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3525,Z5555⟩⟩,⟨⟨⟨Z183,Z6050,Z183,Z183⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z7099 u71 71),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u112 Z2376 112),Z4741⟩,⟨⟨(R Z455 u75 75),(R (R Z6276 u75 75) u118 118),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u96 Z1558 96),Z7240,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2839 u115 115) u117 117),Z5087⟩,⟨⟨Z695,(R Z6636 u118 118),Z695,Z695⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7371 u75 75) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3331,Z5304⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6962,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2113,(R Z7600 u118 118),Z2113,Z2113⟩,Z3619,Z5652⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z6124 u71 71),(R Z244 u71 71),(R Z244 u71 71)⟩,⟨(R u123 Z1404 123),(R Z7121 u71 71),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u112 Z2432 112),Z4806⟩,⟨⟨Z497,(R Z6330 u118 118),Z497,Z497⟩,⟨(R u96 Z1604 96),(R (R Z7302 u75 75) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u122 (R u114 Z2986 114) 122),Z5147⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R (R Z6742 u71 71) u116 116),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1941,Z7423,Z1941,Z1941⟩,Z3418,Z5386⟩,⟨⟨Z1151,(R (R Z7037 u71 71) u75 75),Z1151,Z1151⟩,⟨Z2189,(R Z7689 u98 98),Z2189,Z2189⟩,Z3697,Z5773⟩⟩,⟨⟨⟨Z292,(R (R Z6152 u71 71) u118 118),Z292,Z292⟩,⟨Z1483,(R (R Z7146 u71 71) u116 116),Z1483,Z1483⟩,(R u112 Z2482 112),Z4916⟩,⟨⟨(R u3 Z530 3),Z6415,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1655 96),(R Z7324 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3075 u58 58) u59 59),Z5211⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6820,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1996,(R Z7514 u82 82),Z1996,Z1996⟩,Z3460,Z5472⟩,⟨⟨(R Z1197 u71 71),(R (R Z7056 u71 71) u75 75),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u112 Z2274 112),(R Z7797 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3811,Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1209 32),(R (R Z7061 u71 71) u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2300,Z3820⟩,⟨⟨Z297,Z6176,Z297,Z297⟩,⟨Z1500,(R Z7154 u71 71),Z1500,Z1500⟩,Z2645,Z4942⟩,⟨⟨Z591,Z6464,Z591,Z591⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7332 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u125 (R (R Z3156 u117 117) u121 121) 125),Z5230⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6849,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2020,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2020,Z2020⟩,Z3495,Z5486⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z5990 u98 98),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1254,(R (R Z7083 u71 71) u82 82),Z1254,Z1254⟩,Z2343,Z3874⟩,⟨⟨Z391,(R (R Z6254 u75 75) u98 98),Z391,Z391⟩,⟨(R u32 Z1531 32),Z7194,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2797,Z5062⟩,⟨⟨Z667,(R Z6556 u98 98),Z667,Z667⟩,⟨Z1830,(R (R Z7354 u75 75) u98 98),Z1830,Z1830⟩,(R u48 (R u32 Z3283 32) 48),Z5267⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z6918 u75 75) u82 82),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u112 Z2064 112),Z7579,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3559,Z5583⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6102 u71 71),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1330 u58 58),(R Z7107 u71 71),(R Z1330 u58 58),(R Z1330 u58 58)⟩,(R u112 Z2390 112),Z4759⟩,⟨⟨Z478,Z6302,Z478,Z478⟩,⟨(R u32 Z1575 32),Z7265,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2865,Z5114⟩,⟨⟨Z721,Z6718,Z721,Z721⟩,⟨Z1906,(R Z7379 u75 75),Z1906,Z1906⟩,Z3341,Z5312⟩,⟨⟨Z1105,Z6975,Z1105,Z1105⟩,⟨(R (R Z2135 u97 97) u121 121),Z7614,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3637,Z5743⟩⟩,⟨⟨⟨Z267,(R Z6134 u71 71),Z267,Z267⟩,⟨(R u32 Z1426 32),(R (R Z7129 u71 71) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2458 48),Z4834⟩,⟨⟨Z506,(R Z6360 u82 82),Z506,Z506⟩,⟨(R u32 Z1642 32),(R (R (R Z7310 u75 75) u82 82) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u122 Z2991 122),Z5174⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6768 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1971 u98 98) u118 118),Z7453,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,Z3437,Z5416⟩,⟨⟨Z1167,(R Z7042 u71 71),Z1167,Z1167⟩,⟨(R u123 Z2223 123),(R Z7733 u98 98),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3741,Z5794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5883 u71 71),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1216 32),(R (R Z7068 u71 71) u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2313,Z3827⟩,⟨⟨(R u3 Z306 3),(R Z6214 u118 118),(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u125 Z1505 125),(R Z7176 u75 75),(R u125 Z1505 125),(R u125 Z1505 125)⟩,(R (R Z2651 u50 50) u51 51),Z4992⟩,⟨⟨Z618,(R Z6496 u98 98),Z618,Z618⟩,⟨(R u3 Z1772 3),(R Z7336 u75 75),(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R (R Z3180 u58 58) u61 61),Z5242⟩,⟨⟨Z989,Z6856,Z989,Z989⟩,⟨(R Z2027 u71 71),(R (R Z7534 u82 82) u118 118),(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z3509,Z5505⟩⟩,⟨⟨⟨(R u3 Z148 3),(R Z6008 u116 116),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u57 Z1267 57),(R (R Z7087 u71 71) u82 82),(R u57 Z1267 57),(R u57 Z1267 57)⟩,(R u48 Z2359 48),Z3878⟩,⟨⟨Z405,(R Z6262 u75 75),Z405,Z405⟩,⟨(R u32 Z1535 32),Z7216,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2810 u51 51) u53 53),Z5068⟩,⟨⟨Z671,(R Z6584 u118 118),Z671,Z671⟩,⟨Z1851,(R (R Z7358 u75 75) u98 98),Z1851,Z1851⟩,(R u112 (R u96 Z3309 96) 112),Z5284⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6925 u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2074 112),(R Z7583 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3589,Z5624⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6112 u71 71),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1354 u82 82),(R Z7111 u71 71),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u48 Z2407 48),Z4769⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6314,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R Z7295 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2888 u116 116) u118 118),Z5128⟩,⟨⟨Z737,(R (R Z6734 u71 71) u82 82),Z737,Z737⟩,⟨(R (R Z1923 u97 97) u117 117),Z7411,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3380,Z5333⟩,⟨⟨Z1129,(R Z6994 u98 98),Z1129,Z1129⟩,⟨Z2154,(R Z7643 u98 98),Z2154,Z2154⟩,Z3644,Z5749⟩⟩,⟨⟨⟨Z283,(R Z6141 u71 71),Z283,Z283⟩,⟨(R u96 Z1440 96),(R (R Z7133 u71 71) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2471 48),Z4885⟩,⟨⟨Z510,(R Z6372 u82 82),Z510,Z510⟩,⟨(R u96 Z1647 96),(R (R (R Z7314 u75 75) u82 82) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u123 Z3032 123),Z5185⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6772 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z7489 u82 82),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3446,Z5423⟩,⟨⟨Z1178,(R Z7046 u71 71),Z1178,Z1178⟩,⟨(R u48 Z2249 48),(R Z7741 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3760,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z5934 u118 118),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1229 96),(R (R Z7072 u71 71) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u125 Z2329 125),Z3859⟩,⟨⟨Z310,(R (R Z6238 u75 75) u82 82),Z310,Z310⟩,⟨(R u125 Z1510 125),(R Z7180 u75 75),(R u125 Z1510 125),(R u125 Z1510 125)⟩,Z2754,Z5015⟩,⟨⟨Z634,Z6520,Z634,Z634⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7343 u75 75) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u125 (R u122 Z3191 122) 125),Z5253⟩,⟨⟨Z1005,(R Z6888 u71 71),Z1005,Z1005⟩,⟨(R u48 Z2038 48),Z7567,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3519,Z5543⟩⟩,⟨⟨⟨Z159,(R Z6038 u75 75),Z159,Z159⟩,⟨Z1292,(R Z7096 u71 71),Z1292,Z1292⟩,(R u48 Z2363 48),Z3885⟩,⟨⟨(R u65 Z449 65),(R (R Z6270 u75 75) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1549 96),Z7229,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2834 u115 115) u117 117),Z5072⟩,⟨⟨Z680,(R Z6612 u118 118),Z680,Z680⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7365 u75 75) u118 118),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3322,Z5294⟩,⟨⟨Z1070,(R Z6952 u82 82),Z1070,Z1070⟩,⟨(R u57 Z2095 57),Z7597,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3616,Z5643⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6119 u71 71),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u123 Z1395 123),(R (R Z7118 u71 71) u98 98),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2429 112),Z4800⟩,⟨⟨Z491,Z6324,Z491,Z491⟩,⟨(R u96 Z1601 96),(R Z7299 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u122 (R u114 Z2983 114) 122),Z5144⟩,⟨⟨Z741,(R (R Z6738 u71 71) u98 98),Z741,Z741⟩,⟨Z1934,Z7416,Z1934,Z1934⟩,Z3397,Z5351⟩,⟨⟨(R (R Z1146 u82 82) u118 118),Z7009,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨(R u122 Z2168 122),(R Z7655 u118 118),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3666,Z5760⟩⟩,⟨⟨⟨Z289,(R (R Z6146 u71 71) u116 116),Z289,Z289⟩,⟨(R u96 Z1451 96),(R (R Z7140 u71 71) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2478 112),Z4910⟩,⟨⟨Z519,Z6405,Z519,Z519⟩,⟨(R u96 Z1652 96),(R Z7321 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5192⟩,⟨⟨Z894,Z6807,Z894,Z894⟩,⟨Z1990,(R Z7494 u82 82),Z1990,Z1990⟩,Z3454,Z5430⟩,⟨⟨Z1189,(R (R Z7053 u71 71) u75 75),Z1189,Z1189⟩,⟨(R u48 Z2261 48),(R Z7777 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3793,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z5966 u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1238 96),(R (R Z7076 u71 71) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u125 Z2338 125),Z3864⟩,⟨⟨Z374,(R Z6247 u75 75),Z374,Z374⟩,⟨(R u32 Z1520 32),(R Z7184 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2759 u50 50) u53 53),Z5056⟩,⟨⟨Z651,(R Z6544 u98 98),Z651,Z651⟩,⟨Z1818,(R (R Z7347 u75 75) u116 116),Z1818,Z1818⟩,(R u125 (R u123 Z3248 123) 125),Z5263⟩,⟨⟨Z1023,(R Z6892 u71 71),Z1023,Z1023⟩,⟨(R u48 Z2048 48),(R Z7572 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3536,Z5558⟩⟩,⟨⟨⟨Z184,Z6054,Z184,Z184⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z7100 u71 71),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2378 112),Z4751⟩,⟨⟨Z459,(R Z6278 u75 75),Z459,Z459⟩,⟨(R u96 Z1559 96),(R Z7248 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2840,Z5093⟩,⟨⟨Z697,Z6640,Z697,Z697⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7372 u75 75) u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3333,Z5305⟩,⟨⟨Z1095,Z6964,Z1095,Z1095⟩,⟨Z2122,Z7601,Z2122,Z2122⟩,Z3620,Z5658⟩⟩,⟨⟨⟨Z247,(R Z6126 u71 71),Z247,Z247⟩,⟨(R Z1407 u75 75),(R (R Z7122 u71 71) u116 116),(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u112 Z2434 112),Z4808⟩,⟨⟨Z498,(R Z6332 u118 118),Z498,Z498⟩,⟨(R u96 Z1606 96),(R Z7303 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u122 (R u114 Z2987 114) 122),Z5156⟩,⟨⟨(R Z773 u75 75),(R (R Z6743 u71 71) u118 118),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1942,Z7425,Z1942,Z1942⟩,Z3420,Z5389⟩,⟨⟨Z1160,(R Z7038 u71 71),Z1160,Z1160⟩,⟨Z2191,(R Z7699 u116 116),Z2191,Z2191⟩,Z3703,Z5785⟩⟩,⟨⟨⟨Z293,(R Z6154 u71 71),Z293,Z293⟩,⟨(R Z1488 u61 61),(R (R Z7147 u71 71) u118 118),(R Z1488 u61 61),(R Z1488 u61 61)⟩,(R u112 Z2483 112),Z4926⟩,⟨⟨Z567,Z6416,Z567,Z567⟩,⟨(R u96 Z1656 96),(R Z7325 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z3077 u59 59),Z5213⟩,⟨⟨Z936,(R Z6824 u118 118),Z936,Z936⟩,⟨Z2004,(R Z7515 u82 82),Z2004,Z2004⟩,Z3488,Z5473⟩,⟨⟨(R Z1198 u71 71),(R (R Z7057 u71 71) u75 75),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u112 Z2275 112),(R Z7798 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3813,Z5849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5870,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),(R (R (R Z7062 u71 71) u75 75) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2304,Z3823⟩,⟨⟨Z298,Z6190,Z298,Z298⟩,⟨(R u125 Z1501 125),(R Z7173 u75 75),(R u125 Z1501 125),(R u125 Z1501 125)⟩,Z2646,Z4957⟩,⟨⟨(R Z614 u75 75),(R Z6472 u116 116),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7333 u75 75) u98 98),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125),Z5236⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6850 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2024,(R (R (R Z7526 u82 82) u98 98) u118 118),Z2024,Z2024⟩,Z3496,Z5487⟩⟩,⟨⟨⟨Z141,Z5994,Z141,Z141⟩,⟨Z1255,(R (R Z7084 u71 71) u82 82),Z1255,Z1255⟩,(R u48 Z2349 48),Z3875⟩,⟨⟨Z392,(R (R Z6256 u75 75) u98 98),Z392,Z392⟩,⟨(R u32 Z1532 32),(R Z7196 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2807,Z5063⟩,⟨⟨Z668,Z6572,Z668,Z668⟩,⟨Z1832,(R (R Z7355 u75 75) u98 98),Z1832,Z1832⟩,(R u48 (R u32 Z3284 32) 48),Z5270⟩,⟨⟨(R Z1040 u116 116),(R Z6919 u75 75),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2065 112),Z7580,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3560,Z5586⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z6106 u71 71) u75 75),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u122 Z1337 122),(R (R Z7108 u71 71) u98 98),(R u122 Z1337 122),(R u122 Z1337 122)⟩,(R u48 Z2402 48),Z4761⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6304,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),(R Z7266 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2866,Z5118⟩,⟨⟨Z723,(R Z6731 u71 71),Z723,Z723⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z7383 u75 75) u116 116) u118 118),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3372,Z5313⟩,⟨⟨Z1108,Z6984,Z1108,Z1108⟩,⟨Z2136,Z7634,Z2136,Z2136⟩,Z3639,Z5744⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6136 u71 71),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z7130 u71 71) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2461 48),Z4854⟩,⟨⟨Z507,(R (R Z6362 u82 82) u98 98),Z507,Z507⟩,⟨(R u96 Z1643 96),(R (R Z7311 u75 75) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u122 (R u114 Z2992 114) 122),Z5177⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6769 u75 75) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1972 u98 98),Z7454,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3439,Z5417⟩,⟨⟨Z1170,(R (R Z7043 u71 71) u98 98),Z1170,Z1170⟩,⟨(R u123 Z2229 123),(R Z7734 u98 98),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3756,Z5798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5887,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1218 32),(R Z7069 u71 71),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2319 u61 61),Z3830⟩,⟨⟨(R u3 Z307 3),(R Z6216 u118 118),(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u125 Z1507 125),(R Z7177 u75 75),(R u125 Z1507 125),(R u125 Z1507 125)⟩,Z2748,Z5002⟩,⟨⟨Z621,Z6504,Z621,Z621⟩,⟨(R u3 Z1783 3),(R (R Z7337 u75 75) u116 116),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R Z3181 u58 58) u61 61),Z5243⟩,⟨⟨Z992,(R Z6884 u71 71),Z992,Z992⟩,⟨(R Z2028 u71 71),(R Z7535 u82 82),(R Z2028 u71 71),(R Z2028 u71 71)⟩,Z3514,Z5507⟩⟩,⟨⟨⟨(R u3 Z150 3),(R Z6012 u118 118),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z7088 u71 71) u82 82),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2360 48),Z3879⟩,⟨⟨(R u65 Z437 65),(R Z6264 u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1546 96),Z7218,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2821,Z5069⟩,⟨⟨Z676,Z6588,Z676,Z676⟩,⟨Z1853,(R Z7362 u75 75),Z1853,Z1853⟩,(R u112 (R u96 Z3310 96) 112),Z5287⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6927 u75 75) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2083,Z7584,Z2083,Z2083⟩,Z3613,Z5628⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6114 u71 71) u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R (R Z7112 u71 71) u116 116),Z1360,Z1360⟩,(R u48 Z2409 48),Z4773⟩,⟨⟨Z486,Z6316,Z486,Z486⟩,⟨(R u32 Z1582 32),(R Z7296 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2890 u118 118),Z5131⟩,⟨⟨Z738,(R Z6735 u71 71),Z738,Z738⟩,⟨Z1924,Z7412,Z1924,Z1924⟩,Z3393,Z5336⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z7001,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨(R Z2159 u58 58),Z7652,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3658,Z5752⟩⟩,⟨⟨⟨Z285,(R Z6142 u71 71),Z285,Z285⟩,⟨(R u96 Z1444 96),(R Z7137 u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2474 112),Z4900⟩,⟨⟨Z511,(R (R Z6380 u82 82) u116 116),Z511,Z511⟩,⟨(R u96 Z1649 96),(R (R (R Z7315 u75 75) u82 82) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u123 Z3035 123),Z5186⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6774 u75 75) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z7490 u82 82),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3447,Z5424⟩,⟨⟨Z1181,(R (R Z7047 u71 71) u116 116),Z1181,Z1181⟩,⟨(R u48 Z2253 48),(R Z7750 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3762,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5954,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1232 96),(R Z7073 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u125 Z2331 125),Z3860⟩,⟨⟨(R u3 Z317 3),(R Z6242 u75 75),(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u125 Z1511 125),(R Z7181 u75 75),(R u125 Z1511 125),(R u125 Z1511 125)⟩,(R (R Z2755 u50 50) u53 53),Z5016⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6534 u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7344 u75 75),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3211,Z5259⟩,⟨⟨Z1010,(R Z6889 u71 71),Z1010,Z1010⟩,⟨(R u48 Z2039 48),(R Z7568 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3521,Z5547⟩⟩,⟨⟨⟨Z160,Z6042,Z160,Z160⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z7097 u71 71) u98 98),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2364 48),Z3886⟩,⟨⟨(R u65 Z450 65),(R (R Z6272 u75 75) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1556 96),(R Z7232 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2835 u115 115) u117 117),Z5078⟩,⟨⟨Z693,Z6616,Z693,Z693⟩,⟨Z1871,(R Z7366 u75 75),Z1871,Z1871⟩,Z3326,Z5298⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6959,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7598,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3617,Z5648⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6120 u71 71),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1397,(R Z7119 u71 71),Z1397,Z1397⟩,(R u112 Z2430 112),Z4802⟩,⟨⟨Z492,(R Z6326 u116 116),Z492,Z492⟩,⟨(R u96 Z1602 96),(R Z7300 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u122 Z2984 122),Z5145⟩,⟨⟨Z748,(R Z6739 u71 71),Z748,Z748⟩,⟨Z1936,(R Z7418 u118 118),Z1936,Z1936⟩,Z3399,Z5368⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7017 u118 118),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u122 Z2172 122),Z7656,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3668,Z5764⟩⟩,⟨⟨⟨Z290,(R (R Z6148 u71 71) u116 116),Z290,Z290⟩,⟨(R u96 Z1457 96),(R Z7141 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2479 112),Z4911⟩,⟨⟨(R u3 Z520 3),Z6407,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1653 96),(R (R Z7322 u75 75) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5198⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6809,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1993,(R Z7503 u82 82),Z1993,Z1993⟩,Z3456,Z5464⟩,⟨⟨(R Z1195 u71 71),(R (R (R Z7054 u71 71) u75 75) u82 82),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u112 Z2269 112),Z7778,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3794,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5970,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1241 96),(R (R Z7077 u71 71) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2339,Z3866⟩,⟨⟨Z377,(R Z6248 u75 75),Z377,Z377⟩,⟨(R u32 Z1522 32),Z7189,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2787,Z5058⟩,⟨⟨Z663,(R (R Z6546 u98 98) u116 116),Z663,Z663⟩,⟨Z1821,(R (R Z7348 u75 75) u118 118),Z1821,Z1821⟩,Z3264,Z5264⟩,⟨⟨(R Z1036 u82 82),(R Z6893 u71 71),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u48 Z2050 48),(R Z7573 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3540,Z5568⟩⟩,⟨⟨⟨Z185,Z6056,Z185,Z185⟩,⟨Z1307,(R (R Z7101 u71 71) u116 116),Z1307,Z1307⟩,(R u112 Z2385 112),Z4753⟩,⟨⟨Z471,(R Z6294 u82 82),Z471,Z471⟩,⟨(R u96 Z1560 96),Z7258,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2841,Z5101⟩,⟨⟨Z702,(R (R Z6656 u116 116) u118 118),Z702,Z702⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7373 u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3335,Z5306⟩,⟨⟨Z1099,(R Z6965 u116 116),Z1099,Z1099⟩,⟨(R (R Z2130 u97 97) u121 121),Z7605,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3632,Z5707⟩⟩,⟨⟨⟨Z261,(R Z6128 u71 71),Z261,Z261⟩,⟨(R u32 Z1419 32),(R (R Z7123 u71 71) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2435 112),Z4812⟩,⟨⟨Z500,Z6334,Z500,Z500⟩,⟨(R u96 Z1607 96),(R (R Z7307 u75 75) u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u122 Z2988 122),Z5158⟩,⟨⟨(R Z774 u71 71),(R Z6744 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1943,Z7435,Z1943,Z1943⟩,Z3432,Z5393⟩,⟨⟨Z1161,(R (R Z7039 u71 71) u82 82),Z1161,Z1161⟩,⟨Z2200,Z7701,Z2200,Z2200⟩,Z3708,Z5787⟩⟩,⟨⟨⟨Z294,(R Z6155 u71 71),Z294,Z294⟩,⟨(R Z1489 u61 61),(R Z7148 u71 71),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u112 Z2484 112),Z4927⟩,⟨⟨Z569,(R Z6432 u118 118),Z569,Z569⟩,⟨(R u96 Z1657 96),(R (R Z7326 u75 75) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z3078 u58 58),Z5217⟩,⟨⟨(R u3 Z942 3),Z6831,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2009,(R (R Z7522 u82 82) u98 98),Z2009,Z2009⟩,Z3489,Z5477⟩,⟨⟨(R Z1199 u71 71),(R (R (R Z7058 u71 71) u75 75) u98 98),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u112 Z2279 112),Z7799,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3816,Z5852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5871,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1212 32),(R (R (R Z7063 u71 71) u75 75) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2308,Z3824⟩,⟨⟨Z299,Z6198,Z299,Z299⟩,⟨(R u125 Z1502 125),(R (R Z7174 u75 75) u82 82),(R u125 Z1502 125),(R u125 Z1502 125)⟩,Z2647,Z4969⟩,⟨⟨(R Z616 u75 75),(R Z6476 u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7334 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3158,Z5237⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6851 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z2025 u71 71),(R Z7532 u82 82),(R Z2025 u71 71),(R Z2025 u71 71)⟩,Z3500,Z5493⟩⟩,⟨⟨⟨(R u3 Z146 3),Z6000,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u57 Z1258 57),(R (R (R Z7085 u71 71) u82 82) u98 98),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u48 Z2351 48),Z3876⟩,⟨⟨(R Z403 u71 71),(R Z6258 u75 75),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1533 32),(R Z7206 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2808 u51 51) u53 53),Z5066⟩,⟨⟨Z669,(R Z6578 u116 116),Z669,Z669⟩,⟨Z1834,(R (R (R Z7356 u75 75) u98 98) u116 116),Z1834,Z1834⟩,(R u112 (R u96 Z3300 96) 112),Z5275⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6921 u75 75),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u112 Z2067 112),Z7581,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3561,Z5603⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6108 u71 71) u75 75),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u122 Z1340 122),(R Z7109 u71 71),(R u122 Z1340 122),(R u122 Z1340 122)⟩,(R u48 Z2404 48),Z4763⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6308,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7293 u75 75) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2876,Z5122⟩,⟨⟨Z735,(R (R Z6732 u71 71) u75 75),Z735,Z735⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7398 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3375,Z5323⟩,⟨⟨Z1114,(R Z6987 u118 118),Z1114,Z1114⟩,⟨Z2145,Z7635,Z2145,Z2145⟩,Z3641,Z5745⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6138 u71 71),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),(R (R (R Z7131 u71 71) u98 98) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2466 48),Z4861⟩,⟨⟨Z508,(R (R Z6364 u82 82) u98 98),Z508,Z508⟩,⟨(R u96 Z1645 96),(R (R Z7312 u75 75) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u122 (R Z2995 u121 121) 122),Z5183⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6770 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1973 u98 98) u118 118),Z7461,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3441,Z5421⟩,⟨⟨Z1173,(R Z7044 u71 71),Z1173,Z1173⟩,⟨(R u123 Z2232 123),(R (R Z7736 u98 98) u118 118),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3758,Z5811⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),Z5922,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u32 Z1219 32),(R Z7070 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2326,Z3832⟩,⟨⟨Z308,Z6218,Z308,Z308⟩,⟨(R u125 Z1508 125),(R (R Z7178 u75 75) u98 98),(R u125 Z1508 125),(R u125 Z1508 125)⟩,Z2749,Z5007⟩,⟨⟨Z622,(R Z6512 u116 116),Z622,Z622⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7338 u75 75) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z3184 u58 58),Z5247⟩,⟨⟨Z993,(R (R Z6885 u71 71) u75 75),Z993,Z993⟩,⟨(R Z2029 u71 71),(R Z7539 u82 82),(R Z2029 u71 71),(R Z2029 u71 71)⟩,Z3515,Z5508⟩⟩,⟨⟨⟨(R u3 Z151 3),(R Z6030 u71 71),(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1281,(R (R (R Z7090 u71 71) u82 82) u118 118),Z1281,Z1281⟩,(R u48 Z2361 48),Z3880⟩,⟨⟨(R u65 Z440 65),(R Z6266 u75 75),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1547 96),Z7220,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2822,Z5070⟩,⟨⟨Z677,Z6604,Z677,Z677⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7363 u75 75),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3318,Z5288⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6948 u82 82),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u57 Z2086 57),(R Z7588 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3614,Z5634⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6117 u71 71),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,(R (R Z7113 u71 71) u118 118),Z1388,Z1388⟩,(R u48 Z2411 48),Z4774⟩,⟨⟨Z488,Z6318,Z488,Z488⟩,⟨(R u96 Z1599 96),(R (R Z7297 u75 75) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2892 u116 116) u118 118),Z5141⟩,⟨⟨Z739,(R Z6736 u71 71),Z739,Z739⟩,⟨Z1930,Z7414,Z1930,Z1930⟩,Z3394,Z5338⟩,⟨⟨(R (R Z1144 u82 82) u118 118),Z7002,(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨(R Z2162 u58 58),Z7653,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3661,Z5757⟩⟩,⟨⟨⟨Z287,(R Z6143 u71 71),Z287,Z287⟩,⟨(R u96 Z1445 96),(R Z7138 u71 71),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2475 112),Z4903⟩,⟨⟨(R u3 Z517 3),(R (R Z6384 u82 82) u118 118),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1650 96),(R (R Z7316 u75 75) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u123 Z3044 123),Z5189⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6780,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1977,(R Z7492 u82 82),Z1977,Z1977⟩,Z3451,Z5427⟩,⟨⟨Z1185,(R (R Z7048 u71 71) u118 118),Z1185,Z1185⟩,⟨(R u48 Z2254 48),Z7769,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3763,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z5958 u71 71),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1235 96),(R Z7074 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u125 Z2333 125),Z3861⟩,⟨⟨(R u3 Z318 3),(R Z6244 u75 75),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u125 Z1512 125),(R (R Z7182 u75 75) u116 116),(R u125 Z1512 125),(R u125 Z1512 125)⟩,(R (R Z2756 u50 50) u53 53),Z5028⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6536 u98 98),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7345 u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z3234 u59 59) u61 61),Z5261⟩,⟨⟨Z1014,(R Z6890 u71 71),Z1014,Z1014⟩,⟨(R u48 Z2044 48),Z7569,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3524,Z5550⟩⟩,⟨⟨⟨Z161,(R Z6048 u82 82),Z161,Z161⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z7098 u71 71),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u112 Z2375 112),Z4736⟩,⟨⟨(R u65 Z452 65),(R (R Z6274 u75 75) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1557 96),Z7239,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2836 u115 115) u117 117),Z5083⟩,⟨⟨Z694,(R Z6632 u116 116),Z694,Z694⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7370 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3328,Z5303⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6960,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2110,(R Z7599 u116 116),Z2110,Z2110⟩,Z3618,Z5649⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6122 u71 71),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u123 Z1401 123),(R Z7120 u71 71),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u112 Z2431 112),Z4804⟩,⟨⟨Z495,(R Z6328 u116 116),Z495,Z495⟩,⟨(R u96 Z1603 96),(R (R Z7301 u75 75) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u122 Z2985 122),Z5146⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R Z6741 u71 71),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1937,Z7419,Z1937,Z1937⟩,Z3417,Z5381⟩,⟨⟨Z1148,Z7018,Z1148,Z1148⟩,⟨(R Z2184 u98 98),Z7660,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3670,Z5767⟩⟩,⟨⟨⟨Z291,(R (R Z6150 u71 71) u118 118),Z291,Z291⟩,⟨Z1466,(R Z7145 u71 71),Z1466,Z1466⟩,(R u112 Z2480 112),Z4914⟩,⟨⟨(R u3 Z529 3),Z6413,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1654 96),(R Z7323 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5203⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6811,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1994,(R Z7513 u82 82),Z1994,Z1994⟩,Z3458,Z5469⟩,⟨⟨Z1196,(R (R Z7055 u71 71) u75 75),Z1196,Z1196⟩,⟨(R u112 Z2273 112),(R Z7787 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3810,Z5843⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z5974 u82 82),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),(R Z7078 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u125 Z2340 125),Z3868⟩,⟨⟨Z378,(R Z6250 u75 75),Z378,Z378⟩,⟨(R u32 Z1523 32),Z7190,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2795,Z5060⟩,⟨⟨Z665,(R (R Z6548 u98 98) u116 116),Z665,Z665⟩,⟨Z1822,(R Z7349 u75 75),Z1822,Z1822⟩,(R u48 (R u32 Z3274 32) 48),Z5265⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6894 u71 71),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u112 Z2058 112),Z7574,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3553,Z5581⟩⟩,⟨⟨⟨Z186,Z6072,Z186,Z186⟩,⟨Z1315,(R (R Z7102 u71 71) u118 118),Z1315,Z1315⟩,(R u112 Z2387 112),Z4757⟩,⟨⟨Z472,Z6298,Z472,Z472⟩,⟨(R u32 Z1573 32),(R Z7259 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2853,Z5105⟩,⟨⟨Z719,(R Z6660 u116 116),Z719,Z719⟩,⟨Z1899,(R (R Z7377 u75 75) u116 116),Z1899,Z1899⟩,Z3337,Z5308⟩,⟨⟨Z1101,(R Z6966 u118 118),Z1101,Z1101⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7612 u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3633,Z5733⟩⟩,⟨⟨⟨Z262,(R (R Z6130 u71 71) u98 98),Z262,Z262⟩,⟨(R u32 Z1424 32),(R Z7124 u71 71),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2436 112),Z4825⟩,⟨⟨Z502,Z6336,Z502,Z502⟩,⟨(R u96 Z1608 96),(R (R Z7308 u75 75) u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u122 (R u114 Z2989 114) 122),Z5164⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z6755,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1954,Z7436,Z1954,Z1954⟩,Z3433,Z5413⟩,⟨⟨Z1162,(R Z7040 u71 71),Z1162,Z1162⟩,⟨Z2217,Z7705,Z2217,Z2217⟩,Z3710,Z5788⟩⟩,⟨⟨⟨Z295,(R Z6170 u75 75),Z295,Z295⟩,⟨Z1497,(R (R Z7152 u71 71) u116 116),Z1497,Z1497⟩,(R u112 Z2485 112),Z4932⟩,⟨⟨Z588,(R Z6456 u98 98),Z588,Z588⟩,⟨(R u96 Z1658 96),(R (R Z7327 u75 75) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u125 (R (R Z3152 u117 117) u121 121) 125),Z5221⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6839 u98 98),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2014,(R (R Z7523 u82 82) u98 98),Z2014,Z2014⟩,Z3491,Z5480⟩,⟨⟨(R Z1200 u71 71),(R (R Z7059 u71 71) u75 75),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u112 Z2285 112),(R Z7819 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3817,Z5859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19174 ok19174)
