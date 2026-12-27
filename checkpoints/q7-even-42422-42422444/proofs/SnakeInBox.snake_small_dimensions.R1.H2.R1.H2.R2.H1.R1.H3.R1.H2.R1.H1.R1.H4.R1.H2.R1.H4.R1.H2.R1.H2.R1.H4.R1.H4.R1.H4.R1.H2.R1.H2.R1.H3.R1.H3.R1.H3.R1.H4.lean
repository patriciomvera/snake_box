import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s39177 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 891806189405749290) (lf 1106053)) (node (lf 31338833174565) (lf 900819991971561526) (lf 31338833174565) (lf 31338833174565)) (node (lf 178126521466949) (lf 882794046778015752) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 6272586616372495335436) (lf 17114587295) (lf 17114587295))) (node (node (lf 1206988891270283277) (lf 3457359) (lf 1098987168515063878) (lf 1206988891270283277)) (node (lf 6936768500368374268044) (lf 6420169578360718196752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246157188956235) (lf 1157536165243994138) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9150666052579048063144) (lf 7453178238191565750286) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12147990681) (lf 3506557) (lf 12147990681) (lf 12147990681)) (node (lf 11363716799950966136882) (lf 9371657641756916432920) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965257) (lf 141300800766002) (lf 7583965257) (lf 7583965257)) (node (lf 134705544077493) (lf 738675008532152346) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020239958028) (lf 837759151492251678) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 6125057697579801018376) (lf 8120901657) (lf 8120901657)) (node (lf 1720445434923499582) (lf 9076563786369625047076) (lf 1720445434923499582) (lf 1720445434923499582)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 9076689890457726533674) (lf 13221798021)) (node (lf 128104984289447) (lf 1080966176089964602) (lf 128104984289447) (lf 128104984289447)) (node (lf 179225630408775) (lf 88520081686540) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 738667311950757900) (lf 2105565) (lf 2105565))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 7600770206279531741200) (lf 11879702695) (lf 11879702695)) (node (lf 59929625469003) (lf 90170758414372) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 747675606824828942) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14429708423) (lf 837759150552727568) (lf 14429708423) (lf 14429708423)) (node (lf 11437512784544570728498) (lf 7600959361861928157208) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14631485652) (lf 108862456561734) (lf 14631485652) (lf 14631485652)) (node (lf 13798705064518622036022) (lf 8560054946807259938842) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10671579279) (lf 900812295390167080) (lf 10671579279) (lf 10671579279)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 1810651) (lf 747672312182259720) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 891802893421166628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188972293469110281) (lf 3506491) (lf 1044943972181000242) (lf 1188972293469110281)) (node (lf 1400875) (lf 981896879892283468) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 765700456868823054) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 8560054939110678544396) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938927759) (lf 3342701) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288703017) (lf 7379517363785671557136) (lf 3288703017) (lf 3288703017)) (node (lf 936861435992506508) (lf 91268122558502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139653413453998) (lf 909805195020877838) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 12416393353) (lf 810737553325326360) (lf 12416393353) (lf 12416393353)) (node (lf 8120639529) (lf 6862963500321660567580) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 6124949611188743929864) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 9076680874462378754074) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1400995) (lf 927836092177694764) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8043681230626878980140) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1107960283043086344) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 8560054953404329705510) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 26941055131685) (lf 1144031964036055126) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 738675003700289562) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 891789699281633292) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8855234388183685070992) (lf 7526974227183351070744) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813078204559) (lf 909820588183601185) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 8560199055398266290190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558603) (lf 783715955829489692) (lf 102814874558603) (lf 102814874558603)) (node (lf 32439015923739) (lf 7379454321087469649950) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650887) (lf 7453124191697502322696) (lf 16577650887) (lf 16577650887)) (node (lf 17114554555) (lf 6272640672762163413028) (lf 17114554555) (lf 17114554555))) (node (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2105535) (lf 7600977402648716738632) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 9076842994153359736840) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 7453376409769309945894) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1098971775351799850) (lf 1335431)) (node (lf 31338833174537) (lf 963870386754863158) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 1044923633363648520) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 7453178237092054122508) (lf 761945) (lf 761945))) (node (node (lf 86321394720907) (lf 3359063) (lf 9003056054142271029322) (lf 86321394720907)) (node (lf 846771849111306380) (lf 7600761199080276983824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410282221707) (lf 88521021685786) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052578913616040) (lf 9076491716680959082510) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295474309) (lf 3441023) (lf 14295474309) (lf 14295474309)) (node (lf 16443187381) (lf 7379472332187444281368) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 10805411890) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 747682203894595610) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 121506572230797) (lf 954852741804097566) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 9150503881753393463326) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 7305649318299359805448) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 1044925280483164196) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 9076707904856236048426) (lf 13355786375)) (node (lf 97318121808009) (lf 918844286085726280) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350214) (lf 909804095509110796) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777825) (lf 747674507313201164) (lf 1777825) (lf 1777825))) (node (node (lf 7527046286980976582788) (lf 3228003) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745452199) (lf 9297870661063897497616) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 882795695575695396) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734823) (lf 8560036925811680657422) (lf 17114734823) (lf 17114734823))) (node (node (lf 117659959279768) (lf 954852740864573456) (lf 117659959279768) (lf 117659959279768)) (node (lf 16577454263) (lf 9372062965723380514840) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 1044946172882255946) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 882790193923768346) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104910) (lf 963862690173468712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 7822347321140702724136) (lf 4228341807) (lf 4228341807)) (node (lf 14967070875) (lf 7305676339897124077576) (lf 14967070875) (lf 14967070875)) (node (lf 3350935) (lf 909817291930681380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454791) (lf 3440961) (lf 1044946171204288562) (lf 92918464454791)) (node (lf 1342130966160048171) (lf 1144026466477916236) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 99135754527527676485861384) (lf 141296774037518) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1099005867796758692) (lf 909804095509250060) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 6420178585566483398790) (lf 3441009) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703081) (lf 8043618164838932889616) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 891803990382395425) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 1107963581577969678) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 918823944382414872) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 7600842270470639566876) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 7305541231908302716936) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 9002902905366661087258) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 160531650773029) (lf 1080958479508570156) (lf 160531650773029) (lf 160531650773029)) (node (lf 17114325167) (lf 9150512896649229615148) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 9002893888271801679880) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 882796790993535014) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10403045515) (lf 3342663) (lf 9002920942854914785348) (lf 10403045515)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 1157516374034399258) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098120) (lf 9002920912068589207564) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959857203) (lf 6198817661073102192664) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 93465736462369) (lf 122609439662223) (lf 122609439662223)) (node (lf 13724936103172250681428) (lf 9003056021156922195982) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 120407194820747) (lf 918823944650850332) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399583387) (lf 7527046288075924013086) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577716439) (lf 9076437670186895654920) (lf 16577716439) (lf 16577716439)) (node (lf 16913219770) (lf 7453232293481722200100) (lf 16913219770) (lf 16913219770))) (node (node (lf 161631296618535) (lf 837768497676632116) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105533) (lf 88520082333708) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 6124958620587021942796) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 9076689888258703278118) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1122437) (lf 3260711) (lf 8560172049193664806954) (lf 1122437)) (node (lf 89464347826477860678582308) (lf 1135007172595253302) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 954875284611965060) (lf 725157614727577612) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 106390194915959185433296928) (lf 9076491715581447454732) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479093899) (lf 3440987) (lf 9076897073632771997770) (lf 112710479093899)) (node (lf 26941189316623) (lf 9150287701274697891856) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860459298954) (lf 1107974029354909722) (lf 119860459298954) (lf 119860459298954)) (node (lf 68727060930667) (lf 7231862345302922264590) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 116558702772356) (lf 734170311808974864) (lf 116558702772356) (lf 116558702772356)) (node (lf 16443154597) (lf 8043555118842196099096) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 891820489163980868) (lf 16174948557) (lf 16174948557)) (node (lf 66528440377399) (lf 8560036932408750424090) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1302559) (lf 1116982328389730334) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 9298239963929923944478) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 9002749773083725561864) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 7305793448880598712356) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1368199) (lf 3326259) (lf 9076897056040585953322) (lf 1368199)) (node (lf 128104447385737) (lf 981894680869027912) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 76973061971980) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 8560036924712169029644) (lf 942187) (lf 942187))) (node (node (lf 43433863553039) (lf 3178857) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745419407) (lf 7379472327789397770256) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 1044925284308811812) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114652879) (lf 765690005334343694) (lf 17114652879) (lf 17114652879))) (node (node (lf 1261056277933719577) (lf 1116982327450206224) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 3825655861) (lf 6862900449926877265948) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 1108013059601661985) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144050661371723958) (lf 84669643505690) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 270361) (lf 1134999476013858856) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 8043564137036567134252) (lf 4228309023) (lf 4228309023)) (node (lf 14698504347) (lf 9002776794681489833992) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 127550597431346) (lf 110511187435657)) (node (lf 96218878664843) (lf 1144027565989544014) (lf 96218878664843) (lf 96218878664843)) (node (lf 110514274869385) (lf 1044923633766301710) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1107962482066341900) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842271574581174406) (lf 3539313) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 7600977371862391160848) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 1098969579348983846) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011328954544) (lf 882783599538503694) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50031738724379) (lf 981874339165716504) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 7527172387765978988572) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 9076428662987640897544) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360920) (lf 9002920919765170602010) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95119098552453) (lf 810743601377476654) (lf 95119098552453) (lf 95119098552453)) (node (lf 499745) (lf 8043618185729653817398) (lf 499745) (lf 499745)) (node (lf 16980353237) (lf 891787500258377736) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 91266713272358) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624369291) (lf 3195211) (lf 9076897070334237114436) (lf 13624369291)) (node (lf 59926403915789) (lf 5829855753602429288464) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 882794047985975322) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1107962482066817036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697043081) (lf 3539321) (lf 114908697043081) (lf 114908697043081)) (node (lf 7718002739) (lf 6862900447727854010392) (lf 7718002739) (lf 7718002739)) (node (lf 1712209) (lf 107762944606258) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 9076897040647423164430) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 981886983952629915) (lf 1116982328255512604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325099) (lf 8855220868584682405918) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 693629112761401352) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025498824900668) (lf 9076545771971115532324) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 96218610196615) (lf 954862087988478004) (lf 96218610196615) (lf 96218610196615)) (node (lf 1450145) (lf 725164211529007112) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 7305550241306580729868) (lf 14967070935) (lf 14967070935)) (node (lf 3522845) (lf 9076707902657212792870) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 11074117765) (lf 3522857) (lf 7453376411968333201450) (lf 11074117765)) (node (lf 101716168335525) (lf 927843788759089210) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 738678858970333196) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 7231862344203410636812) (lf 2105567) (lf 2105567))) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142112670088899674126) (lf 6641539514444890226704) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 59928820162635) (lf 747687708901818404) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 738668411462385678) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224793) (lf 774708755769425936) (lf 12282224793) (lf 12282224793)) (node (lf 34638307680295) (lf 7379535382582227583000) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 909835981346619425) (lf 16174948497) (lf 16174948497)) (node (lf 65428660084791) (lf 765696602404110362) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10551960966121102983182) (lf 783718705078321192) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 12765570287955624935450) (lf 7231871349203642138632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105599) (lf 9002893903664964468772) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 107759387836466) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 1144024267454660680) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 738668406630522894) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 765688905822715916) (lf 1892515) (lf 1892515))) (node (node (lf 1216014783430656015) (lf 3178861) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3288719405) (lf 7379481334988652527632) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 765703204775477286) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084739278) (lf 8560054940210190172174) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1515673) (lf 734173610880778264) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 1810645) (lf 1157560360539963508) (lf 1810645) (lf 1810645)) (node (lf 66528440393833) (lf 7453367395972985421850) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319065) (lf 819749701120606252) (lf 1319065) (lf 1319065)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 909801896485994504) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 765703199473877030) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454313395251101828) (lf 3260741) (lf 135247849947186) (lf 7379454313395251101828)) (node (lf 783720904639398026) (lf 1144030864524427348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107132035269) (lf 1098956382188871694) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 882782500026875916) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686381) (lf 6346382606463792283672) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 882798990016725025) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 1144003925751349272) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 6272532570977943535624) (lf 16577667287) (lf 16577667287)) (node (lf 9445854496202495295672) (lf 9076843004048964386842) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125906229502117) (lf 927837191689322542) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 8855419042361449857082) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9002920909869565952008) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 7453367402570055188518) (lf 3522833) (lf 3522833)))) (node (node (node (lf 24740957921293) (lf 3391821) (lf 9076707920249398837318) (lf 24740957921293)) (node (lf 95119232770189) (lf 7379382255796850196496) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979639883) (lf 891797397272313882) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 6272586617472006963214) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412517) (lf 8043492068447412797464) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 141300532297778) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 7231862351899992031258) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 774708756708950046) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 7527109338470707314718) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 8559982879317617229832) (lf 8120901717) (lf 8120901717)) (node (lf 16980549821) (lf 7453250307880231714852) (lf 16980549821) (lf 16980549821))) (node (node (lf 8486322021408760414342) (lf 1116991674574110772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 765686706262515720) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 9002650696090946486284) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 1098969576329019430) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1138821) (lf 3227941) (lf 909820588183666730) (lf 1138821)) (node (lf 22542605918217) (lf 918834390481076278) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 891801246032773128) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 693631311784656908) (lf 778333) (lf 778333))) (node (node (lf 1207006483456327693) (lf 3391829) (lf 1107994367904022598) (lf 1207006483456327693)) (node (lf 846773498580123812) (lf 6862891436130552741904) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486246157188972619) (lf 1044923634571608090) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8855486620552901755048) (lf 8559982882616152113166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295474329) (lf 3359103) (lf 14295474329) (lf 14295474329)) (node (lf 11363716799950966136868) (lf 7379454317788934766616) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 127550328553505) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982748884) (lf 9002749782979330211866) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361549) (lf 900809546275553310) (lf 10537361549) (lf 10537361549)) (node (lf 4094074925) (lf 9371783745845017919518) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 6272631650169745866760) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 882795691481907236) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 8560199070791429079082) (lf 9597689991)) (node (lf 101716168335497) (lf 1116994973108994106) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167279687) (lf 882794047046451212) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 9002749775282748817420) (lf 1810593) (lf 1810593))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702671) (lf 7822131135164449013776) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710733) (lf 90168610930724) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314407980) (lf 7231871352502177021966) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429905055) (lf 900809545336029200) (lf 14429905055) (lf 14429905055)) (node (lf 12416639143) (lf 8043681219631762702360) (lf 12416639143) (lf 12416639143)) (node (lf 1753300) (lf 1107994370789785670) (lf 1753300) (lf 1753300)) (node (lf 13798732086116386258998) (lf 765696606296424474) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12819095707) (lf 918826693899681832) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 9371846801737359360040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853147) (lf 9002758780282980319240) (lf 14832853147) (lf 14832853147)) (node (lf 3219847) (lf 9002902910864219226148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989885655154697) (lf 3350935) (lf 108858899480626) (lf 1188989885655154697)) (node (lf 32438747504683) (lf 1080976071694614604) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 78068681285646) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 765688909715030028) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 7379535378184181071888) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769868) (lf 141298384650278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1974385) (lf 1044913185855258638) (lf 1974385) (lf 1974385))) (node (node (lf 14563877001) (lf 819744752580083736) (lf 14563877001) (lf 14563877001)) (node (lf 8120639513) (lf 7379472334386467536924) (lf 8120639513) (lf 8120639513)) (node (lf 16443482325) (lf 6272523563778688778248) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445145505848) (lf 7453376403172240179226) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 954857689941966892) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8043699245025388494892) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 7453367386077380771848) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 765703203366191142) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10403029131) (lf 3227975) (lf 9076689904751377694788) (lf 10403029131)) (node (lf 59926672416811) (lf 1080983768276009050) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 738678859909857306) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 9002902897670079692812) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 7600761203478323494936) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972619) (lf 909820594022334506) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867061) (lf 909805197302775822) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603019) (lf 810737553593761820) (lf 120407060603019) (lf 120407060603019)) (node (lf 11584834534455804051498) (lf 6420241643651337650206) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1761479) (lf 8559928836122088685576) (lf 1761479) (lf 1761479)) (node (lf 17047716058) (lf 747687701452734500) (lf 17047716058) (lf 17047716058))) (node (node (lf 1368103) (lf 1135002774548742190) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 8855355999663247949896) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 1098953083654602760) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 8560181054193896308774) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1107978974740758570) (lf 1335435)) (node (lf 57727112241161) (lf 981884785264377910) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 1098953083653988360) (lf 125907571875973) (lf 125907571875973)) (node (lf 761889) (lf 8559982881516640485388) (lf 761889) (lf 761889))) (node (node (lf 95117487743115) (lf 3424599) (lf 9076843030437243453514) (lf 95117487743115)) (node (lf 846773498580074636) (lf 7822122127965194256400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 141297579819034) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 6125057700878335901710) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295670941) (lf 3473791) (lf 14295670941) (lf 14295670941)) (node (lf 12685058213) (lf 7527046284777389129752) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 17247862834) (lf 16174948559) (lf 16174948559)) (node (lf 1135041811574325428) (lf 7231871359099246788634) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12684861581) (lf 963859941058854942) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 8855364983772758523934) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 7453223270889304653832) (lf 14564368585) (lf 14564368585)) (node (lf 2089183) (lf 90167201644580) (lf 2089183) (lf 2089183)))) (node (node (node (lf 1171591) (lf 3195187) (lf 1044928579286925354) (lf 1171591)) (node (lf 128104984289445) (lf 927851485340483656) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035941177416278150) (lf 909815644810723340) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105553) (lf 7231871351402665394188) (lf 2105553) (lf 2105553))) (node (node (lf 1171471) (lf 3260771) (lf 1171471) (lf 1171471)) (node (lf 12819226795) (lf 7379454313390888255504) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114947084) (lf 1157532867380150308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734799) (lf 747675610717143054) (lf 17114734799) (lf 17114734799))) (node (node (lf 117659959230598) (lf 963859940119330832) (lf 117659959230598) (lf 117659959230598)) (node (lf 16577388711) (lf 6346391615862070296604) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610181) (lf 111057922768929) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 891797393312727066) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1318945) (lf 981877088682983464) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 8043735271623384268840) (lf 4228341791) (lf 4228341791)) (node (lf 1794251) (lf 7453250292487068925960) (lf 1794251) (lf 1794251)) (node (lf 3449251) (lf 9002920925262728740900) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 111057922768946) (lf 110510650499207)) (node (lf 1342130966965354539) (lf 963883580894396494) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614661) (lf 882794047180668942) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 1044912086343630860) (lf 1908967) (lf 1908967))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 7527172381168909221904) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139655) (lf 891803996489564198) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145169) (lf 7305793436785970806798) (lf 16175145169) (lf 16175145169))) (node (node (lf 50029859676187) (lf 927831143637172248) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 7527109337371195686940) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 7453115184498247565320) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775456441) (lf 9076689881661633511450) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 160532187643941) (lf 1116987276527599660) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 9076680864566774104072) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 891803990382493734) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11476787339) (lf 3457353) (lf 9076707919149887209540) (lf 11476787339)) (node (lf 59927477723179) (lf 1135043456478969976) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 765696601867165722) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098088) (lf 1044912086612508684) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717953587) (lf 6346391613663047041048) (lf 7717953587) (lf 7717953587)) (node (lf 13893165199) (lf 93469293772842) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681396) (lf 9076842997451894620174) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 120409073901723) (lf 927831143905607708) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107371) (lf 8043555122140730982430) (lf 12685107371) (lf 12685107371)) (node (lf 16577650887) (lf 6051225685288554807304) (lf 16577650887) (lf 16577650887)) (node (lf 17047437498) (lf 8560036937906308562980) (lf 17047437498) (lf 17047437498))) (node (node (lf 161631833489447) (lf 900818892459933748) (lf 161631833489447) (lf 161631833489447)) (node (lf 1515697) (lf 88521021857818) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 6272532573176966791180) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 8560199068592405823526) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074084997) (lf 3309863) (lf 882798992701292586) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 1144014371850010678) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1026932878649892996) (lf 693631310643806220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835723) (lf 3539291) (lf 1099005860212736104) (lf 112711552835723)) (node (lf 34637770743847) (lf 9297861653864642740240) (lf 34637770743847) (lf 34637770743847)) (node (lf 119860593516682) (lf 1107970179386490906) (lf 119860593516682) (lf 119860593516682)) (node (lf 68726792478797) (lf 7305649321597894688782) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 116560313417880) (lf 734172510832263184) (lf 116560313417880) (lf 116560313417880)) (node (lf 1098981675520925860) (lf 7379481339386699038744) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432081) (lf 1044942876494856260) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 747682207786909722) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696870927) (lf 1134996726899245086) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 6862963506918730334248) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 9076536749378697986056) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 7453367401470543560740) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1630343) (lf 3391797) (lf 891820483057057842) (lf 1630343)) (node (lf 128105521160329) (lf 1080973872671359048) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 1098955282677243916) (lf 44535120453701) (lf 44535120453701)) (node (lf 23757471850) (lf 747674511205515276) (lf 23757471850) (lf 23757471850))) (node (node (lf 43433863667727) (lf 3211625) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 7527046280379342618640) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 90167201529889) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114652847) (lf 7231889366900686536718) (lf 17114652847) (lf 17114652847))) (node (node (lf 10330573028833030774792) (lf 1134996725959720976) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655849) (lf 7379409283991684235292) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 1157560359734657128) (lf 14564368581) (lf 14564368581)) (node (lf 1117028512710705334) (lf 1098962979258777626) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 270353) (lf 1144006675268616232) (lf 270353) (lf 270353)) (node (lf 8523341879) (lf 7527082324569524437036) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 9076563770976462258184) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 1098968476817391652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261177481) (lf 3178821) (lf 1099005860212703282) (lf 110512261177481)) (node (lf 102816082649227) (lf 963886879429279828) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107132035271) (lf 78072573599758) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686383) (lf 8043699229632225706000) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 93461844148257) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7986913395) (lf 9002893891570336563214) (lf 7986913395) (lf 7986913395))) (node (node (lf 3959676955) (lf 1080953530968047640) (lf 3959676955) (lf 3959676955)) (node (lf 12416524441) (lf 8043681221830785957916) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 5682236760618164142088) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812360888) (lf 9076707896060143026202) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125905692598437) (lf 837765199141748782) (lf 125905692598437) (lf 125905692598437)) (node (lf 466977) (lf 8043681238323460374586) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 1098969576328544294) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624500363) (lf 3244363) (lf 8560199086184591867974) (lf 13624500363)) (node (lf 59927477723149) (lf 6346364587667236257808) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033081294923) (lf 1157532866709061658) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 9076897039547911536652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920815357227335731) (lf 7379409281792660979736) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465229) (lf 141300398063666) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 6125057707475405668378) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983818403978) (lf 1134996726765027356) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325083) (lf 9297942726354516951070) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 7231817306008113594376) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 765702099962249252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 127005338443943) (lf 963869287243235380) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105505) (lf 1157509775756574728) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 7453124193896525578252) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 1044926380263669798) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221601413) (lf 3162411) (lf 8560181056392919564330) (lf 13221601413)) (node (lf 92919941079177) (lf 954865386523361338) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 1157515273583230988) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 7305649320498383061004) (lf 1826977) (lf 1826977))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142112670088899641358) (lf 6862900443329807499280) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458688581) (lf 1157516374705487908) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 9002749776382260445198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429708441) (lf 783715955024183312) (lf 14429708441) (lf 14429708441)) (node (lf 65425170161715) (lf 7527109335172172431384) (lf 65425170161715) (lf 65425170161715)) (node (lf 8855378520966094717072) (lf 909835987185123398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826975031351) (lf 7231889373497756303386) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613844549658) (lf 810740302842593320) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 1558297154291458074) (lf 7305658325498614562824) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105597) (lf 9076680879959936892964) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 1098986069003108402) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 927853684363739212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 738678859104550926) (lf 57729796874311) (lf 57729796874311)) (node (lf 15436906658) (lf 7231889365801174908940) (lf 15436906658) (lf 15436906658))) (node (node (lf 1216014783430770703) (lf 3195245) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288719401) (lf 7527055287578597376016) (lf 3288719401) (lf 3288719401)) (node (lf 121509793800333) (lf 1157518573862993958) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084739246) (lf 765690009226657806) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1777817) (lf 756694357796782104) (lf 1777817) (lf 1777817)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 5239505895649074839560) (lf 16443416773) (lf 16443416773)) (node (lf 66528440295513) (lf 8560172040397571784730) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 837764099630121004) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 7600896322462261133356) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1044909887320375304) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 7231889380094826070054) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 7453376426261984362564) (lf 7379454317793297612932)) (node (lf 837764100167843978) (lf 981902377450422358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455598217) (lf 1098966829294845966) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879653521) (lf 6420169582758764707864) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 882798994110578730) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329415253) (lf 891790798793261070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 87421711769739) (lf 734173611149213724) (lf 87421711769739) (lf 87421711769739)) (node (lf 33539064487979) (lf 9371927859933582409756) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967038151) (lf 639585917232857096) (lf 14967038151) (lf 14967038151)) (node (lf 17114833115) (lf 1098962979259252762) (lf 17114833115) (lf 17114833115))) (node (node (lf 6641602578041397330052) (lf 954858789453594670) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564857) (lf 9150566947541339553850) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 9076707886164538376200) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3358995) (lf 8560172046994641551398) (lf 3358995) (lf 3358995)))) (node (node (node (lf 42333143965709) (lf 3457357) (lf 1044943972449714246) (lf 42333143965709)) (node (lf 103915460059277) (lf 7600743184681767469072) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175328519692063703115) (lf 1157533966220705818) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136905372803241) (lf 693632411296284686) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325524299813) (lf 8855148807692109463576) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 111055640870945) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 7305649328194964455450) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020867438799962124) (lf 783715955963707422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124085) (lf 7600896314765679738910) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 693629116653715464) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 8560054952304818077732) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459212463857270853) (lf 765700456466169864) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9076437672385918910476) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 1107976775717978150) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1335429) (lf 3260709) (lf 1044928579018047530) (lf 1335429)) (node (lf 57727112241189) (lf 927841589735833654) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 909815644542287880) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 7231817308207136849932) (lf 778321) (lf 778321))) (node (node (lf 1207006484530069517) (lf 3424597) (lf 9076897071433748742214) (lf 1207006484530069517)) (node (lf 792728653582860428) (lf 7379400270195359711248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416455883) (lf 1157552657918656538) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 693632415188598798) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295441541) (lf 3383707) (lf 14295441541) (lf 14295441541)) (node (lf 12416622757) (lf 7822176175558769311768) (lf 12416622757) (lf 12416622757)) (node (lf 7583965201) (lf 127554154201138) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982748852) (lf 9076536759274302636058) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12684861595) (lf 918823944785068062) (lf 12684861595) (lf 12684861595)) (node (lf 4094074909) (lf 7527172388865490616350) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 738665109035188232) (lf 14564384969) (lf 14564384969)) (node (lf 1720445434923302974) (lf 891802890870865956) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 1122439) (lf 3359023) (lf 909820590465564714) (lf 1122439)) (node (lf 128105521160359) (lf 1135009371618508858) (lf 128105521160359) (lf 128105521160359)) (node (lf 179226167328839) (lf 1157532865769537548) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 9076536751577721241612) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582794) (lf 3162467) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105904807) (lf 8043492064049366286352) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388872717) (lf 882795691481792545) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749316948012) (lf 7305658328797149446158) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 100066162573446) (lf 918823943845543952) (lf 100066162573446) (lf 100066162573446)) (node (lf 16577405111) (lf 9371846792941266337816) (lf 16577405111) (lf 16577405111)) (node (lf 1786068) (lf 1157560357452955718) (lf 1786068) (lf 1786068)) (node (lf 140204444672215) (lf 9002776804577094483994) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14966579355) (lf 927833893154439208) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 14967070923) (lf 765686706799460360) (lf 14967070923) (lf 14967070923)) (node (lf 3252619) (lf 9076689887159191650340) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989886728896521) (lf 3375425) (lf 1098987168514752562) (lf 1188989886728896521)) (node (lf 58827831877675) (lf 1117004868713644108) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 88520215904270) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 882782497342373900) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703085) (lf 7527109330774125920272) (lf 7583703085) (lf 7583703085)) (node (lf 990904631520952460) (lf 882796790993436705) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132188794928) (lf 78072573739022) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1269787) (lf 837759151089598488) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 16443416773) (lf 630578717978099720) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955257345633878072) (lf 8560181047596826542106) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078370853) (lf 963864889196724268) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9150503889449974857772) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (node (lf 3162383) (lf 9002776811174164250662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11476770955) (lf 3260743) (lf 8560199085085080240196) (lf 11476770955)) (node (lf 33538124898341) (lf 1144034163059310682) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1157515274522755098) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 8560199054298754662412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 7895909108658213191704) (lf 3691421747) (lf 3691421747)) (node (lf 13893197967) (lf 1044928579017981985) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 9002920913168100835342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073885339) (lf 819744752848519196) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834534455804051482) (lf 6862963501421172195358) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 2023639) (lf 639585921125171208) (lf 2023639) (lf 2023639)) (node (lf 17047716026) (lf 7231871364596804927524) (lf 17047716026) (lf 17047716026))) (node (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 9298077857433082495048) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 5682236762817187397644) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 891803992932794406) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 89069703970948) (lf 3211559) (lf 7305793452179133595690) (lf 89069703970948)) (node (lf 57727112224777) (lf 1080963977066709046) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 1098966828892192776) (lf 125908377247941) (lf 125908377247941)) (node (lf 729121) (lf 693631315676971020) (lf 729121) (lf 729121))) (node (node (lf 112709673787531) (lf 3359067) (lf 1098989367538319434) (lf 112709673787531)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 981897982156300426) (lf 1098966830100152346) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742763) (lf 6272631653468280750094) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295670917) (lf 3506559) (lf 14295670917) (lf 14295670917)) (node (lf 134702859460773) (lf 7600833261072361553944) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 141303619682354) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 7305658335394219212826) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 981874339568369694) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 9298086841542593069086) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 8560027915313891016712) (lf 16711885013) (lf 16711885013)) (node (lf 2089151) (lf 1098968476816916516) (lf 2089151) (lf 2089151)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 9076843012845057409066) (lf 11208351879)) (node (lf 101716168319113) (lf 954873083104755784) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789254) (lf 909804099200434188) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1712289) (lf 7305658327697637818380) (lf 1712289) (lf 1712289))) (node (node (lf 25840603766799) (lf 3309923) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452175) (lf 6420241635954756255760) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 891802896977936420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114734767) (lf 9002758783581515202574) (lf 17114734767) (lf 17114734767))) (node (node (lf 117659959279750) (lf 981874338628845584) (lf 117659959279750) (lf 117659959279750)) (node (lf 1107989974287311014) (lf 6420178592157042720796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 1157560357721391178) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310192311) (lf 909811792090644506) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 1080956280485314600) (lf 270367) (lf 270367)) (node (lf 8523341883) (lf 9150539916047970631720) (lf 8523341883) (lf 8523341883)) (node (lf 14698504347) (lf 8560054936911655288840) (lf 14698504347) (lf 14698504347)) (node (lf 3482023) (lf 9076707901557701165092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 1098989367538040882) (lf 92918464454789)) (node (lf 1342130966965370923) (lf 1080977171206242382) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125765) (lf 891801246435426318) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 76973062111244) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 7600959357463881646096) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 909818394999078950) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175145137) (lf 7453367389375915655182) (lf 16175145137) (lf 16175145137))) (node (node (lf 3959660571) (lf 954852741401444376) (lf 3959660571) (lf 3959660571)) (node (lf 12416622761) (lf 8043618171436002656284) (lf 12416622761) (lf 12416622761)) (node (lf 1540295950055702615) (lf 8559919828922833928200) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 136905775325369) (lf 8560199061995336056858) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 160532187676709) (lf 1135001675037114412) (lf 160532187676709) (lf 160532187676709)) (node (lf 516129) (lf 7600959373956556062766) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 7453376393276635529224) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 909818389160411174) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 9076843027138708570180) (lf 13624270987)) (node (lf 59926403964941) (lf 1144050655733727352) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 765700457674129434) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 9076842996352382992396) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114910844559503) (lf 3473785) (lf 114910844559503) (lf 114910844559503)) (node (lf 3959873587) (lf 6420178589958019465240) (lf 3959873587) (lf 3959873587)) (node (lf 14966972559) (lf 1098971775351734305) (lf 14966972559) (lf 14966972559)) (node (lf 13724918087124272185396) (lf 1098956382189486094) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 837756402579759242) (lf 963859940924637212) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685107355) (lf 9150359766565317345310) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 6125012661583527231496) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 747687705345048612) (lf 2072701) (lf 2072701))) (node (node (lf 161631833538599) (lf 918833290969448500) (lf 161631833538599) (lf 161631833538599)) (node (lf 1515681) (lf 725156514947497992) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 639588116256112652) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 909818391442309158) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221568645) (lf 3326247) (lf 9002893906963499352106) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 900822190994817082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1026937276696404100) (lf 725164211797442572) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827033) (lf 6272631652368769122316) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787525) (lf 3318163) (lf 1108013059601694824) (lf 112709673787525)) (node (lf 25841409253391) (lf 6198817656675055681552) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1157560354500165658) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 7453223274187839537166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 116560313385092) (lf 734173610343907344) (lf 116560313385092) (lf 116560313385092)) (node (lf 1499191) (lf 7600842268271616311320) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 1107993271278157892) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 9002758790178584969242) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52231030431771) (lf 1144003926154002462) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 8043555127638289121320) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 6272640657369000624136) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 8560172045895129923620) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 909834881834975282) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 1117002669690388552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 1107974028415385612) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 9002758782482003574796) (lf 1892581) (lf 1892581))) (node (node (lf 1215997190170869775) (lf 3309929) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7010555477762724118670) (lf 7600833256674315042832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 765703198936973345) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503843503) (lf 7305676343195658960910) (lf 15503843503) (lf 15503843503))) (node (node (lf 10330573028833030774792) (lf 1144003925214478352) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655833) (lf 7600770212876601507868) (lf 3825655833) (lf 3825655833)) (node (lf 1777877) (lf 141303753916524) (lf 1777877) (lf 1777877)) (node (lf 1144050110474928310) (lf 1107970178647736346) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319071) (lf 783720904101576748) (lf 1319071) (lf 1319071)) (node (lf 4228243487) (lf 7527091331768779194412) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 882780298319118344) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1107975676206350372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 6198790635083801870468) (lf 3195205) (lf 1108013059601662002) (lf 6198790635083801870468)) (node (lf 6862972516324592599178) (lf 1080980469741125716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614601) (lf 88520216379406) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892551) (lf 7453367388276404027404) (lf 1892551) (lf 1892551))) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 8043708236831480463376) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 93469293297706) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7852679219) (lf 9076680867865308987406) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107160603) (lf 1116982327987077144) (lf 6107160603) (lf 6107160603)) (node (lf 16711622825) (lf 7600977378459460927516) (lf 16711622825) (lf 16711622825)) (node (lf 1777879) (lf 6051171642093026263048) (lf 1777879) (lf 1777879)) (node (lf 9445854497302812229816) (lf 1044919783193903130) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229469349) (lf 900815593925050414) (lf 125906229469349) (lf 125906229469349)) (node (lf 401441) (lf 8043708259921224646714) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 8560199052099731406856) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 1107976775717503014) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7453250302387237781643) (lf 3293515) (lf 909835983628353606) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 6420151563962208682000) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174317131) (lf 891797393312587802) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789388457) (lf 6051225688587089690638) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482805) (lf 7526983234382605828120) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 108856349179937) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 6272631660065350516762) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981886983952621706) (lf 1144003926019784732) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12550758555) (lf 7379517371482252951582) (lf 12550758555) (lf 12550758555)) (node (lf 5973401625) (lf 7305604282303086018568) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 7231889378995314442276) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8486322024707362447522) (lf 981883685752750132) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9445588753034933305504) (lf 738665108095639560) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 8559928838321111941132) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 9003056034351061729318) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1351813) (lf 3195179) (lf 891806191956049962) (lf 1351813)) (node (lf 128104447402149) (lf 963872585778118714) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 747686058225090572) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 7453223273088327909388) (lf 1810649) (lf 1810649))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524510375) (lf 7379409277394614468624) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 765702099425329185) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 9076536752677232869390) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429659271) (lf 810737552788455440) (lf 14429659271) (lf 14429659271)) (node (lf 65424633258023) (lf 8043618169236979400728) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698602709) (lf 1044943976006484038) (lf 14698602709) (lf 14698602709)) (node (lf 13798732086666477846614) (lf 7305676349792728727578) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 86441664369572614550798350) (lf 819747502097350696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 7600959370658021179432) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287955624935450) (lf 7453232278088559411208) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105593) (lf 7453376408669798318116) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 1107993268392067122) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 954875282128011340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57730333745223) (lf 747686058359308302) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 7305676342096147333132) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 7600842263873569800208) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769924) (lf 91262820859937) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131956832059566) (lf 882783596854001678) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14563877001) (lf 774708756306296856) (lf 14563877001) (lf 14563877001)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 1745093) (lf 5682227753418909384712) (lf 1745093) (lf 1745093)) (node (lf 66528440295481) (lf 882790196608270362) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 900814494413422636) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 74774038855688) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 7305676356389798494246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793767399558) (lf 3342661) (lf 8560181070686570725444) (lf 7379454317793767399558)) (node (lf 837765199679471754) (lf 1080981569252753494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107668906181) (lf 1107974028549603342) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 16174686377) (lf 16174686377)) (node (lf 14027448463) (lf 891806189405683745) (lf 14027448463) (lf 14027448463)) (node (lf 68727329415221) (lf 9002902898769591320590) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 102815008792731) (lf 756694358065217564) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064422427) (lf 6346436652957855711262) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577716439) (lf 7231763262812585050120) (lf 16577716439) (lf 16577716439)) (node (lf 17114833083) (lf 1107970178648211482) (lf 17114833083) (lf 17114833083))) (node (node (lf 8412490009117514285188) (lf 963865988708352046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564849) (lf 9298140900131284402234) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1044909887589253128) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 882796793678037030) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42334217707533) (lf 3359055) (lf 9003056051943247773766) (lf 42334217707533)) (node (lf 97318390243469) (lf 5829873768000938803216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360290627659) (lf 909811792090505242) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835670185) (lf 7231817309306648477710) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 417819) (lf 3441021) (lf 417819) (lf 417819)) (node (lf 11363464596172608782372) (lf 9150296712871999160344) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965261) (lf 111061479538738) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461493) (lf 7453223280784909303834) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020239958042) (lf 810737553727979550) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 9002704737087451774984) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 765702103854563364) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 88519813251080) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 6051225687487578062860) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 9076897053841562697766) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138823) (lf 3309861) (lf 93465736527914) (lf 1138823)) (node (lf 26940786663433) (lf 954863187500105782) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1044909887320236040) (lf 125908377215173) (lf 125908377215173)) (node (lf 778273) (lf 7305604284502109274124) (lf 778273) (lf 778273))) (node (node (lf 1207006484530167821) (lf 3539285) (lf 1044946171472969802) (lf 1207006484530167821)) (node (lf 846773498580123788) (lf 7526974222785304559632) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 113813212455051) (lf 84669643366426) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150666052579047833768) (lf 9002704740385986658318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295670937) (lf 3408255) (lf 14295670937) (lf 14295670937)) (node (lf 134702591025317) (lf 6862963498122637312024) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 141302814277682) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 6272640667264605274138) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 103914386186381) (lf 927831144039825438) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 7600959365160463040542) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 7231862342004387381256) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893308837950) (lf 909817289648783396) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 9002920928561263624234) (lf 11208302727)) (node (lf 128104447402121) (lf 1144016570873266234) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393167559) (lf 891801246301208588) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 6272640659568023879692) (lf 2105561) (lf 2105561))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 8855148803294062952464) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468997) (lf 882795697723179044) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845393964) (lf 7453232281387094294542) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117658348617862) (lf 927831143100301328) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819292327) (lf 8043699234030272217112) (lf 12819292327) (lf 12819292327)) (node (lf 1786070) (lf 1044946175029739594) (lf 1786070) (lf 1786070)) (node (lf 140204444672183) (lf 9076563780872066908186) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12819095695) (lf 954855490918711336) (lf 12819095695) (lf 12819095695)) (node (lf 4228341815) (lf 8043699242826365239336) (lf 4228341815) (lf 4228341815)) (node (lf 1827035) (lf 7231889363602151653384) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 8560199067492894195748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728962057) (lf 3408193) (lf 1107994367903711282) (lf 1188989886728962057)) (node (lf 1342104577880981547) (lf 1135019267223158860) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135754527527676485877768) (lf 78073983025166) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 891789696731332620) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3408241) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288670225) (lf 7600896307069098344464) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989720716) (lf 882796797234806822) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161131920359472) (lf 1098956382189010958) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 2080612379) (lf 900809545872900120) (lf 2080612379) (lf 2080612379)) (node (lf 12416639145) (lf 7379481341585722294300) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 7231754255613330292744) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 891797395863027738) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 981879287706239020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819226783) (lf 8043708252224643252268) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 882780301003620360) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 9076563787469136674854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 909834884116725828) (lf 13624254603)) (node (lf 24741897609229) (lf 1117024659922944112) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 747686059164614682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 909804097791148044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225610018867) (lf 8043483061248158040088) (lf 63225610018867) (lf 63225610018867)) (node (lf 14966972615) (lf 1044928582843695146) (lf 14966972615) (lf 14966972615)) (node (lf 68727329169461) (lf 1044913186124136462) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102815008776331) (lf 900809546141335580) (lf 102815008776331) (lf 102815008776331)) (node (lf 11584834534455803985946) (lf 7379472335485979164702) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804653068487) (lf 9002650693891923230728) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654889947322) (lf 7305658340891777351716) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1324087980348211239) (lf 819754099167117364) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 6051171644292049518604) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 9002902911963730853926) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9463472261) (lf 3227943) (lf 7453367404769078444074) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 1116992774085738550) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125908377182341) (lf 1157560353292206088) (lf 125908377182341) (lf 125908377182341)) (node (lf 663585) (lf 9002704739286475030540) (lf 663585) (lf 663585))) (node (node (lf 95118293049483) (lf 3391835) (lf 1107996566927278154) (lf 95118293049483)) (node (lf 26941189349415) (lf 8855139796094808195088) (lf 26941189349415) (lf 26941189349415)) (node (lf 113263389532298) (lf 1107970178647597082) (lf 113263389532298) (lf 113263389532298)) (node (lf 7181262891) (lf 738668407570071566) (lf 7181262891) (lf 7181262891))) (node (node (lf 98966516727940) (lf 3539327) (lf 98966516727940) (lf 98966516727940)) (node (lf 16443220149) (lf 7895981166252251250712) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 141303753916466) (lf 14027432137) (lf 14027432137)) (node (lf 66528440377431) (lf 7453232287984164061210) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8117414157133615939724) (lf 1080953531370700830) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 9371927861033094037534) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 738665112927502344) (lf 14564368537) (lf 14564368537)) (node (lf 17114783967) (lf 1107975676205875236) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 1098971775352274986) (lf 13355835527)) (node (lf 128105521160357) (lf 963880282359513160) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575865442438) (lf 1044923633632083980) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9445732885817342951584) (lf 7453232280287582666764) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226791) (lf 6862963493724590800912) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 1044925280483049505) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 9076545759876487626766) (lf 16174932143) (lf 16174932143))) (node (node (lf 1253401) (lf 1080953530431176720) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 1531287651155116117) (lf 1099005863232700520) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1144050661371723990) (lf 1044919782925025306) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270365) (lf 1116985077504344104) (lf 270365) (lf 270365)) (node (lf 4228309039) (lf 6862972516317008347180) (lf 4228309039) (lf 4228309039)) (node (lf 1794203) (lf 765686710691774472) (lf 1794203) (lf 1794203)) (node (lf 3514795) (lf 1044925280752042020) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 1107996566926999602) (lf 92919001391241)) (node (lf 102816082665643) (lf 1117005968225271886) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 909815644944941070) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1098955282677383180) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842271574581174410) (lf 3506545) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702697) (lf 7822320286348798918672) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 1044926379994693665) (lf 52232104534031) (lf 52232104534031)) (node (lf 16174948529) (lf 8560172033800502018062) (lf 16174948529) (lf 16174948529))) (node (node (lf 6107144219) (lf 963859940656201752) (lf 6107144219) (lf 6107144219)) (node (lf 12416622745) (lf 9371783744745506291740) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822150) (lf 630578721870413832) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641107641) (lf 909811794372542490) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413531813) (lf 1144008874291871788) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056831) (lf 8043618184630142189620) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 8560181037701221892104) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 1044926379994791974) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11476885643) (lf 3162443) (lf 1098986069003436100) (lf 11476885643)) (node (lf 26941055082509) (lf 5756068777307456864272) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 88521021210650) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 1098955282677858316) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717969971) (lf 6641539518842936737816) (lf 7717969971) (lf 7717969971)) (node (lf 8191291231262545068174) (lf 1107978974740693025) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781667380) (lf 1107963581578444814) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 981871590655615114) (lf 1080953531236483100) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015911211163) (lf 7379481342685233922078) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 6272586614173472079880) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 9002758795676143108132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100617059377319) (lf 927840490224205876) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 725157614459142152) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 7231763265011608305676) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 9002920926362240368678) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1155205) (lf 3424553) (lf 9076680883258471776298) (lf 1155205)) (node (lf 97318121824421) (lf 918836589504331834) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276964839556) (lf 738667307118895116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1827025) (lf 738667308058443788) (lf 1827025) (lf 1827025))) (node (node (lf 95118293082253) (lf 3375457) (lf 1108019656671527020) (lf 95118293082253)) (node (lf 34637770711055) (lf 6346391609265000529936) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 747687700647411745) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564993069) (lf 8560027918612425900046) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 116560313417860) (lf 756694357259911184) (lf 116560313417860) (lf 116560313417860)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 1157560357318737988) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 9076545766473557393434) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551816850933027127310) (lf 774711505823563816) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12685058221) (lf 7379535391378320605224) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 747672308289945608) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 882795694166409252) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3473717) (lf 1044942872669356082) (lf 1122313)) (node (lf 8560118009301034123428) (lf 1135017068199903304) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 725164211931660302) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 9076545758776975998988) (lf 1876131) (lf 1876131))) (node (node (lf 1216014782356914191) (lf 3342697) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1450033) (lf 8043555114444149587984) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 765703206922960934) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114456239) (lf 7453250295785603809294) (lf 17114456239) (lf 17114456239))) (node (node (lf 1253513) (lf 734172511369134104) (lf 1253513) (lf 1253513)) (node (lf 8120639543) (lf 8043492070646436053020) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 1108019659557224564) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 810742501865848876) (lf 1319069) (lf 1319069)) (node (lf 8523341871) (lf 7379535393577343860780) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 891787497708077064) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 9076897052742051069988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379382255801213173892) (lf 3227973) (lf 134148204101682) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 1117009266760155220) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 128107668906183) (lf 78073983500302) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 8560172032700990390284) (lf 1892519) (lf 1892519))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 5829873772398985314328) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 93467145814058) (lf 14027448523) (lf 14027448523)) (node (lf 7986896947) (lf 7453376396575170412558) (lf 7986896947) (lf 7986896947))) (node (node (lf 50031738740763) (lf 1134996726496591896) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 6124958618387998687240) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302006923448) (lf 9003056027753991962650) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125905424130181) (lf 918829992434565166) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788214909369626001440) (lf 8043735281518988918842) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 909801898767892488) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 7305793449980110340134) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155085) (lf 3342667) (lf 9002920943954426413126) (lf 1155085)) (node (lf 103915460059301) (lf 6862873421732043227152) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979623499) (lf 891801247240732698) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899561) (lf 6125012664882062114830) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 7600770210677578252312) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 108862456250418) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 738675004639838234) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286173) (lf 756694358199435294) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 7379535385880762466334) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973385289) (lf 7453178234893030866952) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 7305676355290286866468) (lf 16980549853) (lf 16980549853))) (node (node (lf 8486285992611741450374) (lf 1080962877555081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 747672307484598280) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 639588120148426764) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 9076843010646034153510) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1613957) (lf 3244331) (lf 9002902914162754109482) (lf 1613957)) (node (lf 97318121824393) (lf 981886984287633466) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757857351) (lf 765688905285771276) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 8560027917512914272268) (lf 1810641) (lf 1810641))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 7526983229984559317008) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 90163309215777) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 6272640660667535507470) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429905049) (lf 819744752043212816) (lf 14429905049) (lf 14429905049)) (node (lf 65425170161703) (lf 7527172385566955733016) (lf 65425170161703) (lf 65425170161703)) (node (lf 14631485652) (lf 108858899480609) (lf 14631485652) (lf 14631485652)) (node (lf 13798732086666477846582) (lf 7453250302382673575962) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10551960982613844549646) (lf 837761900606865448) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091053) (lf 8043681228427855724584) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 8560036922513145774088) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 8560181053094384680996) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3473723) (lf 909835981346619442) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 963882481382768716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 765690004797399054) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 7453250294686092181516) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3309933) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 7379508356586416799760) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 91270270042150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084542638) (lf 891790796242960398) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 14564139161) (lf 783715955561054232) (lf 14564139161) (lf 14564139161)) (node (lf 3825541145) (lf 7379454319987958022172) (lf 3825541145) (lf 3825541145)) (node (lf 2007253) (lf 6051162634893771505672) (lf 2007253) (lf 2007253)) (node (lf 66528306077753) (lf 9002893898167406329882) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 918828892922937388) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 7527172396562072010796) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1098953083654127624) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767399556) (lf 3162439) (lf 891820485607211076) (lf 7379454317793767399556)) (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1157560353694859278) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 7379400274593406222360) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 891806195512819754) (lf 13893198023) (lf 13893198023)) (node (lf 64329148440629) (lf 9076689875064563744782) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120407194837147) (lf 774708756574732316) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 6862945487022662680606) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827031) (lf 7305550239107557474312) (lf 1827031) (lf 1827031)) (node (lf 16980336827) (lf 9076897047244492931098) (lf 16980336827) (lf 16980336827))) (node (node (lf 8412526037914533249156) (lf 1080959579020197934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564833) (lf 9371927876426256826426) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 9003056017858387312648) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 9002893904764476096550) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217805837) (lf 3408207) (lf 9076843028238220197958) (lf 42334217805837)) (node (lf 103915460010125) (lf 6346382602065745772560) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246156383649867) (lf 909815645750247450) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9150666052579048063176) (lf 7305604285601620901902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 18388238362) (lf 3473789) (lf 18388238362) (lf 18388238362)) (node (lf 93091568025198314593337380) (lf 9297870665461944008728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 111059332055090) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 8560027925209495666714) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280076) (lf 819744752982736926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 9076491713382424199176) (lf 5973286937) (lf 5973286937)) (node (lf 1720445434923499614) (lf 9002776810074652622884) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 26940786663461) (lf 837769597188259894) (lf 26940786663461) (lf 26940786663461)) (node (lf 178126521434181) (lf 141296371384328) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 6125012663782550487052) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 882798990016790570) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p39177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433442f516d8596141436448f991f623e28b5d0ab049545a68b28400a2cf192c340516590ba458e40481cca2c32fcc0f5515f900e457644a885a8fcf1ec43f3515b80d242fa8acc3fd22af18cc429915591e622928a9c06902e9454632a842ea29f06840b7514d8ca61ae28a5c0630019438e24f90e2a293127c13380d715651ece47987b298e71e6c3cc87630b5e0fca40ac81518e6108a8a3c563085d4516034800c8bfb1e642fe862ea28717340b1818ea2830efc0b381a8a27f0b540e78234a27b23a4424416182c20032892c611224a14c23c1c6110f06240c44b5133836e1734899513b836e0e4c1dd83f4a1370fac1ed909aa27319040ef5137816202bc57651338be618ba5e6c5090be644cc5e6862f090a162c20b46d18f3e14543684c25984630941fa51358f3e1b42899c5c70b92105a898c48509dd2c5657b80ad1629211e42383d6a15318cc8548248a257139c3174bcd8a1244ac3174b87970e02c40578b6e970f2e1c0568bcca23b44741eb512f837a06fc11a512d8fde0d943d78840a2571134277512980c6027a594c7910f2a2ca2451c7b1114523a63d588e8a21b18443f588fb113105ee886817a85fb0e9c17e5127836e175c04e818ea24b2264441c8fb1105227e3d7889f0c21448e30a84eea23b2114481c90512050bf61bd833105c60f5c88e82fca24323ec419511f86060f5c88ec83311f6211a88dc5910ead446631f8414a22f19f43ac4afd95fe1b8c57e4c1b983630641fa483591d620d288ac1cf22270e5c18951118ca218ea887c647097944363f783d70f5e213265dccb719760fd2885cfc906c23eea884c3bb06ed43f60de83050432077a86fc47f2187437c1254d398d1a3ea269ac63321fa07a2699c0bb0f92218a696c6530c75349640787c991be1f2268bc7890ca61cd241dc90510751e1e3c887869a1f23ec3f54d0d8f2e1b1c685c3d7119623344254d078f261e5c3514cf98a7a1492679c611111a241444b4c9580ca09e404f4c8b8c8a18ea444c905111121f6482887c981f206c45cc8f311711e8640d87a111721a9a433cc0f0841207e44a88668f4b1e9440f4c85852a093262fc023019531260f48bff83962fce879880a97cf04dc0884bc98a7a148a411c06121f11ea63d488228f47208c1fe87a910b91886347848321be09321f9cbc90c420fa41f0879b0f321e8c3b283770ec6165c0f1879f0c320fcc1f7832d1a1e1b4c68685ab17ce0ab40d48c4917e61e9c35c4bf38f3a1e6c31a86550c961ad4679870297cf1e7c3cc86bb17fe1afa310c3e907c21e6c3cc87a30eca0ddc0e087630b2e18c43cf86d70c4201ac15686bb0d7e194c32a864b099213946928d331a5a33e42418627a1aa1082310c7a307c218641f981a90dae078c1f78bc9065a317c36b879b0f321d8c2d58d2d0daa34e43cf879d0c56189c31087a70d7218d432a864b0e0634946998d350a76133425e84651a2e2fcc5f34c818f52205263dc815084a31ce3d488688f471e8c5e4c65321851e8e0f1879f0f361e6430c83f307de0fa41f0832d0f4618d435c86bb0ec61d941bb82ad17911f1e47a87c6979306a43d3c62b0c3216ac2778563006604b23d1c79f0f361e645e487a70d7e0a343b187a3063a03f464a4c65899a44223d1c1ed101a1e8c45380fd191616ac640868b0c651e9e3cd87990f4e1d8a607c867112a204a3d3c5ab0f4d2fce2188437087e345c607801508251e9e2648bc907c21e6c3cc862b0c320fa43b28377038218ec32a864b09de01ac3d380fd18f51e9e07e8c95190a0c743d38421086e10fc639910d17e51e9e43387a7102607ac102802b18ca340600e800c99f310dc21f8d17221a303a5e4c79b0f320fa41f087630eca165c1bb81c1179216ac31d8bff8caa192c5ff8d0697930fa41f0879b0f322f243b283770ec61e74381879f0d721afc32a864b055a31242d58cf39a16341c67c862b0c4e1884680853b099a33cc23284bd086e2f9e24e8be09793343c3cf879d0f361e641f483e11a1a1d8c3b285970b560ddc68081c10c7619543258cf91a0e1ce45ff86bf049e0ab46248d0b099a43c45e4869d17cd2ffe67c8d01038218ac30c84c909de01ac88588710f4621842108437087e33cc5ff910d802a42ea885c4830d16342a884c68b21d343a4319487391be21ca404c7a91011441e0e69105a1e6206a086c10d0019440e012800ca203009411e50ff8c6643f640688f5114d43ee10281caa1f3006c00650c38f3a1e6486150f7803a045a87ac4a321e143ce47987fe8f7b23cc3de50f18d1643be86d8480a14f429c439482d918620b2876c0e3004643ae03080cca1d322b4873c8750905439624e90e38902438686783fca1bf208443ac89510e9437624e8480a1b721d431987a711594366030802f0019435e21290d5a16621c2869c49d21a3120420090cf90de43364798852a1971e743cc85610e5d432603080e30199431e0fe81e8a18b0c540f650c38aca1cba860c81d0f4620340f450bf8056003285ec0612177008c00650b980c2003285bc49d080142d645390b391ea218240fc81f049542c631990a9049942be46f881e915322a431950ad8ac6149a855c6332153207c853c8df1151429607184c2a14707b4850c81d213f23d4406509d8f3e1e6415486baa13706fc0e082b4a133140416486650d8d) (ReplayFast.packedGroup 6 0x20c642188308f87210c3e147bb90861eea3e0c8950f811ee644a87b891032334440487b919a21ea413c8cd104d222e475888a910b23ac442488f91f6223a43cc8fb10f120f647d883c81ff241407f488d920a2232458c8c311ad22b646f88bc8f7f237c3df489d91ea22ca3dac8f50f69226e47988d2913323cc4584633915a18ca308c89d0c21225e44d8610909b2264308484b912e18421ebc84d07ad1f6e42583d681ff1f6c07f51af8f3e0fcc8d74199835a06620cdc1ad033506760d6819c832f06b40cb40df8366037a0cfc1ad033d1b2628086c8a26317cc898511b8f3a446a8f5c1bb23d5479e0dd91e690db006c43651bb804246ea89cc1bd2271470e0d991c2a2db1e5c8b651478066451a8a1c1b7228545060da9140a27f0d3489f4c958032325288ac34d222943f600e90fc81f706ec07d40f5837603d207cc1bb01f103de0dd80f6831f06dc0c742578382095a12ac1c104a949763478480a1331e5c84c41f7837e07da3bdc79b0ef51d663ce875883f306fc0fc41fb837e07ea0fac1bf03e91d5e3ce87568eab1e743aa47538f3a1d4a3a8c79d0ea107760de81dc83bf06f40ef41db837a076a0f0c1bd03c106a60da81a884b7070412d425d8382097212cc1c104b111ae0dd846aa24f0e74893519d80e6124a84ec65721392126012919c8427084c1eb8849102f23ac40b525b8eda1da292cc6c31147132435e484f87ae1844451884ea4af165c3b5525583ca0722422c3d706ca20ec4225253908a0f5a928c3d710a2213a927c65509d600bc217524d8d861aea925c20503d547ee03491faa49312741fe52478a520ffa85dc1c121750a6614c88c5104b2414412524580464702921c421248342cc400523f8136464a91ec7ff039122964528632a477007c006523980d60a9c01680d2a3a7070403591d2a46f45bc2115235809a0322919d0d5090548c6018812ca45f0704153802d03f5214e42f88f310a548b68b88420a45745bc1fe52298a3a1c0a913c49508fd4896007914aa44710dc1fd521585f2071a315c62b0f320fcc3cf86b90c321aec15692148f9b210c3e647cb912a1f2a881c0112205488621b885f219a0fea42dc89510b6100290fc0110469487639c8720a437082c0f552198b5a124a90bc279098d4856277879b0f3216ac3b15213884a4846390886511c3230c470520f84164752906c0270019482e0fe8d34a41309a41255201893a43c28aac4cd23ed203640688f5100207321f9c65707e531a60e687ff8c6645543ff43f3a4021e6c3cc876506ea0fcc634486191ea2182903c86703d9481684f8854a407455c2004cc38056330a900c7990f361d8c3b283e907c216bc1bb51ff903e1092661c1a1025922ae455863298d331a407e8cc2a3fb43fc0f551fb8056068406951f98992120a8fbcc7b03d922be4578632914f229c31951f58a8e10928f9c00f220547c631a801b082521864308420a1bf1a3c86f50b5886e0ff2568c061050d2aee55d8ad101662a7a5f2c633216a10825f1cbe5177e1a6c5f151ef970e2b3202fc6570569017602f800100b904d60d7833f026947b637d863a8d931e5c16486650d9147ae16b80f68283050408a446b8a320b7c07c446988d2189423551318a0e44c28f4c50f0b9218ba363c7970d8d479e28b80f6a3cb0afc36251e385ae0a1a8f0c38d0ee9477e3f987dca31f005431f918ea3bb184c30b84c2a3b716142fb85090c5d12b61fc84fb0959469e01580c8a34718448d3819e8ffb066c2cd91a30ff947662ba8130a273007489c4181836601ec2e18180a3af14fc29251a58686160430891a50261475640a81eaa3a70a9c12e50cb8cb2432a465c8cb07fd474600b914aa39f005c8e6c0650019472e00b8114a393158c21651c786820852436c4b500ce02823ecc7d910a221b28e2c8cf0faf22843eb51c38596141406e47e591de22843f28133836204ca224c5010cc215f422451c1802200328d6c0370f55340631e8bdf8c9a18ea5c7c563024d2e0e0de8d0096b706c41a18581026246b43a247ef91421fba5a7c6430c752cf65c18b5b169e055c59e4b83971e2e0c0a58bdea37f100c26347b18f621ff2685c6630682342c3644b8f82a205245c751bd88a2015a429c853080146ee3238414a37301b400651b7835e06028dac169001946ce08e800c8fc323ac3f051b190920f5a89ed13d07ad46be3cc86b88f5706c43d551958fc223ac3e947af836223bc3d791949073241441c510d835e052c2f1910d02fd46b647791ab91421f928c0c06d230146a60de800ca34f1fcc44b51a58fc223ac44d47d58a5204423d6c7ad0fa9468e3d888928fe724143f951a180e600328cfc5630a45237647a88dca33b04dc095519b80ce00328afd15f07fd46660de864503bd465e0858702a32b1f9409848338dc60e1c1808745106623ec4735193806200328c8d18b07f9463e2308412a31b10048c5d15f039542ee03590baa3131ec43ec5187a16a18ca181c30322421f7a8c2c645062200740f0518386323432853c633214e11fa8c0c02d001945fe1fe88cba2be07223f5c7eb11f61f7a344c7ad11951a1e34486350d0d11263a2844911da21ae466886a90331ec440c517d803e105a8bdc033001945e600b800ca2ef01c400647ab81c21f4c3d587e1026545d6049800ca2e7108c8b8c3ff22df)) (q (ReplayFast.packedGroup 6 0x495c29385470e460c746da8e4521923af296cc28d226f1af426485270a8e1c8c18e842520653326639828d25ee44dc2cb84830992332435e863525b210c429e8523082e151c00d801508463522664ccc90a7a4be2664c6d10a2a0fc46648d06a26f44dc3b55255840a353289bc77d0a4e151c92a4d078b42169c317440984d24c6445490af04920a341258359114a43cc45388dd0c66207c456887325764af42048fdb1fae38ac9478d991a0e165c239876b0ed21df43b686a30a4e151c38e86610839341e45488730906319426490c91d45102645488ad215e21cc95d8495257a09a41258359114a43cc319881f2646341c31a863907e6104c20b84090a3a44da683c269114a43cc4548873215e22b495e932325761254124828d04960d6445388dd1a0e104c20886370c8614dc29992ed0ed61da429387990efa1e2c3b6877b0a8e1a8c1f383a1073e1c74361862f03921af426e850d0cc602a498752ed8a6614dc13493230b2e169c24184c9235e1af497693250c5e0fc489a53258a321b3c02c805706a608da976d2eb099a4ba441192eca647006c00a81c91c6208346a051378b0a151c218876b0ed21e2c29285370a761dec1f3862f08b6108c9754409886222a445690af10e64aec24a92bd114a226c87988a7113a4c4498b84730a4e16bc2d085a70a4614a42c58409001a4c8c41191371c614c8e238824100ea4c84317845b25d63194974532187e20f9c0db81bb050602a292bc4c90d62495c2414d07915222b4857887325761264134824b04920ea41468359114a43cc45388dd0c66207c0e391af0d7a1b0436186d10a2a1e2c35183f10eda1da42d0862f199314cc412c5850a45071e2188d0708e2132428484830b2e1dac3b4877d0f161db427786a301560afc14d8825118a1b1c2938547083a1c74664873d0cc6494c0e382f71f954c7e3b686bf0d861a8a98ec53b0e15489e31f844f258a10ac00284c9244e104a885d10b1e154c662b19318a6370d847e753198caa10bc26488a910e64c5e24193158b2e149a989d0f325ed4c4629d8522a61f37d414a8e309bf338d414a8df886130c2438442258ca208928ffc633099a47fa93ed27d25090896112832303f14c360c3816ca50700d432e873925054c2e40f8422a6130e843b4418982de06dc0c4862ea60f18f431d527b915249ec4525305851a07f4981c03103ed4c061fe808525ff1f0c42e52fd8f52092297dc44b08554be600f8410a5ef080c0e452f5802a4462979c50708254bc624a84a30826006c70952ef8036105a976ce31251e3502975cfe3251e366a95dc26925754ba6754928f1aad4b9e3fd83d6a5cb165c24152e3899213ac96a8e90a50b42cc46e9285084921063fd8840a5c33e1496fc31d03d94b7614a81ec8527128424c92db03da07ac1498209109d4b6e18f8317109d495692a8722a5b3007c20952d7910218428c3d18708454b5624e90a6a5a7455c92452d18b0e1d52967d099259b1dcc47c88c6a5970d640b652c985f20732963c59725614b1631f863aa58704dc008805aa58322a414a90af04914afe21b8422a57b09b425192bba562165c24052b9852a092295bc7210e3a1e441d991f9a3f21e1295ac13700b54ace21f8422a563092c353835924b54abe2189248a55b0084323825f255a07f40ee510d8cae1c84886831503fa07e2956c4950d3a104c218866ca5570084323849523c2104c2948431222d4aa62228d74a54f086c0ed52a58e721bb2951c4cd21ae11fa950c43108450dce34486c686db0db41b9529f8ed61da43c6877907e94a7628980f886e70dcc1fa529b8b2a045294cc30b03c1239e47388f90ee54a5e32b82a1042e07da94ac2f503b54a4e251929181ae0212947c26924fd4a367c288eb1d1d4a2e73a88eb1df54a2621c8422a21b1c74335877d0d861a7488686b8a50f195c0fd81f7062a1c8c3be86c10d764a062859280a50b1324391877d0d814a0e390831503f207f4337866b08621a74886842aa5030b7489a524d8e3e19ac3be924ca4ff08340e4527d862a07ea93dd0af21e6499293cc7c1104149de15881f6a4eb092423f86a5051a4962939c39f0ef549c60fd81f9051a07f4124926fa20a07223bbc7770ed149b614686c30d7949ae403882124c949a624e90e1a1c211fa933c7a924cb0724931c24924c307f414681f6a1f3018c87c525f8e72229c46e8720a433195464551f9913e24328f2c76d0d861a828f0c647082d476638e86690efa1b0c35c51a584da128c35351379c6a445e39c86e90d3219a247dc1bd11f54436264847e9a1711fc21884950825322e0de8c8a96b7018c0c18172962b11440148056920b128c23f48fb8032452a47ac6550ed623ce360859723f123ae266842491bf060c00b811691af1b1434486108ffb06b43fe48d38592342a0bdc1af02f523360d891a490671e4c41948c38b724432224c795089122f689b8b14916701c490c41358af604d2450c79723c905060088140912b1e545ad485183624762256c5bb0959210e3c991e08f3b1e7488b47458f2a1d123a1c7950e8505fe0d7817e82fb06bc0be47858f221e123bfc7910efd1e063c8878081b706cc06d47418f2a1d023b8c7930ee103860d980e081bb06cc06e4131836204c23b9c7930ee51dd63c987748d8b1e5c36247f190a21fc23fdc8a10ff5) (q (ReplayFast.packedGroup 6 0x355421f820b0cdd388e74b87391d35364601592cf1d25100e2ad88a51136229c44e909f0c66207c45488ad10e642bc0e392bd2576100c32586390c6a31cc23886a31b22388c6f38e1f222e4b8c0f55117983207f41058d3f002a016c02c8413082a163c07585cf23ba18ba711c64b0c7218d400d882323e2105461d8e970972173c29485330a7618bc6838e9b0f161ce43b1876d0dd136462188d910846208c2a38e970a46149c294853b0b2e3a6c88b925c880731cc45490af10e622b495e88a51136229c44e8633103e1a8c2018de71b22388c70f92c5000a326a711ce2325c70c7470b4e23983231cc84f81eb250a07f410585471a7e148c293801500b214cc0758d069b23306421884230a8e148c29385290a6614ec2cb8d071c46497422c91171c3d100e319881f0d4631cc45488730482100c6c8831d003632849718e8e9b2318cc40f86a3048222a44398403114e4bbc976801b18e6229444d889d213e07b40f59285051a082c2a385230a4e14a4299853b0b2e497424184950992106c99086bd222e341c9928d90a5df006c639863f2232104c29b8533092a12e424085970a4e151c942831d1942157c3175285a13e4a140f652ed80363a5c41192eb8c6e326629e84148807006c63984311932108c26485470a46149c29b85330806101c2d393210c7618bc00585150a2e1af405180a1059a4ba61ce8282a577156c1ad81c7115242bc43988ad257a386c63988a7213e4aec00d8cad259e3a4c971c8230c6e104c20a84b90b9e14cc683862f25c3157c29352bb914e427c95d8f9f18e6006c65692cf1d2601847c2831d03d607b40fe820b051a362422f845b01c6341c8d380550236149a967c29525c14aee6568c7308ba11646838cf8a50b0a34942455b86b6071c7b3855b1eca4a8624e9227915218cc439915d23b3120486dc5970899156e319855b103e1a8c0158e8a8ab722a443990af115a4af470988a51136229c46e855b21b63dac8ec85970a4e14942a385290a763dbc39c86e90e3a1db43be8762a3b3497463292f11d1618dc41150db8036326e29e91188ab718cc40f84310ab63dac64d8cb18a8e108a64dc431114a226c453889d115221cc293859724ba148c294853b222e3dba64cc43121b610722adcc991936117495084590a8e156a226c5250a5210021adc35b038e00cc22648f58a7610522adcd070a4d113632a844d228e229c84f88a910e642bc3e484c925c611fc2418295190a12840f680bb063e055c228c5e30ff9113645488730caa1ddc32a91c9115221cc85788ad257a19549138495089a229c46e889d086211442ad842f0a8e476439c88f50d3a19b41058d911a7e190c29d92ee91eb195445388dd113a22a443990af049609241ac828d11ea1df435e86c30e460794336455b8992109c98b444d98e632c470f801b093211342258d0721590d6e0e3835b1eca00cc2ad52578b5e14922adc49d0caa156c3bbc47f0992451a2adc65510de433495791c8897714e4292435b8066326c64c835b1ed622a443990af115a4af4709801b114e237444e86550eee495c23f84c9085610bc218844d0896151c2ad91d90c5e1ce429b84bb1ede190c20b52579932326c24a869d093210c433487391ede44de321912b8a76105a24cc6550856139c24c4777993632641ad8f6b115221cc85788ad257a384c00d88a711ba227432a824b049249d41ac828d092a23d43c5849908621134225862f1a0e1ddc2938f6f0a8e109c39c91d889331954208842b0a6e14cc26c862e86b7195431f844f258a00140048415085614dc29984d92255071e13481c7093a22a431988a510e622b48ae90f309021a9c35283fd080207340e485b3070e1b9c96741c784d20d6c89b81c7115242bc43988ad04920a5424c8025114a43cc95d41c78ffe0d6c89b8033038e3f5c319881f0d4600ac7515137a4ae44da95dd2f70056357292bc025115242bc45290f3114e427c015826904920a5497b8d6324960c746ad5137806622948798633004a207c97586a300564ba2351c4cd18ca1026855842486b71ffc98c840906b622a48578873115a126435150db890642ae2a393148d4722a43df8873115a09a4857824b04920ea41479257052a0a341ac88a711ba18cc40f92f70d46165c2d7848309924c3c97646a38c960a343b587690efa1db435186c3226d3316341867f06aa1d5224cc63f0c964aec31d8495000a14f420b435ba632102432f8269038e331445488a7215e21cc45688dd0496092495d83590752126485585270ed61da42a3877d0eda1c7439186a3066e0afc686835b1f9142ae1208269115242bc12585af2215071e0e38cc9917222920e3d0ab21b6192c31f863b000a09a4120824b04924aec95e8359051a0ea424a84990826105c22c845d0a6e18cc453881f11ba071c8d792d90f1618bc9908c1c88134c646648408a4af09a42518087010a46940e4847f0d4a06bc1c684f9040a08046864cc984d222a48578249052a0a341258359114a43cc45388dd0c66207c456887325764af424a8cc924ae165c2d7848309924be4987d30f219238141b08e44a61f39f41b08ebca5f309a497b824b25db35cc1b08db4a5b34c7c3b25257915221cc45690af257a09a41248295051a092c1ac88a521e64bdc45388dd0c66207c3b587690efa1db435186c325b2) (ReplayFast.packedGroup 6 0x43ac28c80e52269302e45388dd0c66457445488ad10e6195439e8fdb1fea127496a84c90d821af48a893170efa1b0c2a384310d421c7437083fa8e7b19540fb928704361cf42a38c7308591e9625d862e8e7b1af465593168e7716bc8564449a432322c32b8fdb1fc64b5426688a90c66132475490af10e622b48ae92bd1c620d6e86487a51b3d0c1e1ad830725f10d6e18381c7037a191c31d80210e1a1124454835b215e1acc124824d04be0d6494181e088930c4422444cb9d52451420544498a7646ec010864723321c241aa911a860f0a340e381bd0c8e18ec32b865507e600841fb82410e1a22a431988a7215e21cc456881f213e227446e92bd23c20d6c14a828f1bf2097c13581dd03c207f486e86bf0efa1e3418391e3255a11fc92e85970bc2149c2a3871d0e461e5439e873b0e724c7c21184cb087e112435085b725b6302c62c90c9186537e6146835b052a071c0de86470c7622a443990af23c222b495e88a7213e195c1f982410e1a092c1ac92d90f161e346fc81fd23c64aac0f5831d26360c1c76388231c9d4c6e010864703c20b5498d8287263a393a98dc6470042078416a81bd04fe208c622931b1d8d4c7e98f834d060e398c76e90c921d6039411e531f8042191c0f082d5263e0a1c731931d8ef24c7298fc6470042078416a81bd04fe208c76e8c4d263714ec1fa83550e11478e0f5831d1d86208c7254df9838e06f4323863b115242bc14a8873115a4af414683f30042090438681dd03be0e5c183931b25564c7c6fc91e3019a01a470780fd1c9d4c7e1cb8021037a09f44118c5b07ea452c1a783450352049298dc021037a4c6c6fa915b1c1603f4725531b804206f48a58823258f3a0c07e8ec286b7071c0de86470c7622a443990af23c222b495e88a51136229c44e8633103e195c32a80210e1a4b1c12f81dd03c207f486e82f50d7e0c1c98d835b0e724bd434d866aa58f071c0de86470c7622a443990af23c222b495e8633103e195c32a80210e1a092c1ac92d926364aac1ad853b060e1c2c3ad852486b73f9c71a835b10463ab2955c8a51136229c44e88a9115a42bc0e392ab258e43c2183c6470a760c1c8dd852522361d6c381531b9fc638c41ad88231d514c661cb82cd07e94c5e32a842a8ab7195c2ad52838ed61d942e58e228ab74a0c39c85470ab54c3e39c866ea5fb1bfc3b45185837a4612375c25f093a1a7c34e905d1ca6418400c87390cd61bac94ac1fd25294bd639c86eaa417482c97a50dd8042191c86e82dd08264bee2889134a5f3482c0e380210c8e4bd60ee825f21514bc6251849d1c894bbe251849d1c5520464708810a49b194492652ed9d7a10e46ad52e9826e0452971c43f084133ce679859aa59f0c540f552bb899a11fa946c13700ad4a2e21c8d78a50b45741fe51e18042191c26486b108fe120c24a859723c21dac3b18359072a1744125877b04be1bfc0f0527d8a1610aa926c21d03ed47c688e8784a3bb111492450dd8042191c36882dd05b207726c8c6bd05be0332655c2dd0da1329e00c90b8983309b404246fb865a049233ad2fd10ed102e98d8f108807118497a40a98ac6451c21685090151071e0e380310805101e29485248807101c0e38403081618cc453881f22ba1bec33a85970a4a149c294854718321a8c85b86571d220ac493e46758cae06fc31d8633103e22a44398481090612742648f910d463a4415881f70cea1af237dc657037e18ec324853f0df5306685b8f908df7229c46e8633103e22a443985250a46165c2a38481250e12741588f910d463a4224cc00f01ed102e29e840a881f1ce42a4440b838e195c0df8403080e4b1445388dd0c66149429185af0a8e4a1c158881f251603f49464407838e100c454863310e64574203840b0cae32942078529216e329a207c525249a165c86e440b838e195c0df863b080e192445388dd115221cc857919f0df636443b4852706b2151c126828d250d101e0e38657037e18ec45490af10e622b495e84030482102c29b8533081a103c2038d910856306424c440ba3ba14942cb84810906125426491af085647c42058c19a6423062653c657194a06fc9628ca71956158c054c42d0a4e115c68340a58152000c052524d994e32ac8f8c5250a46154468351dd89b24bea8bcc76b222f1d8c1ca877a9c470e6c3bd4d918b2e147424184c922a1342e1a5875499534ba40504ca589b2114c2154403838e00c420181c698e7132426c8427090611bc2cb858b0a3d126626c84990bfa1e6c3b147a5887249222add151085a1324218847f0d3a19a22a5c43103fa45fa1adc4cd06b5152632b81f703f607f418a924c889b1e9440144038cae09a493d435b9a1610820e3c8a910e6071c24e84810b2e18cc149d15d0899071e2ad8633103e0d6c0e384031f221a8c748802b115242bc43988ad257a3864319881f0d463a4403082930c7245e2149c293063a3e0a149c633103e1a8c74888a9215e21cc45692bd1c32329465488a7213e07b4942828d051e151c2a585490a4e165c2d7925d09063be426490c91b0e0a4c1ae826b0495100e2ad835b038e100c453889d213e18cc40f8c73222e18d43258d910d4600ac0008c3b1c4614ec2918525082a105c2aa855f23d1445e00488a7113a427c319881f169e4b146c886a30056388e74b8e23004a)))) (q (q (ReplayFast.packedGroup 6 0x4d3603384b5091d4d2e29f8522a69300ec3d55347899a189a653c02b194d4d162a38bc8a68715142325341806a10b299fc2790032077299ec01100b14cee01380130436016a996c01326594ce60e0863aa66f05fc99ac7e926671fcc0cd533191362292997c20503d14cb610d81dca657218c21050cb8da618ca315d0cb0c5542a634790a88ceb1a3c33a5329840a07245f9cbf303d14c9e64088b6a64b1a3c85846758cea11fa5f2c43717c91c7639c871ca2cb45941fe521d8da648728cfc529233d4c8e01491c0a643004485d526fa4de092a98fc1a1019120ce19e8832909b23e4426531da2da47148e1531b8a524c568ab83fea5f34be439150e7a1ce208297cc8e111554b6e037837504b94b662b5842ea2eb026c8ba52bda2c20722958c8a7113a19ba313c62708fd4abe3dd8868a55706fc016882292171a244855295843649d2943c0df068616043e987e102654a0e21b917ea4eb009c0fb520b82ee043a8f2c2672479478621b91e0a3c745bc21051e1a45610828ecc007000603dc07a82db00b546be0c783990229446e2e98393031d44360d4802b2371442e1ce8286a1d700d40fd50dd878e06a2335c7390cd543261e08df986920cb2681c0d5010932ae3e1887698670a549054c0b89021dde0a880868dd709b48b546e9863a07aa350c3bf06ed156e2a385498a52148a183c1c7037a0c1c1adc641061b192c31d4307860e00740e34307861a0c1c0e3835b115242bc124824d0a92156c31a920a8ab7071c4548873114e227446e88a5113642bc124824d06b2156c45692bd0c6645740de8c8b0d421dda2adc25f0e721ba42cb925d0d3a1a7c335929525e915261ac88a910e642bc45692bd114e2374319915d060e156c32a86570d4215222adc359114e2374319915d115222b4439855b0d43127424085970ed61da43be876d0dd61a82374c7390dd11bae29385250a8e14a438e83fb8cc20fea2adc1c719160d644548873215e22b495e88a51136229c46e889d060e06f412087770e72156c37485970b5e120c92e910b0d3a1bac886841b0cd11ba63b587690efa1db438e86e90f4b151c28fc5290a3d156e45388dd113a22a4439855b21d51dde72d903b22960d8479f44cb8a8e102e2d7852686b70d6c18683071152229c8578873115a427c124824d04c609ac1ac840b093a4b5424085970ed21db435084f703da0c7c18e83171a063432205c1ed063a40da1adc30d060e102c32a86571fb6127445490af10e622b41268481257a0d642cb835b08931acc3b5440b861a0c1c0e38449093a22a496a90af10e622b41268481257a165c264849d06b21da43b686a10d861af40de840b099a30cc26582b11d860d84741440b893a0d643b4876d0d4e097c2058e5f1c960d8439d8e0a881706f48a5840b0f4a1274605886f0eed302e158929706b212746458471219a22e460592830ed61d940ed85a10eda086c3bd86a107421b0c35c84d901f212f40524c0b8d6e4abc98b47a5a0820d847a24449860e071c18681bd115242bc43988ad049a4af472b914b1e760d8481b430d838e112400e830d052a22a4439863322ba31cc0e381bd060e22a443990af115a4af4655873d2172391407e8e048e7b3af4207c0fd1cf90c364548873215e22b495e863322ba0a3418381c7037a0c3400c8013081e195c0fb81d70c75103e71591dd1a810c364548873215e22b495e88a711ba18cc8ae828d060e071c186840f0caa195c2a4849d25aa120426485971bf21df429385250a8e14a438e83fb0e7210dc7f345498c66207c0e381bd18164322207c1c7060e0c344548873215e22b495e88a711ba2274319915d051a06f4120873d0f4a152424e92d523ba49d424084c904be165c36086bd0f1a1b0c350876d0ed243741bb83e5071e0e4c89a81db0a2214640fe80a50cda10dc20750dd837a45148a591d91a76086c0fb4549914e237444e8cab0a9243266558defa1ba3f22655d145229637ba3d2c28d038e0c1c186873d115221cc85788ad257a229c46e889d037a090405587a5093a4b5424084c9099a02cc05885970d821af43c5878d0d861a843b68769081e452c0d4837707ca44d42888519153d103e731840f1c591e964548873215e22b495e88a711ba2274319881f038e06f43d28c0b0a93152439c8f3f01fa40ea3d2d14b0d46394a39ec8a910e642bc45692bd114e237418381c7037a1cf4875849d25aa12042648597235e1b0435e9151262e1e2c2a886d10a2a0fc43d2430d915221cc85788ad257a0a340de82410c8a486464586572192446c24e92d5090213242cb92b11bf2097c3c681e1061a32ac8ecd145229637a288dc1bd21d73f24715914b21bb03f478550c9915221cc864849d0902165c8eb50c98c66207c605c6a31fad112660584489fc70e3c1bb4df98d7e47943b14cab86ee4bf42924c0b838e00741838295038e22a48578873115a4af4319915d037a302c639c49d23b130ce8a2914b1be9302e72b90b91d9d11261468307038e06f422488a9215e21cc45692bd18160d6c32b81f70c76075c619435b8c6645747ed8fe31c624b5426684c906b63aa2619c1c7060e0a342248c0b115242bc43988ad257a229c46e81bd18664a1c2a388a910e631cc24e9315090131ce72b90372296316607e8f3a98673f6c7f18e3125aa13342648ea90d7a) (q (ReplayFast.packedGroup 6 0x7c61183ed037606dc1f383f107be06e442f8865219a20b458c81fd162601745428bed167e5074a10801d183608341ff8c2f0a52194408982f50626308431e82f30d0a1b5c3a38c34963342cc00f8c23162f0fb41f383f107be007490f8c1a962706ec0dc81fd007201745f6417b83722cfca0e8b17065605ea53cc001000606ec0da84c9015e032c608417b837206dc56f81b515e6508458c81bb14f22cfca0e8b17168e2c4c0f78b03058e30845918be9000230d436b81270a8e1d8459285630772309c2118865105a0bcc07e8385067205eaa10c003036a06dc1ac814902da305290fc1b70372200442a9420967f007c611800107da06ec0da83e707e20f7c0dc8c1d167e01745f6801d1836080c5558b61168e508c0f3d21f03cd508e0db81b91026202c8ae90f328430ffc0e5941f8a520bd40894b478002000c0dd81b5168d2c8e0dc81b515e6000c0db816f1646052c60a541d800206d40dc921f862a04925a3c28d015a03246084b3f87da0fc400e921e966700dc1f681bb036e0fc40dc8a8515be00e459f8b33168e07bc00e8234968f06e40da800102492cce0db81b5166606ec5428001000603245a380ad1821506e22284371805502e1a6834503f10346222873907fe502c33740cf819e001c068428980aa016c28b91ea850b0a141f28288a603127c980541987d60f8c1a2828703b5505e02d80550b0a145c31754158596141436351958266465406f5413815a0ed40cf45d58baa12f2a08c347059e07bc11e540f877e06a42af85f50a4d50362c58583085909f613e827f07e9502e8ae88b4a8131b4493e9134a4ef00b432b9276a80f1944341540589ca123aa01c7b300895006018832703f54ffe10d8013004e1904328924d03be4cb41f0c1f907820d141f0532b8f924caa262c02700264ffc1a78349098a077a9ffc05523ce4cea9fec46f08594fee1e5860103514f5601392a7068a4f529fcc2590006001c9fc81f6a503195c94053f98c6a07720fac27503e94cfe12d825d04ee09d415283f484a308743208003000e0774128924c83eb09dc328821d0c82093c92681f500020eec0ef834507e9212e13c825904b64de499f4599909622342cc53f78d724fd636093f385a644d28f4c5f123d14fb624f83fca7cf17ec86e533f803209e499f93e727da07829f8c84d0ee54fbe1468258a7db0e3c16783f48f8b1ef43e253eb802608b40ef53e9888a0ff29f3c27900324cfc1a681e0a7cb035c02253d98026086c9ec53e3805a195c15881faa7c34f4c02253dfa08210e481b53dd8b9e18ba9edc30b270d4f660ee839703bd4f5e01a842ea7ab4cb410d84c58c6a07e2260c4c50c3e1302953c013254d4f4e3dd885ca7a310e41fe53cf86a60492875c65d21d54ea69d4866ea77f01ac153802d0cae4efc8e953cd8b56149a9e5c29d05ba0b640fb800704b14f261139274a78f195c36053c58b3e18ba8f4c58523d14f0632e803527814f0e1b5825aa78307dc9de825ca77f07dc9dec25907760d1c9dc53bb84ba4ee412c53a78552195c9de93a7077e450412c803103f607dc19193b8a74f0aa432b93bd274e09741e193baa77b17fc30086c0a77701bc0d453b985aa0e441fa53b7843a194434253b1805a4ec29dac1bb0372009c009821b00a94ece0dd81b527630a9c06453858cb24e129d7c49508014c4e989880aa75b007c08853ab886e19b421093a9903e22d29d3c2a90cae097400381faa74b00948a553a38b064e862fb862ea73f194c3c4872ea5031aec360928103ed4e762d58490a737127423f5399a13e42cc211871703d54e5e35c80c50d751ca63948d0aa71b1a6c9c653958b0e1d5a9c9c64b260d4e462b285228f3b0d543ce42119032494418c8210a71f0e9c1988846a71b0b1436251cf8382473a9c5c68d04912d0e5a1807b00fe2ac25a1cb4300fa2a12993c20b0cde4c9c0f55389a60e1dea9c3c18b002e043a9c2c03325b11fae3f58130a70717ec8a0527984da306493c8248a70316543ac537f803a07829bec6390c6e1a029bdc5ab0a494de60328259077a096a9bbc5c90b9e149298cc0a701420b5c07c43e187c24c62054c3e101514a7e1f0929e83130f840c44d0787c2341a1b6c3e106d947a61f091e8a3b70f848ed4bcd87c22f32899c3e1226544ee1f0913a8c5f0f8431743f587c20fd29bac4950992123a8b1c01d22b5113622681cc91b3457446c48db8dde458c46d518ba3160ffa9b9c027043607e29b8c9b1135a1a6c4cb47838bde0ee43c1536f87721e129b6c9030f094dae2d7816ea6d32ee45a2814916d149c605780ad0ce947363b1816b0ec946a60718056a13b0dd412d4bb38d321a6c5d947ed82fe470c3d687ec97bb0d0c2c0874316b31b1c3d3c68911d91e7e10581e88f3707048e647998d8e471406f462b803201848d44619886210821f9c26924e10fbe2b5832c87d32f740a48b5887c31e643cd83e10b5e1d8a1f0c7990f361d941f483e106ee1e643cd87630c321e7c1f986bb0d720fbc1f0909d055a18ac0d4832d0f4d4d9e134849d22fd4d9603280a28fb31f642235363a2ba0ffa9b0c0630306029a9afc49d07fa4574345863299933324353517b802e18dc8bd535d8cca07229adc8ad0d494d660fe828d24e94d5e4298424a6ab008c8a25353840647529a8c0710b5a12429a7c07304b9) (ReplayFast.packedGroup 6 0x6ec0db862d00ce21b424984df08c907ce0da898103762a6c316862300ee01e41f484c716ca2d3c32181f30e1120e63b58789032606d40dd8a9b0a0a1b0c5bf898103722bc45be81b702e204d4644862907da0f9c316862318fe1da43bd819519061d5c5c083430b0219845bb88e716f2130c03b883891cf06d44c08473093a2dec63886b1169d20e60da898103762a6c0dc8af10c5218b431184bd169e19548d6846c8e4f0a340dd81b509921c9a0c9c76b107206d40db83e70c4606e492d88e7131e2e2c5c886b103261dea473c1b50c5a0fc489a86ab130e06545c6484f87ae211e3f7817c907304d40da81b702e2496c3b584c9037606d431683f1107244d435680cf186e211c55480b116e5211e0dd81b507ce188c3bd8847016224540ca484792f64e4a41cc4c9037606d4553883916e21c9e06787269073188c1f381b517221dec4c781b9036e1acc0c947e19a1e05f237ec1b7037606d453e813502e2496c59d876b0dfa1acc3588b2d019e2cd4393c0b1186d1bf631183e70ef606dc0da81b912b6064e0c991ed0225064e37e863a826b064c0ac81348d531dec3b443e9836a06ec54d81b7166218b4311807700f646fc5bc4193826a06d40db8193029e2cc20c9c155026b06d40db883916fa064c5ec813507720ed459e86ad179504d60db8839169a06d45be8a1f0c5a0fc40c98bd9226a06541f4838d0b8a06e458e813517b616041a186a903762b240d58727167a17bc3c2890d121e227c92884f9057a2f543578bca8e4f06ec56481b516fa06ac35686ab17962f5415e85ed09f2213a1c2c5ef26dd0cfe4738744832b0f9c31193930ef5064e0dc8839163a04d45ed858106861aa40db8b4d03762b240da8b7d07da06ac1f3862307e20b2c282819507d21dec0c9833f070a0e240bc8bcf177a1eac37e803700722e640e7913f047e0a0c32893388327287c0dc8b1d03762b240da8b7d03260ed41d8928717962f449c98037007250445cc433f85961f820cac2cb0b020d0c1c6833f032a1f8219fc5c50a0a233209ac6a91072287c0dc8b1d036e2d340dd8ac9036a2df431483ed03560f9c3118d0b026a0cfc19a833b17322f445e794330e4e2f6459e85050bde211c3bd87550f3a0fa43868bd30b8a15fc3c1484783722c740db8b4d036a2df40d586d90df21bd45eb83e90b7e15ec9f846a99072287c0da8b7d036e0f9c316862307e21e5c3c8879317b22cf41f491350d524e2209ac839287a342ca1b81b9163a06dc5a681bb159206d45be862907da06ac1f3862307e20f5c42391b10fae46ac59b88f9102e2f4ca1d8b99007204d45eb94390ef61d641f4865f0cf21714421821517b2070c282869b01c22ef403b828aa87720e4a1e8d0b286e50eaa1eca1f036a2df40db83b907622cf43938bd09a1706dc41c8b4d036a2df41f38623070a0e345e78d0b07d150ee0dc8b1d036e2d340dd8ac9036a2df431481ab07ae211c8d588f9166e2f4c3ce943917ae15ec0984b37a35615fc59b54398db21bcc1f485c50ee550de0dd8ac9058e0b2c5cc943317b1342e37a877a8e4f18a41f687270eae4e4c6854b37807604ca41cc14d107107ce1f683e707e2073c141828b046e01940f9825c907306d40db8153166d0c8692988390641225e44b9435911615325bfc1bb036a2a6c1658b7e8fcf1f9c09854338c5a0fc433d9134a8631eb43ed52e7866a4b9c0cf542f837606dc1f383f105060a2c032801b014150b663f8c1509463222a15c03103f13ede36b86d51f6d50a613381c8a7fb4f849fe4ccf826e009400885270976157ca0b4c07886e461a5fbcccf180e08145fb4ccf840608346675427854e07daa12c15f284717340c752098d1a4822a10c2ad04b945468a891e9262d507619593e2a7c310b4284842e889b18c422653a38d2a1bba99ad1eb0a1a146435f5171a2e2107a90fc4910a0e124a8bec26d09462a128a7c89d1001446632390c38a7a45f285ec1c1050a26fa62fc003229d30d600990ba985f0d6412d4c238a0e4ddc29393a30a49306e1fe847508412fce299911897db003c85e484187560d9c420819c97d306ec0db83e70c5a188c1f884bd014a2dd41414b8f84e207225bac1bb036e006405043ef87da06d41ef81b9006604941f7812696df1e248a64b47862a04a259fc05d00ae004c11b4b338056032a592c1bb036a317a270c1bb036a00bc27080ca964716b461b4b198862015a58bc20317e64bda567c439040645fa561cc7708722fc2560c43902192afe0da81b9171d2ac60048d2c950b497434790c294f34cd40be482d836a06e40038126905306d40db800d02de00945f8410d802e04323f0c1310fc246c23f5c5ef077206720bdc38d0ee504360dd81b5021a2a7459f941d16ea05ec5898b6103de2dbc000800301923044058801f18462c5c8598001036a06e43f5410d905a00040da81b900222fb45999421021a29e43f5c1270a8e107c2b18c26821b00445f68b33283a2cfc00e817b000a000400181bb15862ac455f810d159e16fc2bd8c2103762b041ef83f107da0f9c60d8a85105620a43da90f3008a073419f83890fd646da558c01117da2cfc00f8c23003a00040db81b905ea044c2948ab127c20ffa558c3df07e20fb41f38c1b037607f41068c2f0ca207dc0e28ab1049e0a02542c2f30dae0cac61a482d82f6))) (q (ReplayFast.packedGroup 6 0x27c003806100ce30dc63f910f015a02bc0ee847f10e221cc84f81e7024a31bc0f9832b192107ce36b88a883cf07f40da81b903ce319a0f8d3b51071036609a81b5036e05c40ca8c6d03263224316862303e6036463f84c324e201dc61b806118da49c461b868d037606d40f8925d10ee1ea4124828d234d07c6636868d080a49c42f181f10d49101645f88c110ea1ea423f8727049107c68e187cf0fe6066206cc1f3036a06dc0b8813519120654636868d03262fac0dd81ab07ce0fc423881f1050e01dc049886d18e210145f886fd0bc6138461b80ad01b20924410881b22ba22e420083fd0d4e16f42bb859889c311c434680ab09c231dc9e88857115a1a9c35288292386462444946fd826a06d40db8171080a2fc464481bb032a0fc41f381f1050e21b463881f3012601dc04d8c6d0d1a064c314862d0dfa30dc2708c771586119c9e88b5310ae22b435386a50b8a1fb41bf8bd28dfb06dc0dc80ad04922084243d15d0faa1002202c1b5036e05c409a8c89032a31b434683f107ce07c41438283276a319c0f9809b0126101461b86fd257110160db81bb10da18a431681b909c2008c8d48055046211920f8c1f3036a06dc0b881351912065463681930c5a188c1f883df0fc2305426388bb0f4226ec20281f1186e02b406b80af175e2fc45dd8487056907c6346824b103a427c0dc8b07137601b44208baf11ce2fc401c81e903e22e4a202c1b9160e00542028bf100762eda45dcc6d0fc230540dc8b11117621049c5881d213e287c00a840517e200ec5e04a1f80da2ec40dc8b11138e239c5f8803903d22e540f8cc6703e20032473c06d09ca2c9245dc9c707e20f7c61b80ad01ae02bc5d88bf1178e0ad400a8487890e48323f0c1bb036e019c00b809e8f43064c2f183ab08e206d40db8171026a32240ca8c6d0d1a1f8461b819d0fea223c41488410f420922420c1bb036a0a3427280ce905316dc2ce47e1826a06d40db8171032a31b40c98c890d1a02b412486fd903622e492d86a684e708c40ee41f3826a06d40db8171032a31b40c983e707e207cc1438b4517862ee42dc85e307560dfc13983e98b3a224c3f8817c84e749c40ce87e10fe907ce63681bb036e0f9c1f880a505062dd40308067186e49c463f419587d2064c0f981b5036e05c409a8195143e06ec12f80a5182a1bf403c8b570bc62d2c6448273048221043b580af04ae1adc5aa46fd836a06dc0b88135191207cc0dd825f014a30541388c6304e6065450f82410326186c1f3862d0c462b1456985e310821bf43b480ab09de48643bd46fd832606d40db8171026a065450f81f303762b4c2f18ac51912097c0528c1504e2318c139824107ce188c420876b0ed22aec414877a87d306d40db8171026a32240ca8c7f0d16287c0c981bb07d2318c64a8c150dfa1da43b686a7117622fc84f87c110ea11fc04284c9036a02bc3938c37247220e60f48c6690531acc64546fd826a06d40db8171032a06ec0f98a1f0382064c00e88290dfa2a1c5628ad30b720dfc1d585e314f120a60f981b5036e05c409a8195143e09040c981b916362c9c57083ab0b720dfc0be836710761fa237ec1fd037606e401c8bf100aa001c41443e987ce188c3548769038607cc0da81b702e204d4644819518fe1a2c50f81b90eda1a9c3b588bf1182457440483e918e242dca0f81cc87d30704a178b4f0d66095a0f9c1950c5a188c26184bd00ca07cc321876b26721acc12e41f38c460f9c3544195a69e467435b876a832704d40da81b702e21bf40c9876b0ed207cc0ca919d0d6e4d3a0cac62307ce1dec64481bb036e31b40ca83e904be09a41368c63182a019c00c809e87d318a43c483ed0eae31b40dd81b507ce0fc41f48c8b0cae1acc3588c670926033c0338c37050e0a545b143e99072320c1f681bb036a0f9c1f88c6305062a5c5b686610cc62d9c5ae83e9046e305432b807b169e45fc638483998da32240da83e707e206f441c419598da188c1f3877b191206d41f8864b032a322c41ccc63050609a44bc41f3836a06dc0b881350dfa064c3b581f306fe1da441c8c6d143e188c1f3877b1912239c12f825704b61acc0328c8b182a09c46314a1f98fe32240dd81b7092a50b424e80a5192a50bc63848e7836a06dc0b881350ed61bf40c981f306fe1da441c8c6d0382322463f868b0c460f9c3bd876d0376239c64a806518c6097414682a90d4e319c45d909f265e4e4c64148e78f1232446448c7f0d16188c1f3877b0eda18a41f681b50c5a0fc42618b6927260a2c64187572432322c5c48c770cae332433086630e1e1c448ea8c66907331fc64482410f1232444738a1f285a20e250fcc890c460f9c3bd8c7f0f123244473824107e2287c141864500322a9c24a849d225631c2553d21918ee322c0dd81b50cae1acc3588c67019e30dc26682950ce9287e03b8c890c460f9c3bd8c7f0f123244473868b0c520fb40dd81b5036e18b45b58a9712f202942dc87ed2726125425e8c830eae2d3c5b686550cc24d1c63b48e78d1606ec0db825f04d209b46318c150032027c00383070dae31ba41cc1b507ce18b431183f109860a1c5b441f38ed220e43b58789036a26040dd8a9b03261bf409a81b702e218a41f683e70c461dec0ca8c830eae2e04330866316ee2d7c1f48c1500f607cc5bc43e98c52) (q (ReplayFast.packedGroup 6 0x39d407e8e8e97873a645e18e931876019c26f848f092600cc8a84b778c6e3a645e785290a92005c08a8b771d2a019c8d94bcf97822f0e5b58e949783019c5e18bc0979716ac5e3d39d1846124a5e1c54727992f062d5939d092612542649356977b16342914bbb8b8e18ba5dcc737273d2ede29c862e97633b945b58eec975f30bc1794b99806610b25cac81f22ba306a5c9c1cb0dca19ba5c8c20505f2072a5c6d20507fd2e2e8ae8b8990ea2e063458c7296ff0be446dcb7d0d271a4c200885d10b2202445893a303991a4e34b869311b52df645588af240622c440486ef0d3e07325bdc2f91d812de634592a096ef127429485250b2e43c25b9d15d216d2dc674a8b6b1d312db67608ec516d71a2c24e920296d310dc98a4b679d8212747624b65840a10dc8c54b639962148a5afc269220e48225aec1b9036e044a5abc6350d7219cc3984b558872080c8c5427b84f64f0a5a9c28d0d8112de25b862e969b0b4404f4b4b85a60ad2108c33304212d163478c32967b06c497348399072095a0b8c1b302e11e0e0d68782860f1a2c183464f8d164b52054c64f01510626031818891a71e5446947d5874e1f5237ec1b30df9131610d84c4966f0dec9c74b31a78243aa593c6d325e92c9636992a4963b036494f41c78d16071a58dc68b234923363ca88cc83270b2c0c94b07868e5062569c1bd21792b2600793a4958f1a2c9cd4ac5801e46a2393c5810e4d05ee2e2817a958700b4a13423b8c86007c47a423984760fac11c445d88ba2fca55fc01726c12aee9df93e2956f01ac9d94ab384da4e2a557c1b5274d2a9e03593b0952719049db4a9185524f1a547c68f08fd2a3632a8ca49087171442147fd80621ff2545c033157d2a1e32e93d6950719749a04a7fa76a4ffa3cec5910f39287e1ab93808e53161c39448e780de4272112c0310449235e21b88bba73219ba449c44507fd21b628680f690c301cc2484841837e197431d44ab8b7612aa0c9c50501ba47140c9483984b201ac416c007026e21249c181248ffb196c19581fa8fc30b3415a47df857e1b1a3eac37b06621f6a3d0c2cf078207bc15a472786861d0a37ec37d05864942362c1330a62220c3ef44e18a0a064a227c1b7037214a40894405836a06e4000812687f7019c24843e98f121daa176c06b284107c684f82ed03d9079e2b28526832b1584293405f87e20f7c02f419385961b120b8c2cb0a0a235a09ac53b0a4903663168623036e079c0dd819304be02940da8171026a32240ca8c6d04d2318c00c809f00ce443c0de81f107f606dc0c9825f03ce06ec0da8171026a32240ca8c6d04d2318c00c809f00ce31fc34680a5092a11fc43887c700c230dc06c8ac7048602e20f8c1b5036e05c409a81e70326097c0dd8c89032a31b41348c630032027c0308c370c5a188c0528067221e31fc0de84cd18ee195431d419383ce01dc06c8195032606d40db8171026a32240dd83e707e2101414183e9092a2dd40338c7f094207c45468ac906fe0eac227817f15aa1fa42f6933283e304d40da81b702e2079c0ca83e707e2101414183e9092a2dd40338c7f08e63224250807701b2064c0dd844f151207c4563444f832a0f9c1f88405050604d40da81b702e20fa464481e7092a2dd40338c7f093a31c432381bd07f713843b541f18756178c0f843e981b206dc0dd83fb158a2b4c1f48a8687f710140f38093032a0f9c1f882830ed60fec24983e70c461ac464586a887f70fec3b580d9037610140f38093032a0f9c1f88283037a06d40db8171026a3224636868d032618b43118c7f221e497443b87a904920a342278c3701662b54270c6b10c75113e0da81bb234d0fee0f3819500ee03640da81b702e204d4636819307f606ec0db8a8319121a34125881b1172113c1c686a6889f06ec0db8a830b72178c0bf87e9111a166a1fdc1930bc610140f38093032a0f9c1f8828300ee036409a81b5036e05c463681bb089e31fc436876b092631c435583fb0b720dfc0bf859d111a1fa21fdc3ab0bc606f4644868d037606dc54783fb0b3a224c3d8819a87f732240dd81b707ce188c2db85b315261a9c545877b117e1bcc9c9915d15220fec641444f87ce03640db81bb0c5a188c23884bd07d2113c2db85b315262a2c29d877a889f064c1d585e3026a1ff21f4c1930756178c0f38077026a0fa2202c1e700ee036409a81b7032606ec5578ab714fe0eac2f183e98b7207c61bf933683cf036409a81b5036e05c40ca8c6d191206ec1f3862d0c460fc460a828704da079c261942d1565079e0da81b702e204d406c819507e20f9c1438c8918da305413681bb155e2adc53f837f0b72064c2f1847107d1036609a81b5036e05c40ca8c6d032632240dd81b901b2079c63f84050006001c033806d03e2305461b8bf104da12a405680af00ae31c49c58431237a20744308c76880b125424841f180ce01b460a80d7186d079e24a8c8918da1a340dd81b707ce0fc4238849d285a31c4052801b04be0a0c0508647000e01842098c37015a092440e90af2166427c0f88c6f00c230dc05784310d1a079c2278c77083e151c41641e783ce07cc64841f1837606e402a81fd03e1079e314862d08da15ac41640d9836a06dc0b8813519120654636868d032606ec31686230372036412f826904da318c60a8019014a) (ReplayFast.packedGroup 6 0x424e3208645212550467d9863d1f5d4ffe84386411f514fd6442852ea7e3421c31e908ca7df1f0440353e38e6e113a7d3cfab0c7a3e9a9ebcf510c7a3d329d3d3a71e014f1e32286431df14f1615680cca78709b4125536584da4d9297fd2ff010d4f06828863d20ad4efe70786431c094ef626491f4a76f12a41388086a767385c3238e44a7630814a1453a78c8e3cf29d2cf8b0c8e40e29d1cf030c8e3cfa9d0ce050c8e37f29ced0370c8e3e22887c271221d4d869b088a4a7370b6c436539980aa479c02d538f85b244d29c4cf7b0c8e4042931c26724c650a29c1c81911a14e0625490b4a6df3f0c1388e269a6734cc21053658d1a092a93dc52924f54d8686690b4a3c710e48f1535d81aa0162935c26924d52f4e0e48bd3265d4d6e0fd834703ed4d5e10d9276a45f08b418281daa3a709e44734ac386c2092a2acc559273d0a9e31a82a7245e2b0c9de91d2a3c7478c9e85341886e363299bc34d046d4cce0fb81fb068e08fa97acf8904163d8a5c9c20d17254b9e21c8420a5a71114106917ea56b015c2a58054a53f18cc45488a522ba22b4879910f07f92f065e086a496af1e245ab529da6b6215a93dc4392459467e16883f4a21f4d743524bd98c6a1e249fa8b6e976313249164457886e43cc8668899039242d434e866c84430aa40fd42138442115c1094b71832619b222bd19f07ee0bd45ec8b711762236c22b4bd980ce137c5ec50eb91b21bb2740c1a9024d32c616c82df0145322604f929d014d09ee1cb828284270884109827a98af0c4c1cc8110842743ac032806718e618d4003940b00c6000c1fb8649042614a429182f51912229487981cb03fa07e41898399023e04421afc445041a462a130c1b70376027a109c2f5221e084c7498ed71db642dc42e8809039a09a475a806521d5084e88783f70c92197c0f182f50c6a2ec4875800700c601946398c8911b622944578c5718a63a1475d90f3219a226c3d4927b03960ffc376826104ca07f421c834103ee084c146835f0499322674a8e99253e3a340e385971d3a149c95292d2950f0e641cb8a8707ca0e641cb80f9013d2d760e6869727a11a4e1c7831284f70884349852916ba09ec76b8cb11db509ee5ae827a982b0d3c088427b8a52495c13d8c1518e731cc3458c88982b30543458e8084f714a495a85250b2e148c2a382f5114a18cc879881f10ea07340e5842303fa10c41fc827b25ce09a492e8ee2a5cf43bc75b427b84be14a429285a107ee1924032827b0626005c1a886870d9612f49b28bdb08d54b56894851309794ad629485250b2e4a7a658c52518b7165c9004c23839a1a9c5e0c8ad10052d76294937a8d271a4c6118c5a8d2708845e0869305ea2ec46588b5511b63b8c6b28b5d0d1e3aec5e7c06517b52d7600788a521e643340e583ff03fa10c45ed800725691a4e5e78e98889f18d4895422196ba1a4c2278529002e148c08b91cb03160fdc32480310c6a089408f81f903f6088415783f496bf0d845af52d38c6a07e433b912aa54b1cb43b58763072a4422543c0a70a26027a25bc3bb07e912c625884b68d272d745438692a4e3115402b4ccf8c6a1544a0685228d272d7431b8017235200c485e914b00ce1a4a5b6c031026e04e408f81f903f60b3c11f469387ee19246678b6d17620be434980fd1d09333e94f92710b2e089c667529f9d32480474a52719d263a6474a8d5524731a2c21c92d2a44b124c90f93a0a41300c419193cf03f147ce1e286c0a37f1e243b151bd804e07e28d9c22303f146c6013922496fb02841ce80a28d272dac772869316f946b600b8539031a045a8d4c1b923512a1e00b8563150d46a60db810e950f00d431a8523150e4f842938539281a17cc899862f0372043a8d2c2d101f1464e42e8400a313019413d517b91621bb28a8cec10d1e3ac289fd0f3219a226c0e583ff0cce1bb2895c7890e61443e00b80672179441e113805aa1d7005c85ec63723253a06740909d81fa3b02658ccb11d4d329621c83fe985f171c2e7849096bb30bc5ae919f194911ee24e847a994b14a400b8117030639fc62ac0fd1d7d30be6178b5d194a316a22bc6350c9231548a380330ac642b426c84e7085a148c2e384570c5d32962b18ca49ddb16343a84ca5a2f618d40038065085a10c41ff915d194a18ca685c68f090532c65b58eaa994b31cc5b58c898d1e3aea639cee30d1a3ada62dced716d63b6a408c811243930be5ae86351846137c8a34c2380ce31345e54b7b8aaa2dde29a852296bb2ddc5bd8c2316ba14a462d852918e632246178065239604dc6b0868f1ab1322621c82030846217c3d98047025e472a639c5290c66207c43a842308720fe42928597185e000c24092e91ac130be2918637002e30ba45bc7bb116d2d762948b5d18e2148c29285f10aaa4f12638c06709ae12c42474c6d90be108a62dc5470a4530ee2aa8522985f46cc08a4c238a52005c08b8183178739dc07e8ea096f72dec62d8eed16d62f0c7724b7b97822dec3498ee30d1e3aec60acec501fa3a141ba85af16b51a4e5b58ec105f21a4a5bdc63322ba0ffc21c8b7b1aca18dc5648e8501fa3b125bdcb6b16f62df25f9c28d03d12fae21c917297b718dc8f94bd98b56124a5ebc5350c5d2f5610192f703d22f4e12f93ee9787019c5e54b7796ee3a4c8cf8bc297a3))))) (q (q (q (ReplayFast.packedGroup 6 0x14a41fc89ed0a46149408a93770be251d223cc1bf08a632dc00480050c6e18e423c8fbd085a10ac2fb84b11f7644fc0df81bd0c6e18e400484791f7a10b420e8fc125d60c4c1f2912f0d0a161c2b0875488f306fc0028637239206fc20e8fc10c7218dc9758479037a0c4c1f2912f0d0a1cdc7b08d9507323f147dc82f90daa001421c917b022214a487583fea5d718dc31c834d06a21a128bdc1bd037e10747e086370c720d3c083831307ca44bc34285230b0e4e443aa4479837e11e47dd913f826e06f40df841d1f823ee47b08fc505f20024002800b00b607f488a823306260e640888529231a12540538e2709523f0a23cc00525d510760df8009000a18dc31c841d08563ef423c84151f7610dc291854718da06fc0048639083a10ac7de8637000a11e420a8fbb219a42d48bd8fc288f306fc0048639083a10ac7de93dd0cbe114c7dc81bd1ec23f1417c8cb7000a18dc294913f13d64cdc21e843b08f210dc2588fba88f306fc7dc81bd1ec20be44f786d5001617e42fd85f113fa25f424989f51f7e11e4452889b0dde2c942db8782a7bb197c0df81bd1ec208e46ca843f041a268299bc9eb13de106c4f9441d8c6e00140df841d239332647dd513f801200140df81bd020e015c02d82db266d107620e81bf23923ef42648fc5086e44fc42f8420a27f06fc0de8f611f720be436a8549227d10760df91c91f7a132422981bd1ec23f147dc82f90daa32dc00286370a8e17dc2588fbb086e107442f90b321e6433445381cd216a1a5c7e144b1882a104c2c193dc88a752440df84531f8212c47e2510f886e306a258c6250c2e06fc65b81bd1ec2002400586391f86443c7df84d7091e10ac25884af1f7a389c1428fbb04e210dc4de510f837e3f0c0de8f611f720be436a80050c6e1a2c4578633115220248ae88ad221e141c28584131f7612741fe81cb0cca290a887c1bf1f8606f47b08009000a18dc31c842b22f63ef485a8fbb082612e47138285221e09c44de5491837e3ee40de8f611f8a0be436a8005001614242878517091e3efc7e1868b18d2097c13880a31c4d114e0df8fc51f721b540058453086214242878459091e3eec7df935f1f85114e22986250d9633128bdc0050c6e06fc005849508263eec2479494998b18dc31c8cc488a7001431b81bf001618e4229849522f6524c33f84130a165242a4ac49d1f7d524e0df8453092a002ca49517b88a612540df800b22f6524e28484592923123c8c88fbaa2f7114c24a80050c6e06fc00584131f7645ec24791919f7e12747e1517b837e06f47b0800508a6125431b84131f761d2c39b8fc51f720be436a86390a1a142c34181fd2926072c4f5880507f245ea229c1bf1f8a002431c91910e9652547de84530856141c2859490a92b06fc7e291910e963ee40de8f6105f218dc31c86cb2922143c28985070d06524c4f589ef083627cc39286b8a92706f4004800506260f94946912ea92306fc7dc81bd1ec23f1417c89ed14860c4c1cb839b137e291c34d8fc2a32306fc0de8f611f720be431b86390d9619fc340843108b207f48c88fbaa393002431c91c8a41b06fc906548f80ce01c46fe5199862246629e3c07100e63bd29a9c43926a52cf61d88b3c82e31e5c0b852798d1a49e23c1c7910f0502a601980a8a7470704696532d804e4cb294cd3c7274549c60149270a20f009c88344c587d6131238ec6d30e3946ce01291b2a45f007494c42218cae08828d8c01d245d2c560df91b0958b008c5624abb802a2c5255bcabb005a2adaa46c00f01c6522e0118058a23f01c40398f0684130824103911ea9131a3461151a183824682a43cfbf290b1a347f654838552195c0fb429f853e0fd2a40c39106ed48169028892a8ff081495e42a7805a2adc15343e18c820f82a3ec651037e4c1a8dec651044e46f2425c065109551ee118801303bd4d76008935c854f01ac1535181837e4602a3cc31d25b951de21b9050a8eb050c317547390760d9a181c303026551c621b820523a90f8632883e097a7201c4098bd2a8df32045e9546d868e0cb2a35c05b00ae0b6c11b5469a53243f41fa5467893e38caa32c1fd03d5518e10e81dc89cf19642735461893e099c542545f85ae09eaa2ecfcd28b71b5c7f84bc19782072289ed13d0e81516612f828d2651515e40981ea8227063c089529984ee4a62996d3b526592cc61548b30a8ab1e1c9ecc19f0f631ec4487532da7b24a5410d932d03f2077c16683c128160fd21f0d24d043a077c1f081dca8a70d449ca5451886210a2869c68b21a549963469264a89f3c143208f58a3670c8c8d9529f895209c494f544d9ede18f47b5544b8da63e3aa24cc0f0d49511e1348248a88b411431e90408fe31fc444354378d1a50daa21d07b0c7a4202274c4e909b618baa20c2f91f95159e1ee828289cf159c273842e97a708145e9543f83720f9c0db83ed0626044a932c26924c94a7694e8400a87b1a34801543b856a1af2a1cc3c1056950de1348ac2a8673cf43218f5aa85f0d2c3ac542da01218f48025233899a48cc475542786e20972a10c76b0ec60dac3bd46d196de2f6436786d090f721ec308541f8ef61d92a0cc6c316dd5046a0890890c7e41a2a08c63d0c8641927d3cfa90c8a42323f2cfa70c82191484447278fca1c9a849d093282140be815863d205d) (ReplayFast.packedGroup 6 0x442ec81b314e224e40d58af104862bb43058345068e2bbc57481c5042a2bcc02591e70d930f448a94215835a06c457481b314e200dc218821500b62bec0118fc68c3f0e74140460d836606b40d8813714e2014c16b82d115d62bb41218af10022083c0d681b1026e24e41e9c02502c108561ea83d30cca1b249c182148c170f048cf43d182c60032107c13707a2083c0d681b1127249121e8c20f00a606c40d581b3035a01841e8813714e203a405f8aed04862bc41c984b729411766134826d182d0f46107806100a606c40d981ad0bb229c454b839d224e0f4454f45d9841e0184029824101d2442c0d681b1026e2baa107c137041d109e4c0800c87a309040d981ad2846063c0808103154a176454c8aa315520f448848a9a87a31b9c306860b07a60f4430381b30ee623dc47e888d106a2214180853106c20fe460993011051083e0d881b3035a29c4107839d012e109c30f818e841f06cc0d681b114e2014c120860f07aa0f4c1e68607035600dc5758af515e2090c57687a107820b4415a8ae903c62bdc1fa83a107322bfc57781c5041e205c48488c90f0a4e3458086ad15f52bde0d681b115d6014c1a293d515de07146308361193d2bd6029824119d920de1c983768ecf071461c8295192d109e04b91ea8513090c5764053836206cc0d68837026e527c003807300de019403594a70ece29c4029850d10da47641f2818f0c2613bc213812680a706b40d881b314e23f1c57d800700062bdc02991d90c3e144c0c78af5073a2bac34e8c531a56133498b8d1e80a706b40d881b314e23f1c57d805323ce0a241f28aeb2846063c57c85d715ea11cc34e8d2a8ecf529c41b949f00d601940378003026e0f0c9fd81a90c2617d48d7818f22360e843b354a7906e527c035806500de04dc0d881af036606b456b8a6f07864fec0d48fc70c2e17fc07b82d10d7d126607180ef0931529602a834719d1528e0ae94a1a236004408a4499878606a4012861709320032a4fc837293b070488144c38a2602642eb84c2a93717643bd4fc78a323f1aa4cc27504520772674c39d07ea0b54674549785aa442aa49c15d19db0e4c8844ce985ae015259dc65d265920de01294931676334c0088137022a043c29e853f19b233b417c86d5193a06f45c19497106e0f0c09181bd0022149c67485970bea48048868ce0906f043c08a81b1036606b4538812701121ca42e983a1106d525e0d881ad02c2056c1748af0a9272cec66981b1035a004407e8c6b026e25040878aef02b6440a9d5c56508152cee0d881af035a2ce409b8b3b02162b5c091840a9677495c59cccd3165f03f46354afd80ce440a41bc1af035a20dc0818b2f16761b8c59c4837836206b457e8aee89fb081421b91e12756524c210922d09fa217c43490f3113232040e5866f03d607a41c183370dca0b941808837292b1a244505493a3c21a749d543b5876a067225bc345096d52461579400a893512412454758f72457402383ff025e4fe62948114a7bb0094008813705114c6610e91e9865650aa2e9c10f022a174c0c74c498406312214fc2ab053d47260188124985f3fb47ec84a91c5d11066178440a323000c12c517b869e049289fc6c10d7e192c89a4e9f842e3a7a852c37b214943ae2ec818ea14b0ce49294fc785be03da74fc275053a4fe265cc5230002190c23c4cb787820b4c1fa4bb7a73e34b468b834b0c7e1d62220c58324491076220853f0839114e2e385830be218ba220c1bf1f72114c5db85ad08812ede0df8cb70a463efc31b800508f23eec0df8bb708a6165c9008fc297af03f47dc4bb7837e3ee436b93911f8d27ee286842a88f311e420a48c3893e12022a8c6850cfe0b74897449387860cb2229d1d70839110e2fc876a883b06fc2298fbb0886107465b80050c6e14f423cc41723d21492229c41d0886161422981bf196e11e42948d070a4911e60df81bd1ec23ee47e2841d0862110c2c2845305f21b5465b83ff10ba216440488b1039a1bbc23c855f176d11e6221841d037e32dc29291e9147a1a7c7e14443837e114c7dc8cb70a46149c29c85350c5e16a4220c0fd1e0d107622981bf037a3d847e28fb905f232dc00480050c6e18e420e8fc108f227ac2498d95088210b47de933708723eec20a84130b9e43aa220c47908a606fc00480050c722f5c7de842b088214942a89133022d11060df84931b2a3ee40de8f611f8a0be423c89eb0c6e001465b8453001218e45eb8fbd085617dc2588fbb0886110465c800b0b0618bc2e985d10b9e30bc2e3896313f627b47df89f5071a127c71388c326320284061897c97af06fc0de8f61092636547dc8fc505f211e44f58453196e001431b84391f76157c258449388f206fc2298fb9037a3d847e282f9196e00240028637001618e45eb8fbb082a104c2e7913f096217dc2fd85f1085627bc2498fbd1f7e133474f90a5019544fe31b8005037e2f5c7dd84150826173c23c841d1f82114c0de8f611f8a3ee417c8cb7001218e42168fbd266e43ae293845d0be618ba5ebc47908a606fc0de8f611f8a3ee417c8cb7001218e487589f1227e10b47de93370a4e17cc2e38bd6a27f06fc7dc81bd1ec23f1417c847921d627c400480050016147409b805b03fa463424a8491232143ae0df8fb9037a3d847e282f908f227ac2298cb7000a)) (q (ReplayFast.packedGroup 6 0x6d40db814f02de31da30cc68f04be06d40db8a7b15b6186486f867506b20a540a688848c332b6c0dc81b5117a097c24a8b7500f6307461392b9052a2074859909f0c312b6e0da81b7169202b459a4a7b84be06ec0da81b707ce0fc455e8aa115120a5453d8ad9892a2dd41434a7b836a06dc86f8359029222160b68c6680bb0fbc30d862d09de0f7c3f0881907da06ec0da81b707ce0fc40dc8ce31976337c62084cd15b229ec4428019014233ac24a868b268e4a8c23f84310a8e21c484f8129062a07ac0fe803f00ba2fea56cc1b507ce0fc40dc88bd050e06ec0db81b90032028467584950d164d1c218803b17f62b5e01280568c3307a430c8b1295730f9c1f8828700c62fa2558c1b5036e4daa554c819037a0f9c1f8863b050e191c5f44aa5a1ce0922551c29526512a7e18991a8953b06d40db81b91537049c54cc51d022129de02a822708c929ce1f681b707ce06e48d481110a7e0c4a538c031037e0f9c1f891750515121e0db81b9090e46a2537c011241925160dd81b51665242e218940691b314a48c6448785ea0734243880691930f9c1f8828a911b05bc1bb4829837606d4414488587ce0fc414341cf839e46a204dc29503d1024e04d8093103222140de81b7037200348d481110ece076428e83ed036a0f7c0dc812915620cb2442c1bf012648fa436d41b181210e468e4829970e20a455c80b3153920a60dd81b523dd20661f383f105051f660dd81b5005a0ac406447678c52186c0da83e70c5a0f7c06c818906ed1b9e0dd81b9004a4ad230fc13b0a820442307c89311b22c92306c64128f5181e1aa82d50479176601191b88b3b163494d4599886e45ca26ac439251212a491544998eae4e545de448d8ba21d8a223c5890b1e148a1eac2db01f509ce320827287a7160c2e8862e879b0f0c09541ab835200ac0954187804a04920b3c57d007a199c3ec80de82c311cc2da859881d3223c2ce40c78836111a029c41b09a9012e30783d5079a181c363890b0f09012609b80530092012c0d781b1035a2b5c0918ae5018e0f0c49b81b314de009400680e915b20b5c04580f710da479c30b851315c610a456f81a915c2106c03881691a3211cc57340e9804a06c40d78049126e06b456b80530096031c00681b314de0904074851702c203dc1f282d115b6090c56e8167221105860d781b1036601245378025126e06b456b80530096031c00683c31592023403381a915c217d42ff8ae715c611cc63e80fd19f503a601281b1035e012449b81ad15ae014c025812315ca031c00681b314de090456f805b05b61e8456d824315ba450430b85f50bfe03dc5738ae308520234033841b15c211cc68c40c7835e06c41208013001e0a140c38ad8809706bc0d88049126e06cc53781ad15ae02f4881404980920f0c0b0804b073206ac1a283f5018e03a424c815b0c160b5c029824129260f4c0d88025091912660d48613031d031e00883d300920e640d881b300a60904a4983c303560d141fa80c7059e0a260128054818f1764306404b87a6012402981b103661264012804b037e0a241c9861f0dce183406391c08dcf187c14483930ecd187e144839307ca126402581bf004a0f4c0b080490786014c12081b103661b9c3d0860d01ee013430b861f102f056c0d446e787a605849cc80032381012e1e981610092012c373804b09320f4c0248053036206cc1c987671222183406391028ecf009424c83d30092014c0d880c1017a1236008861e8097009424c83d302c201241e18053048206c40d9812305120f941c994390c1a03dc30b81a902b6057c02580130c3d012e07b91e710da144c2468429030e012a144c0490ece009424c83d302c20f0c02981b10356528c36483f502b60044107828905a20b3c02a4767804a0f4c0b0804907d60f8c1a386e700224e62373c1a10d9300442e9461f841e0a26144800c8c1b29d4539824314ed12661e9816100920f0c029824103560e7424c80110bb30094674449987d60a040098b0687a704640244215903223c20c3c5d91966099c618416180920464012800f036206cc0b080e300c224440064161804a003c02483c300a609040d881ab02c2025c04480ef29260f4c1fa8187041e1264906893d287208521e9c053048201240b094930112025c012800f0362083c006909b051324f410ac243127d083e4a2800c82c3009400780490786014c12081b1035606cca52805514e60d1c3d08a75048629dc0ae913b27f606a416e85ff0d7d012e0d88b11161a2c3c5858b0908e6106c68c404980a609040d881ab036606b4107813714e2012c0078187012e038c0778aeb02c2009ca1c8aed04862bc425b8049035a06c45778aeb15d2076c3b34161836204dc0d6804b041e018c00789390019012e0d881ad026e012c009805304822c1c0d98a7102c22bac16b81ab073a0fd41e2860b1272083c8ad933482c3012c00981b3035a06c409b8a711272083c029824107a601240b08af1042a0a221e9c25f0096004c0298241160e06cc0d681b1026e29c449c820f0356076c1cc860b15da090c1e98af08097083c0c2804a842b012436487a08097014c1078137035a06c4120860d0c3e2bac00885d9036629c449c81ab0dce44ec25b8161068e2bbc0258ae9038a085457946e780a6083c09b81ad03620904306861f15d6) (q (ReplayFast.packedGroup 6 0x7bc2328623021a01dc25f82531192074402f828785524c0a129c1bb036e2d0c5a88acb00f22efa0f7c18903de2a14202851d0ca200141299307287d094e32886410c75093e320946283df06241f681b5036e0f9c1ef81b9022214fc8d4851d062604a409381bd0c8200c4696832c83af2a64094418987ce0f7c06c818906ee075c0f78a850c9607041f683e726724c1c54f41ef83820fb41f383f10062194499c93070c820c4c8e791a905160aa48c841d795d62a2c31481bb0c5a06e423281d7004a004402b41d787ce03641ef818906ee149c2b286fb15d62a2c1f881ef00e6467443081d7150a093c56e8258849f18b4311921714e5075e01886570552468499c81f703ae4cca0f7ca8b15d6073c316862908ca0f9c06c83df03120ddc29385650df614942948547156a186c0da83f103722bcc2778af50062472418a81ef10522b8c9998c5d152621520f7c1c1037606dc316862303de093c129800d021a01dc5a184bf10da0a1c5f74af587be0f9c06c818906ee149c2b286fb1516186c31684ef15d6073c29285290a8e108c42f8869219a3204571828d07fe345496f8cc68df70fb40dd81b507be06e40158aa70df52bce5458aeb039e18b41f385250a52149c2a3861b0c4613bc211885f219a2b8c359876315e3475c3bd4ae3839e18b4314846510520ffc625418987da06d40db83df037205bc0038127024a15941968657036a06dc0b780030376001c0dc8a8b15d60fb409283df024e15941968a7700ae151c03785250a5201c402e83e7001618b430d8629031201a4571863b15e24e4c54fc641153d2bc6311862d097e186c27781cf15e2312c5f78c4f1822127c4364af18c4618b425f83ed037606dc1f383f107be0a1c5a18c25185613348b84ae3836a06dc0b780030376001c0dc8a8b15d60fb409283df024e15941968a7700ae151c03780710c3618b403484ef0f422bc40e78ae3105231ca578c1b5036e05bc0dc8007024a0fb41ef81270aca0cb400183e7043a2bc431e8a9e95e306d40db816f001618ea53bc629037618b40dc8a7708cd2bbe1f383df00e201cc1bb4aed836a06dc037816e95d706dc0dc853d27592ba626688eb21aa11f2573c53d27212a161f681b507be06e40008405150a0492572c1bf0ca24b12570c0b91a4a07a245ec1bb036a06e40128013030e049c02a83150a8e08c445e47af99a218a41f683f103721d646978ae1181a08f421f820b16062e842c083430f5e1d02570c3ed03760fc40dc8025167d2b7e10181e895bb06dc316862307e2131c8988c89049e036256dc66311292b4600881bb0372015402b8ab983fa10c48ea4ab58daa1b5c55a8d370a7e1b5c92b80fd19212ad636a8565272214fc20580fd19192a5e54585651a452a0629d939094fb1b4c8784945837606d44a28ab514fa01fc54b80b3155929f60dd81b5036e2a040598a7c956b06d40db807d015e01ec5954945928a01ec56d4945837606dc55a807f15110a1e0dd81b515962e140578be080bb206402e89450cb60a1c93b81d315b90a1e4a2881915a22ae4143861b0c5a13bc5ec894495a306f46964ab9928a017432d931910310a1e02e8819037a0f9c1f883df006a2ae414383769573251440c83e70c4648643c4941e850f0a1c87c8ab8928b017c1f383f115a201743ec805e90db06ec0dc8b9b163e00e456541d980d205ba0e7c94510da344202fc81900ba017c0188b8280bf2064003805d00be49349da81d9039e313c6028d2715b22a2c68d41d9800e017440c924d276a31045fd8ce715b207620e7c68f000e017440c805f249a073c00193b50c3618b454584ef15c218a49da862d000e4934545846d037206d4093854700062b7c571c6290c5a11b44a2882918ba314462586d7180d2b86314862d08da3134414886d1a222b7e3238c9883b32a2c66f405f80be076256ec1bd0c7507660018819037a46a40ec863a84931a3c1244a93a76a42cc46e87210e6e2b745f78423086210fc5498c5095bb4ed44758423180a10c421f8a931a4d073e003825f036a06e466a8cfd188a1a3c0938547039e0a34124881d21662a2c4758cf6839f311440c805d276a2ff40038003249a341456c8cf70cba073c0fb4ad98c52186c3168419087e13bc236882880bb01740038aa987da06d41ef81b9024a049c542c565065929ee2668c3c94eb1ce4993494590da344c21f8c00917b0fb40dd83f1037207f411e8b1923a91ad63478619a5720a2685092dc80bb06ec0da805d234e251435a8aa8848f06d40dc90b3213e10940f68547168d01761f7881904be0f7c3f0805d0c32346c6668c4f052a22f463f8289103a091c1b08cfc85130a540dd81b503720a2245ec619189e0174666829504be06d40db88bd2596091a45ec619189e0174666829507de346c1ef87e1103206ec0da81b9103a0a26859909f25ba07a418a81fd051230140948547084600fc01e8a74851306ec0dc80130511186640c83e707e22b6440c83ef07be1f8430d862d09de017430c825f117a165c542835914f630dc1b08c4494f706d40db816c917b06d40db888582de03641f383df06ed1866347825f037606dc30c84cd19964ae414a882110ea22f45408a7b110a497253dc3e707e22b6245ec68f2572208443a8295099a06d40db80af165a2214240849500f62dd461348858b2e) (ReplayFast.packedGroup 6 0x942ab9323064a18e422a89fb24e11cce26688eb21d2151c2cb852080bb017429146fb98f607a237bc5090a2a2dba373ca290c7511e610580d080bb017423c460b80ba182a14fc05d053d12c602e84b087a701741e9467780ba32da220c05d088118be02e92248c5b017465c462980ba2f1a229c05d08a512de02e84b68c470174a3443e180ba0f8230dc05d166117f602e884a89d3017427444bf80ba2f2a13ec05d04f9121e02e933e88df0174a0b41f580ba07d21fac05d27750fc602e93b88153017405443ef80ba341a1b6c05d06d90fb602e91da87cf01745e643df80ba17f2192c05d0c5d0a2602e83f484e704dc88342618066093e02e8635085e17cc9f08523199e2eea11fc6f70b1a287c3ac8325025508f631a8031065607e4399867706aa1bdc2c68758843b4fbc94841ef8ac2102a0ecc00700ad075e009827283a301b4a0241bb802204420dcc49f24b906de1548258836b10c48c54147828e02020c4c877151d04a621891ba821b1a2c4824093893e2ba202fc2030395017602f810d17fa2a2c67b809300ba04a48ce84c915d633c493d8524825316ac049410d80ba024c039949c81b320540f6409380ba070402f80d918420194049910317f9024e02e805f01b2308403281bb036e04a467b810d0142125467e8093188a13341308d090d1611fc43790f3192a328412f92f714e232fa086cc21001e006c5fe810d19e104a602f805d01b2308401991ce81b3017c06c80931889036605580d900be33f430d862d151613bc02f8a8b19ee165c1f681b507be06e40e881890252049c0188cbf065a07bc3c4865316a5074602f868b1a11036654581b500be074465f8031037601745538c4515da31bc67e861b0c5a33dc27784cd01b2035c5fe801115d629dc11f41d180be01745768c6f19fa186c0da862d0372078c1f78cf70126311427784cd01b2035c5fe8025030e049c18a854715a103660dd81b5036e2a24550814b15a9024e02e81bb036a01ac15691a680bb017c049805d0ece308202ec09301b20f9c1ef805d06ee06d40db81d880bb017c622805d049e087404980d906b2017c66a8ca117fa1a3c133824b10421f040e8929080bb093c11e81d700ba017c30d81bb036a18b40dc8025030e005455d812700aa13bc2a387a119aa311467b868f128a4a8a127c1d700be33f211ec6230c5a075c03b84bf043a017404980d900be06ec0da81b707ce0f7c66a837719fa33c46508c4502de452424f826700061b9c5fe421d83ae017404980d900be18a40dd81b5036e0f9c316862307be087411e93b506ee33f43b38bfd19e230840b78069097e127c0018c45049e035c2378d05088a2b2a11ec1bb03720a24012801300aa08c411e4289812606d40db8885037a000c1f8421d837a075c02e80210c8e0774144821d04e60fc60eb809301b2017c30d81bb07ce18b41f883df19aa0ddc67e8767197e0fbc5fe915b184213bc67b8c45056a133414a80d715790a260eb805d0042191c0ee81bd0126036402f81b507ce0f7c0dc8289024a0ddc682915b0f42311411e93b517fa2b645458cf6847b017c1f683f1197e0fbc11e88bd19ed0a261f683f100624402129c86511c24872123c0d704ce2ab20f7c597099a120c1238870839f0a2464240938b2e017c0da81b919aa024c2d68cfd0d1e073c5588c45000e062409341d1894634220c4c54700be2a2c9198cf6821b18a4316841903dd024e1f383df06ee017c6378cd5021a024c2d5805d15d633f461081b5036e18b43118cf1097e127c9b4826d1a11043634785ab19f9024e02f810d1942062402e809300ce2dd20c4c01900be2a2c67b8597036a06e4130800700ce01840938cfd188a151c919410d80ee017c5458cf719aa18a4316810d03122ff40e8801b19e207be2338ac083a3070c5758cf103a2125424341d1837606dc40c80a4831306d40db81b9004a003c54d410d80be09a4684405f9516017c08685af0311043602f8a8b03a2337c0eb8d1b0d1e04340128aa9276a32b40dc81b5024e2a5c06c876706b2309c133824b215e07ca0ebc3e707be16ac06c837715de2ac20e8c05f151603f40e8410d80be2a2c55a81b50372043401891c9065603f463b81d1156201c468d8cdf1a460c1c69041d198ee16bc57641cf80d22ac2086ca8b00be300c1f683df19960434554802b189a073c19681d11056427c90d8d1d25ba07ac66f82032746190465641d19552001c545805f199604345428ab5036a06dc07e8c77235205b417a835905e5073e02f8a8b1552001c54281b5036e06e40948a99036a06dc0b7818981fa31da086c05f036a06e418a831d152e04a202fc1b5036e06e40c4805f03ae07bc316862915d62a2c232805f047e073c0e8810d006200ac30d84ef01fa0fb41f8823d07be0c54196870d272214a429f87af04a6344c693840518a1094e1298c01180a2fbc202c4cd2459094e0dd81b50372094c202820b264e2aac5818b6123aa1cfc42880af0bd2477c0cc440594f63332129c1bb03722b345908039173908fe0dd81b915ad07462d58188821b017c54e818880bf000c54287d9031218b43148aeb151607bc232805f0b5a00440e7801d021a0fb40dd83f1047e03f45918c8317e2318c06b820d1555017e54581ef15d6017c00881ce80bf2a1432b8a8b0c5a10142b2862915d6)))) (q (q (ReplayFast.packedGroup 6 0x24945c3837702d63f34239892c841f002c2478009000a06fc0e0894b041e25241bb816b02ba30044a84b878efa002c2478005037e07045c28921124a2e1c1bb815d180311cc0508c2e97fb189459a86f70ea12fd61ab83550642189459a8bfb17ea1d425fdc6370c721b2c3414bf597f62fd459f4bfb928e00f44888bf58a322dba5f8c625166a18e45f086c10f121d425f7c94b007e28aa58fc943163e00e428b891e95e700241a5835702562bcc1a88357000a04543128b350bb600240e0834b07c60f6c392875117c2426c09281a10a3a0ddc3544be9941a4c7448f4be18c722f3636586bc97772eec6cb4af3966a06f431283210012001431b81bf0016070431c83e307d62e743a8854316462eec102914d0a32144428a94090506123c20980a31b162d0c6c38af31a7d2eee6d182f91b012e7631c86cb0d710c8659a835506a20d2c1ab899b06422f2c3a88b9d179a2c62589cb1316212e765e5832106aa2cd431b863906960d5c5ce874d8c4a142428586830ea10c86190835506ae24ec0048005037a07041a5832f07c60fac3a68be1173a1434284850b0a0e13c402a8917134226b45de857f05962eea5f0cbe10e9a176c1a5835716221c945f4855d06492fa628c914c97c30d544d2874d0e960c841a8899b166a176c00480050c6e002c0de863906960d5c02a8543022a2c44392914d161e17ec19285110a2a123c4d18413085626845a18b490a3a0be44d584731bb10c861aa8357127606c41a8899b0696267419783e307b62c645e389a517c21c343a58be90a2e143c28a8917134626b41658797229a1c944d4857517de267c17183a706f60c825f7c1c106ee1d840a2816113552fa649d8bc7134a06c44ce8009000a18dc0e08639085626842bf803b122e146428989ad1346104c3cb8b2d05c6267c1bb814502c226ac0b5812497c30d541ab893b16322f1c5e5835113360d2c59a8751179b197c49d81b1133a00240e0863907c60f6c36586bd135a331484d81250f2e145c0d0891706ee0b2ca0a899f0d121f5258cc357069600240958bcb06ae0d2c58c4bcb86ae00241a5858702552f1e2868509122e2efe01d89a0977b268c4d68917000a002c051899700fa1a746a74bbb8f5601dc1404b9d8bb6002419285ff02492e6e0df81bd1b2636045a1831d14012e1e48f8935125a0b8c3b08920970b28ac28b892696ef4bd4101820d1f9d2dd601e894696a71254002800b037a097c0e2807d0d3e028c7104b51840a362a591c1bd16452d266da84371b6d21860df8860968f08146cc84371b352d0e6c493411b0d2c8e5918d84967f00e401f8922966b00141a883570a7e0452599c5f90ec52c8e0df8b2296632cb46da8db7086e36ea596d3df165710fc22290329647365c1028dba91eb001431b88f4964326640e289b4963f267401f8a009633176c1928b13801217ec0924b11801204aa587c00902492c361bf814914f12bd60df834715e92c260df946c8f63066c3d88786960f17a42f78a6096071b9419e8740960309a433a4aff877637e257dc5f90d812be60e582eb114d2bde09d832495eb0f141964af3893e1b9a577c55506492bb65bb832495d70b3c15a48258b162092574c5db001218e421693170bee13641924ae3801206fc31c8127025a2b741a491f306592b7600481bf024e4324096467d837e06f401b803b007227ac4cd867d04712b6627f85c101ba1dd447c87d095af0a540c94ad5a2be0732569c6370c72143c288867e828700140a1811095a326b44d7866113412b3616a912e9597293c20d8a34879b0f340d44ac189522a5a55ec27109462b4a480c4a91c91211e4238900957700140874ab5873e0b660de81c105b20a0a558c005001606f40e0839114e6028416b8282955b13cc23984d29553099c7194aa785f227a2550c5cf022d2a7e40d90f325912a764d8869b1359176e9bb85da953740e424f904a953306f40e08a9704d238ec24e8e3e952f386424e8e1c951706f40e08a891bf925160e08e4d06c2390a2edca8b128a2a5c2d085da952f25142e68524909f05244274a93982a0c4a545c5cb09752a26544827104ce3c8a544ce0d04d23802542c07900f626fa53dc6390d7929de0de81c105b209ea539c1bd03820a12538c7ef120205ea0b0c5e109e605824fdc005001606f40e080a128be029a4a2c5c7097524160de81c11192099c812849f202523267cb849f1f5122f64b9869f12d122161df8fe290db001408a48619b3e378418e8dba90a3197c0df81bd00922fdc64b820b17e91d0e1a086630e85212e16580de9057007c29e805c90530aa455b8aaf0cae097412c81f7280248241f84105806206fc1958565272204ac0968527020a46d2364c85d1012215c857800724c513a62f983248117001c001813727ba022c02a408f800604dc087808f073a1b221f3c5f30b8e14cc274832507ce4bca40cc02b0342049a40ac26703991f6629485470b311ebe09b81268ecf423417c8fa88e7f087c11182888a87377c6c682f91b75115629d805c831b0f8c1a685d2818717fc061850d03520f641ed83dd078603e407b8849031a019c2b184ee831b143407c802501ee11545c1818c88ab143407b80f9026e0044277849108a604442aa9132831b04dc0088455031a043c08885430625124622084910132044222ac1370022) (q (ReplayFast.packedGroup 6 0x229c835889b11ba316a625caa10b462f6c8334aa18b5a312c29345a397b62a8434785a30e02404c56fc37524ae16bc473853924e61da2550c7010d462a842d18637115e320420484c9099a3b4403491fb056200ac5c19103051a3f747cb8adf1b8d1026319881f081243a22d4c635260600c431b8011026e16a2550c5a317b6098482f45a9a2b601549cc80f31821168e5ed85a90b4643cc3458aa0957f00c48e84aa18e022294351c6d70daa4eac838423d8aca08f49c845a9a7561a2c5ed85a90c822a843808637157e41c400e86d722b618cc769881f0d452afe3458bdb0b52190455086d5114a18cc453889b103e237492b8529099623ac2118abf087e314c62dd21d05ca2c92629c6371b963b54612c06922052afe320863722c63b3a550c2610e02417483086d5114a229c44d88dd2756418c6338b2505ca132c90e45a997b61c0432480a91f223e6436a868b0c6e18cc40f85a90b5e149c2a388eb1d221cce8ad8109166916a63458633103e18dc29287330b2e3a44877802b0946474470c42618ac609822d1c7010b460bd417582f90b52007c31b8cf90a7a148c08b8115023a0f422d4c1c30d1611c431b8649015241842d48aa11cb6128c45290ef214e1ef42cb84cd010e3b4c0bb8b34954318dc00b8063159242f46e492f71fbd16a612f82711cb6005c0c18abf235a4b522d1c4710e0207340e5825f04e209a42d1829d8c7e070c31b829d002e018c5648183157e456c8948c890a260f941f584bd06262a8214ec63f0c6e38ec037825b04b2440c1de83691a8e080c7158225053a30922d1c1c30e02192462d8cf90a7a168c9c886d70daa39ca2d1c1c30c9207f43458c53041a165c31b801f18b6456c2d485a3003e14f4291856318ee04dc012846e98ef35246328d3a98a7165c2d485a318a5316e31b801f22b6018c5648183157e322420683e507d60c4c08b4c538c6e007c29e915b0a46151c2aa8563064a314c72f92331be9314e25c8abe849f093c2934bdb8a7a495a380cc510e02314c9a586430db203f42b1856523ae3cdc7a085970dae2f6c2d58f3897b718dc34590ef18ca128c73e8b87277d1c063808c532696151c07e8c5117b6127463085630aca3d2c8eb86d718b52f6e5ed8c6f8b56475a5edd34b0aca158c628870118a6151c32280fd1e863bf47a98c4118721b5c7048d77180e2f6c34680651e3d31b6211885f219a0ffc633c52924ad318e2b2856320f1318621b923721692e2631990cd17111c06629934b0c7a190c07e8c611e76159438091d7189641b472b859720ca1b5c87a4c6198a64d2c31e80fd18a2475c29f85650b2e3d6436b920126f63d3262fd1af022131761e8811098a718f407e8c5318a23d52629d34b0ac6191407e853f18a6495c7804c53a696151c29f86d901fa31447a394330aca10dc7ae84230dae217c40f8c07219a42d49bd8f4f0d1e127c7918e0d00ca2f4c00b90bd1e25314629f9256989f18cc626c43f2615312e2d6807108821492622c06f2205310621b9237270130f62c4811098731114106845718d91c0631b801723a2060c08e8700986f02c4022470182221c040874c3181d6032a130c2610a4d044e8e58112970b179c5c24c2b85ba0d1c1444c278f121aea610c14902f9014e27a8052983b17bc0599454982f0d4c11a417f8b8a0e340bf4c1580c601840d44c1380760cd42bf813298230b4407b4c0d8a6e14921f8c3bb07e13026a0a91c51095301631892a2980706bc2e2884d108530062bb83f922492ff656481a8867b0cf43a24bf58de61d625f8c2cb0cc234325e5c67322692e1e015801721712e16389878696eb1bcc3aa4a89951237f477a826d1e01252e1f1894a960715e458144f9835a13e40578b3f8bda468a59acc5f22b52c7e2e7850f06492c662ca83570ea9014e2f280529627106c2a74af38e4a4b42425c505109525465798951203a09c471e4af39f42386c1368f7692a309a41338e6091fb125434f83f9082239623b9c77327ea23f24a5c3e507360e7c9bf8234928300040e583ff05ea4fe23f5c1ed21420922316c53b0c591e6628683d4869719548a3420786960d5c58982068e9b16443a5c5090649081e1038b350bb618dc31c835506960d5c5e583250e9a00242b2812a8cfb2cfc5ba891086430b2416089c8840f081c58c42fd921a1fec3f5420786420d441ab82fd040e250433e803f123a145c4f542fd86ae0d5410783210012001431b800b0c720d4457989ef05fa10ac4f5874b0a32144c4fb8683091e104c4f686651b8a373c6ea83f9266e11cc4f8851d13e91d2e1ab835106aa083c579894105fa27ac2bf834b13ce13c4190832f123a1d2c163909b0156465217ec35706a20d541078af30696279c31284f106422cd400486390a2e145448e89f7058e1d2c17e86b90cbe1d44392812a8e9724744f78009037e002c4e880cd03ca02c46ab42fda13602ac3cc420f8012001402a851700b5081e1908b350012002c0de863906aa0d2c1ab83e307b62c7c5f8828d21362fd421885170a1e1454065848f0d722ff43a58459041e080c10382fd12963eb418e8f86929706f40e082e51f1e3dcc7c6868f0da642c217ec1bd05c6327c65182fc841f002c24781bf037a070420e820f05c63f4c7ea8f631f9a1b4c0e290a8841f002c24781bf0382083c01c8b851242) (ReplayFast.packedGroup 6 0x84c1308aa1053a1c0483b8dcd18c6495c64a85291cba41d430784a920e61004320885d1f3a202431b81cd039609c41018e5d157e3f82149c2932756226a0b4c637004a440c0b487ae85271b5c399829304260a7464a8c730812325c21884390d1e18dc622849f112a31fc6d748958d1e18dc0129103026e0044037805b112a07f446c4c458c6e390c6228d4e992f319c9164c7398e6328c3198475192e0ff2639c4cd154210e464c849f244e1a3c31b8c73220636bc63b8d6498e701a40378c72993318dc6a78c251bed226e14e889b093e1ccc7388c95881618dc03191d103060486090936a91371ccc149889b053a102c92b85470a52100442a90b311d63bba44dc63700d206848ad936b0212495a399c293053a1c0431b8b79093a2a4c36b86d50816495c2d78547180a1ccc778429384c20a7438084050526226c1308637093e2de4913868f203a31fe0378c7e91b3236492b4c7f990632540064a87a29e19ba149c70104c2101414e8637052600648a58031150e2de47f24a878e020a741308405052618dc543864115922de46e8907b088a2c2c9d5908296170c7453a4a8796f24202202c6d70daa4eac84242938426098414e870105261b54380829d04c2084c1498a8718fe2de42024a938d16237e2b288df2721101631b826116160c5431b8ac900c6084c1308701063a10140e58805116232642948a9323a132663768737089e420a63fca870c6e09848e880311ece0c749d58fa4950f098414e8a8716f23e82543c29d16f218dc1098261150e2c2e55f8fe4950f18dc56484050dd745840e5440584063742149c6371592018c7d18c7f23a2005c85e802b1fce2a1c1018529231a462c24e84452885084e130829d0e020bd417282eb05261bac1098405161618dc6564b0b9c360be4731440584c2101444dcb791cc1101632082610c6e018c5648019001a00c45bc90811fca41ec44d8dd084271bac14982eb05ca0a74380863704261904202843708722c2c5648b791bb92c2e5bc8e6a880b10145bc8ca30c661a3c64c8e42880b18dc0318ac900320034018840491bf1274372c5290a4e165c86844058c822de465188130c661a3c20286e523a63f0a372c01905ea07ac0fe81db04f236bc372902a880b070c8498ff92436378a109c6eb05260bac17a829d0e02101417c88df04262c2a46fc8df16172de473748df887218dc5648b791bc51016375829305d60bd414e87010c6e237c21c840515922de46c748df842610165bc8e20842718dc8e888df005614a420282128dd70a4c17582e505ea2a8414e87010c6e1bac5858c9f05f23874656d1d1002e060c087811d0815327e55086371cd23eac56491d11bb200c421c8fef1946080ca2b4b0b954218dc0e18641178a328c58586331f4e39a434691d1192a409a5e2c637086e10e47328ac91ba92c2e5508ca30c662ed400e90bd16152ed6031806f1cce1a3471f4b0b994618cc4098641154218dc00e91031706456c5da81ed16160a346eb92db0d1a36aa5dacfed0d1a32547df4b0b85ea1b940f581ed1cca3b840fe829503b609e481146eb85260b941308aa1053a1c0431b9077178a397400e864100c62b245da429385ca0984550829d0e0218dc14986eb1616406483b8bc500de00743209103176b42f48398dcd11363f82585c6eb05260b94550829d0e0218dc5da82f9204e01bc8818dd90872328c403881317aa2c2c7f74bb5976a1f6464f4ca3903e4574650cc8d0845327e3208aa1204632660378c9517052ed655086371f563de403791031b1610e45da8f690dca4ffc25493d1192f215485984cb08452ed60378b0b990642f2375c29305d60ba41308aa1053a1c045da8bc50dd62a845854c8d8a8e15241ff46eb8e022a841308293176a2f1417582e9053a0be437587d927e12f1683b82f91f392ed614982eb05d209845508bb50dd641d25dac1c305260bac1748aa1053a2c2e37593ff0fb3102c3ec92568dd71a34375429385d60a7424f8c8d052622543479226912b098444a8b0b16f23df2585c64116164d845bc902a961709845bc901c912b1a2c7be8641203a40ac205854718c10a4e646829d093e0b94174826115420fdc38082f90816151c44a8b0b04ce0a4a585d01f18c240ba149c49f0d1e518412585970526208244ac1c300ee09c414284c10c922ed432f8729023e2f1444a8b0a991b323464ac06f081616bc1ba8c91824205d2646c06f0c6e0034641c06f24ae16bc1ba810902e531fe8818dd2836b06d402b418587ca0fac189415b802204dc0888115030a056c1898345030d31f632f86488b53089c2d44c7786ea0bb262dc68b093a4d82629c49d268d312e21c8c37895230da543c183002e2a1c46f4a93802e237c0c1802b150f2a1c5494c3784e2459256fc81f22ba10849ba83fc82e3204c405881f0f72457444c84210846011402383fd07fe19bc33685e50b0216ec0b8489b888a1b9690d932710261b949b146a38a52236a2d1c7b5216610fc61b8420853b2f6c14e8aa10b461c0435147e3841a10fc0e5880121661ed444e8423008e0114336866f0ae60d0c09884e10d121f8a351d0670d1a2b7c807429d8b462a8435194110daa1c046258bdb20ca19047c982f90ffe072c0e6825f04e209a414e46a39542168c38085af19f2149429390690d4614a42a38565114a))) (q (ReplayFast.packedGroup 6 0x15945e281b51e923d1c36a82f911b62de42948f430a4a10ec2cf8b5d18e20c920dacbc509aa1a442b285550abe151c0da808902d21c0407e8407004a04dc21d85290a721474192846f08c607f402b85130a1a122c5d9808902d21c0407e88d503960bac17c8f5b16d64f5a46ac16901fa2004879909f03d60bbc18e88a51eba1a2c7a94407811205a438080fd080e23525e2c4d50d2215942a38261011205a4380863701fa3c047798efb289e3edc18e8b791dfa2f14601c067097d2f167808dfd09522db46b58025220617648d093c71cea2a24346861896db4a248b793d089ab1a442b2854704c202240b480fd0022005c5ae8f011df635ac26a8dfc96bb09840b480fd11aa2d747a38d751c0e3d2c1018271063a4af25aec08902d21c0407e8407880e35f45b68f5e880f03f40b48089178a1c0436a82f916ba22542034bc59af63d745b6c31d26a522562cb9201112a16ac6bb48d584c202240b4870101fa3c547898d6d1e1a1b5417c88948d23098404481690e0203f43488011002e2db446a8f151e2635b47868dff05f2312a46ac5230a52149c04481690e0203f446a82eb05f23d6c4168e0f176b12a49014b6d811205a407e8bb48d23148c29a85270b8e06d4044816901fa1a445b68bb59e02084c9e68efc96db148c294808902d21c0407e8b6d17673c5478986d516fd2db62938261011205a438080fd11aa0bd417582f91eb63d244168d7d0c6610e4101947491ab148c2948261011205a438080fd16ba3d2446a8f4696bb2d546bd8abf9afa235636a88da8d23009409b87af0bea0f3419280eb08c6015a0dac26101120fdc0b4870101fa3d5c77f8f111e8a0be434885270a46171c294853516aa35e40128011026e1ebc21e85f5079a07f419280eb03691a4613080fd02d23d143808f5705f202241fb85470aaa15947ac831d26a635e40128011026e10f40fe86ea811305a4380863501fa0224348863f0c8e3d5c77f82f9003e14f4291939108763d646bc86951e22101610184048d2b00c45b681150222502c34a4691811205a438080fd1e7e3cec36a86411e7a3be446a82f90ffe072c0e6827104d2381478d91cf004a00c46b982031e1502260b4870101fa197c04493a725321b5413086910c923cdc46a8633114e207c46e8abf0a8e15942118f41086210fc90e8d73063a04dc99d8f0a957f03f4380816901124a6436a93a70d22098479b865f0c9218dc2938597279a3ce463290f1094639f465393a091ab1a2c3468f391e361f8e03984be8d23098436a80fd0e0205a4323801f0a7a3bec29193910876151c7828d6b087e108c58590b31de6229c85e868b0d1a17369e38efc811303f438081690d2250cc36a82f9286609840448f370b9a1f8c6b945cd84c2070c32f8025002204dc21d85290a6a10f40fe81cb1002201484f88b1164a1bb47a08737047a113c9678f0a887b016c02a851708c910ee09b8011004a149429181150222157c1cc85cd06260d34237408984c202246438f47039614f440088050a464e4485988dd1162151c7ae8423084a1c745928b270e7210f421d85eb0b7a4ada348c1c301fa1c040b4865f0c6e1924348801f19f214f413085970a464e447a485471ebe1b5c4168633103e21d42118431087e10446be8495220612042448f50905b1a2c2d58f508d23197c38081c30c9203f40b486d505f202240e5869121e622943458ae71ea61cce2d58cf88113070c32f86370c6a07f41068205011200c40fc8323003e14f42918b6d0ddf315c08a469587320c4a044cd6d003e33e429e8025220604dc08a811100aa0e6404491428d23072c400880521e6227445888a50cd61a4459344d1840a101618e86ea853b12a41388c228527111458542138a4e148c2cb852921a505a61498213154218dc3998025220604dc008806909a205a42a3856516ba1494294829d27fe3e9c8478b2511aa237490e871d062a1df4416876a853b0a7455f84a90c6e1ccc56483f7154213040b48137004a00442af8b5d097611bc2a384d1220601bc149821304c21c04200885510ae216486690b30f7e22b445884050b32108c3f284310daa1bbc02b88a50d2a340a202d077080a40647ce86ef0d1a09b40e981d517661a925aec6370a3a31720b4c1690a4d2afe26886370e66440c564829304c22a8414e87011cba2ed470e8e690c821b545e285a9994618ca268c6370e66440c0378069002204dc56480250526084c550829d07ee1c040e1815b0a52134432485a916ba10c402d81fd157d2d7661b8ad504d238fa55fc3f70396463440084a9185e427c71f809b1be5134638086370e66440c0e1815b0a5201bc0348011026e2b24012829304262a8414e84d10b5240947338ee31fda099c14a81cd15aa2004218909f218e016a268c7010c6e1ccc88181c302b614d4294806f00d2004409b8ac9004a0a4c109826115420a741fb8abf03fa072c8c5918d1002201c402843121661f04458805701aa13ec205854720ea10d421b8bc5084a3b8481293f11a52134413386d50dde300c0404abf80b601549cc80f308c91cce1498aa1053a102c2a38733157e2d746c58dd70e020a4c5508dd90daa084c14e8c6711b52d763208dd71baa310464a8d4a957f0a7439988d98872226e205854718d9225621c92891946217c4038633219a2d72399c40b0526) (q (ReplayFast.packedGroup 6 0x1840d080e505120db498640e580c20a8c07291a68003000432c85611763149c2918baf885e4f842f985c7281a0c925bfc37b05c62cdc41e836482630cd409844b7871e12da57cc5f30a0e0c922c8c5910ea92b5616783eb07ba0fd255fc641037a4442046c65124ea009c2308015231e0164289920d017e023460848e79b96369c6e18dc71b92233636981c6912b0f641f282b490b3194c613474f895209b43534541899a1082184c74f0a820c22418c5250a46167c2a98324905f12a49e840c5818a4692416c2cf046a0f6c15a471f8da61ce4958470184ce092234bc345065a0f641894691803a4662343c31d243519a63c48b6f27ee1b3c97d4539853e4b6a253c43f248649fa227c8e728b24b6a21ec287265e0bac5ff440785de0bac3754287840a08b645388a5213e43cc34881ea8453035c2519278844b02448d741b5822a0d143774171886e204c405881f0f72457444c84210846011c85a866f09e617940b884a7119905a64008af8811306d4044801d045902260da864102d21c0407e8f570daa09847a2808904522ecc112843d19463d34319868d097e01cc790422d82d2022413081b50c8203f41148bb3044a1c0431a822d080e204c45a843d1aee3d4436a86330d1a3c7c1438f53047a09cc78742878e722c2c3378f0f03fa0a1a21ec225011205a438080fd152617345bc440799462e2c7a1422d81fa1c040b4808904c206d4320822917660894238822d22ba328c1ff83fd1e9235d429484a927220bcc7a590bd16163c32116c40701fa05a413082250c661a3411687e31e39101e0b4870101fa1734122c565279908b604480fd02d2089434687e3279a12fc2a3806718823802114c4070dae1c340da80130c6e00940068261044a190404483f702d203f409b843d0a8e157c2aa824504360754114822d022a043c5bc851d089e049429c8c15221a38247a68c411e8514e61df83cb0ed5113e196913b078a1daa21ec013004a148c42487af089e0f0c10d822d0659101e0da8013004a0894320808902d218dc07e84071eb21594549852710921ebc21e8f4c880f02240da801304c219041fb840703fa091461d844f8a6a0912203c08901fa05a411281b5002614e421b8ca3116a0094203866f062a0bbc39b8b790c66113c7a9868d0d0d14e601282610c6e3d2c09b8565152604ac09385271e8610f619485f52219101e0b481b500260094130864101120fdc31a84371946204c45a81eb0cde1cdc203821b252a09140fc83c1056204dc30a85551d01101e0b480fd1e2e15949cf4225836a190404483f702d203f47aa8261003a3d1c21b8ca3102622d41128f5d0aca4e4411e85351e2609cc6bd8849048a0f1e18a946484e7082c90d84070cdd0916012843c844b03f438081690c6a06d43208f551eb61b5404482611e8e10dc65188e3116a1ce4337866903fa1b0c112921d17621c7a112c315063a50ac78941b5811205a438080fd04c209cc1128017048a06d47a48efb1c0e0be461b41b5848a089400180fd0e0205a40da823d0b9a18dc04483f70c920f1c32f8b790d2e14e425f93d68d2f12fc77e453981fa1c040b485cd01122dfc17c85290a4a148c2a38894848b089400b800301fa1c040b481b5047a173413982610062022431a8f471e023d6c17c8ca3100e20bc0e581cd03fa097c5448baf03f1089631b870102d206d404483f70c920f1c139822504c200c431a80fd048a151c29c83ff0a521bbc097811f03f207f434b8f471af6108c376d2af008d1a5e0da80310c6a18dc380816901120fdc32483c7048a089413985470a720ffc29486ef023e07e40fe812f0a4a0ff400680fd047a1734130849d09520bcc211885f103e18cc3d990f3105a1a5c02392151ad50bce7a180671c0d09160da80310c6e003407e870102d208f42e682730112149c291852907fe4574122821305e51a1e8d08f268b9b1b5c36a8f5e85e702240b4870101fa18cc416868d16fe1732122c2730112148c29483ff10b222c442e88310a7245740da823d006205a4380863501fa3c047ad8f5d0daa0be48c58ad50dda18cc0fe871703ee0bcc12282a91e4514e61398261036a00c404481690e0218d407e885710ba42bc40485391e923bec7a382f924ca30dc625453990aa42cc1398422878f00c40089103026e10ec113805500b614d429c85171846157c19242738e0202241fb8649036a10c413986870a4614a4130808902d21c0407e8c2f078e2afc044821304c205a407e93cd1e851a1e130808902d21c0407e86870a4a10ec2cb8c2f188a3d2436a85ab24023d0a625cf1d239e381a622c0fd0e0205a404482610d0e10ec1e38c2f0a4a151c21c8d6b1afa1b5444a46878e0206d404483f70c92089411e92d10aaa157c218826102d203f429485390a3a0c9462286cb0d0d31160fe8227185e0f1c6228abf88722afc6b54c459df6463424a84a9093a381c1fd8f42878f0f1c21c8f4905f23bea1e3cd6b05f235f2193d401064e0f1c8e44c2f9e8e10e46bd4bb18a8e1df4291852917621ae2611c1370a4e1ebc05e8bc58bea0f325d9cbb3086e4a2a5d9d2a91e892ebe18a8bae96bb1a542914273802209ca46ac025258506d6380808907ee31f40da469185ca072a26ac025002210f609b843c880f0c549f141b584c202240b4870101fa1a442a3855f0aaa) (ReplayFast.packedGroup 6 0x1e0a64fc6390e5e081c3b287630e6a0eec00481270b2a07042d783ef06ee0f949a5875916a71b2c64f49d1933227444da891b16a6278a349c1bd0d25327e2ed81bf038218e46138b6f056a17cc64ec4dd06492ac60e0948102ca2ac24b9c5c10b8625ca64cc637037a12a454c8841192f00f448c4c95a1fe492a646c0090259321e3cb879514cd2d1e0de81bf183e2d1c10682031fb52d1e0df81bd168637121e4c3c9077a1d925a1cb4716852a560d681b315292eae1dd832c92d725d44b08bab12d531fe2f7945498fb17bc27d45c98b9217c41924c6d983e2d1c6cf47738b7a1dca635cc6b1f661b547c54c6b9f1603f46288f00805f00bc32c92d898c716ac2454b419bce09b474c4a979c0e03f47234a3186e20a22516c31121ed27c608684a301ae21bc3de8c1892830a5486092b887c300c41f049358f6643cc8668047025e2502496c13703b1223e00188878c8611523f3c27125251e3e13482488eff2424445854e8deb0cec29787e7110d076600181d88de303049f3459d8366227a232c6f1037a1194273c39b0de9119637882070bb6001431c859d0eae2fd419281150f1e11942fd81190e69119610380050b3a1d5c2ed832517ea045c3c785dd022a1d6436c80090c72139c44784650efe27c44fe89eb12fa1e440d684fb13da12f427193f6911f176c192800909ce001431b8415026e11b23bfc5db064a081c3ab800909ce1e3c5fa85dd08ca300435785f309c612f41d0870d037a06fc1038c3f156a0024002800b038244d43b583dd05be32c41bb8059028a2d043bf8879126a223c4e38a41125a2a5c5184935837e06f45168c5313851dfe48387f50efe26544f294131269223e2d9888e952f071403e8a9709592d064d98b41135625dc4cc83b708a12c8659081c512f2273c5d589c098a7071460f4c3f85ba08da600c63927ed1bc63788c012269307e60f8b43088a10e47cf4c1f9b0e3e541058f64983b0fe42dd86c49803194c5e583eb272a148a5fcc3cd024d210669f8d4d1a8e081421b8d4110823522582c79123e115fe2bb857f16092f2e3798eec86af16541ab875689f713ec2dd8c0097570edc60e4ba7840608146d64753800e04aa378cba707ca0fac37887590c3a1dea378c7530de234b25d3c753179634b2447c88f0b352e9671f8e6704d238723a9c7530c752e863c883ad26da42925a0cb410b6a16ec5d54b41974e16cc5d247538de22f2c1f5875296730e3c1cc8b408deb0d4437a831294e30ee43c3417f94e205fa172d0d708f901260248da71b5e165c2d58dab18a612749c88db305ca43ba024c53d0092148a3a8c1e30cbe1ce4102875104722e82024c5250a8e165c2d5851d1b562ce46d78c530c6643c440f849500921044218858507de112c2118da896731f146d886d3272236ca375c4af064915ae6d483f71b0610740df8dad047211a4102843713410f9e10286ea8093128c24e8d430036369a000d3850ad61964000939104c242b41f380488c0f0c448c286910c0e1c22597c0891b492b1631f882a94df01b425f49438a6e0c92412c6d326622c923e2c64310551ede31a87088d8b15ec36244418a12145c06542e58dae369205bc437191a4afa020c041165d0126019940d01524ff2021c26110550106020856319b9010602080430f8a30fa021c04317f202dc2188441183e04dc562404180862fe4024804119b202dc21b8ce5237a32d421887b719c2110460f81b30992133461f80e321da523414681fd046207a464e880b21e62fb40e5891f05ca334a05bc04317f2012405b88552166108c2a38848816f02dc85980411942336205bc94300862fe42208c1f008233640d781b3016e30fc0718bed1246249c4898a6f0a12209489940b7836606b499580b694df491c292494380862fe402487b719c2110460f804119b206cc2668c3f01c62fb448f8cd307fa0bbc23a88a68087010466c81b1036610e402187b510aa1ecc42f8ca08a3f156c211441f8872306c20f84830a8e165c28f83fe8f6f110460f804119b206c40d981ad12862fe421c80430f6e1f2453784c909ca02dc61f4a6f8362010466c81b30872010c3da885500ce123c24a93d09287110460f8067009200944a18cd30bb603f463585ad0c5e149a4a1c555027a04aa220cb39165e11042b28cee88832cbc92b8547088230fc0208cd918c62fe4011804900d206c40d7801114de003465a8cd3063a250c081896498cb06840c3c137030d318e21c8c64965f334c2058b2e8883110459c47c5808233640d981ad016e1f24431842525ce151c6318bf8888331b40208cd90f8a33842d680710882149a636c04119b21f146708b390b5a14923e2c1af036606b424f84cd01061f1405b4041808214f46368cd298e71a2c9194c6d802a022402e404197f231b431f864719ca32741069345008131b66368c1f0a7a006c02e4c6d97f206c40d781b318da10c402187b70f7e020c24a90c298db14f400f841498cb06c40d98423255e010a020c1b103664acc957804098c7012442448238056208a062c50d018931765b786c105a650e210ac6670afa0cf410a91c698af314c6d5868d1bad314e347868b1b5d312e6a886d71a8931161579281078a07ea61dc68b18a530de8fd93bd198530be25192a298231894891408d844e02325ffc2cd050515862fa90dc81cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b40de8a2314da27843c8934b0d2e1194147823502060dec4d789710a9f0aec852814928e514c610482df03022c1c0258009037e06f40e08add025a049c1a48329065a1d941d283d907ba0a0c298854f0b1e139c2b889e88b1f153c0d6857113a626ec15c8383070a2c1448683390ff6267ca09912f009e24822b8c36103361fec48687848a9f289c4f28243139d14c62a785310e26289c12189e48a63288c12189e088cb00243d7428f93fa1c4c4fc42098ae20024025818105be1194104812d037e06f49a58697024e0d241968329035a2c1c56e83dd0a6218dc20593cd0a4614a43d7882b020608d42c78f631dee0a3c513814912e9163e0df858f1f9a3f4c6cb8fc90d1e432c2cdc43926c5163e0d6828f144e25d44d98149040635c2147c713144627844d789f9051e2e822b8c1bf0096002416f8465025a049c1a4832d06520f7429881bd038210747b987af046a369410189b30e2626ba2a7c9cf0e26272a298c7650b2a2dd429144e98e261c5c50944a594da1c6c5074209809600240df81bd03822b74096812706920ca4196876b07b20f7410490011f0a1294821828304d226d2252c1bf1f96070480085db0c720a5475f86c109da137457b44658012119409d812688cb012c56e818113ba29841dc8b070bb6119405980ad149624ac2868325070a17cc4868a5b0ff605540cd446594c20ee458393d9070910b61a6869285bf002416f812c884f146435c42df8096070416f900b037e3f540c0800915ba049c1a48329065a0e94213815308c9109e0df8009024e0d2419683a506522c1c0058f350f62066c0b68a270fea040441e89fd06f60d92104c0090c72082216fc2df0a450826216859304110b7e004812d05be1d940c0804b001206fc09383490b1e0cb45ba83a501fa109a232ca2713a60a5463f4427960e1ec40cd8a6114da1fdc2b9943485bf012c16f43b7837e07041d6c3bd112a0dda104c5db001218e49f084e9085d06060c08989132a262c2f3804b00122b74096812712f60d242c783b706521d945ba89910e2615cc5c29435121106060258009075a0604104876a875b012c16f8764865306fc5d542df801208260df820915fe04b2104c009024d06064c5856f132a1e442f38009000a002c3af8427075a06044c88713170a241c484890d1a1e220c4748b0312fa049c1cd85db037a0d3c080831312b61b640d7837f0b7e227c8db853109e201dc25283f7098e26120c0c99500160024002875f084e0eb43c8898b009606fc0de81c1040e139c4be837b03021c6c4bf832d15ba049c1ec83dd12f62c6436c828312f2090c02081370382107410381bf037a08d44bb81c50412360a0c0c9951316179c0058009000a1d7c21383ad0f0e24342b787910096049c2ca854f15c5012e0048005001618e438687350e5e327c02582df131626542f38791030226242b783290ebe109c1d68787121a11942a7c5f30bb62be4192898509e214342dd859d12290ca62b789950bce07043b5898d072a0eec1bb85b3028a166ca1a889083030b7c4ca898b0bce012c64f86390e5e1cd43868009001607040c0876b072a0eec1bb816f0206049a0c0c58d0f2206f4273897d0bb60024002800b0ebe17cc57c8427064a26141d6837b0a1614343c3898f122a241c48782cb0366343c92881810676256c081893885bf012c64f86390e5e176c0048329024e165416f85f30e9a0c9428585230012049c2ca82070c6e18e45fa86830f5e0b3c89742df8e1a18e439a8c9f065200241e081270a92002c0e0876b072a0ddc0a2816f0f620b7a194c04b0c721cbc64f85db001218dc0df83290ef20e543b581270be6165450f874d064a142c341813712950ca60258c9f0c720ca439744658b2a049a194c5db0c72309c285854f08c90b7e0818a5882ef0fe45a3404b8c721cbc64f82070e6a012c3b583950d8219dc5b7404b8c721cd41948c9f0ebe06f431c872f09ce081c39a870d037e07040bb804b160e0b7c62e870d0012002c0de81c1144e29444fe897513660e845b78ab50cee273c4f280d3164202cc1218e8c85bf012c64f86390e5e1cd42b8897507420b7a2b8cb070c721cd438685db001206fc0de81c1077229c448687fb033e02ac3d0896b07421ebc11c854f8e8e1dea025c1bd0c721cbc64f84e7040e1cd43868009000a002c213898b132a256c4be83ad0bce0e843c382891206012c4bb82df98562dba025c2b70f220eb485281b310a2012c48a82df131d05de00486390e6a1cbc0938c9f0ebe06f4273870d000a002c0bb81af0a9e15c43c88b130bce181421383ad0f0e240c2f481168c0b1c340df81c10c7231722f4c595040e1bcc5fa81070f3a19e44be8977131e0b248524571993e1d7c5308995144e17a41d5837f029215c43048a788ae31d7c5138149075629842f4819b0fee222c386854c8a9f18145308995144e294451c85e90756052420d85710336153c44587f68c0b1814589877f142a20dc4c14b139316287441bc1490f611dfe0048005001615c441b8427130e0eb420d877f0f0d20de2b887b114e205244848a1911162c4a3c1c1c102ca20da302c6030c0a179c2f58783145d31761dc8a71121a1fec0cf80ab18b91ec658383b90f611a7e34e869f14d127464e889d698a706fc0de89ad1466272462989f68f07292c4c38a510ae2) (ReplayFast.packedGroup 6 0x15c11c426585fe060402583cb059200e41f183eb09e2176c00281bf0016070424a833d04be0b0c03e8265014623fc3bd87ad0d3e03742708e431c6602ac14a82b513bd0cf61f183eb0bb606f40e0833d09c21a64141877b13990cf61f183eb037a070414189c884cb12542ed8005001606f40e0825f00fa028c3bd869f09c2390c7108a6904ca17043ba430393921a644e642ff8302012c1e582c900720f8c1f581bd03820bfc141891885ff081c498892f07c613c42ed82ff0ef624ca17fc69b07164e3446388f90ee2210c37186e1122624740858928859314642dc40398096002400580390357142c35680cd066d058620d895080731b640c08207065e0f8c1f5800909e206f40e08283007224ac4978931123215cc16281310cc6245c1a38353025504c65ac8744807306f40c083e307d6070430482830eb61d741038c870db20cbc31b80390cbe459c1a38353069a0cf40988a5d143a271450482ff13e504c62b9874511da23bc34491ab282a283409889528073060402583cb001218140de83e307d6070414183630366081c643832f009600e419e8573060605845068a21139227dc38b837b074e0b0c89e416186c60cbc103833d0ae606cc64384f10596058438b874111da23c434486c709c219840d589b7059227a20d5c2cb036606ac4dd837b074e49420d5c2ff0d3a285c2878a1482c3081c6438617001200140df81bd141626741a982390356015c0a285090a1e15340b08a02867b321c5078a671446272c17f89f8860706f42ef8a0d144227244fb82e30e2e07147c74039837a0f8c1f581c10506002c90f8207068e0d24107830314ce26b44e489f712a6071401c833c86070d241a381bd07c60fac0e08283040e0cbc16585750bbe27e451189cb06f6071418145df8ae6198c37e87448aeb083c10383eb09e206fc0e08639135e26ac49d85730bbe15d45de92870a0e02aca1d45758366081c64384f10c7215d2181c3470692083c0d9800b243e081c643832f09e218e418189af135624ec2b985df067a15d65e3803b0d7a26944d0909b0a1e02ac33c89a2867b06f40e08d931b16360c6c7870f038d0c0e19e89550aea00e4181433d8ae6198c19e86fd8f4e50521b1c1b3040e321c19784f1037a297c52e8a1d138a0b2c1be86fd13e60bfc5048347069226a4107894f0cc6071401c8d8c85ff0df416581b3074e0b8c3ea8b370d12448441e84e105fe09a41b146fd840e297c1978345069a28244d483a70cf7198c68646098302081c00486370e0a18161a2834f025506060c0934b06e517a616682d517c214245fd43738d96189431b86390eaa33148b385e90a120b3c35e417f82fe05ec54288ff06e624ba2dcc6390a1a0c7c06086bc8a9b28145268a1913de1e5c1d38b7e8303012c0c0833788164fea18fc1bf038218e428683290d790b261d386fc830318943ab81bf00960f2c196863900124f8427881bd01561374076823705120de42f9828d0d5a030430282c91412297c4d48a5d12560cdc0c086630b7206cc38d42c9990e13c40df81bd0c1215345078a4f14ce24c419985e5059206cc33d8719063e1c6e6868c0906362dda18fc1b305920ccc52784f10016199451a850f091e291426987db074e0c6c18f81bf038210749928fcc89a71eb4440868901ba134c25184e08cf706fc33d871b1faa03f478b471b83660b2419981bd040a082c7c7884b0e270c64a18467b837e06f433d454d89e21c4c2a68a050e362932389c341037e247c49787170cc60b246988ff7230641522a6c4f10a9a143c3898a0114661c6e38b85b88e270b1c20d81668b7306fc0de87128a9b06fc0de854d14061c6c521454d836617942b984f10cf21d1c3ad854d0e2e28342dc8a108a9b15cc44b854d0b82222453488e50e851d1e0df81bd1416298c38dc7170e27198c33dcff71f62080c6044609990e13c44ce89af134a26b448b85730e2e17940d986090a1e268c2dc89b10cf21d6c4d54679955a16d496b460993422b4420d907e8c0b068402545f389ba00240058639019a146435e40ed89ba002400582a301da03322f4c6cb0c6e06fc0de863922ce19fc23182348b8b05ec2e288468bcf00240df800b037a0704167823518620ad22dcc5c10f2e1a6442687748b3b16744bd80b11229167605980af1235163e10381bf037a19ec61f45718012001428c851500b103ce00480050c721e3414486cf01e61af428480588a9f002400580c90a1a034a298c03d108111962dc85b512d10f162de85c114790ca616882b4824f002400281bf037a51aa025c04b001204b40df83c5024e0d243c4832c85bf18dc31c86850a2a4df2147c1bf037a0a3c105820d1d150a3e0df81bd1d2e080c75442098c6e06f41cc91970625060615d82c913ba1ab452e404b85be06041478a6107720824583804b001204b40938349065215c450e42df83020a3c53083b905be0824583804b0012070420e831d1412049c1a483290eca287423282e913e511960df8349065228740de869702021bfc4b68a530b7e2c32147d34b009606fc6468add05be163c38989e50012049c1a48329144e1e542918765088e2dd419683dd074a14c40c081ad037a1a5c232828f046a040c1bd89b30a9e25d22c7c04b0a46323400481bf024e0d241948765088e2dd419683dd074a2b7416f85310302)) (q (ReplayFast.packedGroup 6 0x6f437c84e705020442091c07d15320582029c1230071012e002800b0a26027c26040398bb600140df81bd009600e40298131064a04fc2ca858d16220f0c162832c827f00e42ed8131064a014c025939f027d0e3e00281c106ee0e4c1c7810e865f18dc0df81bd0c7244bc11c82dd0cfd0b163a486ee854700140884265926e24f403c8910836706cc0d88910842b0e8414041a58012002c16b82cd019905ae004800b0c720a8c6c8413f827e002409d812a827f06fc2494131809607042fa8601074e1d8c1df8395034a0dda029c13100a600e402585db027e0694192413180a60f8c01c804b0bb616e41d3813f0649046633e8917177e24ea063c1bf037a2cb45bb89a080a70024274811900a6031a08cc3e30072012c2ed863702d605743bd85b906120e9c19240c78072081c31b83eb018e44d431c86850096176c30083250b160992063c3e30072012c2ed80c70ef605ac3008aec818f04640048567040e4df436c81bd07c60fac0e082830012001431b86390e12170421785df00b60b141c58321040e0cbc10a84f702621d1452e8a33149a254c476803f09ea21ac06344f78ae615f451742158c7200242178a5f146a2554565803f1b9d04c60988a2b13de27045f781c5042904c619784f702610b16103832f127626944cb89af135a2b4427b82c50b0204c22efc0390b164d0a2e0c6370072012c2ed85ff06120c922a6c953127a1a6c4ab44e9800a2c441a2810e874f17d4300876a82330024029c347025500e602585db000a002c01c84e90a16144428c851502320e9c1f1820702d60b643bd80a30b6e01fc02982df869a043a029c009000a015c31c93e1037e06f416f80530cfa106e6a092551a7d0e9e9a58005023200e402583a70eca1d8c1df86930f06043a1d3c0050bb61dec711854c823313a428885190072012c2ed85c12696046455a877b074201fc36580050a22002c28c80a30a2a142c31c800927c206fc0de8c3f143e15c4029872f08360e9c7368d51041a389208cd34b0b8213a436785150a32144428580390c7200249f0804b000a002c0de87650ec60efc1b686930f062ac45ce80a100fe046450f8a970e6a0e9c99b8e511c4a0be473945c189d2145428c85110a1600e431c800927c2012c2ed8005037e002c0de81c107d60f8c103834906a60a0c39783a705be028c029816b0ef616dc03f8e251c6e0814736416b87c60f6c0e087650ec605ac1bb4567868a04aa0d5c1bd03820f642b3407f835601fc4df45b983821a822dbc5db02ba063c3bc83930ec915d6273810e82bb057c0ae876a8a9b0e8408745318012001428480570016028c0df81bd04720cdc33e83631b1a353455e8ddc866f002428480050a1a016419b893a89d300e431c861700961aec35c84dd08164372270c0050016028c0de81c1205a3ec46f08e6d21163bac8a4906c894b49040e4441b837e0f0c6fc43a7874e129452f43a789d2298438a8a0887170e2c533866514690e2e3318667146500e63c4803886c706fc0de8dd516a2367219bc507178e2ef2181ce0d02c225144cf407f835601fc4af42ff9dc63b4424f8df6835f27244dc895f137624644db89c70f2e0b2c1d381af02a22dfa0d5c2ff00f206aa17fc91300fa25a20bbc0050c6e105c492892302ee24a2140c15f06c5079631b8495001200140df81bd0c72104c3418059050228cc5008a3713aa1a640f28ff31b4208347b64281837e06f45a3828105fe24bc4ef8a0d007a079463642ff8cca1a6483d84391bb90a060df8a69126628444f18665007a07946cf41ab80fe24920c9c00903fa001402c86390c6e1a0c20981bd02c206045f185311249060634f830282c306fc0de8e331c42080c6a7407f950a01fc48c4053837a07044d48997134a05844d0403980960f2c004800b059206ac025803901560cda01cc181040e014c1f183eb037a070401c8283139500e60c0820700a6299c17f804b07960b240b38a450072143c5699415146a0cf484c8ad082cf01f434e819280a70bfc0d98181040e321c02583cb05920f8c1f584f10bb6001400581bd0382059c46786890fae014c24a838b0156137414085730816149c3ad82830146063c4b986110bca2704526807d23850a061f183eb037a070452e91c300ee01f414089c487170cdc02542658012001409c812b068a0452029c16705fe060402583cb05920f8c1f581bd038200e40298283137d014e46787d7118a21f410384f10c72141c2878ad30d7a426c0558265067a014c4d4433d801200140df81bd067909961f183eb037a070416380dd01be01dc01e8281137900e646388f9119e1f5c17f804b07960b2401c8181040e0f8c31c84f10bb606fc0de82c304ca141c2878ad30d7a426c05580dd01be01dc03c8037047206840c7895d007a259a029c9a500a626821b1c15d0ed1099612f85db000a002c52180a30ef6291c34d838b10861dd44b485b7284a29020b3c2ff00960f2c164803903020f8c1f585db037a07040b38a5d282a13843308a2f05061dec28789c50d3e28fa0b3c2ff00960f2c164803903020f8c1f581bd038209940b38283139226fca0a850f0cc226f20b3c3e309e2176c1618167282a4e34330877b148e143c51b4167840e13c40048005037e06f431c8a430a0e143c56986bd149a28cc84d841b0156059c4d6833d86a6) (q (ReplayFast.packedGroup 6 0x70400280a1073a0a0c16680c905aa0fac15b81ab0bb60c9403b8039037e18e42f486bd0d76309c1f684d901e60cb49ca8209024a040c0af817702ba07944c280ad13ad057e4bb8917133226c44d189ad133602b41c3869915b105761c5809e826300e42f88b32823716744c38927015a2762085c32507a6162437740f59302248405689d2818707046ad8d591ace0d8455340c1837e06f473b8d53040639d203dc977122e26644d189ad1336267c4ae80ad06f605242e1807b0fd9027e1478d62807700e401d809f0b5e00142ed851d013b046c62f403b8182027404f803b007217ec2ed8005001603d419285130216029c0af80c2821700ec04b803901ea17ec01d85db064a046c28989fb157503d604f8039000a160c2c480f502be044207ac0390182027401d80c38c721bc49fd86c0818300ec06185db007217ec01d809d0a1a0c9404f85b101e9027e01d80390bf6176c002809f0a1a0c942c185890222001400485db007217ec01d809d013e1434060832501320fec07ac55718210306192858901e9027e060803b007217ec2ed809f239a0f2c08582c90649042e060809f00720a0408d85830545027e04e809f00761d74060810b16b63f1a085c09f013a00ec1e580db14f5027e3b5803b013a0efc06d809e81eb03dc07a82db08dd036e0df81c10651030604e80390bf606a49fd83bf0ed5027601c85550139027e31c86c0813b00ec06080390bf6176c2f9832480f306fc0de86370c7219fc11c80790a9a4dc401f821480f306fc0de86370c7219fc11c816115a239aa01dc039023600ea029ce211c9a0be4737404981b64c743e88a3314aa290c43c84ac807700e42fd85db037a00ec04f83990216012410385870262139c19282350eca0f2c9fd80ed051101260d181bf0012001402b81bd013e0a7411c811900760e6417a80530c6e002c31c841500920f6c1ee83cb0626082439885b70eda06ac05192fb00f22674568886080f302745914049800a068c0048057013e0a7401d839905ea014c01c85fb0bb601240ae8235031e1d94577876d000a18dc20a81bf0012015c0de823902320b1416f81a5134215fc03c42df800a002c2888ab5014506960df8009000a015c0de8239023202761c5827a8093001431b81a3082a06fc0048057037a027c14e8239023200ec1cc82f500a600e42fd85db0382155492b8525064a2ba40c781a90eb60b1403b939101562e6c2f984dd0d5a146c0d2809d26e201241c58b5f1af10b160df81bd0472002431c8b231b762684568927d16910a7631b863925d6154213dc1bd038236b46c68dc51bba1a3414e8b5f1a9a060c6bc4079837e06f411c893b133a26bc568834300f2367a132c1bf1bd237b418e8dfa834b00240028057074e19f41c5886117d1027e01d809f0742176c3bd8c51034906ce004800500ae18dc0df81bd0c7219fc28d8239066e0e2c29841a5813e00ec1d085db0ef6027c01d83a121d614fc8e5409f807621b401c82810a3a1d8c3b483cb071d00ee002810f0016001401d809f0142176c0d282c524e5069653b80390bf6176c0df81c10c7206cc8e683cb0546160c1928507034a124a0d9c039000a08d43b2876927f606942298110834b06f40e08507034a09ea01dc0390bb6001401d8abb046a317c0d9851d0ed106ce2ed8abb1c462aec00282c5007217ec01d8abb046a068c004800500ae06cc02986370eca1da49fd82652452176c2c383250d5a17ca132c6370c721a0c132872528a508d60e088848367176c00281bf037a0d341978235030a1be462f403b800a00ec098810e807700240d1800500ae014c20d803b05be0cba070c1bf037a070420e8d8104ce350203cc31d0e4d00ee004800500ae06cc0de81c1135e26744d0893b122e25743ca83430076140c03c8285132d01e60df8389058601e40708d410e26351220dc0090346001402b8637037a070431c81fd0cfa1a1410a841b0982199c4b3892300f20a144de44c1837a0704498897100f20a144e5441b8012068c00280570c6e18e40fe86850cfa085402981bd038236b46c6826708360a144dc441b8012068c00280570c6e18e40fe86850cfa014c8958860874f06fc004800500ae06f431b86390cfe08e44ce89a11276245c56889ad22da233c8d58c1284cb06fc004800500ae06f431b86390cfe08e40e0828504ca268449d8997122e2b444ae803b00f23532132c1c1037a0a1431b86390cfe00240028057037e19f41908b23042a09941c58d9f1b5a377413689cb137a27244dc8501063a2f7210ac1bf037a106a0d1c2150072068c08d8aba842b13041d381a30072046c2ed886d042a063c88d9308842b13042ed821515e20a02260c3a7034600e408d85db000a2aec0af851d235d124e3f086bc885f0afc165891a874f001400580390bf6176c2c283250a1e028c050839d07da06f40e081ab050606940c181a8860f00240e08d431896353c6a883071a9504c60de84e7040e00e48e6813115e5068e0d180390bf6176c2c283250a1e0fb4002800b037a07041d380a3035609ec0d281a8874f068c01c811b0bb60fb42fd8585064a145431c86b9079600e42ed800518be0e3c28e92fd1c461da2162c6ff0221068e01c85fb0bb61614192851507da18e40d081c1034606fc0de8c51030a50ea09fc9cb132e2b6c4e44131800a) (ReplayFast.packedGroup 6 0x57c060828f018635520afc99d134225dc4d789a51362245c1d7857d0f2a0f1427c40a1801614940ba81030141029e31b8039027e16240d1810b00f2176c1928bfb143e0a041f183d91056002c25f8379009200ec2a38005072a0db41c981170a3a1d8c05386ab0589029e1638bfb15d2176c00480050016314c02580a7059a082403f83b7032610bc0af42cd842a321c1638bfb09e218e4286831f0d7a02ac14682cd042308441998341141d0b364ce89a112ee26bc4d589a50afa06b41d88465167d084662981bf037a0c8436388d105aa343410882cd10c2031c18c831b1fed0b364dc81c513cd08467c4821105990b560df81bd17ee32ba163c009000a01642b880eb063d068e01c813f0b12176c31c82c705121e3416a83250bee068a16ac78d0c720a8c1de82cb8d760b2628586c0858f04e409f42c58a32144435680a08547176ca0f42818c7244aa0d9c03b0072002c0e085f10545068e06e8199877a1b0209fc0790501042e098839501b9039e1d081a280f300e42ed8005037a18e403c83db0f1a0f041dd87650d761b0406e850b021501e601c800501ce047c03c811481cf002496140798072160c31c8729009200ec2ed8009000a06fc005811f021e0b2425f851d058e0cb41f1855f064a0b2c07386bd00f2426c28980ca81cf012401c8729023e0b2c16286370c721a1401d85db001206fc00581bd0382146408c820911ce426c08d8d631aaa355c6b38d5f1ad210dc3a84079809200e439482cb09e20b1431b86390d0a0c5401d85470bb607040d982150d7a314c3bd831f051a1da405580e706ee051409f89a1132e2a744d1890500f104fe0df81bd06421b1c46287f3059a04fc4f7897d0bda066209fc1bf037a150c09f8b76859b307c7cf80d91ed504fe0e282f9027e24f2165c50d0a0e142c0d942c78bb60b1c8df42c98c6e20aa163c3a10ef50b162ab8ae88547223406e419f8bde067a141c039037e06f40c283450d2e12dc189872d07361d92140c009007604920a5c97d136e258c4fa814b151508d64bc80ad123101f600289a1132e269c48b89a3136201f447e416f864a1624587414381fa39e207cc5850a2e0c9206ec0390be2110a050c0050016029c00480d3023601fc6f680fd1bc9025e005800901a600140538fc7023601fc1324051864a013e2c48124809300ec01c85db0012002c0e08a7300920b5c04b804f07da161428b83250be217e4098876b02de0e7c1bb9109077a034c07c8051161d013e004803b0286001406e805b009e0284093414394e6012406e80f101c600e42ed86390b120c942fb813105022ad435e404f94e6012406e80f1000a18dc04b80390bb606f431c81430d0619fc0278587064a15d4098414394e6012406e803901e2176c55a8131064a025c2c1814281bb037402480c5050229cc07380970072176c0028235156a1ab40988763064a114c61e423594e6012407380970072176c0028639272e17e411a40dd809203745398049012e00ec01c85db00120014005854f01a617dc11ac32501e7160c61e40dd85ae18e423580f90a1a1af2050c3470249012601d80090016012414680c9007202842c280050b12015c31b86250b0e070431c80dd0d0a04640798235271e085211acdad052a358a079c039014216242c28009000a015c06e81190c6e161c31c8685037e367c10a80390142161431b85870c720024002858900ae03743428625271d0126004803901421614002858900ae161c01d8637037e002c31c804901ba0a0c342811901e6367a10ac38b15a10126004803901421614002858900ae161c01d800b01ba0a0c02480f381e608d41c586af01960a02024c283007202842c485850012001402b80dd023218dc2c386390d0a085430a86250962160c2b68a7300ee097c01d85470016371415182c50156032c27284eb0d5e37546e786750df6125424b849d009205da162c2cd001200e40508589007606fc0e0943902490a8e08c891b13aa278449f8999058e140c1a087aa850700e405085850c6e161c31c8009000a162402b80dd0d0a00ec00584c901960a044cc859d046a027a140c1bf038218e43f083c90f1a2ad435c423593aa27843338998842b00242c280050b12015c30a86370c4a12c42c381bd038218e406e82150d0a04642648da7085615aa10ac0090b0a00142c480570b0e18dc0de81c10c72037434281191b5a03cc5d38d8281e726944cc86af15a103762c285870c6e06fc0de863904722b3433f83e305b102860de81c101e62ad41cf80a117fe03720d5c68f154903762ed81bd038218e435e86bb07be17a414140a1807600240df81bd01420b5411b8347279d028606e80f3156a29cc12f803b0072176c0048005037e002c0e08639035608243f086bd0d76309c1f6875b07be01643178507014214945e581030716057408c836310c236b435a8d9e8413032c2768c9c82af0e143c089910e2a25fa06ec0f3073e2ad45398077037a070448b8bff135a1414165803b12ee266405680dd0f9e240c3f982090eba1d6c4cf89ab0bc6055c1da4209870a26ca0d4cd651dce111476840f394e6176c002800b037a0704098832501e614446588ca8834b03f46ad40f38bb604c4192803b001206fc00581c10c7206ac07985070196124a0d1c7630f061d92079c03b0012002c0de8a730262)))) (q (q (ReplayFast.packedGroup 6 0x3a61348df6813f06fc0de8997137a027c1478b42818f01e4024803b0072176c00480050c6e002c31c828d018e03d406980c10d821af419287890ae2145428c85110d9610ac20980a3091e03a207ac0c7051a01e401c85db0bee0c9400285db00720fb431b8507082618e428586830012143402c80490016028c01d854f09b2135c42c80e981c203b407482ff03521b9a074c0e1009206fc13480e9132e35841018ea681db06f47488b411d26355421c89bc81d3038402481bf04d22af44cb8de904060c1a070c1bd03823a3475b8ebb157a37aa063c28d00f2012401d80390a8e176c00480050c6e002c0de81c10c7202ac060832501ce13241f684d90a1a142c28384d700b22fec05182350d76216420989510efa038420e842510ca2384063856b1b4d031e00286370826002402c8119018e0d5c10a84e1063a1b5c39140e18076012411a8009000a016414680510c6e0a5412180e101ea04643ae83570e06041c38240e78c721af428c811a818317dc57d409784ce09c475d407b8dae071a03cc03b0072176c00481bf001606f40e08639012e01e42fb832501da143428586bb105a0fb40028009251901e604b803b0072176c004800b038218e436086b9059e163c06083250bba17c406e810b018603a41de837705124fdc0558209028a08cc03c83d5013201ea060c6390d721b042ed8009037e002c0de80ed173a426c61f4097807600e42ed80090bf21e343c48af5064a025c35b93cf0bcd025e2ed80390bf20c940df81bd0c72025c35e8be10a2a146419e8c3e812f00ec2ed80390bf20c943c48af50f1a00240df81bd07da1aac2868507024a025c09b8c16812f0014024800b014601442ed83e5012e029e628818e812f0f9415b800900762bd409280050092002c05185db007217e419284f100a21b640df81bd038201fc9b583770a7e475c09b875b0472197c04b897912be26ec4e6814902fd025e54580a7128a025c0c08984814f001450a8a1b144a23f450b4097829222f44a24053835a06c449c405180a2025c07380530076176c06080a702221dec09840e787b2039a060c5db0ef600e42c48583012e014402985db0ec61d940b2842d0225025e029803b00121e2457a93cf00721e240298af50bf200ec004804f0bb606fc0de8639064a0dcc04b86cf04720b3c06086bc8223176c004800b0c720c9407682cb01d306fc0e080e881db1374213820881d30ef457540c3807218e42fb810b033206ca028c0510072001407980e900a600ec01c85db0bf21e343c480c3064903a601c80e90a3a176c88b40e9800a044408b834f0d25014601c800500a203cc053c76b01ba014c01d85db037e06f419282a307b20f941f180a716a608da028c03b01ba014c01c85db00121e343c48b0900a2030e2ed81bf037a18e405383eb0d9e0b3c1b986bd047203061f68137024d029e5848009279e025e0df81bd06e608da029c049007600e42ed8009037a014c0c28283014e0304189869307b20de41cc839b0eca1e2457981250b12041c19280c3131225dc4c8897f132615e42de86e10666025c19f8663131d030e278800b02da030c04b80e9132e26bc4cf895d13622a744d381490dc23d6a074c3b1035a03b4199813f01d20c8433d89c881d306b416087db24a60f5c34487f310761fbc07486630d8d03a64b780e91441025e35586ad0a22025a09fc1ad01da25c44e58a57144629ac16085bd109d03b63c9879514d503a60a481bf0382066c0cb83670c0602ac1218c21056a2582061c1ad1372283c4ce89ff12ca281c160879506820eac2df884e8183014c141803b001245ea053c5db1c4604c203ec07900f7261452482fd0709014e2ed80530262042c3bd407980f601e40ce87f90ff62204486878514a22ab4532407b930e26342da8aad08e603a443f4079835a0f3c1dc83b114a229b45328a1309e619e41a4858112b1014e01c80790b0a176c1f680490076002400281bf0016070431c832501f213c428784410a2a1bdc24780a30d721af43c6889521361dec19692d100f6014c4c289bf140629145218a47134606b41d883830d36234a029c637037a06044158053153623243b382f9093e41ba029c1bd00a501ee4be89b7123a27dc4f789ed015e059a03cc03b0072176c03c807b07ca01f43bd813102dd02862fb85f90d7101f603d83eb07ba01e4024803b0072151c31b84f10c4a2fec16386cf01da2ba43ac8215063e0a04170828d105601f405080a713ce27ac48e803d10c1029e0de83830a86325c4de40a193360e0c4cb407d98a603044ce899b134225dc4d78917152a0cc41d88bf080f701e4024803b0072151c2ed86370c7204fc2c48ae903460f641bc810b064a13c45fd8a1f05020b1c41580a70142085403d850d0d721af4146807d0eb603044ce899b134226bc4d8899f05c615f441940c1842a321c108407d8a2618dc415852502060b3203dc215058e2fec01c858915d2012401d85db001200140df800b037a070431c8209056a1aec35e8507014601f42928175020601fc03d81af0296071470f407d800a012400580a3007600e428e875b00fa27440ae817703ca02b44c240a1814e04fc0d180390b120f642ed810b064a0b1c03c8bfb143e012401d8009037e002c0de81c10c721464288850b04120ad4360811b014214742d7875b13a2) (q (ReplayFast.packedGroup 6 0x20840e481cd04964e2c19c82bb05f20bec1d48844800b00240258051007200f42c386370b061c0c3b687090c2a161400286250962162418480f3007603141978119001500ee31b8639024e1abc33f400b85ea0a7419793f3042a09ec6dd4009809600e401e85870c6e012430a8585000a189425885890ada176c0058009136a278449f89d5068600ec4eb84bd098e121403b84911236140c1619348807700e401e85830012276c2dd858513aa0fe42c4893f0b0e27841a180510db218dc18486c5006e00fc19789988013012c0288039007a161c31b85830e061de401d858900a61c2402486150b0a001431284b10ada1b642ed80090c72013c1a6832f01e600dc02b812705b6197c33f82890d560e9403c807d00b20eec03f89bf130a29145248a1705720e143ca809880ff01fc51c8a6d012e296203fc79100fe260c4de8a35142a0e1415c809986860df488e407f80fe26444c480978686307203fc7910bde0e1427d890914ae23a41a1874480fb014c49c8947129a2ca44ac8c7d129101e604c84c680b3016409987dd2356240c47781570e8a29b202cc3350686283a027c039007a161c31b85850c721a142c48625007600240279135024a0fac1ee8039007a161c0df85590659013e01c803d0b0e18dc02885830e12162401d8009037e18e435d88590f1a04941a2832c8097014401c803d0b0e18dc2c187030eda1c240248615000a162401d85db001218e402580590156013c03c846f08d61af203cc04f007200ec024803d00a2161c31b85830e121c0c3b68779009618941a682db05121e3489f404f801200e401e803b009201442c386370b061c24381876d0ef2012c02c80ab2136182c0274059807200ec024803d00a218542c386370b061c24381876d0ef2012c2c28639001218942c480590cfe1a1497582dd05121e343608677009d016617a80050c6e12c42a385db00120164237834d024d016631c8009085606fc00581bd04720164069828d27e6321c10a80791bba3fcc6248fae80f306fc0de82390c72002421581c100f2265c4de89c3127a2d1c60f83f9007e52242b54079837a18e4004842b037e070403c8f9f1b1a3dac7bd8f9504d6098c21c89831456251c06c85ed167901e60e08269083a31246d64059837e06f411c81c108d6027c10a8eb91dce09a474b404b8b0a18e4004842b0c2a001431b8625096216242c381bf001606f40e080cb00ae0a7411c81190096046c04f8d651ab209a46aa404b837e06f42c28587053a08e417a8615000a18dc31284b127e608546dd827b01e500f6024803b0072151c00480050c6e002c0de81c10c7201e403e803d00960164247807f0a3215c428a80a30856104c0508951012e029c4828ba502c213344d240a7947626140578924812f06f40e089510016123c04b827104da03847bc40a192f227040578918812f002c24781bd0382254454c8ba5099a28ea03fc04b00fa02ac01c85db0c720c9406e80c1037e070406d4059809600f403e80ab00f2014401d80390bb618dc0df800b038218e428885c9064a18bc2fc813101ba1754600805908d6036c08d4059880611843798684809700e42ed863900960284192404b80f2012c09b820e80970014024800b007a01f405586390d721e3418f804b0a1e028c24781bf0076039c0e0889500a201e400481bd00b22a3404b807f26d60ddc18191d70eb606044df8a3b12a213345d24059807a0014028804b0a1e0d2c02c409780a2176c0534059a26e11a2025c1bf007a2dbc03e80ab0076039c84d86390d721e34196831f00a2012403c8039001218dc00586830a36041c25f88f5024a012c08081030e1100f603e80c700f2012401c85470bb60fb42fb8325000a18dc28384130c72142c34180090a1a016400580a30992136426b8097132e26f448c89c9137e2d1c01e86651932377204bc6390c6e1a0c004800500b2002c05181bd038225440618097083a2e9c7be8f791c2a03863458c2e818718e431b86830012001402c800b014606fc4d08917177a1bec06b843f1c61025e0de81c112a2001431b8413012e28a40918922812f06fc0de8b47183e10e421b82671a9901f603c80490072176c00480050c6e002c0de863900fa0fb42fb83250a1a142c28380a300b21a0c20984d909ae137404f80e901c101f601d80390bb600240df800b038218e403e80970a220c942e485f901ba030c060862f077a130c16982090569025e03e849500f2014401d80390a8e176c0048637001618e40508b6f0d720c943c6850f0a2610ac16386830412041c47a82151ac63b645b68ece80fb01e401d80390bb6002431b800b0c72025c104807d01422dbc35c80f90d0603b4083810b0eb603d2085c051007218dc9148768820f081c9ca40f5a3ae0142076c0510ec2475a03ec00b0076002404b80d30566176c104816b0072070428c86ad064a17742f880dd02160ddc1448145040e01f204bc0790072176c0df81c10c72025c19280dd0142030406dc3bd1695025e024800b091e00ec2ed8005037e06f40e0863909e2025c5b786b90d7a1e3484d889501b60ad419680a3056e03840748979138224644e489bf137217b4269826507621fe403f819d028a063a074cb4104ce03a204bc00b091e00240028637038218e42b885150a321b2c215841301460384076809f012e) (ReplayFast.packedGroup 6 0x652070cf391aee3d4c79681291e1e0c740708f4d0a920cca070cf3906863cb47a98f0f1aee00d47a18439032a0764294853507fe215484f86e903fa192c07041d98252148a070c64122720c143aa80e0832b00140ca8f4d0252090c29185291e5a3bf401a8f43269614f47a88f3905f22d94787865b011218ea0cac1290a4e0cf400285230a6a171c012910300b204dc61185f5032a076219ec1290a4614a419e8f4d1aee3cb477e8129269614f47a88f3905f20d7a19ecd770252148c29482430c9a3cb477e8129006a3d0c9a58ac51ea23ce417c843916aa462c78781fd23d1090e1a28f390f8a090c09481b484873bf47968f53068a3ce43e28f5105f200d47a18d77067a3d3410680d9087e090a19ec33d068b04a477e8f531e5a1b5c1a18f510a920d12070c0e10d010d1617c88db1e9d06d609b88490a7a06d21a1c12926950d06796833f811220aa0dac01f03690ce629e843a82533cb40448129049f195c0d4c0050c7504a62a38f0f066e3d3419c8f2d03523ce41a08efd067e3d4412780351e864874471881f0a7a04a4211433f83523ce42a38f0f066e3d3419c8f2d06823bf432380351e860cfc22a4341806a3d0c10291d50862007c29e8089082906a619c83371e9a00d47a18f0f0a8e10dca3891d51dfa07f43488f510352093a19fc013004235dc79c8445241d0ce619c8f0e867b2b1479c433986723cb219dc00506b50ce618e824e84f72c6413d8114866f3cb419ac08905710cc63258078863f0c44306424f8aca3d4a0cac463064901e60029306808718d44154035806a010c79c403581520fdc19881950cba00d42b18a83049e01e49fe858b0a45065619880a91e9a3c3c2b181950cb23d4c9a58f511e5a0a4c18f4333a40a486a0cacf4d26963d440198b9908620ccc7a99391175e0652199cf2d0e1a0c7453a831f863e35da198c0a91e9a3bf479683290cba196478785631ea64d2c7a8832f85f21342194c56300662ec2190c563249d0c7e130856300f2212402c83c3065a0c6e18293ea86331a2c780431381123bda184c4371875051e0028146860f1324108426b88be09aa181c68d25810bfe3298789273e163416342fd8dae3bda171c8691902217c44c820b24361c4433742e19e0a1b4c78142df83d610dc5c640918bae02440c740ef81de009c10f805485b30014006407f921a1fec03f42d798f607aa16ac2f90a7e3c92169c26904ce3932168c59920090b3e21f88670f3d0b36251826d0d160724403926f0f8221d460542cb805601ac5c142c78e5e50bc39a42c5813e441494742c390621694292410b8916135c08542c1803e2f2429e83ed08210aee2cf8c0c8573001418640fb916e011204ac01526a9013616d8513012a013407d42b78a7a148214ec58312850a3e00d919a850700648cd428184d2250213dc35125a109ae22d832484cb098c29b8c630e96104a131c4b30dd5094e2f885f70915090e39c8a86846b1fc40be42338c8e20aa10ec32507de4b8210bd3910aca1b920a4c87702910856409879e83cb12a40f242118f3e49b40ee420f8d1a09b456140f58b4a03d2104d2ff07f9081e07e8e4483cb1e8c55941dd841619b20e2c4df069507067ff80fd1e3506fe07e8ef2837b3cf407e90388377302435241b3842e086414441b184ce202493341af893a1a9a0d6c01303b9025e04b8161093e11f20d4c253257d068e347819c833f04dc0dd419d840a0a5469a419ba4824aca0ccc20d087e4ea4959419783fa05b205ec85d10d210dc2108423216a306c1ff85e509e612ac2dd856f10f5016e09b8025125a016c16d80bd046e0f6c1a68817021d064e222820d1a6a22bc45386330f762024640889d22ba011402392f7243619b49f482c309fe0cec1c19495075e1f6a0c8c4fd094d06062949172817f001c001805b00aa02fc16891e682ff09047208e4b28f206040bf8e64830313347208295102606043e5887501762a3c6858153075616d422841819c820a5440790af049a1a3c7328e4b02ff03f45508e0a82ef4c4409a81758a8e05be2cb923282db2dec26a416b8dae22920b3c2690d1a48f20b2c0051a5905860448e4c82bf06440c340a581aa02920aec635100e2084a1493590e01055e403881317a9051e007919a816b099c06b92f7052a200440387c70f82051c05a414b81124f020a4c85d170104fe00d84b9082104ce2c485c881a701a40694131895209c410e8b8e824f019413c81b682471cfc93a411ba1fe4b7208cc44527c9045e9e59134822714f429f86488223190c31f863717b218945db410b89c60c92083c3a12935040e36a86d72109040631a83f281f32024a3740f58b3e0c92079c20b088a51d2076c43f0416227445d40e98d9a459a073c32b24610386342851508cd037600f8c9a81b710dc28f922281b308340e540cb8d1a5122063c6d324bd031634590e4818715ec37a40c18ca619a2057c6571889029e5958b4881430e342e2409f8d1a511a04cc68d0e9d025e345847a8077007401d407f8772067a03ec397167101e60098b3a80b300943d7405780265262029c013265901461a383f0809f162c58f404b8ca24f22024c657292100fe55b8aae807b1a34935403b9d3e188a01cd21d164a1ce43358b270e3a19bc28085bd076615dc21285eb23f1002e21f820b0dda4aca004c269100e))) (q (ReplayFast.packedGroup 6 0x105677b8ef50c6a105420bc6571de5105634786d7114e427c319881f02d6433418e80ed28f207b46b58e75051a0fc4209c82b1df10fc65f284c921da37f406dc49f01b50ec6325812a872b20ac785438990563cda1b6cf0d1e963c747958e7f02371b5c18e811a84770db478b4225876211420ecc01f07a1045e3c482a91522216428581168277133490940918c86007c11d854507a6024420b850f08da187409d82250c3d04ae0ec812b0f8a007c562853d16b9066e0cd927e84e709cc2e68f3486c70dac09141d983b2090c0954357a45a10841a5c52910c6149443992e4867b42cc97342fd8f52052216fc02d05c10a9e032800f05b1076616f812b001a07647828f411eb23d7424e83291e960c2485a8e8922ba00b401e8f27054e4ce20ecc2df025600340ec9339054e0ca419e83630d160d8c0f982fd0dae39ec1848f2a85fb0d8c1f8835683e73cbc7a286d707e1076616f812b001a0d2c17e81d906520d7c1c38f3102d607cc866887307290e1e0188341971600f217ecef51dee01ec78042e180c2104a16fc33105c2003416f8c8f19263d047ae8f5f066e0d0479341d9870e0762170cf051df20034780868b05fa0b841c442fd801a18f417e4413802e0b62189d09f21661e240f581e9062a0a3468b93bd0d8104ae1898ae702551016316888f0807005416c43fb80d60f421fccf250daa3c621f9ce7d076e38121f8c49d0c660dec62d915d10ea382c9e892bb07be35e21f6c3b71c010f7e1db8e8287bb14fc9c843d796e60022002c00510450a0e0028282812b001404a428f800a0a3a1eac00523350f4e002923a87a3001485f43cf800a30921e5c005170d0f260028afc878b001459a43c3800a2eda1e0c0050bb10efe00283d0877700148bb43b9800a2f7a1dbc00517d90ed60028ac8875700148a24383800a4b121b9c00522b50d6e00291ec86a300148a54349800a47421a1c28d10b10cde24e834322ba21d485b83fd158e4974295852d09ea17846794313825606a41b1833d1526003202fc4390626017a173c0051a0104ae09582e7001a3c5c78983491e2a1b4c0e383371e0d0d26789864306e5016e2188035806a061c42485fb00b5072e0978c5e81ff03fc929412b85ce00341a4812b1eba1a2c1d98f5f1e6a17340e583391afd04ae1db834905ce00341c18329067209cc1da8351267204ac1ad868b114e427c1d58d71063a0e721d5c0ed06ad0d6e6bd83ab1e6104ae7aa8d7902563cba1a8c34b06b60a1c1a84383800a2d3c17341cb915e2024101838303950ede56282e6876b3d6c6be8f3302571a2c09543b3800a2d3a1d5c2f908090d2600683491e090bf617e93391e02071c77a43a7850e3cd21d2c00517da0dec6ff43a1886e2e521cfc49d25750e769258d788737127c9014395800a18ec5c08362868b00141a240d9800a440a061c0d9041a030c023439385ea51d21c7c89d1e5e3cac10288d68717127c85a4379800a0de21c4d2a11e010e1e36b8f2887070be479a437d832e35e21bdc49f244d0de673f8d7517da381a1b9d3391e0e071c1b6c6d71e110d8e0448f30861b1b4c5bc42e7801a0ca41868f4b1e0a3c5c7a083631eb2081479a8f5d093a316c22b90b510162174925880905ce43ea1b1c0051e6a0d8c9c985cc86c73d7424e868b16d6229429490cd27a235fc198843a861b0ca4006830d06c63c2a1b3cc5b1e250d8e789868b1e121b5c5c4816a86b73c840e38f5486a33cc40e38f1886971a2c3478f22861b003416f830d1e763be41028f3d0d160d6c794430d801a0b7c186834f06be4ce41a58351040a10dc651880710262f4c0e486e900d613f42668e7a86973d147a3834b1e550d6e18e86d723f90d3e1a786d71e5e3cac1ad8f3086bf3c647918f211e3a1b5c62d435b840a10dc9b3435781123caa1a8c0891e5d0cbe1978f248627328c403430d800a0c4c31d42df801a0c3479486d705be0762186c005001a0cc4139835706a2071c1868f3086af0d5c34582df1e610d5e13988a50c66433443a82df17023cc21a8c005061a3c62094c005040a1a3c0ce91e51cfa04a4702434f8d1e071c7aa82871e610d3678c8f231e420d2e18e86d70d1632521a4cf011dee1b5c0e38ef506264ce21a2ce7b1ae22fb4701432f9e320cbc79043438d1600221a0d33901123cd219ec0891e510c36044830c866f3c2416fc089267109ce36b86d31e65076679e81c71e3504ae101831d23f9043e10191fc811f000c0328137011e043c08a911b04ad049609293e702550656002865b220604dc4248061064e47242b48bfc8253005c86c4091800a190c00a81372206151420b8be7022a0e6404840398396200440290b3113a23744588038806b24b446a82db068e08da006c195046606540ec800d1e5a00d4787865b0112014a01ac0351e863ce419b8f4d03b2003409493910a5221240b6831503fa0b7a0ecc00d03b2090e002865b047a18ea0ecc1951aee08cc7878f39000a00349c88529006a3d0c21c819507fe215484f889d01c23d341398d2c81c300143208bde801b0654119819501c200d4006821b14fe05b2006c005032a03840098025001a04a4424805907860cb4182808f236103861a08f531aee3ce407082431e9a3cb40ca8129003a4d2c7a881d90a52034430781fd05ea02240ef4333861601241444243957e) (q (ReplayFast.packedGroup 6 0xd406c42d5852a0b543e380bb02a6055431042d58d1e207443882d519090d36345839e863341241028318865f201c8259049040a2f4c5c7830380ca392204fc2951026208404f42d582b2342a0ced04520fa059410286e9210901c69e993e8809f300c16a85ab009e149c29284bf0b0601c40ce83031df1067625f8071009e4f1ca4785ab0a4a14a42938ef70aca3c1436b819d1e010b5607e8733009e0cbc16a8f830b56013c29385250a8e14a42cc8f8885ab013c7c185ab009e1494294852705aa0cc470b8f8d1f1606742b2944a865f07140278f8485ab013c3f18f72809f29bc6018aa105aa013c1ce804f05aa0cbc1b6834d0e6638121a6c5ab025202242938525097e160c001834d05723cea1cec7331cf90db62d585270a4a160c79483038a6e0c0c085432f809e0b542d587e30a4e149425f8f1b0aaa15942af853b00060994793863f065d0b56550836d009e0b54120839d151216ac29385250a8e1594294859901120e941d08e851bca3a2436b819c874b1a3415c8f548743186417792c0873b0b541b6804f0b56149c2b285ab0a4e151c29285290b323cbc2d585250a52380c798819d066209ca16ac04f073a16ac29287e30a52380416a8a891e4612a48b4439d809e0e721b6caa1009e0e841d28241074e2a2455181c50482078c7a38f4501121a341dc836c874f071473f43a5809e1f8c0e28f1c8743013c0e28f2a873b1f8c78c43959d7e410c820829505890e3e34688ae8713099c101931301350e0ea01885e82bf481c699831502bd0466105811886cf1a3413692c0809f300c027435f903e055a1a7cbb90cdd081e06c8dba813f4cbc04f9050816b2b5c022404f94de1f8c02780b50e66064a05ac0b5009e1ccc1a78207025203f481b417f82fe39b205ac04f016a2b140c9c0fd1d7902d6562804f040e013c1af80b501fa4f346da855f0b5612ec0088137004a11bc81c81fd03250d7e0278ac5069d0c0e25785cf06050d3e07e8ffe869b157c13243038b5604d49e6829d034b17e48bc405b84d20c0a027c7e300b6013c1a681a5050a013a1a6c245050a03f46d28d451b82099c2d591d71b7e1b4c960868d1b790a169e6937b0a8e14a45f5405b850a013c0f1805a8633194c189405ba79a12fc9bd8547000614a402d9172850b03642d5937b0a6a12ec10e8463125a144c2868c62827b04f45fc4253852a027a123c20503271a341404113802e0f52068c02300220b62027c113038a16ac8eb8c030b5618d49e684bf26f6000c2c180d126ee013c0c9826481a316ac631810b0d621232027ca6f0c961f8c32993cd26f6160c0a281e30b56094c29484bf00064ddc027821d006a0a1454b91790a26315435982472042403480d901f174e03446d44247852a04a41238dce84a7184c30b84c704a5064e3c591788227044c0d48383038a1f8c32f81931806051454b937b0a524f3418c80fd0aca411a1a2c0fd20850c6607e94452066410c0f9c6d3033b1a345da419381fa40020b5c40d0a6e042a094c2671545044e0d4811326f5017603582ad04b1010e3298128806704ac31a800d008600540198657072900ce3298657087608ec1b340158256194c021800d02560ec400a80330caa05ac02e834d04e618d479a8f291e5618b4447853b01f221a4292819307ce51fc17a825f0e161d7c12d41938e324acc2018d7080bb081431a819d00ba18d418e91fd0d1620ac79e416b825600341d880150066010c32a816b06be3cd4795838f086e21541fe849d1e6105ae019865502d6064c102828703d607cc40983a11e9507ce34582050dd2204c40f915d221e3d1a0c9c31d1e96316c7ae416b840a3cd4795838f086e200442a88a707fa072423a84fc8087003409583b10c6a107432986551eb2010c3458f54808707cc7aa40338c6a104c3298eff1dee195477d84171e0a0c6436b816b17ca18cc45390cd099a207c0768e751ad60ab41f84015876204ac00684150066064c1a28043002a10aa0cec63510563ca200ac42d0ca606741398015069b18d436b805d90563d0200ac6351e523cc4988853b04d2151c02e819b002a35c20cec68f040a109c0ce91e50c6a20ac1f94033801a04ac1d88415032618d41c4800d025610541d88193068a10b401986350cba0e52019c635006619641c44033885e00ca094c6551e9500ce31a83890d1e00cc85685630b2e168429190e9099210a42c5821d089604a21a2c6350839064e1ce8193069a0d14329868f074a195c11d434583260d341ce865308320d141a7835f85d60bbc1f3434f869e3cd21a2c68f086e0d5c2668205084e0e9c8fe91e5063a0d121a6c4190ca60d7c79341938ca60e741a681930877195c32a8f0c8327064c217c6551e561b5c7a54193840a1a3c0ce88a50c66479487990cd10ea43ec5c0842f18f231d40c98378885f1a3c01990ad0ac6165c29190e90a521324a289314869b3c9c78e865d069a3c1a1cecf211e5e0e743298f58873b1a3c36b837b1c160e741efc6571e210e7636b88a7213e0c74a3c810f07be0e72216c63510563c6a215c6571e150fce1f98d72884f1a3c319881f114a226487987b3041a10fc947804523ca15045b8441d90563cea1d2c4370c662da440f85290a82148c2a392b30cae35b41d28e768837005c1e84415876204ac0068eff0caa3bec20a86531e09) (ReplayFast.packedGroup 6 0x4e2c146807f1d9223347639257170214ec75e407f8ca61e2447983e880bf013c0008033013e113c056807f048e017c2058563208501fe22790070b5e102c92b854700fe402405d900b01061e2429b9178817714a43458cd319ae02ec14b8291018e209418b82fb01fd01fe92b840b089e14ec2b1807e81771a2c102932f1a6a32043698149201214ec7ff40ada096091c801409f806a013c0008033209216bc92b809f200a01bc1ba92db0ed21dac0b981070d660d6a04fc52920a2027c8ae90b70a7a40da041c1ef00fd016e641805a80ff3ffc1d89000806b013c0008033006a0dd403785af06621da40838172806b00d402780010066020c03f8c43188e3ac48a88ec524ae0cc456285291d8e0f5c75e407f899a017c056829500fd02b6345840b158a151c7ff849d2545017e266900708160a54347854711d648cc95191f710c616d43e4805e810700d402780010066020c75f8eb11d8a0cc476388cd03de3b22041c0350152410c800825310422b145c5903280ff094c1348b01103a1fac0d584a10f8e017e11280ba806b013c00080330b5e102c2a380352006320c037837500b7324416c40359d8202a481f904b04a609a4346805b103a18648598315084a132415c8331209a1b4c5ab904e8003013c0f18083000200d401b805f0472427403f80fd1d7a3b0c29e882b0a464e4432185471d923b1c39c819880ff080c01b8419028a0fdc21c846901fa01fc5b0940f172e056404bc0c51d8901fe0a98155172e2e7c3b08ba300fe0e1202fc0350002020c04b8ac5032610e419880fd1d8e3b1402f935f04261b7c2a391728137151c2a48ca480eb1bdc2089131018100d60008083028a013c03a80fd006a356a04bc04f0106427203ac5db16f6087430b8145158a427407e8d5b1d7a009403a813700220a9c5fc8c5f0aca14fc7648ec70da62de476240298ab64afa000c0830052315404b8037000209842b1882b0a464d2c294819301fa3b1c76184791d91025e04180a918a900a604180290652357a014c083028a00a462a40838106051402781e30bb603f413d836d0406026c26682d5012e08e40b880ad0a7a33e441586430a46165c2a388eb24660b9442f868b092a43cc44c905120ae0b0421f8b93175102b620c85db08d22cb42a0885f10d21ecc6408045008e07a40f580ad025e0a3418a8b6127f6503c3b5825d000601943a9851d18bd05c626682d5040603f4802843f076215047ff885f0a7a20ac32188992722402433787392015025e10184cd0bb62b1405980970662192c81d90390d161024369903d06261e2443892e52841025e101843925ce478c1ab885f10c611dc49a8873239e025a059cfff087230ec803409b809e020c13d836d01fa176c0a281e316f6087404d823920920c0c80180b30a7a148c1978547189902ce824843f04061064234903502e2064499784c9016202cc1468aab16c214649fd86be86070a54162904a8137080c56290350872026c801904b194604c41818156813710e410182950712026c6248e491026005c1c9436d81fa0db46dc8dbb076236d429e8cf90a46165c1dc8dbc86db03f4562839d1b6a0b5c6de427b8106013c0f1836d04720ca41e1820301fa0db41e685db19ea41045bd821d09e20e541f3853d19f220ac00f86430a464e4413d8597208a151c82390430da61ce453e868b115643a45d684a1256223842678577256d0f9e82082032066410c09881491c8e019407c4395872a40021eac6d3208d0f36194903e878703f41948db6873b03f46dc436d81fa0db40548331158a0c36819904520861a2c24e8217061a411a1b6c0fd074d0ca632a832885af1a2c164c213093a151c95142ab8da640ea11fc7890ca60b2442c418780220db2041c0fd010500d62ed801103c62dec06c8187006a08749fd85090a2a185c86e86be81e305940128565272208fc9cf40838556020c078814505ae176c0088025026e2dec0c391cf18be08749fd940f0c2e1dac28e83cc85af13340a285db0022009409b8b7b01b2473c62f821d0a7e118c49688d501aa308c0fe8ae10a8e0a3416b808f062a445441c42ab809e020c07885db00220514012813716f6473c62f821d0a5214f430b9035055641240c385990a8e0f32155c025239e176c008813716f6087406c81e308c62354496818d1f8e4e6c61185650c961af4155832d0249025e04b82b881e3013c041839d099a0b54078900507623ffc29e8cf90a46165c80383b98a8e31ca1d8c205099a10dc27e84a50a810e76027900301e2412455182692095061e0f18059030e0e742af826a8503151c1094187802210640f1805901b2061c0b68547006a0c5455c41a38da64112041c3b10346020c0a281e3004a036400885db239e04dc01a8b7b043a317c22d853f02da063411b818587ca06142e941a38762068a014c02905010ec60148145050342b42b18137178a158c02c41a3809e020c81f81a32002410431882050502410a041cac501520ec402783a7028a40cc2ed8011004a04dc06c8b7b043a473c62f84631c8e14a446a892d093e10040fe80d510ae46343df82f52416020a1d8c04f01e3051403ac5db01b22dec03a821d08c603c449643a7815240fa088c16515020f0c608811087430a7ca138288873f1e241f487650b961dea0d1d041034640021cec01f06db))))) (q (q (q (ReplayFast.packedGroup 6 0x6b20b8c6d70daa3ff20b5c0411ffd04d6134880710420724930878e822f4d2c0da40f98a660992077c53302d5033e32d8116816b0cac0ca40ad86a60632007c00f01dd00160e1800480131a3400440ab8c8a181a04ed26f04d2099c0b04091841611148ee879f016a0772002c005000201fe027807e810303f40b8407f81fa055a02dc04f00730104017c0fd006500a672283b71b690016000804f02ae00bc03f802900720004015841900b6013c0a28081000a0f2c7228091105614f47278161272223347284081840a10dc1e58e4926ce05a2014c039040a0004015804f00ee4ec41338801100e51fc99490b30f8221d418a828d186e00cc2ed802901560b34347926f02b2053468580810992035406680cf000640e429e809d179102ae000802b0832016c027903506320244827833901da36e2014c205086e00a44654039800202ac01583cb1c7201ac1e980d11c8a00e46a24005a06a001472440ab8002013c0ab80010056106402d804f028a02ac09a80ad07a6024429e8cf900d640249c88597200e402c2518a7c815b0004055802b00ee081420c805b03c63ffc035817901f22f4c0538db510d21ee402280ad084104d60159003206a01ac1e940ab80ee081400080ab086e176c5bd821d09e204d424f838b22fe2154138826f213e2274925932f0cda0ebc14c88a0826b0fdc20c805b0002013c0f1900300d600e40bc8db880ff00bc02d800100fe401409a83cb1c9504d6000804f026a055e0838032826b099c027805b209200040158419028a04d481b8091067236ec8288203059904d603b841903c60fdc24f8acf1b7605fc2a5818680ff00bc02d8001005601ac03f83d3206d01fe01c8206805f0ca40c9805b0002410410281570d1e00bc347805b2082081402793b104ce47944038803101249bc43a90af06b21c04146807f208e1b4c822819d206604d42d781aba0860b34019419d8292410a0abc0010056016c820900102ae473c72341999c8e0edc6db402f8bb600ac5bd83cb043a391c26d8563005e10a49a58e5108621c7c72741578056400403580d107a636dc81980a702ae127c94241938002013c190903e832322d41084179802201ac09b817f15aa05e20bfc1370022135446a861d0b0a162c40c8c5e82f308dc0c6834718c905ce72583b71b7505c663b803282ab1a2c94f415382ca40f2084c49f10b5016e02d8001020f16bc07fd25701bf0dcc08483c4818b101c11640bd81120592054c8a703e242c204dc06b03b1016e562800100b62dec2ed821d0c960ab4062405b80b6013c0198001013603f47ff80bd1b6a080c1e58e45059a40e204dc0fd2069016e02d804f0066000405580a900d600e404d80fd2642176c5bd841b043a3514278849f1b7a1a2c0a4827106f6085c3e188090392073404380851b8208040ff817901be1b4c18088350fa5026e035803901fa03446dc403982ae00e48ae809a8153016c0278033000203fc07e81070d1e054c198815502d2052424e826916f22e2c4048acf117e07340548dbe82d30f2c72641558d1e127c1338acf1b7a36fc10b88cd1b81054e05e80008253053404340bd96f602f4090c5db0439041e07e8b7b0bb6087405e8da5040610e432584dd0d96328c35e881317e503fe0278033000203f480185db16f6087405e8db9209609a458b828d0c96031626e8bcc817b03640758463125902ee2a39288815b132406a93c481531b740d7405b8152013c019805b066203f4186405b809e00cc07e805a81071b54848405f82f21dca02dc04f074d00e61af9288806b0c7440894788003000419f8034800300d40278001006600e402d808300be102c05686d70aca3b52056c68f066a0a1c767405f80b6013c0008033006a00e40418001009e00cc00b805f0dae02b49d58dfa815b099c17882eb0899017e3478089050e017c15c8df480bf1a3c45786330f8620248ae887500bd027e218931b0229020e76692570a52314477286d505f2236c771405b8072013c00080330106016c767844f1d65016e02780010066016c02087d91d71016e02780010066010439d8eb48073013c00080330072005e03180170306102c0908350807300d40278001006600e4041805b013e1a3c14a80ad0816158c2b2817f1cbd02b6102843c813f0a540948701103a208440d909f0f82457443a90f328f2017c9d5906c80b70a5402d8e55185a30a47328205048e4cbc84f8c8102d202f42d790ad1cb9016e0948267081631442b2908900b6422a041c3350069016e17c880d28f100e601a804f000200cc01c80411c7638fc19a8e4107621cec71e4039806a013c00080330112027c01c804186ea01bc2d7805b081500e601a804f000200cc02082b90106336c8088205081631442b185650a8e4054806901705f200e2041c49f015a13341d891e31b5a495c2948082815b127c205925718a214a4200885510ba427c404856320362e440ce40838802464c9168855190210c485991f50105027e044809f06ea4b6c2d784492671027e807840b24ae158c2a385292032166415c9022810723541e3884880bf099c24f81b9039a021c20083fd0b660be417b817d0aee1fc42974035809e0004019803500be3b0c041844f1d61020e027803500be3b04762868b1d860814000803304d20724937880710060d648ae8875215e) (q (ReplayFast.packedGroup 6 0x3ec0c0c2851ffd045e9bd8181279903ee0d882612012369401f803101ce0a3c80580dd1c72401406b843f041a03ec9874073800614f4447882b158a148c31a869480a301cc028408d8022195c046853d0f8a1a5408b41b180e600c4028410d821a32ac3f341ab806220a2028c2a9036e0884a418051269d059e0188112810b09c4254808482a3164c23641319c9204c4825403f807e09841948f84807f098401f832902a240cc0b38651035640fc1c390428013457400441ab8ca2410c34684bf26f6300c2948e4702bb12a40ae416784c20ca40a89033007e41040b3903f208609a424e92d30292195c6db88090f52009c93240cb89925064065416784c20ca40a8803f208640cc34684bf26f6300c2948e470952195c0aec6c9080105560b2904682a30ca4130904306520984399903f007e05441279045119a08f4823401b8036221a0a8c657076502fe25f93cd023e02fa095c24f0b5603bc9bd403f84c20ca4800812b1d7e3e14819803f0fc640fc0a883131c8d054682181490f861f9a095c26106524004095803f9b6e010432b803e82572b9482087e31f0a08340958031061904ae81f8f851d7e391c8218b8f27de1f9a091c0fd1df5023e1879386801f04dc8d9800e807f0aa4981803f241201241fa82390246023c12b830f2225039602087e30065032624f928281770604292409da83a00be55b80bb08e20ca4017809d1f0a4004158927703fa032401b804b033203940d540c9a4ee07f41588329005e02748008f85017600b40b390330362410a04ec02f017603240aa83b7013a3dcc8058e39044a1b4c2028fff093e49dc12781fd285a04ac803409d82aa0edc0648631005e02ec238802d0562195c93b824f009607f4072803302a2074404e81e502c2099c0ae87c110ea40e424f8777118507960d882cd1c8907461d98157059a071e82c86d320ad05463188f8f1c2e3e243698f8d080a3e0c7c5849d029210dc13687a921c608240a893c282af39443698e4e82ab032401780bb02aa3dcc8058da5044a1b4c32b824f076650b48038fff050230e20aac0c90c6200bc05d8471065200b4158865724ee093c08381fd0066055c0b381c703ca4ccc16e86bd09920744a148801216606240aa8db483cb197c0a586d320b1071e93b81fd056200b40d882cd05c239120b3d27703fa195c15880bb005a4aac56282d326664a040e482dd0f16201c35e88750992137468585970a4e0a7429241578cae3e3c6c286d31f1a0cc41d993331f063e2c16e849d1146478a0aacb2d0841032601780bb01920edc0ab8f731c720ac40f2804b1ffe40140aa900682af03241db802f01761a3c93b824f03fa055c8f28e51038e05820abc1571f1d032601780bb02ce03246d281e51ffe48e480341e5a00e1a2c14b40c9817600bc0b3802d056249dc0fe80c903ca40f40d8905883cb02ec127927703fa1a3c01681c723ca07461708160834340e417f8dbc819349dc0fe868f25562b148f280c882cf3e3c7b98157838e3e2a095c43704e245fa075c5db043a03ac49640c99c96109c6a2402f817611c409580bb08e20324017412b805e039693b82b1005a01a417d81d1034248d2064c6510562012c16f80c8817702ec02686d9156e49dc0fe8261209e3e1c0f88166817702ec026908d212207c482680e50072409a072cfab0256055a05dca6f01ca0c6482587c5206a02ec55b900281770ca481f802d04d2079482484370cae49dc05d81fd1b7245fc1db890083cb09a401686510c7a02ec6dc83b70096089c724828d0952079414c80ca81770ca481f803d103e02ea18cca6f18a200ba130c65703d1039653783291f0e3ea47ce8fad0dae2adc32b81a9076609843f28f9301fa4d8406980e51581059e8258167200506c6347865704d20b6c24e9259178106260d8849f03110a5e803927703fa4aac14b8e3885b72b1c43a803c83ef1a3c69c40e5805a195c158935b00920392095c38f0f5250da069c65702550136026918081930684034802d01a603243cc81f683a349dc32b82b100d200b499982db263d03362cd803c809b195c03684e50562074401680cd009a07da0a3c027028d0c5e035802d05b10c4e01891ce861b006c3cd42a188720a82183c4370b510c0e434887710ba107a05dc0bb26950c063698f7e85ff10e42d440e78aca1ff40f3856101cd06062a3818081ff16b407f42fb805a0eaa06ec01f01ba117422c82bb064a03d42af82b685ef00941dd42eb85aa3e1a155c43f05550b9603683d085ab013c7b142c381ea14d416142ab860e1082150cadf0c65091e123813484ab0da412a42998d86242a14bc7ff171d0a46254829504da079406586651281073e17882ef039d09ee1b98ed484df1324685426584ce092a130cfa70d1a3de4322902684a700147be424790ea043211cc37105520d8a007c327001e0a2211bd2ef28cd08b629f84990e0d089636b86d32011081e3698dbe840b1b4c76340838106413a100c04103ff03f400641f18dae1b4c82641ef81fa3f320f4c0890351078678383491c4d077e07e8f4083bb01bc01741d99f5a3da408d8f7880033a9c0008e94836b1a2c3479012835f077ca4b81e0835b0c1489c419d8da63e320cac2890542048a0c9c2ab207906363479006830f1b5c36a8ef082ff1b5c36a909682f30bfc291408b8116) (ReplayFast.packedGroup 6 0xcc405b8f7a80fb01f417540c98a6a317a05acc81008900fe266864f1ef900561948009007e00540b280891f090056004803f048a07dc0b280b5052a03247c380cf21620d641b083e90b5e0052067c009007e09140648f8702ca07dc0e780b4819300fc0b2824503ee02d406680c9039e3e0a064c295048a07dc064849d069a4a8c4388547213e431468b40c9839e3e2a05acf651eda3d8c7b480cd06121b54a26403f865200fc7b38fa50097013c7ce868f02363e1201fc03f009e07dc05a804b1f0d02d602781f7016a192c03c80cd1f6e02fe0ce8f8e816b01f408d8f9b1f6a0c247d8407d9f0602d47c4403f9ec63dc47b6807b007d01ce7c1864f1f15012e08d8fac807f3da455081be801300fc00482611d1e01f47c384cd00e6195c047804b1ee602dc7c480791f163e3446682431f1d02de21b8356809700fc00482611d1e01cc03e8f87011e0aa405b8f8900963e2c0948d84816f00fc00482611d1e01cc03e8f87016b0c247c5408f8d163e2a03ec261001200fc03987e30b563dcc293937b1806151c2948e170b323e24a3e8f8d00a23e2c0f98f8e80e7002413080731f0501463c480d30a49011642e8869016d003e0fb800f1ef100f626689f0801f07dc3458f7c8013011400782611d7a0024013803f007a3ac40288ec10cae0d0476240519d7a00f4758865726f612fc0a385291bda3b14346815c807b195c013805129060aa441482391d8207f4113825700ca3b0c12f80c91bd9003e0228009004e00fc13080cf001e40e4803803d011a412c26686570312393458a804901ce46cc82c8195026e023c82b86d3019900f632b8147004e12fc9e6937b0006151c2948049236616640ca905107ca04dc0a2400f819e01141308009004e00fc05f808d0cae01f4089803d0f82457443a834d01aa392405a8137001e413c0c5808f270e067c0f8904d05ea1a8a06ac027095202149c083fd01aa4124218814a8227009c80184cd061212741a6900521c221c4113804b08621f1c146935d017101f60138fff206a09a409a84cd10ea091c6858e45162a00cc0a78159026e003c03e9386817f011400480bf18de044a05fc04b237a089c0a380be8297089c99e40cf8012011401382a70cae520c15481a90472088c113821f2502095c0678649163a1d6c1458397045905161139398826301bc06c4101836a403c346906681bb081476440c38a6e16ac9e681a501f10236046868b03190236a1e904a808b0234004c045007e098400480dd25da226c75e40b388724b9c1a5922c8127030c04988b28013037401f8261008a0024059810111b240e2080c03f008a098406e800901661a2c094813100820402098c04501ba098401f80090d1602cc094903b02d62334082903c816736d46de849d0d164aec43790cd18ce42da004c261007e01140048aa11b72412c0208331200602cc82441019b6a40e409880b31ffd002606e8261008a00fc0808aa1209a40d48258cff19f605140209257200614a40048ca482032a846dc40dd97b60112069d1bf0ba245e2066c4cd21d242ac8ff40938992024a061c43907fa12549a84093867a2152022c03f0126034c1308d71008a0a14794409798e20b0c314404584c2024c6b880451e6200fc0698e7b01660374797409384c200fc04980cd01863b048eb87c50b2e4bb404b8ebc819b024c0228261007e030c3e28101019a412c347810da69605d48eb40cd8d1a02cc06641019b7236d426680311b7a195c16d40cd826204a41989048818731bc049c0450482098401f80cd0126356c7638ec122a2090c76486d32196109c8ae8ec3158a4bb475e92491d89024e066804504c200fc0498101021a1a3c061814b02ce090c82c41678d1e1b4c0d0414b8d1e23340948243207904a6266843924d1030e266903b08724384181849b093a1eec404824f0296030c916410da06a090c82781f105fe1a348254093819a0114130803f0202024c82b8ac520961a3c8288243087e083438f9058812702cc5628093209223341219054820336e46df868f099a090c6e086d30811033601f8261008a1ccc08680cd050a40e2066c16704c20114399803f021a044c328868d048212fc9e685ab26f606a400385470a52040418a92a50252033481e85db0da645e43be92f8825340ec72786c91949044e324824e821b36d46de8dbf0d1a09a401880e7022637046a286d3219612a48b580fb8f8204a2059c20d251e0b142d1880081272b14829404584c200fc0228eb101261f8c76080b325da3af48eb8597012d02ce316888f1051024e01f82611d8e06c4760807325da3af41218ec90da64d7c762404584c200fc07d80450126400c6d287c50165024e3e28181099a024c08684390842217c866924927da0c4c726410d899a0432049cdb52696475c01885470b2e473c0498d44830336e481a934b0062151c8e78e492512035c42f87bd010a412a098c331206d011601f826101f6011480184cd0486402c11290070d161022022c03f04c201cc09884cd0302043412184cd06061eec21c824f0552195c0189303239e07f402280d702c2055c5bc410d8062473c722810d207106066df8db504863704369864f1b7904c66dc90350cae0aa40189303239e07f40984073803e00c403982d881f700fc13081b11b4a03ec3e2818081f709840d88da5007e))) (q (ReplayFast.packedGroup 6 0x2ac08d816703c602ac08480da823748bc02b83710f1a0a8a084cc5901fa3cfc03e8d7281b7059c0ef409184020166194801d02ce0ae4084805901b64104819903f0d1e229c31981230f6a427c44e915d10ea0504048819881b7016408482b902ca0ca400e816701b6046c3478b45114e18cc07e909f22ba21d40a0812906e60ca400b8df082533d2c7a2868706f1046e0b3801d06520ae40f181650156042402c80db20e641dc83c82931b9a046c20583cf0a8e00d476b411b80b204a206dd05b0d1e30cc07e8ecb06e63cda02cc10901b6016409d810901b60ae402c801d0d1e2d1431982ff22ba21d40a0814326c212740b4801d0235050e0b98ec28283127c86d81b882770ae4076d049086e02342d4404788f2082c29481cb008d016608480db03c60ae40b2801d02ce054c81b90350d1e2d144538ebd216603b46da831b01a20164211843103ad01662a3805881b7078c15c81650156007406d840b0a8e04ec0a0868f180e063418e814306e6495c2948017073637d20c6c68f003a2d1417f8eeb079e37820a0c2b902ca078c0559257081604ec2a385290b320ae40b281e30156102c09d81410d1a421a0a0c01d18660bfc77083cf1ba904ee2a3801d02ce04ec3478141063a050c0c680c706e63b4a0c6c01d02ce0dcc7674143852a45520a0cb4504f504ee0b3906520d241ac0c68035079e3b3206dc2b902ca007409d81ff0d1e036c18e80fd060e0ca40b382ff06fa47f206dc68f168a03f4453863305fe3a247ac8d7f216645741db80db1c2104ee0f180ab0652059c0ff868f03be0c7407e8f3b1e7e01f48fe8197033904260f182b902ca02ac19481670276400480c900d2036408480f831d0e72050492b840b0a52151c00b87211c7a04244714141865204fe07e8f1c82770ae40f18165015604ec09f808d0572078c0b280ab003a050492b840b0a52151c0a1859906e6102c2a392570a52005c75c81d11c81050e811902720524afc39c831d242105060ff868b01fa3c8a09fc1e305720594055813b114e18cc17f90b322ba050c0a09003200a033406d813e8287102c2a392bf084a408c6d684cd079e3ae20a0c63322ba229c85982ff03fe03340a180fd1e4235bc06d83ec815714fc9a583110e1202ac0a093948277059c7ff8165202e0c7415c9011201e405439c807d1b4e070420583cf0a8e04ec75941c182ce07020ebcb7b01d50746475849f10a506fe80281b581fa3c820d8c53f0d220c443848671035105460a882ab005106960b38fff20721a340d241ad9ffe4e9475e83672765069e7ff868d2749069600e81671ffe30cc75e4161893a127c0b0419d81fa35ca0cac311003a4ba4055418da0d641a403e8dc2824b04dc092883880af48bc02b831b0511016602c8849034e0cb2065c0cb0ce9062621b86530f12062418a8d170e62151c39b93a9257d06260f591d51016151c44c834e8307216411f938e830322541cf83ad077a018c0c187e1169a0ad20bbc789047e1b0460884ef0bee0b1a0b7c0fd1e6d044e0eb82310225059e00f80050a7a1f14291882b19f22b14323800102ce05bc0b580be82eb4acc21f885f10c621a444c8873190209bc108416f80023edc0b5c55307de137437b80c10821059e002882b0c8e000467c85a70b2e1ccc31a853d0a46151c56285db0652007c0f1833f05d60fec00788af114e43a48778c81216622742648495082210c413584231f3e08446c4415d800a013c7c341598d1e054645787a926ca0d6445488ad094643bc58d859724b5052e09180fd186639fa094c3290251051e15d84b505824d32099c53d0652007c0a88bc9082204cc67c40d781ae0e0c2a0414581fa04d209fceb1079638e209ac3b5001904a60ff903e824730cc75f411b98663b12089c3c927b9044681f8db905564122073c27506de0a2206ac3f7046d020e0f8808281a7195c0ca40cf898a002204ec09d001100be017800880e708bc0d6401583860022000c0151d32002400a8e8b009e000434583291d2601cc1988e970f8a475c9a58e910b2e151c24e848121aa4afa039c01500e601045e8408f8daa16a2039c009002a3a2c02780011d1a3a6c74c88cd1d3a01442cb80731d22480436a8e8e80e700541948e8d1d360024745804f00023a644668e9d00a2165c088851d0aa60fbc11f86f7112a04fc1cf8de706b245f2025cab3181e026201fc68f1ee500561948009007e3d9c00a80731eee012c5738fa480970ca40254073807e0ca4039403f802a1ccc01f407d887e2c2a01fc07d007200fa03ecf87011e005429e8cf902ea148a01fc0150652002401f807d0aca044203ec00f03b2003c03e80cf01a63e02067c1cf019901f67b08f7100f63db201fc0150652002401f8653001e04441d9854705d605bc028403f801e0bac01f8f81019a05dc180403f9f1e3e2c46681771f19005600a8329007e3ddc039cf8506520104091403f802a002401f804f0fc63d8201fc03f00e602f47c14073807e05940398089011e3e1a039c03f02ca02247c3803f0ca60594004807d00f201447b18f8b0b2e0d3491988710a8e427c68b939f062a19cc1a181ec807f01cc01c800f007d01ce01f8f870c621334039403f802a00fc01c80ce81a71b5c06640cf9f06002406780cd1f0d033e17582c918d500fe7ba8f811ef2133401f86d31efe) (q (ReplayFast.packedGroup 6 0xa402180470832190432286350c6200740f1810900c20edc03e4061886e36f424e83090c4e356c264806101822dbc5ec8519047e2df41598377073d011e06580350c82002c32290530da64154056802920a212740384043815a00a406580350c8219140058631003a010c078863102c210dc9a381571bda189c2648b6f17b21b440c4851903fa082ca458d44808702b401485db019600d432086450016392c8299051200a011c3698213051a41542a9855d008502b601a8645001607c405681010052032c01a86410c8a18d400e904f02160edc0848db8821710640f1807c8213082c0c440ad819602b401a4101806a191400581f1005200d406580ad0c8219148278e4901e7412c620854702f102b632090488053032c01a864502ce40ec00586d3020202b407980cb006a1904322801d02ce40f40b38fff00ee106431a81e300a201f40bc85970052151c0ba410181960402056c0f30bb6032c01a86410c8a070c0b393a527664bc481e8fff04da02b2080c0350c82059c81b40f38196059c81a40cb811200d2056c05102f2032c2d38553051a010e11f8324806b002c0b381e30652176c01a80430fc616ac08080ad208a1b4c0f39046815b04049e6854726f614a405681930b3203ca080ca6f01db091436a86d70c6240c40e781868087078c0058035065218c40b380430bfa03b40809033208a40fc72386d3093e085c823410181da010c2fe81e3001600d4318816702ca020c0c9815701e203ca076c00b008601040f1803502ca03f4139404383c6002c01a8329008603b40d1815481db002c0f18035008603b4318816702ca020c0c980f3086e03c40ab81010da601646df83b702123b1a02cc43700b20b8c38c92888213133414a815e820318c40b3819301e603c40ab80b7099a0f2c76440f381e61b4c15c905281e70ae482a40f1893e10dc63090ab21c503b611281652015028e8ae887502810246294925707f1010e021800a80e318c410b40438daa1b5c31881652062073c07e8ef1020e09ca01ac53f03620652005c1e30bb6002c3f185ab14de2a849bd93cd23ae14d401a863522f217e4192810b09ae144435e8895075a1aa201ac00b0b56475c9e680910a8e2a8453787e3065206a415c80a300e21a348218aa106523b6c07e8f491e8a00d40214071865201c2051c2b9001616ac9e680910a8e4dec29a85290bb6028c078868d01e6042c24a80ed20a103ce9e6854726f614a42d5810b092a03b407e8aa1074903c605182b9001616ac9e6854726f614d42948aa10fc6176c168810b092a06d4076d221257d028e15c800b0b56475c9e68547154229bc3f181670382079c0d28aa1081e2a8407e8f3b1e7e00d47a0409180164f342a3937b0a5216ac8eb8aa114de300c3f185db0652007445787a90122028c03880e3052a4b046428d3504be0d640fe87691c46076a071cdf1176a3b6a051c63322ba229c859842509924ebc6314091812218d40058a6f18061f8c0e1816703d206b2048c00b154229bc3f18329003a024419d800b279a151c5508a6f0fc600740518c07037e30cc96340ad83524f342d5872b22f1028e0058aa114de1f8c00e8167038230cc39e4091829601c609f900080b302d490d400b80160ca40b38071206640fc5bc90428017002c320801d02ce01640568091011203c4032918904f2096414680a30d16414414f82ad23623b146de84cd059d028e13c8065019a03b424a849d014606840718ec481e3190400e816101da1a2c82891e1099a0fec76240ed85fe03349b08dbb186a3b0a048c0ad00b2002c320801d00e241240488065231209e412c828d053e46c41828db901e60852048c059001619040389049086e412c0568635065200740b381e31c924e040228ca310aa320445a90b307f6024408840d78aca05e2056c059001619040b380ad00e2023417f80cd01ae01dc0a19361093a3b141db81a081af05849b08b7920a102b602c800b0c8201c4076407d830205da02cc00b0c8218d400e81c302ce01f402c8071274a4e7434588a7019a42cc84f889d1d7a0aac85d8db4812301043208329003a00940b6813701e2074c0ea80ad024a174c1ec832c80fb002c32086350386059c08088a72166427c44e8059019a01c47ff93a5273a054475e40718112002a02cc00b02ce022481a404785fa2aca005c5db0652059c02c80410bfa48bc0c780db0016011c819903f1c8e127c15c82cb20823afc08d8db700e20462023c00b00b2011c15c83290bb601042fe922f031e036c99c811b01fa3d247a28043052635d2023c00b00b20104194816702dd002e2ed8059008217f4917818f01b60074005807d01220ae416580d7099a3b0c7638165023610dc0228ec9008e356a06bc5fd0bb60104917818f01b600740b2811b0156393c7288d451c9610e418180478f76011a055c49f23c2478c6dd40918bb601042fe922f031e036c72482b90596412476080450f76046408d8db880fb002c2ed8059008217f4917818f01b60ca40b390351c8a0ae416590371d7a046c6da80a70416035a005c5db00b201042fe922f031e036c055809105720b2c0b2811b001603f47438e831d1201f46a9400b8082176c194801d099a03f45d98541245a217c29490cd18be148c9f6812f0a8e34f40058e0a81b714fc51640ab80b201040f182b902ca) (ReplayFast.packedGroup 6 0x3b2c03a804f0652016c04082431dbd020619480750dae3afa02dc07506523b6c001832900b601d49508ed680eb016c02780090cae093c55f8c8b00ea02040468437015605e42a3842310be433485a808916cd02ae0c380dc811b3ba436a8ec2810301d40278009157e016c0408ee716f23b82040c04d00eb013c004824f0c8e01d42d7873c80eb000c004824f0c8e2afc767865719163b4c02885271daa151c36980c7189e0c549b98d5c80b7013c0048329025616ac5508039049e19140288c0326f614a403a92c700b61cf203ac0031d963afc76f86d701c5016e21b807c809f013c19480370bb6016c7518ac50a7a33e400f85230b4e154c03a832480b7013c01b805b048a3a9a02dc003006e013c46f8eaa809f00dc02782b901123a82027c329006e3a947578ea900b6013c756405b806e3aa41948ea500b6006c0569311080a3aac6f480010a8e355c138819a80b700dc7548eaf1d46000c19480371d4a10dc2d486d71d41013e01b86d3009a3a8c01b8bdb178501360018306806f002c002800080530f8c014402780624a5c02482890646195c02481b303f1003e082802e8007003c3f180030016013c0074003809a00dc013805b00061a3400782851fb90136399800e806f003c0268009006e003c001868d154206f40078027050a016e001868d001e07140768fe50cae06a40449042807f04447de4003800600fc00780ed1f71000e19a8002807f000c007803994de2afc0044003801e000c00ac1c501da3ef432b81e92001000e00780ed004e16ac00182e526f64f3429485470abe00e4959885f219a224c00a8fbb01de03e200ac00f1542005400480371e36093c07e81a68073003c00182e501da009c7e0824f002a0a149c44037800602d2007c039006e003c01f868f023900fe01b800f290d00e601b8261011900de01c8037010206aa01bc00f007e003c0f7803900b6070c55b86570552049c04081b70c3609740fa81a901121a2c01380371c9a3b1482184cd01564e92040c2a90cae3a7c003825126b602bc03f828904ee095a02dc68b001e3f4400780fd007f0104097403981a6003c01c8fcd0072034c08c800f80160014007803f1f0e02040004043804a155409e4027804e1f8c021405781fa365a021c0430246016c0058027019e049434580571fa104960058fcd00af0f6c0448056819f048c02d800b019d010e091805b004e002c0218539025e049400581ee824b002c3458125025d010e0058043025e07bc3458124825f3c4c345800c825301fc2434123824606ac0134123804e016c00381230432520a091c02700b609440038e9f00fe048c12b8277015e0a22091c2a9004d01fe1b58a3080b7009c03f800500b60014990800080ff009c091804101a61a2c03f4123804e034c01c8fd081a72adc00440cf9b3a1a2c6d0405b9b16016c6c2407f83de00ca01fc68b00b63e2a013c0270016001403f803f00fe009c005815c80ff009c002800b00fe0002029c0050016013c05e8f78804f048c01380530d1a093c0448dbc80a72cbc127402780a6048c0948009004e0a0c06780d28253014c026812280a7048c62b809d0cae014c044808c81a7195c94a82af04364d5c069830b254e09f49ee4123824604a434794848253048c346812915423c4a094c1230d1a049607e8fd0824736540918bd7223e0362091cfbf023b1a2c7e140bd800a002c02d811d0236106405e8f81063a1b5c04482b91ef647f40fe820b1b06059c0b6411d82360ca4088411b8016001400084710101016e005800508e2016c00741198d163f42088c00b000a3dda085c1650c8a0142084c0d91b41040619480be810b12a40dd8084817f001405f800b1f0903a611a852e817f0014005804f001600041e5800b1f0e02fc074863310ea45740a08e16817f02fc079c00b0796000205fc00b03c60b54074800b1c2e02fc7c3849f2696151c63083311f1102fe00580bf009e05947c38161042d025e033809681db002c02740e9801600140b38f8281cf059c0058f82816b191c05a40db8b2e01f2065c3d5208903263258641045603a436685910d05030e3e187a90183021c05dc14d26c9008e01183aa816b221c061937a815b00844434003800612fa03ec0bb0a4d01c68ab882e80c318740644059893e478a023c01d0a7e0c448eb934b01b6045408e83be808b007418881af01b5010e037827706d2096a01ac25d01ce0962014c1390ba5002e0b3800b0c6200d4322864100520ca43f18c0314de010c02280470daa41f480f8edd1cc60a448404047a00241047238ebf0522410a022c64500864f342a3937b0a52190402280890b32414a022c6d30daa4f342a3937b0a5216642d581e720a9010e537804301da40ea021c6d30daa091481e4029806a19140058167019600a419490332086411481f849d0da601c48234029819600d43208645001600740148043008a011c032827904b20a3403080d7179e0162030c0b50f3d011e21b8631008e0584078934707f637b2023ce4901e6020a022c6410c8a18c4824905320a21b4c24e821720a9010e06580350c821914005816701ae064a014c047008602b401480cb006a19140058045002e0182022c04500b20edc06e8309038d01661038dc0808b10dc31a863100b202cc0229059099232045c5819080c302b400580350196)))) (q (q (ReplayFast.packedGroup 6 0x2a8400f8023003501be21c809f0036447c0a6406b80ca027403588d91542006c92b85af1fba015c06f8229001101ae550801b24ae16bc06f809280cb01ec031c107000101760018f6280b7191429f83110d220cc40d481650f6e0d5424c403b80520ca40319000805300a4002803b0052046c02d80e70051016e014803b023600a4005800100d6034402d805d0076361407c8e1680bb0ca4014800b1f0a090405e803a80b703cc014403b805203b401d404180b642cc45993510b5a132424a84250f4a048a01dc029000a00a40b3802900163e4c01d8029001600040358f871f5201047d5805d016a03446c5405d8052002c000805d055a3e1c12080d305ce060a020c00b00021b5406883cb1b1601c470e403b8fc60ca481f8029001607743f18329007603646e6403b86521f8c81f8029001601ec7ce4035899a21a443b88eb2156038a014c09b003a010474f802900ca483413c83171912062c01a8305018d00d604d82790082076c9bc81b28053010404d802900de01fc01d90fd054a00d203fc0290082026c03780b28053026c064801d0052035413b804101363a7c154807f04ad035601380408193010404d8e9f060a0cca04dc09d008101ce00b8d4080af005c71540418652015c7e5832900ae03f40208f0c80af01cc02b80411bdd01ce3f1801b0136024a02bc05708720434004805d0fc6006c03e8597028a01cc24e80d50386039407e816880e710e403e859701de0ff202bc10d001201ac068805d0fc6006c0398d9f086e015c6c0827901b6350202bc10d001201ac06881c300ae0392039c10d001201ac068864b00f2004c0398d81024e1b546cb40738c9601e4086800900d60bb402e839101c2032403983a0824f192c03c810d001201ac068805d04be070c5dd80dc81df215c43980ee81ab1f8c00d849d01aa09e47b6410d8fc6006c16b810d0026033436a8fd0817f007c15d8cf90a7a2a842d28c5f088e098c160848e806b02fc01a40438c2a010a064c3eb0191046607e8002817f01bc05f4027804e027208ac00b003503ae07580d082030ca40b640a98152000a07cc43901b7036c0a240d380161b5c05e8fac818f3a7c09440bf84ee0952059c01d217902be00580bf1ee5029e82090451c8e411c819903f014e1b4c04f40ad893e100486780f8813f127c03a4095a08a411c09a904080432b143e28021003e14f44158cf90a4608cc044816b1faa3f4446683fb1f71024e004808f8a7a33e429185470b2e04ba045c165027a3f5203dc2030189018e0018fca80a31b54628801280470dcc03d4013813e0ca47f380211fbe01447b780631b46004c0118025076a0bdc00482d91c6a006c24f84cd23c23fd432082310115018e0288f6f00c6002400e837280c70ca47f380211fbe018c049801a80c70ca47f380211fbe00f626680b2804301447b780c71f8a00847fc808f1e2a0ca40568fe7003602546d180631c6a0dcc01e800880c7023c78a80511ede008408080511ede191c15c80511ede023c78a88fb0652025406380ad00363f9c26680631b463f147fc8ff5087e4b8c08c885f10c622648578873255a342c069859706b232442934095811e3c541da80ad00360ca47f3808f1e2a02540048ff91c6a128c265811480f7033400440519fa602bc03d80511ff901ee0a98ff902221ea40638fc504d23f4c0938f1500f62a8400d407b9ff2070c063807b1f89054e0a981711fa5054e0478f1500a316bc028415187960022080c3730011000e0018100817f000c05f4071800601c20a6c003054103c600180f0821b000c08640b7800602da059c0030165033600180cc8297000c13241458006438a054c0030151050e0018bb4818b000c062410f8006043a0a0c003042d04fe00188c2827b000c865413b800645aa09cc003050d04d6001871e8263000c94e412f800648ca095c00326c1049e0018ac2824b000c66441238006480a08ec00321dd04660019346822b000c9514111800622ba082c0030d4903e6001847e81df000c24040e38006120a069c0030495033e001824c818f3f4c02080af81fa3c52056caa1013f3c54047c0fd1fa501169b782691551006e7e680ad01fa003400d80ab00823efa00dc00306523f8404f8f69008a3fac21b801b011e3fba00dc09f1ed2011407e800d0996006a056c08d1fb101160468fd9008a3fbc1948fe1015a3f6418f80c6808b0ca47f08fcd015e034c02280cf1f7d034e0a28fcc819f03f407140ab808a027c7b4404580060ca47f0833b1fd63f340468fd9086e01147f786d5262a14a407e92570019011612086450089027e1948fe11f9a02ac04f934b23ae14fc2b28ff10dae034c008813701b2067c08a8399228502ae7e6809f269615947f886d7028a034a04fcfcd013e02ac71782671f7e03f406780e382620032055cfcd01fa04d4067409f9fde02ac00180e3101207240fe81cd05ea034c0088137013e2352071c0031fde02ac45740dd800631a2069c00305fe3672067c0cf1fe2367405a86d71f99033e1ee80af1fdd031e6ce82e728ba02d600182fe815f000c6ce8fcd0daa0bfa055c6d51f99023641580891f99006e0018feb06523f847e6801b1fb20234a2d8c06811b19140b240858006461a040c0030c6501d6001915880b7000c453404f800609c40424009809e0024119832900ea) (q (ReplayFast.packedGroup 6 0x40cc1078aa11e6d0066007802f0cae06a4323805b065211c4025400f805e009c9ed802f0032009c13f830b03b607f4007802f0086195c0d4864700b60ca40038b310129003e024802f003200c416c8447004e048430b8c15009a04b42a3865703f60a340c5827f001e0024601805b009e020c6028035099a12543e680a50171013e01786570352010c2238019009200c416c81210c2e3054026812d0a8e191c194800716620212026c02f004e09fc00c830b03b600c400780290f42047c94085270ec21d6c0264043805e003c32b81a90c8e0ca410d83b500861352026c02f004e09fc185818b0745012e00380a6801b00a48038fff001a38e2023c32915420bcc25f4045800e3f2201fc22520161b54818403d8e66023c046401d801600e2001c00d04da00f425480050006078c00e86d5007e100409888570f7e42bc4568c19010e2acc9b28099057a0e341d48365107e209c344829b0a0a02c48f087de807f1b5413684a90db614b40258099117e23043e087a9010e4d941bf83a9225a05f200ec00d04da12a401e8005071e04ec0a181250f861ea4296876f010e2acc0be83a9003a1fa2001c00d000a001c02385af001a0114003803d000a000c65e8cc1066e0174023803f0216008a022c00d007a00140228007008f000c784404580ee00fc36a8003154202aa01fcc670285003601e86d9000a00fc2cb800d095200a408e809121a5003601f8005001900fe01f80050052001c78c403f8a4a12a42948401007e00f48ae813d028200a4003900a807f00f425485290802457409e802903ce2a84814403d805200cc01f853f007900362d7800c807b12a401e83fd10aa42cc5b1400d8b56003201ec033005200f401fc007201100f621b8005005214942d783311e4100ce254826d006600f41048087086610dc3e08821117e2acc9b28099020a0e042de82bf259a1b1a01ec033095200140508099117e23048ae87a907fa4d9421a837f0b7e03a2019c26d0952001420088570f7e42bc456808715664d9404c83a9071a05ec47b801d9076001c1b24005800a00cc13684a9003a100442b87bf215e030200ec005003a00cc25485290a46151c01e923707f900f601e84a904da10d401f88c1013201143e0882126ca0d743b9404580be021a01fc26d018500f6254826d0da604f407d813a806700cc00281190073001c7e84033800e00cc01c9477022d00ce003809d003a001482580a3027a016c82b401d803a00cc121800720b1007601983f7003a027453f821b02010076002803d095200cc121803f1042457405190b5003a00e46ed403f841e370201ec4a904da20bc21c8857041242bc05d4033800a04640028077006602ac12280071fa900ce002849f02823fec7ea81490f52083a002c0050052001c7dc80070052401c2548033000e090c0149005013a402c095805b044900ce55f809c800b001c01e800b005200cc00280ed1ef100f6005802904a500ce16b80090052002c0a487c30066165c0a785270a4a01f49db8583086210e40758d82806705243e1802905ae0ca409f814510de10e421b88b9009e02ba016c007200100ae00382331ec50096003800280471b543698fd4803b42544178de0802f41d45508f46802329bc00d400f805a18aa003c007001e011c005826100261b5400e83730012004408a80cd0112093c003800f008e005c008800b00520ca408a8e2d00263ef436a81591fc900465508007801e022407e80110046001c32f80250056002c026824f1e1500ae01180fd048a4dec29f8272804b007488c8147057614f42578c5f026e04ca003c00f003a008c0039119028e0aec29e80bf18be46ec2448593056e157c13140078056003c00e80fd000e0092015c00f003a008c07e86d7001600ac122823a80570f841218f58804b002c78583e11e75001e00780230022002c07e802b000e00c4012814d1ad900ae00780230022002c04480fd03520f7c5c1806d0506007400583e1022637fc6b680711e25008e07e800d04c20044007800b011203f41198def00460ae4788402381e202dc6ff84cd02a1007e10d823302010046007808901fa0ca4005824f1e19003e07e800f006600445378000802302240b2809d01fa003c0198029003e3c9c783831d0dae04e479080c5021e07f46b78025026e004446a83c900c201541e0846301ea03dc8eb8184803f027407e800f00660014601823b1bfe015c088400fa756018c0178017003e0ca400780051c59003e007801f00ae495c194853f02060442007c01f00520ca4007803e803f00f40148053007a008c146809d01fa00a40158051002e389c00f8fbb00de365406c807b223e056c009801b0a520be424f804522d100f65508023013a01ac146802b020e002400d8059007a00d402bc8090f522054174814a807b0024039803d0126015a02cc06b013a006c083800900f6004c36a80cc80570004032806901fe47ec015801707a6006c2648e1300b23d92035c023020e0a540044023804601ac011802900a501ae05482f105de428c06740238046027407e802900ca01ac6ca802501b20f3c0f0911f0012006c266807b02b614a429e80ad1f7501ee06c853f23ae058c0cf406b8052005c5508c51003601140098a9f0491019600083cf1b01008e032809d01fa00a4035801700a2389c0378fbb003f) (ReplayFast.packedGroup 4 0x2c21b81168017003c6018e308003003c0068001001600ac005800f00b6004c00880190036008c003801d801e00340048329019a3f2a00cc00b0032300c0134019801e0072008c00f001600e4003800b001e016c009800d00120ca400c8fc91f96025c00d834d061221d47e78641011500360128011000e059c01083cb001900960108029065200b2010c0250023003c01c800f005e00840078010805f0f2c013c0070031007e00783291bfe3c2c0018f0c800b003c1948fe51c663f740028f128033003c7e48017801e38a4001803a802b001c7e5400f848600bc19d802f00b6195c19481a90c8e003c00b80150032001c598801f00ea045c05a81611b71007e32b81a9005e016c323800f002a006400381110f520ca400b8b3100523ffc81c903b206e391481e8ab3260a04d200cc01902fe1b5436b9071000639ca00cc029007e055c00c86d320ae00cc81d4019a0b2000c81e4015802e00bc02d8329002a040c0654017803e00ba00ac0290652006400b80152031005e32b81a9001e0064017864702221ea4013801700b60ca40188035014e083c72e403581024574194937b01fa14a459883fe80630ca41a24017865200d40188016806b0ca40238e5c806302048ae8329028612a429483fd24ae2eca013c0290652394c82f900d20b6))) (q (ReplayFast.packedGroup 2 0x534084400b8016002600380088017000c6018aa1003e03f400b4009801e3f24001cac50003000c007804500021f1406b4001801e00e4194800f0006000401480091f7a3f5c7f482690f8a004c369944101b90026007800d0012000c003803d1f91000e0078329002a003c01c8003001e003400482d70036) (q (ReplayFast.packedGroup 1 0x140114003801e000c00e801a800b003c01c800f0006006c54980088007091400780010c9601e400980030652002c7f28fdd1ff61b4c020800500ce) (ReplayFast.packedGroup 0 0xd006e00041988005000e000a002c00f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39177 : (runProg 6 (evenMask 217) (s39177,get4 s39177 0) p39177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h74 h75 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u125 (R u113 (R u105 Z2936 105) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s39177 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7634 u89 89),(R u65 Z19 65)⟩,⟨Z991,Z4474,Z991,Z991⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5990,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6934,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3684,(R Z7788 u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨Z1142,Z4754,Z1142,Z1142⟩,⟨(R (R Z1896 u5 5) u33 33),Z6320,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2676,Z7074,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z497 74),Z3878,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1330 u10 10),Z4936,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2047 48),(R Z6504 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2992,(R Z7406 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z697 u10 10),Z4210,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6793,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3233 u55 55) u61 61),Z7510,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7658,(R u65 Z71 65)⟩,⟨Z1022,Z4538,Z1022,Z1022⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6058 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6954 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨(R u119 Z1181 119),Z4776,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1932,(R Z6358 u89 89),Z1932,Z1932⟩,⟨(R Z2755 u50 50),(R Z7096 u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u75 Z556 75),Z4006,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R Z1383 u11 11),Z5013,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z6582 u118 118),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R Z3023 u51 51),Z7428,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z761 75),Z4274,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1561 96),Z5379,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6813 u118 118),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3318,(R Z7534 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3595,(R Z7699 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨Z1042,Z4602,Z1042,Z1042⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6976,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,⟨(R u32 Z1212 32),Z4839,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1973 u118 118),(R Z6407 u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7120 u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z4070,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1431 32),Z5091,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z6718,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3075,Z7451,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4338,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1603 96),Z5468,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6837 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7572,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,Z7738,(R u65 Z221 65)⟩,⟨Z1096,Z4690,Z1096,Z1096⟩,⟨Z1860,Z6293,Z1860,Z1860⟩,⟨Z2645,(R Z7004 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z379,Z3855,Z379,Z379⟩,⟨Z1250,Z4912,Z1250,Z1250⟩,⟨Z2016,Z6461,Z2016,Z2016⟩,⟨Z2958,Z7146,Z2958,Z2958⟩⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,⟨Z1483,Z5198,Z1483,Z1483⟩,⟨(R u105 Z2229 105),Z6740,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u125 Z3147 125),Z7489,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z934,Z4410,Z934,Z934⟩,⟨(R u96 Z1647 96),Z5753,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6872,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,Z7597,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7640 u89 89),(R u65 Z26 65)⟩,⟨Z997,Z4490,Z997,Z997⟩,⟨Z1753,Z6006,Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z6938,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z275,Z3716,Z7805,Z275⟩,⟨(R Z1146 u118 118),Z4760,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1906,(R Z6330 u118 118),Z1906,Z1906⟩,⟨Z2680,Z7080,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z503 74),Z3883,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u74 Z1349 74),Z4956,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2061 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u121 121),(R Z7412 u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z706,Z4226,Z706,Z706⟩,⟨(R u32 Z1533 32),Z5282,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6797,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R u119 Z3248 119) 125),(R Z7516 u89 89),(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,Z7665,(R u65 Z118 65)⟩,⟨Z1027,Z4554,Z1027,Z1027⟩,⟨(R Z1813 u97 97),Z6069,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6960 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z299,Z3769,Z299,Z299⟩,⟨(R u119 Z1187 119),Z4782,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1943,Z6363,Z1943,Z1943⟩,⟨(R u119 Z2818 119),Z7101,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4022,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u75 Z1405 75),Z5055,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2136,Z6607,Z2136,Z2136⟩,⟨Z3035,(R Z7434 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z774,Z4290,Z774,Z774⟩,⟨(R u32 Z1574 32),Z5390,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2334 105),Z6820,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3328,(R Z7541 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z173,Z3616,(R Z7706 u89 89),Z173⟩,⟨(R (R Z1065 u5 5) u17 17),Z4618,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1844,(R Z6128 u89 89),Z1844,Z1844⟩,⟨(R Z2574 u118 118),(R Z6984 u89 89),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z347,Z3828,Z347,Z347⟩,⟨(R u32 Z1219 32),Z4854,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6413,Z1977,Z1977⟩,⟨Z2866,(R Z7126 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,⟨(R u96 Z1445 96),Z5107,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,Z6722,Z2197,Z2197⟩,⟨Z3081,Z7458,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4354,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z5485,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z6845,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z7578 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3651,Z7745,(R u65 Z231 65)⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨Z1867,Z6300,Z1867,Z1867⟩,⟨(R (R Z2649 u50 50) u51 51),Z7013,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,⟨(R u9 Z1260 9),Z4921,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2021,(R Z6473 u118 118),Z2021,Z2021⟩,⟨(R Z2967 u50 50),Z7160,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z659,Z4154,Z659,Z659⟩,⟨Z1500,Z5213,Z1500,Z1500⟩,⟨(R u75 Z2234 75),Z6746,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),Z7493,(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4426,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5879,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6888,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7603,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3503,Z7646,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1011,Z4506,Z1011,Z1011⟩,⟨(R Z1760 u97 97),Z6030,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2471 48),Z6944,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z282,Z3737,Z7815,Z282⟩,⟨Z1154,Z4765,Z1154,Z1154⟩,⟨(R (R Z1922 u97 97) u117 117),Z6342,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2736,Z7085,Z2736,Z2736⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3974,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u74 Z1353 74),Z4961,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2070 112),Z6534,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3003,Z7417,Z3003,Z3003⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R u96 Z1547 96),Z5308,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6803,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7522,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3561,Z7685,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1031,Z4570,Z1031,Z1031⟩,⟨Z1818,(R Z6081 u118 118),Z1818,Z1818⟩,⟨(R u49 Z2499 49),Z6965,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z310,Z3793,Z310,Z310⟩,⟨(R u119 Z1193 119),Z4803,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1954,Z6378,Z1954,Z1954⟩,⟨(R u119 Z2830 119),(R Z7107 u89 89),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4038,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1414 32),Z5062,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),Z6665,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3047 u121 121),(R (R Z7439 u89 89) u118 118),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4306,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5426,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2341 125),Z6826,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3620,(R (R Z7718 u89 89) u118 118),Z185⟩,⟨Z1071,Z4646,Z1071,Z1071⟩,⟨Z1848,Z6146,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6990 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z351,Z3832,Z351,Z351⟩,⟨(R u96 Z1235 96),Z4868,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,Z6438,Z1995,Z1995⟩,⟨(R Z2892 u118 118),(R Z7132 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z628,Z4102,Z628,Z628⟩,⟨(R u96 Z1452 96),Z5148,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2217 105),Z6729,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3099,Z7465,Z3099,Z3099⟩⟩,⟨⟨Z921,Z4370,Z921,Z921⟩,⟨(R u32 Z1634 32),Z5658,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2386 112),(R Z6851 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R (R Z7583 u89 89) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3663,Z7766,(R u65 Z238 65)⟩,⟨Z1114,Z4734,Z1114,Z1114⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨Z2663,(R Z7029 u118 118),Z2663,Z2663⟩⟩,⟨⟨Z392,Z3864,Z392,Z392⟩,⟨(R u9 Z1273 9),Z4926,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2030,(R Z6494 u89 89),Z2030,Z2030⟩,⟨Z2983,Z7170,Z2983,Z2983⟩⟩,⟨⟨(R Z667 u73 73),Z4178,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u125 Z1507 125),Z5231,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u48 Z2247 48),(R Z6782 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3180 u61 61),Z7499,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z968,Z4442,Z968,Z968⟩,⟨(R u96 Z1655 96),Z5970,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6892,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3458,Z7610,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3515,Z7652,(R u65 Z67 65)⟩,⟨Z1017,Z4522,Z1017,Z1017⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6949,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,⟨(R Z1172 u55 55),Z4771,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1927,Z6350,Z1927,Z1927⟩,⟨Z2748,(R Z7090 u118 118),Z2748,Z2748⟩⟩,⟨⟨(R u75 Z544 75),Z3990,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1371,Z5002,Z1371,Z1371⟩,⟨(R u112 Z2076 112),Z6569,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3015,(R Z7423 u89 89),Z3015,Z3015⟩⟩,⟨⟨(R Z746 u11 11),Z4258,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2317 u41 41),Z6808,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7528,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3572,(R (R Z7692 u89 89) u118 118),Z158⟩,⟨Z1038,Z4586,Z1038,Z1038⟩,⟨Z1822,Z6113,Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R Z6971 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3810,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z4816,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z6403,Z1963,Z1963⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7112,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4054,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1424 32),Z5070,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z6704,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z3054,Z7445,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4322,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6831 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,(R Z7567 u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z190,Z3637,(R (R Z7725 u89 89) u118 118),Z190⟩,⟨(R Z1091 u117 117),Z4670,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1856,Z6157,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z6996 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨(R u96 Z1242 96),Z4906,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z6453,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z637 9),Z4118,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1466,Z5185,Z1466,Z1466⟩,⟨(R u75 Z2225 75),Z6736,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3104,Z7477,Z3104,Z3104⟩⟩,⟨⟨Z927,Z4390,Z927,Z927⟩,⟨(R u96 Z1643 96),Z5743,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6860,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,Z7589,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z261,Z3672,Z7774,Z261⟩,⟨Z1127,Z4741,Z1127,Z1127⟩,⟨Z1885,Z6315,Z1885,Z1885⟩,⟨Z2671,Z7070,Z2671,Z2671⟩⟩,⟨⟨Z404,Z3874,Z404,Z404⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨(R u48 Z2039 48),(R Z6500 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,Z7401,Z2988,Z2988⟩⟩,⟨⟨Z679,Z4194,Z679,Z679⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6787,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3191 125),Z7504,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z986,Z4458,Z986,Z986⟩,⟨Z1723,Z5981,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6898,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,(R Z7624 u118 118),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7635 u89 89),(R u65 Z20 65)⟩,⟨Z992,Z4478,Z992,Z992⟩,⟨Z1749,Z5994,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R Z6935 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3708,(R Z7789 u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1143 u118 118),Z4757,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6326,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2677,Z7076,Z2677,Z2677⟩⟩,⟨⟨(R u74 Z498 74),Z3880,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1333 u10 10),Z4942,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2048 48),(R Z6509 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u121 121),Z7408,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4214,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1530 32),Z5267,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6794,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3234 u61 61),(R Z7512 u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,Z7661,(R u65 Z115 65)⟩,⟨Z1023,Z4542,Z1023,Z1023⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6062,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6956,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z296,Z3764,Z296,Z296⟩,⟨(R u119 Z1184 119),Z4777,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1934,(R Z6359 u89 89),Z1934,Z1934⟩,⟨(R Z2756 u50 50),Z7097,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4010,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u75 Z1394 75),Z5016,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6594,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3025 u51 51),(R Z7429 u118 118),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 Z762 75),Z4278,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1570,Z5381,Z1570,Z1570⟩,⟨(R u105 Z2328 105),Z6815,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3320,Z7536,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3613,(R (R Z7700 u89 89) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨Z1044,Z4606,Z1044,Z1044⟩,⟨Z1833,(R Z6125 u89 89),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6977 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨(R u32 Z1215 32),Z4849,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1974 u118 118),(R Z6408 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2840,(R Z7122 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z606 74),Z4074,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1432 32),Z5092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2181 74),Z6719,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3077,Z7453,Z3077,Z3077⟩⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨(R u96 Z1604 96),Z5476,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z6840,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,(R Z7573 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3645,Z7739,(R u65 Z225 65)⟩,⟨Z1099,Z4694,Z1099,Z1099⟩,⟨Z1863,Z6294,Z1863,Z1863⟩,⟨Z2646,Z7006,Z2646,Z2646⟩⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨Z1255,Z4913,Z1255,Z1255⟩,⟨(R u119 Z2017 119),Z6462,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2959,(R Z7147 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,⟨(R Z1488 u61 61),Z5208,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6742,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),(R Z7490 u89 89),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩⟩,⟨⟨Z936,Z4414,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5757,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R Z6875 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7599,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7641 u89 89),(R u65 Z29 65)⟩,⟨Z999,Z4494,Z999,Z999⟩,⟨Z1754,Z6017,Z1754,Z1754⟩,⟨(R u48 Z2464 48),Z6940,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z276,Z3719,Z7806,Z276⟩,⟨(R Z1147 u118 118),Z4761,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6332 u118 118),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2687 49),Z7082,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3884,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1350 74),Z4957,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u121 121),Z7413,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4230,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1534 32),Z5288,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6798,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 (R u119 Z3251 119) 125),(R (R Z7517 u89 89) u118 118),(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3555,(R Z7673 u118 118),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1028,Z4558,Z1028,Z1028⟩,⟨(R Z1814 u97 97),Z6070,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2484 112),Z6961,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z300,Z3771,Z300,Z300⟩,⟨(R u119 Z1189 119),Z4789,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1948,Z6364,Z1948,Z1948⟩,⟨(R u119 Z2821 119),(R Z7102 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4026,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u75 Z1406 75),Z5058,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2150,(R Z6609 u118 118),Z2150,Z2150⟩,⟨Z3042,(R Z7435 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z777,Z4294,Z777,Z777⟩,⟨(R u32 Z1575 32),Z5398,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z6821,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3333,Z7543,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z174,Z3617,(R (R Z7707 u89 89) u118 118),Z174⟩,⟨(R (R Z1067 u5 5) u17 17),Z4626,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1845,Z6130,Z1845,Z1845⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6986 u89 89),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z348,Z3829,Z348,Z348⟩,⟨(R u32 Z1221 32),Z4859,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1978,Z6414,Z1978,Z1978⟩,⟨(R u119 Z2872 119),Z7128,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,⟨(R u96 Z1446 96),Z5139,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z6723,Z2206,Z2206⟩,⟨Z3087,Z7459,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4358,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6846,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R Z7579 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3656,Z7746,(R u65 Z232 65)⟩,⟨Z1104,Z4722,Z1104,Z1104⟩,⟨Z1868,Z6301,Z1868,Z1868⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7022 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u9 Z1264 9),Z4922,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u119 Z2022 119),(R Z6474 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2968 u50 50),Z7161,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z660,Z4158,Z660,Z660⟩,⟨(R u125 Z1501 125),Z5217,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u75 Z2235 75),Z6779,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),Z7495,(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4430,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5895,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6889,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7606,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3505,(R Z7647 u118 118),(R u65 Z64 65)⟩,⟨Z1014,Z4510,Z1014,Z1014⟩,⟨(R Z1761 u97 97),Z6041,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2472 112),Z6946,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z283,Z3741,(R Z7834 u118 118),Z283⟩,⟨Z1159,Z4766,Z1159,Z1159⟩,⟨(R (R Z1923 u97 97) u117 117),Z6343,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2742,Z7086,Z2742,Z2742⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3978,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1355 u89 89),Z4969,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2071 112),Z6546,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R Z7418 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z738,Z4246,Z738,Z738⟩,⟨(R u96 Z1548 96),Z5316,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6804,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7523,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3564,(R Z7688 u89 89),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1035,Z4574,Z1035,Z1035⟩,⟨Z1819,Z6089,Z1819,Z1819⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6966 u118 118),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3794,Z320,Z320⟩,⟨(R u119 Z1194 119),Z4804,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1955,(R Z6381 u118 118),Z1955,Z1955⟩,⟨(R u119 Z2831 119),Z7108,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z590 u11 11),Z4042,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1418 32),Z5063,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2164 105),Z6668,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3049 u121 121),(R Z7441 u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4310,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5434,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6827,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3351,(R Z7558 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z186,Z3632,(R Z7720 u89 89),Z186⟩,⟨Z1082,Z4650,Z1082,Z1082⟩,⟨Z1850,(R Z6149 u118 118),Z1850,Z1850⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6992,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z352,Z3842,Z352,Z352⟩,⟨(R u96 Z1236 96),Z4871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2001 u55 55),(R Z6449 u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2895 49),Z7134,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z630 9),Z4106,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1456 96),Z5152,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2218 105),Z6733,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3100,Z7466,Z3100,Z3100⟩⟩,⟨⟨Z922,Z4378,Z922,Z922⟩,⟨(R u32 Z1637 32),Z5712,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),Z6853,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7585 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3665,Z7770,(R u65 Z239 65)⟩,⟨Z1115,Z4736,Z1115,Z1115⟩,⟨Z1873,Z6312,Z1873,Z1873⟩,⟨Z2665,Z7034,Z2665,Z2665⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨(R Z1276 u17 17),Z4927,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2032 48),(R Z6496 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,Z7398,Z2984,Z2984⟩⟩,⟨⟨(R Z669 u73 73),Z4182,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u125 Z1508 125),Z5233,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2248 48),Z6783,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u61 61),(R Z7501 u89 89),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z969,Z4446,Z969,Z969⟩,⟨(R u96 Z1657 96),Z5972,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z6893,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,(R Z7618 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3517,Z7654,(R u65 Z68 65)⟩,⟨Z1018,Z4526,Z1018,Z1018⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z6950,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨(R Z1173 u55 55),Z4773,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1929,Z6352,Z1929,Z1929⟩,⟨Z2749,Z7092,Z2749,Z2749⟩⟩,⟨⟨(R u75 Z545 75),Z3994,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1373,Z5003,Z1373,Z1373⟩,⟨Z2079,Z6570,Z2079,Z2079⟩,⟨Z3018,Z7424,Z3018,Z3018⟩⟩,⟨⟨(R Z747 u11 11),Z4262,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1558 96),Z5373,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6809,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7529,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R Z7694 u89 89),Z159⟩,⟨Z1039,Z4590,Z1039,Z1039⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z6972,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3811,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z4817,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1968,Z6404,Z1968,Z1968⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7113 u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4058,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1425 32),Z5071,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2170 105),Z6713,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3060,Z7447,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4326,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5456,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z6833 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z191,Z3639,Z7733,Z191⟩,⟨(R Z1093 u117 117),Z4674,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1857,Z6158,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6998,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z375,Z3849,Z375,Z375⟩,⟨(R u96 Z1244 96),Z4907,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z6455,Z2010,Z2010⟩,⟨Z2952,(R Z7140 u118 118),Z2952,Z2952⟩⟩,⟨⟨Z646,Z4122,Z646,Z646⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨(R u105 Z2226 105),(R Z6737 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u125 Z3134 125),(R Z7480 u118 118),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z930,Z4394,Z930,Z930⟩,⟨(R u96 Z1644 96),Z5744,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2399,Z6861,Z2399,Z2399⟩,⟨Z3401,Z7591,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z262,Z3675,(R Z7782 u118 118),Z262⟩,⟨Z1129,Z4743,Z1129,Z1129⟩,⟨(R Z1892 u33 33),Z6316,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2672,(R Z7071 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z405,Z3875,Z405,Z405⟩,⟨Z1325,Z4933,Z1325,Z1325⟩,⟨(R u48 Z2041 48),(R Z6501 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2989,Z7402,Z2989,Z2989⟩⟩,⟨⟨(R Z692 u10 10),Z4198,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1520 32),Z5260,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z6788 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u118 118),Z7506,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z988,Z4462,Z988,Z988⟩,⟨(R (R Z1733 u33 33) u50 50),Z5982,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6899,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7625 u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7637 u89 89),(R u65 Z22 65)⟩,⟨Z993,Z4482,Z993,Z993⟩,⟨Z1751,Z5998,Z1751,Z1751⟩,⟨(R u48 Z2458 48),Z6936,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3710,Z7794,(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1144 u118 118),Z4758,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1899,Z6328,Z1899,Z1899⟩,⟨Z2678,(R Z7077 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u74 Z500 74),Z3881,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1347 74),Z4945,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2050 48),(R Z6510 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u121 121),Z7409,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4218,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1531 32),Z5268,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6795 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7513 u89 89),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3536,(R Z7662 u118 118),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1024,Z4546,Z1024,Z1024⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6064,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6957,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z297,Z3765,Z297,Z297⟩,⟨Z1185,Z4779,Z1185,Z1185⟩,⟨Z1937,Z6361,Z1937,Z1937⟩,⟨(R Z2757 u50 50),Z7098,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4014,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u75 Z1396 75),Z5020,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6596,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3031,Z7431,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z763 75),Z4282,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1572,Z5383,Z1572,Z1572⟩,⟨(R u105 Z2332 105),(R Z6818 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3322,Z7537,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3614,(R Z7702 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1051,Z4610,Z1051,Z1051⟩,⟨Z1834,(R Z6126 u89 89),Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z6982 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z336,Z3826,Z336,Z336⟩,⟨(R u32 Z1216 32),Z4850,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1975 u118 118),Z6409,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2864 u55 55),(R (R Z7123 u89 89) u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,⟨(R u96 Z1440 96),Z5093,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2182 74),(R Z6720 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3078,Z7455,Z3078,Z3078⟩⟩,⟨⟨Z894,Z4346,Z894,Z894⟩,⟨(R u96 Z1605 96),Z5478,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6842,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3382,Z7575,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3647,Z7742,(R u65 Z226 65)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨Z1865,Z6296,Z1865,Z1865⟩,⟨Z2647,Z7010,Z2647,Z2647⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨(R u9 Z1257 9),Z4915,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u119 Z2019 119),Z6469,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2962,Z7149,Z2962,Z2962⟩⟩,⟨⟨Z654,Z4142,Z654,Z654⟩,⟨(R Z1489 u61 61),Z5211,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z6743 u118 118),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),Z7491,(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩⟩,⟨⟨Z941,Z4418,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6886,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7600 u118 118),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),Z3500,Z7643,(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨Z1005,Z4498,Z1005,Z1005⟩,⟨Z1755,Z6018,Z1755,Z1755⟩,⟨(R u48 Z2467 48),(R Z6941 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z277,Z3733,(R Z7809 u118 118),Z277⟩,⟨Z1148,Z4763,Z1148,Z1148⟩,⟨(R Z1919 u97 97),Z6338,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2688 49),Z7083,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u74 Z505 74),Z3885,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1351,Z4958,Z1351,Z1351⟩,⟨(R u112 Z2065 112),(R Z6524 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7414,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z715 74),Z4234,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1535 32),Z5290,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6800,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 (R u119 Z3252 119) 125),(R Z7519 u89 89),(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z7676,(R u65 Z126 65)⟩,⟨Z1029,Z4562,Z1029,Z1029⟩,⟨(R Z1815 u97 97),Z6071,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2485 112),Z6962,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z308,Z3773,Z308,Z308⟩,⟨(R u119 Z1190 119),Z4799,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1950,Z6366,Z1950,Z1950⟩,⟨(R u119 Z2822 119),Z7104,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4030,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R Z1408 u89 89),Z5059,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2153,Z6624,Z2153,Z2153⟩,⟨Z3044,(R Z7436 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4298,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5400,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2339 105),Z6823,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z179,Z3618,(R Z7709 u89 89),Z179⟩,⟨(R (R Z1068 u5 5) u17 17),Z4634,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1846,Z6134,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6987 u89 89) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨(R u96 Z1229 96),Z4860,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨(R u119 Z2873 119),Z7129,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4094,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1450 96),Z5143,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6725,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3088,Z7462,Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4362,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1630 32),Z5543,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),Z6848,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3390,(R Z7580 u89 89),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,Z7757,(R u65 Z233 65)⟩,⟨Z1105,Z4726,Z1105,Z1105⟩,⟨Z1869,Z6302,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z7025,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z389,Z3862,Z389,Z389⟩,⟨(R u9 Z1266 9),Z4923,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u119 Z2023 119),Z6481,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2970 u50 50),(R Z7164 u118 118),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z665 u73 73),Z4166,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u125 Z1502 125),Z5219,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,⟨Z3158,(R Z7496 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4434,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5954,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z6890 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,(R Z7607 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3506,Z7649,(R u65 Z65 65)⟩,⟨Z1015,Z4514,Z1015,Z1015⟩,⟨(R Z1762 u97 97),Z6042,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2473 112),Z6947,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z286,Z3756,(R Z7835 u118 118),Z286⟩,⟨Z1160,Z4768,Z1160,Z1160⟩,⟨Z1924,Z6344,Z1924,Z1924⟩,⟨Z2743,Z7087,Z2743,Z2743⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3982,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1360,Z4971,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z6562,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,Z7420,Z3006,Z3006⟩⟩,⟨⟨Z740,Z4250,Z740,Z740⟩,⟨(R u96 Z1549 96),Z5322,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6806,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7525,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z7689 u89 89),(R u65 Z130 65)⟩,⟨Z1036,Z4578,Z1036,Z1036⟩,⟨Z1820,Z6094,Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z6968,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3799,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1195,Z4805,Z1195,Z1195⟩,⟨Z1957,Z6401,Z1957,Z1957⟩,⟨(R u119 Z2832 119),Z7109,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4046,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1419 32),Z5065,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 (R u74 Z2166 74) 105),(R Z6684 u118 118),(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R Z3051 u121 121),(R Z7442 u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4314,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5445,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R Z6829 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3352,(R Z7559 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z188,Z3633,(R Z7721 u89 89),Z188⟩,⟨Z1089,Z4658,Z1089,Z1089⟩,⟨Z1851,(R Z6150 u118 118),Z1851,Z1851⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6993,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,⟨(R u96 Z1238 96),Z4878,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),(R Z6450 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2902 49),Z7135,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u9 Z631 9),Z4110,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1457 96),Z5157,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6734,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3101,(R Z7474 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z924,Z4382,Z924,Z924⟩,⟨(R u32 Z1639 32),Z5727,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),Z6857,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7586 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z244,Z3668,(R Z7771 u118 118),Z244⟩,⟨Z1122,Z4737,Z1122,Z1122⟩,⟨Z1874,Z6313,Z1874,Z1874⟩,⟨Z2667,Z7068,Z2667,Z2667⟩⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R Z6497 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,Z7399,Z2985,Z2985⟩⟩,⟨⟨(R Z670 u73 73),Z4186,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u125 Z1512 125),Z5248,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u48 Z2249 48),Z6784,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3182 u61 61),Z7502,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z984,Z4450,Z984,Z984⟩,⟨(R u96 Z1658 96),Z5973,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6895,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,Z7620,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3519,(R Z7655 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1019,Z4530,Z1019,Z1019⟩,⟨(R (R Z1786 u33 33) u51 51),Z6050,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6951,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1175,Z4774,Z1175,Z1175⟩,⟨Z1930,Z6353,Z1930,Z1930⟩,⟨Z2750,Z7093,Z2750,Z2750⟩⟩,⟨⟨(R u75 Z547 75),Z3998,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨(R u105 Z2110 105),Z6578,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3020 u51 51),Z7425,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z748,Z4266,Z748,Z748⟩,⟨(R u96 Z1559 96),Z5374,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2319 u61 61),Z6810,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7531,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R Z7695 u89 89),Z160⟩,⟨Z1040,Z4594,Z1040,Z1040⟩,⟨Z1826,Z6118,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6973,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨(R u32 Z1209 32),Z4818,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1971 u118 118),(R Z6405 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7118 u89 89),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u75 Z600 75),Z4062,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1426 32),Z5072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z6716,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3061,(R Z7448 u118 118),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1600 96),Z5459,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7569,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z192,Z3641,Z7735,Z192⟩,⟨(R Z1094 u117 117),Z4678,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1858,Z6162,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7001,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z377,Z3852,Z377,Z377⟩,⟨(R u96 Z1245 96),Z4910,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2013 119),Z6457,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2953,Z7142,Z2953,Z2953⟩⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,⟨Z1474,Z5193,Z1474,Z1474⟩,⟨(R u105 Z2227 105),Z6738,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R u125 Z3135 125),(R Z7481 u118 118),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z932,Z4398,Z932,Z932⟩,⟨(R u96 Z1645 96),Z5745,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R Z6869 u118 118),Z2401,Z2401⟩,⟨Z3432,(R Z7592 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z263,Z3680,Z7784,Z263⟩,⟨Z1133,Z4751,Z1133,Z1133⟩,⟨(R (R Z1893 u5 5) u33 33),Z6317,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2674,Z7072,Z2674,Z2674⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3876,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R Z1328 u10 10),Z4934,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2044 48),(R Z6502 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2990,Z7403,Z2990,Z2990⟩⟩,⟨⟨(R Z694 u10 10),Z4202,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6790,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R Z7507 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z989,Z4466,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5986 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6932,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7630,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R (R Z7638 u89 89) u118 118),(R u65 Z24 65)⟩,⟨Z995,Z4486,Z995,Z995⟩,⟨Z1752,Z6005,Z1752,Z1752⟩,⟨(R u48 Z2460 48),Z6937,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3715,(R Z7803 u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1145 u118 118),Z4759,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1901,(R Z6329 u118 118),Z1901,Z1901⟩,⟨Z2679,Z7079,Z2679,Z2679⟩⟩,⟨⟨(R u74 Z501 74),Z3882,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1348,Z4955,Z1348,Z1348⟩,⟨(R u112 Z2058 112),(R Z6512 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2995 u121 121),Z7411,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z705,Z4222,Z705,Z705⟩,⟨(R u32 Z1532 32),Z5269,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6796,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3236 u55 55),(R Z7514 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7664,(R u65 Z117 65)⟩,⟨Z1025,Z4550,Z1025,Z1025⟩,⟨Z1796,Z6066,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6959,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z298,Z3767,Z298,Z298⟩,⟨Z1186,Z4780,Z1186,Z1186⟩,⟨Z1941,Z6362,Z1941,Z1941⟩,⟨(R Z2759 u50 50),Z7099,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4018,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1403 75),Z5024,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6606,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3032,Z7432,Z3032,Z3032⟩⟩,⟨⟨(R u75 Z767 75),Z4286,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1573 32),Z5385,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z6819,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3326,Z7540,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3615,(R Z7703 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4614,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1843,(R Z6127 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2558 113),(R Z6983 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3827,Z340,Z340⟩,⟨(R u32 Z1218 32),Z4851,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1976 u118 118),Z6410,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2865 u55 55),(R Z7125 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u9 Z619 9),Z4082,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1444 96),Z5105,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6721,Z2189,Z2189⟩,⟨Z3080,(R Z7456 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4350,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z5483,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6843 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z7576,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,(R Z7743 u118 118),(R u65 Z227 65)⟩,⟨Z1101,Z4710,Z1101,Z1101⟩,⟨Z1866,Z6298,Z1866,Z1866⟩,⟨Z2648,(R Z7011 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨Z1258,Z4916,Z1258,Z1258⟩,⟨(R u119 Z2020 119),Z6470,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2965,(R Z7158 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z658,Z4150,Z658,Z658⟩,⟨(R Z1490 u61 61),Z5212,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2232,Z6745,Z2232,Z2232⟩,⟨(R u125 (R Z3155 u117 117) 125),Z7492,(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4422,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6887,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,Z7602,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3501,Z7644,(R u65 Z62 65)⟩,⟨Z1010,Z4502,Z1010,Z1010⟩,⟨Z1758,Z6024,Z1758,Z1758⟩,⟨(R u48 Z2469 48),Z6943,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z281,Z3735,(R Z7810 u118 118),Z281⟩,⟨Z1149,Z4764,Z1149,Z1149⟩,⟨(R (R Z1920 u97 97) u117 117),Z6341,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2700 49),(R Z7084 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3886,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u74 Z1352 74),Z4960,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),(R Z6528 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3002,Z7415,Z3002,Z3002⟩⟩,⟨⟨Z721,Z4238,Z721,Z721⟩,⟨(R u96 Z1546 96),Z5306,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R Z6801 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3254 119),(R Z7520 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z7679 u118 118),(R u65 Z127 65)⟩,⟨Z1030,Z4566,Z1030,Z1030⟩,⟨(R Z1817 u97 97),Z6078,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2487 112),Z6963,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,⟨(R u119 Z1192 119),Z4802,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1951,Z6377,Z1951,Z1951⟩,⟨(R u119 Z2823 119),Z7105,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z565,Z4034,Z565,Z565⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨(R (R Z2159 u10 10) u41 41),Z6662,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z3046 u121 121),(R Z7438 u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4302,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5420,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z6824 u118 118),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3337,(R Z7552 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z184,Z3619,(R Z7710 u89 89),Z184⟩,⟨Z1070,Z4638,Z1070,Z1070⟩,⟨Z1847,Z6138,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6989 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z350,Z3831,Z350,Z350⟩,⟨(R u96 Z1232 96),Z4861,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,Z6425,Z1992,Z1992⟩,⟨(R u119 Z2876 119),Z7131,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u9 Z625 9),Z4098,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1451 96),Z5147,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2214 u11 11),(R Z6726 u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3094,(R Z7463 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z920,Z4366,Z920,Z920⟩,⟨(R u32 Z1631 32),Z5603,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),Z6850,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,(R Z7582 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3661,(R Z7760 u118 118),(R u65 Z237 65)⟩,⟨Z1107,Z4733,Z1107,Z1107⟩,⟨Z1870,(R Z6306 u89 89),Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7028 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨(R u9 Z1270 9),Z4924,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2025,Z6485,Z2025,Z2025⟩,⟨(R Z2971 u50 50),(R Z7165 u118 118),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z666 u73 73),Z4174,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1506,Z5225,Z1506,Z1506⟩,⟨(R u48 Z2243 48),Z6781,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,Z7498,Z3176,Z3176⟩⟩,⟨⟨Z967,Z4438,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5958,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6891,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,Z7609,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3510,Z7650,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z4518,Z1016,Z1016⟩,⟨(R Z1763 u97 97),Z6045,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2474 112),(R Z6948 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z287,Z3758,(R Z7846 u118 118),Z287⟩,⟨Z1165,Z4769,Z1165,Z1165⟩,⟨Z1925,Z6349,Z1925,Z1925⟩,⟨Z2744,Z7089,Z2744,Z2744⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3986,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1369,Z4992,Z1369,Z1369⟩,⟨(R u112 Z2074 112),Z6564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z7421,Z3009,Z3009⟩⟩,⟨⟨(R Z745 u11 11),Z4254,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1556 96),Z5363,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z6807 u89 89),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7526 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3568,(R Z7691 u89 89),Z141⟩,⟨Z1037,Z4582,Z1037,Z1037⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6969,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3800,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1201,Z4808,Z1201,Z1201⟩,⟨Z1959,Z6402,Z1959,Z1959⟩,⟨(R u119 Z2833 119),Z7110,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4050,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1420 32),Z5068,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2167 105),Z6702,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3052,Z7444,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4318,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5454,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R Z6830 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,Z7564,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z189,Z3635,(R (R Z7724 u89 89) u118 118),Z189⟩,⟨(R Z1090 u117 117),Z4662,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨Z1852,(R Z6151 u118 118),Z1852,Z1852⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6995,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨(R u96 Z1241 96),Z4904,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2006 119),(R Z6451 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2908 49),Z7137,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z634,Z4114,Z634,Z634⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2224 75),Z6735,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3103,Z7476,Z3103,Z3103⟩⟩,⟨⟨Z925,Z4386,Z925,Z925⟩,⟨(R u32 Z1642 32),Z5733,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R Z6858 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7588,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z7773,Z247⟩,⟨Z1126,Z4740,Z1126,Z1126⟩,⟨Z1879,Z6314,Z1879,Z1879⟩,⟨Z2669,Z7069,Z2669,Z2669⟩⟩,⟨⟨Z403,Z3873,Z403,Z403⟩,⟨Z1312,Z4929,Z1312,Z1312⟩,⟨(R u48 Z2038 48),(R Z6498 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,(R Z7400 u89 89),Z2986,Z2986⟩⟩,⟨⟨Z671,Z4190,Z671,Z671⟩,⟨(R Z1513 u89 89),Z5258,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2253 48),Z6785,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3190 125),Z7503,(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z985,Z4454,Z985,Z985⟩,⟨Z1712,Z5977,Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z6896 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,Z7621,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3521,Z7657,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1021,Z4534,Z1021,Z1021⟩,⟨(R (R Z1787 u3 3) u33 33),Z6053,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2478 112),Z6953,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨(R u119 Z1178 119),Z4775,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1931,(R Z6357 u89 89),Z1931,Z1931⟩,⟨Z2754,Z7095,Z2754,Z2754⟩⟩,⟨⟨(R u75 Z548 75),Z4002,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1378,Z5012,Z1378,Z1378⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6581 u118 118),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3021 u51 51),Z7426,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z749 u11 11),Z4270,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1560 96),Z5377,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2326 105),Z6812,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7533,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3594,(R Z7697 u89 89),Z161⟩,⟨Z1041,Z4598,Z1041,Z1041⟩,⟨Z1828,Z6121,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z6974,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3816,Z329,Z329⟩,⟨(R u32 Z1210 32),Z4828,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,(R Z6406 u89 89),Z1972,Z1972⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7119 u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u75 Z601 75),Z4066,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1430 32),Z5078,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z6717,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3067,Z7450,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1601 96),Z5464,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6836 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,Z7570,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z193,Z3642,(R Z7736 u118 118),Z193⟩,⟨Z1095,Z4682,Z1095,Z1095⟩,⟨Z1859,Z6164,Z1859,Z1859⟩,⟨Z2628,Z7003,Z2628,Z2628⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨(R u96 Z1247 96),Z4911,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2015 119),Z6458,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2956,Z7143,Z2956,Z2956⟩⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,⟨Z1480,Z5197,Z1480,Z1480⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6739,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨(R u125 Z3141 125),Z7486,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z933,Z4406,Z933,Z933⟩,⟨(R u96 Z1646 96),Z5746,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6871,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,Z7594,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z267,Z3682,Z7785,Z267⟩,⟨Z1138,Z4753,Z1138,Z1138⟩,⟨(R (R Z1894 u5 5) u33 33),Z6318,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2675,Z7073,Z2675,Z2675⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z3877,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨Z1329,Z4935,Z1329,Z1329⟩,⟨(R u48 Z2045 48),(R Z6503 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,Z7405,Z2991,Z2991⟩⟩,⟨⟨Z695,Z4206,Z695,Z695⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6791,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3232 u55 55) u61 61),Z7509,(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨Z990,Z4470,Z990,Z990⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5988 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6933,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,(R Z7633 u89 89),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39177 ok39177)
