import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38559 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3195179) (lf 7453223277486374420500) (lf 1155209)) (node (lf 102816082665643) (lf 9371765730346996776988) (lf 108863597101106) (lf 102816082665643)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 6051162634893771505672) (lf 778329) (lf 778329))) (node (node (lf 113810124972175) (lf 3285391) (lf 97866601611286) (lf 113810124972175)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 137454926381166) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 1157515273717448718) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407143362735) (lf 9076897037348888281096) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 963870386419859607) (lf 6862945479326081286160) (lf 9003074042152501477402) (lf 963870386419859607)) (node (lf 100617327796375) (lf 9297996778346138517550) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 1157540563290570778) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372063017957968232630) (lf 7305676342096147333132) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86441664369572614550798350) (lf 7600842268271616311320) (lf 134151425392676) (lf 86441664369572614550798350)) (node (lf 8389107771) (lf 9150566945342316298294) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 1157540564901183538) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824383) (lf 8781343811501069385742) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10268844169) (lf 3506491) (lf 9076599806370551054356) (lf 10268844169)) (node (lf 130303739125925) (lf 8855392004271011168284) (lf 945866977925742660) (lf 130303739125925)) (node (lf 12101460473106039095304) (lf 725162012505718792) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105561) (lf 81372987424776) (lf 2105561) (lf 2105561))) (node (node (lf 44533509398537) (lf 3424633) (lf 130851950936086) (lf 44533509398537)) (node (lf 168229171789875) (lf 7600959370658021179432) (lf 168229171789875) (lf 168229171789875)) (node (lf 131406606491791) (lf 17248141326) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011731607728) (lf 6272559594774731063308) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 119309428007049) (lf 7822320286348798918672) (lf 9224119724561060380708) (lf 119309428007049)) (node (lf 3825639449) (lf 9371900848231422787630) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 891802896977936420) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827377979451) (lf 1071933684510654476) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 801731997700866086) (lf 270353)) (node (lf 4228341807) (lf 9371927876426256826426) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 141303619682372) (lf 138003676356763) (lf 138003676356763)) (node (lf 3219847) (lf 9224110705267177717774) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352271) (lf 3342663) (lf 6051225692985136201750) (lf 352271)) (node (lf 61026049810447) (lf 7379481342685233922078) (lf 16778215492) (lf 61026049810447)) (node (lf 13826097355) (lf 725162012774154252) (lf 13826097355) (lf 13826097355)) (node (lf 16577781959) (lf 7748371176069194350600) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 3539325) (lf 6272640667264605274138) (lf 46731190542357)) (node (lf 101716973740197) (lf 9298239969427482083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 909815645347594260) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 6272586616372495335436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 9372062961325334003728) (lf 8707664933691781955620) (lf 120407194837147)) (node (lf 1531963) (lf 7822338320538517733428) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1157522971909570598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034555501002938) (lf 8781596011980690964492) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 161631833489447) (lf 9298239960631389061144) (lf 135251071254566) (lf 161631833489447)) (node (lf 12819226783) (lf 9372026963314640552008) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1157554860163170378) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 945833992576860174) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112710479126669) (lf 3424597) (lf 9002749780780306956310) (lf 112710479126669)) (node (lf 131403384938639) (lf 7822320294045380313118) (lf 115462277578826) (lf 131403384938639)) (node (lf 1062970472298815690) (lf 1157540562351046668) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135039063399170220) (lf 891787497708224520) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 954862087519273109) (lf 7895891089861657165840) (lf 891797393312874522) (lf 954862087519273109)) (node (lf 9002857885867424645268) (lf 9372026947921477763116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089990970954121427) (lf 1157559254720086038) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440148023) (lf 8707601870102859120652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121506572230805) (lf 7822131139562495524888) (lf 8707755005684329529380) (lf 121506572230805)) (node (lf 138001528610995) (lf 7822347328837284118582) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 891806195512819754) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 7453151216593801478158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920724719606218129416) (lf 9371702679952213475356) (lf 9076707904856236048426) (lf 10920724719606218129416)) (node (lf 2105535) (lf 9150666037728258162766) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 17248977012) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 6051207677487115059220) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1351821) (lf 3195187) (lf 8781388850795878055956) (lf 1351821)) (node (lf 12483657899) (lf 7527172387765978988572) (lf 130853829984306) (lf 12483657899)) (node (lf 127007486189767) (lf 9372063002007264231514) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 76974940848136) (lf 729169) (lf 729169))) (node (node (lf 113260302041231) (lf 3408241) (lf 10066886678) (lf 113260302041231)) (node (lf 16174686383) (lf 7822203205952626606120) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 1157518572252381198) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080995317645164718) (lf 6051171644292049518604) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 7895963147455695224848) (lf 9224480007033692536858) (lf 13745439023113)) (node (lf 135802505322663) (lf 8855337970971087274030) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 1157554856941944858) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 9002776796880513089548) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 9371729699350954491928) (lf 9076861023945032040484) (lf 105014032031887)) (node (lf 8389107741) (lf 9298276005921082507318) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 1157559256599134258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099197104318) (lf 6125057700878335901710) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490135177) (lf 3440961) (lf 1107966880113000468) (lf 13490135177)) (node (lf 130304007577765) (lf 9371909845535072895004) (lf 1107996566926999620) (lf 130304007577765)) (node (lf 118761216090310) (lf 747686057956655112) (lf 118761216090310) (lf 118761216090310)) (node (lf 9445732885817342951584) (lf 675614715459846152) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 79724190736521) (lf 3539321) (lf 6125057707475405668378) (lf 79724190736521)) (node (lf 133603213615283) (lf 9371846801737359360040) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 1157560353694859278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 9002677717688710758412) (lf 16443662547) (lf 16443662547))) (node (node (lf 7969822190145161576584) (lf 9298059812248247402512) (lf 7453250307880231714852) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 9371909855430677545006) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 11007172644) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702428837122097210) (lf 7453376395475658784780) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319057) (lf 7822347312344609701912) (lf 945847186716393510) (lf 1319057)) (node (lf 4228309023) (lf 7600977402648716738632) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 1157540566243360838) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 9002758783581515202574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614443) (lf 3293515) (lf 84672461881366) (lf 614443)) (node (lf 97318524510351) (lf 9297942726354516951070) (lf 1108019656671526980) (lf 97318524510351)) (node (lf 42336231399437) (lf 738678858970333196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 1243039680132481045) (lf 3441023) (lf 6567806586843004485658) (lf 1243039680132481045)) (node (lf 134702859460787) (lf 7600842279266732589100) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948557) (lf 1157559254585868308) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 7748326142271943819276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119857371906203) (lf 6715317487938654404632) (lf 891802890871013412) (lf 119857371906203)) (node (lf 67623924949019) (lf 9372026952319524274228) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061472918) (lf 1157536166049300518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 6420178592157042720796) (lf 891806189405896746) (lf 127005875314855)) (node (lf 516153) (lf 9298276018015710412876) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 1157562556744679498) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1098956382189158414) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13758734477) (lf 3359067) (lf 7305658333195195957270) (lf 13758734477)) (node (lf 8781505959783715651726) (lf 7822347315643144585246) (lf 134153975529546) (lf 8781505959783715651726)) (node (lf 1062970472097464460) (lf 1157554856002420748) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 1062924286098440200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 6198808649475800924176) (lf 1071941381092048922) (lf 47832447000599)) (node (lf 65424633258007) (lf 7822230230848925761582) (lf 65424633258007) (lf 65424633258007)) (node (lf 133055538446547) (lf 1157515274522755098) (lf 133055538446547) (lf 133055538446547)) (node (lf 1684415537855774774) (lf 9224110704167666089996) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8117414157133615939732) (lf 9371657641756916432920) (lf 7748542328248197529636) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 9298086854736732602422) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 1157540564364312618) (lf 14564384921) (lf 14564384921)) (node (lf 9445872510601273245884) (lf 6272568603073497448462) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824393) (lf 7379481341585722294300) (lf 130853293113386) (lf 97318121824393)) (node (lf 2105533) (lf 9372062995410194464846) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 1157559260491448428) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 9002686729286012026900) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 22541666230281) (lf 3326259) (lf 91269397528596) (lf 22541666230281)) (node (lf 59926403964965) (lf 8855337961075482624028) (lf 909835981346619460) (lf 59926403964965)) (node (lf 117661570236615) (lf 9372081028500401651824) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 5682236760618164142088) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3506545) (lf 1107967979624628246) (lf 1187857)) (node (lf 11879653521) (lf 7822239234749645635624) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 141296774184974) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 7453124193896525578252) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252200188107194376) (lf 7822203192758487072784) (lf 7305658340891777351716) (lf 84628054252200188107194376)) (node (lf 9076653869361651925158) (lf 9150512897748741242926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109332) (lf 1157562553523453978) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775554777) (lf 7453286323483111211020) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7010483411371519295630) (lf 7822239225953552613400) (lf 9224443983734231646244) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 8855337977568157040698) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 111061479538756) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 7305649321597894688782) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261177481) (lf 3547567) (lf 111060607123476) (lf 110512261177481)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 1071972167417741380) (lf 130304812884109)) (node (lf 972891882211819656) (lf 909801896485855240) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 892997) (lf 84671522357256) (lf 892997) (lf 892997))) (node (node (lf 114908697059465) (lf 3277179) (lf 7305649328194964455450) (lf 114908697059465)) (node (lf 133053390684339) (lf 9371873823335123632168) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465225) (lf 1157515274120101908) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 675616914483101708) (lf 16577880243) (lf 16577880243))) (node (node (lf 32437673631771) (lf 7896161305839299887120) (lf 8781415881189735350308) (lf 32437673631771)) (node (lf 16711622839) (lf 9298276001523035996206) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 1071946882073083940) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 111060070252556) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 99517413531813) (lf 9371873814539030609944) (lf 1098969576328691750) (lf 99517413531813)) (node (lf 8523341855) (lf 7896161336625625464904) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 1157559257941311558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7453250295785603809294) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5167620109) (lf 3162451) (lf 6272631657866327261206) (lf 5167620109)) (node (lf 105015105904807) (lf 7379517371482252951582) (lf 8781560015069509140550) (lf 105015105904807)) (node (lf 100344827939109294114897932) (lf 801729253753634828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 5756068777307456864272) (lf 93468823470106) (lf 117108525703317)) (node (lf 134702591025317) (lf 7600977387255553949740) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 1157522970835828758) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 9002704739286475030540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1062939679261229092) (lf 1286173)) (node (lf 103916399648939) (lf 8043618185729653817398) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401673) (lf 1157554857747251238) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 9076861010750892507148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 126455515512999) (lf 7895918118056491204636) (lf 1071950177185071146) (lf 126455515512999)) (node (lf 466993) (lf 8043744299713359953998) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1157554860700041298) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 111060204470286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2080514063) (lf 3408225) (lf 9076545764274534137878) (lf 2080514063)) (node (lf 3288719405) (lf 9371873817837565493278) (lf 129756465823826) (lf 3288719405)) (node (lf 44535523106831) (lf 1107974028415385612) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740299874350) (lf 7748542312855034740744) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047979033067543) (lf 7822122127965194256400) (lf 108861986488346) (lf 1252047979033067543)) (node (lf 101717107957911) (lf 7822239238048180518958) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995624981) (lf 1157518573057687578) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310421719) (lf 7453232280287582666764) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 9002920925262728740900) (lf 17044242358287)) (node (lf 7010609527555859234970) (lf 9150539923744552026166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 1157559256062263338) (lf 16711885001) (lf 16711885001)) (node (lf 69826975227999) (lf 82472901722126) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 792726454291169416) (lf 9297942725255005323292) (lf 891810587452407858) (lf 792726454291169416)) (node (lf 1450145) (lf 9371909876321398472788) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1157560360137310318) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 693635711039127572) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1188972293469110281) (lf 3424567) (lf 7748398204264028389396) (lf 1188972293469110281)) (node (lf 97318390292621) (lf 8855364982673246896156) (lf 1071965570347876420) (lf 97318390292621)) (node (lf 1646665) (lf 725156514947497992) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 78074452492296) (lf 1810641) (lf 1810641))) (node (node (lf 26939175854089) (lf 3277175) (lf 111060741341206) (lf 26939175854089)) (node (lf 1466419) (lf 9371765736944066543656) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 1157536164438687758) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107185) (lf 8781289767206029213708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462601) (lf 9371765723749927010320) (lf 8707610890496253411364) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 8043735274921919152174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470535) (lf 765702105263849508) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315055288) (lf 909804095509397516) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8191210140627843072142) (lf 7379535382582227583000) (lf 765703200681836582) (lf 8191210140627843072142)) (node (lf 12684992669) (lf 8043744288718243676218) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 129753177489476) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 8707601871202370748430) (lf 2105597) (lf 2105597)))) (node (node (node (lf 221197) (lf 3211591) (lf 134150351650836) (lf 221197)) (node (lf 1433647) (lf 7822176178857304195102) (lf 15838576708) (lf 1433647)) (node (lf 1486237360290627659) (lf 1157559253780561928) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 565285) (lf 6567779555349635563528) (lf 565285) (lf 565285))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 8707601877799440515098) (lf 7674638256168252850312)) (node (lf 29140480991253) (lf 8855401018067335692328) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 765693309170827284) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 9076473701182937939980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107160603) (lf 9298122862643030704144) (lf 801730898189238308) (lf 6107160603)) (node (lf 12416524441) (lf 8855256909476329340980) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 1157562554194542628) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578660539) (lf 9076707888363561631756) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590600869) (lf 9371900836136794882072) (lf 115459861659686) (lf 98967590600869)) (node (lf 17114325179) (lf 8855401035659521736776) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 1157540566511796298) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 801718803561332750) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3293523) (lf 7748371183765775745046) (lf 42334217805837)) (node (lf 131404458746027) (lf 9297978755151535980574) (lf 134153707094086) (lf 131404458746027)) (node (lf 121509793849485) (lf 141296639967244) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573168844) (lf 9076563770976462258184) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 12147990677) (lf 6715299469142098378768) (lf 9224137733462011756570) (lf 12147990677)) (node (lf 134702322458773) (lf 7896161321232462676012) (lf 134702322458773) (lf 134702322458773)) (node (lf 185823237144659) (lf 1157536164975558678) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982617780) (lf 738667309266403340) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127663781805736280076) (lf 6198817661073102192664) (lf 1125990074983940132) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 7896107283534492270646) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 1157562554328760358) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 5682263785514463297550) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786663461) (lf 7600815248872875294748) (lf 7453376411968333201450) (lf 26940786663461)) (node (lf 1564861) (lf 9371909873022863589454) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1157562557281550418) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 134149948997646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43433863553039) (lf 3514795) (lf 93468555034646) (lf 43433863553039)) (node (lf 3288702993) (lf 8855401012569777553438) (lf 135255768875116) (lf 3288702993)) (node (lf 61028197556239) (lf 725162012908371982) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 115457848393736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782161559) (lf 7822131135164449013776) (lf 129752707727386) (lf 118209782161559)) (node (lf 135802102669463) (lf 7600896323561772761134) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 891801247240732698) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 9076545758776975998988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431767) (lf 9371702677753190219800) (lf 9002956954059747770404) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 8855401025763917086774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 891810593559330866) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 693632412504244238) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1400875) (lf 7527091322972686172188) (lf 1062947375842623538) (lf 1400875)) (node (lf 46734412161093) (lf 9150566962934502342742) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1157562559697469558) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1220745) (lf 3391789) (lf 7748371182666264117268) (lf 1220745)) (node (lf 102266259734699) (lf 7379535384781250838556) (lf 111062620389426) (lf 102266259734699)) (node (lf 179225630408775) (lf 9372062999808240975958) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 6567671468958578475016) (lf 778321) (lf 778321))) (node (node (lf 113811198713999) (lf 3309935) (lf 891795194289618966) (lf 113811198713999)) (node (lf 11879702701) (lf 9372026940224896368670) (lf 135256305746036) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 747686058359308302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 9224479997138087886856) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117659959230615) (lf 7379454313390888255504) (lf 9003083049351756234778) (lf 117659959230615)) (node (lf 135801968418983) (lf 9371783754641110941742) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206611) (lf 10805788698) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 7453250294686092181516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86441664369572614550765582) (lf 7822203197156533583896) (lf 135250937036836) (lf 86441664369572614550765582)) (node (lf 8389107765) (lf 9298140897932261146678) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 17248436274) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 9002704740385986658318) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11342585993) (lf 3350935) (lf 891794094777991188) (lf 11342585993)) (node (lf 103915460059277) (lf 9371900838335818137628) (lf 13556596804) (lf 103915460059277)) (node (lf 12101460473106039078920) (lf 725164211529007112) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777825) (lf 9002677715489687502856) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 134150485868566) (lf 82209907429036952849072140)) (node (lf 168229171806259) (lf 7896107275837910876200) (lf 168229171806259) (lf 168229171806259)) (node (lf 8781650092566125297862) (lf 1157555955648282638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597390000) (lf 7305577262904345001996) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6789122479188201341064) (lf 7896107262643771342864) (lf 6567806592340562624548) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 8855401021365870575662) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 909817295487451172) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 1098955282677530636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 8855337958876459368472) (lf 97867675353126) (lf 1319071)) (node (lf 4228341791) (lf 9372026955618059157562) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 141303753916484) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 6567788565847425204238) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614415) (lf 3457353) (lf 6272586621870053474326) (lf 614415)) (node (lf 61026049777679) (lf 7600842271570151194654) (lf 1126029657402867780) (lf 61026049777679)) (node (lf 14631403723) (lf 1157507577001721868) (lf 14631403723) (lf 14631403723)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 3359103) (lf 747682205102555162) (lf 46732801155093)) (node (lf 101716973740181) (lf 9372026945722454507560) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948559) (lf 1157540562887917588) (lf 16174948559) (lf 16174948559)) (node (lf 8121131061) (lf 6567734521552385032204) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073885339) (lf 9372080975723843518480) (lf 8781451909986754379812) (lf 120409073885339)) (node (lf 67624193450011) (lf 8855364995867386429492) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 91270270189606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663316666) (lf 9076743917160580661260) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 161631833538599) (lf 9372026936926361485336) (lf 137450094542886) (lf 161631833538599)) (node (lf 17114325167) (lf 9372062992111659581512) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1157555959674814538) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 9530015758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 112711552868493) (lf 3490133) (lf 9076536757075279380502) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 7896107270340352737310) (lf 9002956974950468698186) (lf 7010555477762724118670)) (node (lf 990906280989769868) (lf 10805673996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 909801896486141960) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 9297843639466133225488) (lf 945840589646626842) (lf 1237015)) (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 119861130461395) (lf 1157560354231730198) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 8781388846397831544844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572230797) (lf 7895918115857467949080) (lf 8781541981979301953572) (lf 121506572230797)) (node (lf 105015911211163) (lf 7896134305132256542774) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 1157533967294447658) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131196) (lf 81373390077966) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 97318121824421) (lf 7895981168451274506268) (lf 115460130095146) (lf 97318121824421)) (node (lf 1548473) (lf 9298239990318203011150) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 17248993398) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 6272568606372032331796) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1351829) (lf 3227955) (lf 9002749779680795328532) (lf 1351829)) (node (lf 12483674283) (lf 7600959364060951412764) (lf 134152364916786) (lf 12483674283)) (node (lf 127008023060679) (lf 9372081016405773746266) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 8781280757807751200776) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113261375783055) (lf 3441009) (lf 1062931982679834646) (lf 113261375783055)) (node (lf 11879686313) (lf 9297942731852075089960) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 801729253887852558) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 6124958620587021942796) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 31337759301653) (lf 9297915697060171284496) (lf 6272640672762163413028) (lf 31337759301653)) (node (lf 135802505322647) (lf 7822347324439237607470) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269854716114) (lf 1157555956453589018) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 9076563773175485513740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 7379517368183718068248) (lf 9224434976534976888868) (lf 122606218076303)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 104576584816600607743361050) (lf 1157560356110778418) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881518900173848766) (lf 6272631653468280750094) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490266249) (lf 3473729) (lf 1125981278890917908) (lf 13490266249)) (node (lf 130304007577741) (lf 9371927859933582409756) (lf 1126010965704917060) (lf 130304007577741)) (node (lf 972891882211819656) (lf 765700456466169864) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990887) (lf 82472499068936) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015053) (lf 3187075) (lf 6272631660065350516762) (lf 97316511015053)) (node (lf 133603213631667) (lf 7822347321140702724136) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 1157562552718147598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 6051207673089068548108) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161560200) (lf 7822347307946563190800) (lf 7748398213060121411620) (lf 7969822190145161560200)) (node (lf 12416639157) (lf 9371927869829187059758) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 17248321572) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 108861046964236) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1351717) (lf 7896134288639582126104) (lf 11140628518) (lf 1351717)) (node (lf 8523341879) (lf 7822347338732888768584) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 13288874054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 9076545759876487626766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 3457357) (lf 9002704744784033169430) (lf 1155085)) (node (lf 131403519221931) (lf 9371729702649489375262) (lf 1126034055449444420) (lf 131403519221931)) (node (lf 59928551710733) (lf 1157515273583230988) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389533805) (lf 9076536749378697986056) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243039680132513813) (lf 3473791) (lf 765696603612069914) (lf 1243039680132513813)) (node (lf 99517816152213) (lf 7896026213243641315372) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 1157509776696098838) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 84671790792716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 981886983952629915) (lf 7379400274593406222360) (lf 909817289648930852) (lf 981886983952629915)) (node (lf 67623924883483) (lf 9372062981116543303732) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798001593970114710) (lf 1157540564095877158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 135249326424076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 127005875364007) (lf 6715326497336932417564) (lf 909820588183814186) (lf 127005875364007)) (node (lf 516145) (lf 9372081008709192351820) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 14094180434) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 1107963581578117134) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112711552966797) (lf 3490139) (lf 7748380190965030502422) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 7896134291938117009438) (lf 135253487173706) (lf 8781505959783715618958)) (node (lf 1062970472298815628) (lf 1071945231396356108) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438094895) (lf 1071931485487398920) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 6420169578360718196752) (lf 1098962979258925082) (lf 47832447049751)) (node (lf 65424633159703) (lf 9371756733043346669614) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 747686059164614682) (lf 1744981) (lf 1744981)) (node (lf 140204444672231) (lf 6272640659568023879692) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8117414157133615939724) (lf 6420223625954293252120) (lf 111061680865316) (lf 8117414157133615939724)) (node (lf 138001260109995) (lf 9371873831031705026614) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 17248370730) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 6567716508253387145230) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335497) (lf 7600842270470639566876) (lf 134151828045866) (lf 101716168335497)) (node (lf 1515697) (lf 9372081009808703979598) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 1157560360003092588) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 9076473705580984451092) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 40133852274697) (lf 3391797) (lf 765693305077186580) (lf 40133852274697)) (node (lf 59926403964941) (lf 9298059818845317169180) (lf 945864778902454340) (lf 59926403964941)) (node (lf 126457663258823) (lf 9372081032898448162936) (lf 126457663258823) (lf 126457663258823)) (node (lf 2105567) (lf 6567680476157833232392) (lf 2105567) (lf 2105567))) (node (node (lf 9346855575561) (lf 3539313) (lf 1125982378402545686) (lf 9346855575561)) (node (lf 16174686377) (lf 7896026211044618059816) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717255) (lf 891801246435426318) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 7748272099076415275020) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 84122774184073) (lf 7822230214356251344912) (lf 7453232293481722200100) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 9298086850338686091310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 747687708901818404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 97865930522636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191075032088930599054) (lf 7896026202248525037592) (lf 9076897052742051069988) (lf 8191075032088930599054)) (node (lf 12685058221) (lf 7896134307331279798330) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 1318980) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 7453223274187839537166) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 9002920916466635718676) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 9372080982320913285148) (lf 1098993765584617540) (lf 6936768500368374268044)) (node (lf 118761216090248) (lf 909815644542287880) (lf 118761216090248) (lf 118761216090248)) (node (lf 892965) (lf 9002704737087451774984) (lf 892965) (lf 892965))) (node (node (lf 114910844559503) (lf 3342715) (lf 7453223280784909303834) (lf 114910844559503)) (node (lf 133053390700723) (lf 7896161319033439420456) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965263) (lf 747686058761961492) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 7453160222693544607756) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 8855391997673941401616) (lf 9002776810074652622884) (lf 50029859676187)) (node (lf 12416622761) (lf 9372062977818008420398) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1157555957124677668) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 8707773006888699510796) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11611218085) (lf 7896161310237346398232) (lf 1107976775717650470) (lf 11611218085)) (node (lf 12819325111) (lf 8855392028460266979400) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 1157560357452955718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 93468018163726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3195219) (lf 738672806824542230) (lf 24740957921293)) (node (lf 96218744414351) (lf 7600878300367170224158) (lf 115462009143366) (lf 96218744414351)) (node (lf 130306155323595) (lf 76970377617420) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 765686708007419912) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147957909) (lf 5829855753602429288464) (lf 8781415875692177211418) (lf 12147957909)) (node (lf 134702591025301) (lf 7896134299634698403884) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855378520966094717072) (lf 88520752922646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 9224065668171392303116) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944730714125) (lf 8855139800492854706200) (lf 1071946878650187812) (lf 15944730714125)) (node (lf 103916399648923) (lf 8855274924974350483510) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 1157555957258895398) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9224434963340837355532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 126456052383911) (lf 9297870667660967264284) (lf 1098971775351947306) (lf 126456052383911)) (node (lf 1056825) (lf 8855401038958056620110) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 1157555960211685458) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 115458251046926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 3154255887) (lf 3440993) (lf 765694404588814358) (lf 3154255887)) (node (lf 3288719401) (lf 7896161313535881281566) (lf 134154512400466) (lf 3288719401)) (node (lf 52232104534087) (lf 1157560353560641548) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735783) (lf 111059801817096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1252047979033116695) (lf 9371648630159615164432) (lf 111061009776666) (lf 1252047979033116695)) (node (lf 135802102669491) (lf 7896026214343152943150) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 1157522971104264218) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 91268860657676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696870935) (lf 7895963151853741735960) (lf 9076707901557701165092) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 9298113876334496874550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 1157560355573907498) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 8707538820807587446798) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828755251310133384) (lf 9371729701549977747484) (lf 909824986230325298) (lf 828755251310133384)) (node (lf 2105521) (lf 9298239993616737894484) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 1157562559160598638) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7305604288900155785236) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1188989885655154697) (lf 3522871) (lf 93468420816916) (lf 1188989885655154697)) (node (lf 130304007577771) (lf 9298086840443081441308) (lf 1098987168514752580) (lf 130304007577771)) (node (lf 44535120453701) (lf 1157502079175065608) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 5534689829625983565832) (lf 2105565) (lf 2105565))) (node (node (lf 44531361898505) (lf 3309943) (lf 115458787917846) (lf 44531361898505)) (node (lf 1378133375436881971) (lf 7379535391378320605224) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532717199) (lf 945844441963970574) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057660081) (lf 9002650696090946486284) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280507017) (lf 9371783738148436525072) (lf 8781397866791225835556) (lf 119307280507017)) (node (lf 3825655849) (lf 8855392014166615818286) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 801730904430362660) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180837560) (lf 945832893065232396) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270367) (lf 9371783742546483036184) (lf 7453250308979743342630) (lf 270367)) (node (lf 16980091053) (lf 9298122885732774887482) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 141303082745924) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 8781388847497343172622) (lf 2105593) (lf 2105593)))) (node (node (node (lf 352269) (lf 3227975) (lf 135249863294996) (lf 352269)) (node (lf 34637770743847) (lf 7895963155152276619294) (lf 15972810820) (lf 34637770743847)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 738665110243147784) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 8781388854094412939290) (lf 7674638256168252833928)) (node (lf 64324987412517) (lf 9298122875837170237480) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 88520618704916) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9224047653772882788364) (lf 2007157) (lf 2007157))) (node (node (lf 50031738740763) (lf 9298239956233342550032) (lf 7305712384087305895972) (lf 50031738740763)) (node (lf 16711622825) (lf 9297978767246163886132) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 765703206922960934) (lf 118211661586583) (lf 118211661586583)) (node (lf 138005018534075) (lf 9224281840953506480140) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1368103) (lf 8855401009271242670104) (lf 8781596026274342125606) (lf 1368103)) (node (lf 12819292335) (lf 9298122893429356281928) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 13557309514) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 97866064740366) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10537279629) (lf 3342675) (lf 90170020102166) (lf 10537279629)) (node (lf 131403384971407) (lf 9371765731446508404766) (lf 135253218738246) (lf 131403384971407)) (node (lf 130305886871693) (lf 891801246301208588) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554573168812) (lf 801715505026449416) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 14295474325) (lf 7379382255796850196496) (lf 801725400631099418) (lf 14295474325)) (node (lf 6936804533563976614036) (lf 9371900847131911159852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 185823505580115) (lf 1157540563022135318) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 6420178589958019465240) (lf 7453376408669798318116) (lf 85837127663781805736230924)) (node (lf 138001394393243) (lf 9298059833138968330294) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 801734202965245994) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 6051198666989325418510) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 22542605918217) (lf 7822176177757792567324) (lf 108863060230186) (lf 22542605918217)) (node (lf 1564857) (lf 8855419053356566134862) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 15839010924) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 135249460641806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 3154370575) (lf 3539297) (lf 9002776802378071228438) (lf 3154370575)) (node (lf 7583703085) (lf 9298122870339612098590) (lf 137454792163436) (lf 7583703085)) (node (lf 61029271330887) (lf 725164211931660302) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507191861423) (lf 129751499767816) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782210711) (lf 7895918111459421437968) (lf 130852219371546) (lf 118209782210711)) (node (lf 105015642841255) (lf 8043618181331607306286) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 909815645750247450) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 9224119711366920847372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86440483642843358226989070) (lf 7895981166252251250712) (lf 9224317882944665042980) (lf 86440483642843358226989070)) (node (lf 9224227823600260169882) (lf 9298122883533751631926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978131) (lf 1157533967831318578) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889951) (lf 7305604285601620901902) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3959791659) (lf 7822239228152575868956) (lf 1071954575231582258) (lf 3959791659)) (node (lf 5704851525) (lf 9298140915524447191126) (lf 5704851525) (lf 5704851525)) (node (lf 17114587343) (lf 5239505895649074839560) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 6272631656766815633428) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1351817) (lf 3506479) (lf 90169885884436) (lf 1351817)) (node (lf 102266259734699) (lf 7822257242551085383708) (lf 115460666966066) (lf 102266259734699)) (node (lf 179226167279687) (lf 9372081014206750490710) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 630578719186059272) (lf 761945) (lf 761945))) (node (node (lf 113811198828687) (lf 3342703) (lf 909809593067536406) (lf 113811198828687)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 137455463252086) (lf 11879702697)) (node (lf 114912858300615) (lf 1157516373229092878) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341966) (lf 5460875833932270125068) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117659959279767) (lf 7600815242275805528080) (lf 9076897047244492931098) (lf 117659959279767)) (node (lf 135801968418967) (lf 7600959373956556062766) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 17248239642) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957162926262) (lf 7748398199865981878284) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 87421577519247) (lf 7895990173451506008088) (lf 137449960325156) (lf 87421577519247)) (node (lf 4094009373) (lf 9298239977124063477814) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 1157554858552557618) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099734106302) (lf 9076491716680959082510) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13490069641) (lf 3375425) (lf 909808493555908628) (lf 13490069641)) (node (lf 130304812884139) (lf 8855401011470265925660) (lf 1071967769371164740) (lf 130304812884139)) (node (lf 114912455614601) (lf 1157509775756574728) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 5682272789415183171592) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 135249997512726) (lf 82209907429036952849072136)) (node (lf 102816619602099) (lf 8855337967672552390696) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 1098966829294845966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7453151215494289850380) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969714099905612644488) (lf 8855337954478412857360) (lf 765702101170208804) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1157536165915082788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243499579) (lf 1107962482066489356) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 9298059816646293913624) (lf 891803990382641190) (lf 1319069)) (node (lf 8523341883) (lf 9372062984415078187066) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 141304022384708) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7748380186566983991310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352283) (lf 3490121) (lf 693636810550755350) (lf 352283)) (node (lf 91277957943850287122169870) (lf 7822203200455068467230) (lf 1099009158747635780) (lf 91277957943850287122169870)) (node (lf 14631420107) (lf 725164211797442572) (lf 14631420107) (lf 14631420107)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3383707) (lf 91269800181786) (lf 46732801187861)) (node (lf 134702591025331) (lf 9372062974519473537064) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448465) (lf 17248190484) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 693631312992616460) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 9002812838871671652388) (lf 120409073901723)) (node (lf 32439015923739) (lf 9298122882434240004148) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 1157533967026012198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135045111048782010) (lf 129751768203276) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 100617059377319) (lf 9372062965723380514840) (lf 801734196724121642) (lf 100617059377319)) (node (lf 17114325151) (lf 9372081006510169096264) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1157559258209747018) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 1062927584633323534) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11611119757) (lf 3359063) (lf 9224110709665224228886) (lf 11611119757)) (node (lf 8781505959783715651750) (lf 8855337962174994251806) (lf 129755928952906) (lf 8781505959783715651750)) (node (lf 1062963875027697804) (lf 17248124940) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574799) (lf 945830694041976840) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 9371630615761105649680) (lf 10335322138) (lf 30238650343447)) (node (lf 30239992635415) (lf 9372080991117006307372) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055269994707) (lf 1157562553255018518) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684415537923153974) (lf 9002749775282748817420) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6936696433977169445004) (lf 8855148807692109463576) (lf 9076689887159191650340) (lf 6936696433977169445004)) (node (lf 138001528610987) (lf 8855364996966898057270) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 909820594022334506) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 5682272792713718054926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101716168335525) (lf 9371720694350722990108) (lf 9002956957358282653738) (lf 101716168335525)) (node (lf 1548465) (lf 9372026966613175435342) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 17249026170) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 7453160227091591118868) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90169886736520) (lf 3277107) (lf 9076536755975767752724) (lf 90169886736520)) (node (lf 1417261) (lf 7822320292945868685340) (lf 135251876560946) (lf 1417261)) (node (lf 127008023109831) (lf 9298276037806919712880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827037) (lf 9224002615577585745928) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354318991) (lf 3457393) (lf 1071939182068793366) (lf 927837191354318991)) (node (lf 11879686289) (lf 9371729708147047514152) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 1157522970298957838) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712428351662) (lf 6272532573176966791180) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84628054252200188107210772) (lf 9371720687753653223440) (lf 6567788577942053109796) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 7896134300734210031662) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217428) (lf 1157559254988521498) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13872528070710259286072) (lf 9224137725765430362124) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014031999119) (lf 7527091320773662916632) (lf 9003083054849314373668) (lf 105014031999119)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1157562555134066738) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 6567779558648170446862) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001391241) (lf 3506497) (lf 9076689878363098628116) (lf 92919001391241)) (node (lf 130304812884133) (lf 9298239962830412316700) (lf 14093533252) (lf 130304812884133)) (node (lf 114362699792520) (lf 801729253485199368) (lf 114362699792520) (lf 114362699792520)) (node (lf 1982694) (lf 6051225685288554807304) (lf 1982694) (lf 1982694))) (node (node (lf 114908697059469) (lf 3219847) (lf 6567779565245240213530) (lf 114908697059469)) (node (lf 102266796671155) (lf 8855364989270316662824) (lf 102266796671155) (lf 102266796671155)) (node (lf 8781650092016033906830) (lf 1157509776561881108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 6124994649384040972300) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 93469494558756) (lf 1269787)) (node (lf 12416639145) (lf 9298239972726016966702) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 1062939682818326564) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140467) (lf 8781541968785162420236) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3557105701) (lf 8855364980474223640600) (lf 1062940778772856870) (lf 3557105701)) (node (lf 4228243487) (lf 8855365006862502707272) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 17248600134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 9224119712466432475150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1946296333) (lf 3359055) (lf 9076491721079005593622) (lf 1946296333)) (node (lf 97318524477583) (lf 6715425577628246376478) (lf 1126035154961088580) (lf 97318524477583)) (node (lf 44535388872717) (lf 747686058225090572) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 9224110701968642834440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537345173) (lf 3506559) (lf 7305676349792728727578) (lf 10537345173)) (node (lf 134702322573477) (lf 9371765739143089799212) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 738678859641421846) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 8707556834106585333772) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119859250954395) (lf 7600761203478323494936) (lf 945846087204765732) (lf 119859250954395)) (node (lf 94905178124558541550665754) (lf 9372080995515052818484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 11140382753) (lf 1777753) (lf 1777753)) (node (lf 68727731888189) (lf 137448349712396) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 100067236446375) (lf 7600770212876601507868) (lf 945849385739649066) (lf 100067236446375)) (node (lf 499761) (lf 7896161339924160348238) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 17248698450) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 1125977980356034574) (lf 3326231) (lf 3326231)))) (node (node (node (lf 918828892453732493) (lf 3318163) (lf 91269531746326) (lf 918828892453732493)) (node (lf 8781505959233624260750) (lf 8855364983772758523934) (lf 137452510462026) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1157555955514064908) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253550) (lf 1107960283043233800) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1252030385236410391) (lf 7379400270195359711248) (lf 1107970178647883802) (lf 1252030385236410391)) (node (lf 93696104730989123407757334) (lf 6863008546213539004462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 1157516374034399258) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775440087) (lf 6567788564747913576460) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8117414157133615890572) (lf 6641584554839210524696) (lf 8707773020082839044132) (lf 8117414157133615890572)) (node (lf 138001260109979) (lf 7896161326730020814902) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 1157554858015686698) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 7453160223793056235534) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6789194545579406164104) (lf 7822203199355556839452) (lf 135251339690026) (lf 6789194545579406164104)) (node (lf 1515681) (lf 8855401042256591503444) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 1157562559026380908) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 6051225691885624573972) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 40134926016521) (lf 3424565) (lf 7305676346494193844244) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 9371846795140289593372) (lf 13288128580) (lf 90673421238059478307602444)) (node (lf 126458200129735) (lf 141300532297761) (lf 126458200129735) (lf 126458200129735)) (node (lf 1826977) (lf 639585918440816648) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854093) (lf 3211639) (lf 108861718052886) (lf 26939175854093)) (node (lf 16174686353) (lf 8855256902879259574312) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 1157533965415399438) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188794928) (lf 78074720927756) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 101715094462613) (lf 7822239221555506102288) (lf 7748380198661611896868) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 9371873826633658515502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854716052) (lf 1157516374705487908) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905641107641) (lf 9224173754562449391628) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843104918) (lf 9297978751853001097240) (lf 9224471005331995918372) (lf 8191210140627843104918)) (node (lf 12685058205) (lf 8855364999165921312826) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139035) (lf 2105412) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 7748371179367729233934) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652559497) (lf 3342661) (lf 9076743921558627172372) (lf 900812294652559497)) (node (lf 8707709976289488486540) (lf 6420223629252828135454) (lf 1108000964973576260) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9127075848) (lf 1663051) (lf 1663051)) (node (lf 958533) (lf 6125057697579801018376) (lf 958533) (lf 958533))) (node (node (lf 6493974569610265067656) (lf 3375485) (lf 7748371185964799000602) (lf 6493974569610265067656)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1157516373631746068) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 7748308127873434304524) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738724379) (lf 9298113855443775946768) (lf 9076563786369625047076) (lf 50031738724379)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068499) (lf 1157559255659610148) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578857179) (lf 8781559983183671934988) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12148088997) (lf 8855392002071987912728) (lf 108862791794726) (lf 12148088997)) (node (lf 12819325103) (lf 9298113886230101524552) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 1157562556476244038) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 9076563774274997141518) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42333143965709) (lf 3227987) (lf 7305649325995941199894) (lf 42333143965709)) (node (lf 131403384971431) (lf 7822239229252087496734) (lf 129755660517446) (lf 131403384971431)) (node (lf 114912724082829) (lf 88520081833996) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 93467615510536) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441557) (lf 6198790635077291409424) (lf 9002776804577094483994) (lf 14295441557)) (node (lf 134702859460773) (lf 8855364991469339918380) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1157533965952270358) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 6125057699778824273932) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 51129237020685) (lf 9297861658262689251352) (lf 1098968476817063972) (lf 51129237020685)) (node (lf 138001394393267) (lf 9297996782744185028662) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401625) (lf 1157559255793827878) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 9076897039547911536652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 126456052433063) (lf 9371657643955939688476) (lf 1107978974740906026) (lf 126456052433063)) (node (lf 1056817) (lf 9150548944137946316878) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 1157559258746617938) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 9076743918260092289038) (lf 3490073) (lf 3490073)))) (node (node (node (lf 25840603766799) (lf 3473761) (lf 7453250300183650320406) (lf 25840603766799)) (node (lf 3288719377) (lf 8855392005370522796062) (lf 130857722298476) (lf 3288719377)) (node (lf 61028197556295) (lf 1157562552583929868) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 9076707886164538376200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615985504407) (lf 7379409277394614468624) (lf 115459056353306) (lf 100615985504407)) (node (lf 101717107859607) (lf 9150404811357684154414) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 88521021358106) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310323415) (lf 8707610877302113878028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52228882915351) (lf 8855193843688383250456) (lf 9224281854147646013476) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 9371900852629469298742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 1157562554597195818) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 6051225688587089690638) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 828759099802173576) (lf 6715425576528734748700) (lf 945853783786160178) (lf 828759099802173576)) (node (lf 2105505) (lf 9372026969911710318676) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 1157560360539963508) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 84672327663636) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1188989886728896521) (lf 3359035) (lf 801722102096216084) (lf 1188989886728896521)) (node (lf 103915460059301) (lf 9371873816738053865500) (lf 1107994367903711300) (lf 103915460059301)) (node (lf 40136939708425) (lf 725157614459142152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 6051198663690790535176) (lf 1810593) (lf 1810593))) (node (node (lf 26939175837705) (lf 3342711) (lf 8781596017478249103382) (lf 26939175837705)) (node (lf 1378133375436881971) (lf 7822257249148155150376) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 1157540562485264398) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731837136) (lf 9076437672385918910476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119309428007063) (lf 7527172381168909221904) (lf 9002758795676143108132) (lf 119309428007063)) (node (lf 3825655833) (lf 9150539919346505515054) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 90170758561828) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 9395798028) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 7748398214159633039398) (lf 270365)) (node (lf 16980091037) (lf 9371909862027747311674) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 130852689133636) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 9002749776382260445198) (lf 2105585) (lf 2105585)))) (node (node (node (lf 614413) (lf 3260743) (lf 9003083046053221351444) (lf 614413)) (node (lf 25841409253391) (lf 9297915704756752678942) (lf 16375513156) (lf 25841409253391)) (node (lf 119860593524939) (lf 725160913262510092) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040911047) (lf 7305649318299359805448) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3473789) (lf 9076536759274302636058) (lf 1220629)) (node (lf 64324987412501) (lf 9371909852132142661672) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 141297176838164) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 6051225687487578062860) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 9372026932528314974224) (lf 7453286336677250744356) (lf 6107389979)) (node (lf 16711622809) (lf 9371765743541136310324) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164759) (lf 1157518573862993958) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663513306) (lf 115458116829196) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 30239724216359) (lf 9298122867041077215256) (lf 129753513033766) (lf 30239724216359)) (node (lf 12819292319) (lf 9371909869724328706120) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 17248632906) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 891790796243107854) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11611021453) (lf 3375445) (lf 8707601875600417259542) (lf 11611021453)) (node (lf 105015105872015) (lf 9371783745845017919518) (lf 137452242026566) (lf 105015105872015)) (node (lf 130306155323533) (lf 909815644810723340) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957301805228) (lf 97865662087176) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 117110136348821) (lf 7600743184681767469072) (lf 97866870046746) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 9298122878036193493036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823505596499) (lf 17248206870) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511255) (lf 7453223273088327909388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86322065875085) (lf 7379409281792660979736) (lf 7748524313849688014884) (lf 86322065875085)) (node (lf 105015911276715) (lf 9371846809433940754486) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 1157522972178006058) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 6272559595874242691086) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663433) (lf 7895963154052764991516) (lf 8781541985277836836906) (lf 26940786663433)) (node (lf 1564849) (lf 9150566958536455831630) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 17248911468) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 137448483930126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5301854223) (lf 3244399) (lf 9076563778673043652630) (lf 5301854223)) (node (lf 3288670225) (lf 9371909846634584522782) (lf 134156391448686) (lf 3288670225)) (node (lf 52232104501263) (lf 1157509776159227918) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773452495) (lf 135249057988616) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 100066162573463) (lf 9297870661063897497616) (lf 134150754304026) (lf 100066162573463)) (node (lf 105015642841239) (lf 8855274920576303972398) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 1157536165243994138) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372063017957968363734) (lf 6567806579146423091212) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664234464075638292494) (lf 6715398552731947221016) (lf 129753378816036) (lf 86441664234464075638292494)) (node (lf 4094124085) (lf 9371909859828724056118) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 909824992068845618) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 7453178238191565750286) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3959808043) (lf 7896026204447548293148) (lf 1107983372787417138) (lf 3959808043)) (node (lf 1459212463857270853) (lf 9371927891819419615318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 5534653800828964536328) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 6567779561946705330196) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1220749) (lf 3162419) (lf 8707601874500905631764) (lf 1220749)) (node (lf 11678351531) (lf 9371783744745506291740) (lf 129754318340146) (lf 11678351531)) (node (lf 179226167328839) (lf 9372026973210245202010) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 7453115184498247565320) (lf 761937) (lf 761937))) (node (node (lf 95668115996815) (lf 3375473) (lf 945838390623371286) (lf 95668115996815)) (node (lf 11879702673) (lf 7379481348182792060968) (lf 9224480056511715786868) (lf 11879702673)) (node (lf 131405666967755) (lf 765700456868823054) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788341934) (lf 5682236762817187397644) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253401) (lf 7822176171160722800656) (lf 9224470999834437779482) (lf 1253401)) (node (lf 105015642742935) (lf 7822320302841473335342) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1062938033081122842) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372058511608756486326) (lf 93467883945996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 105014032031895) (lf 8855220865286147522584) (lf 8781713118765142343716) (lf 105014032031895)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 104575551798932480008470554) (lf 1157555958064201778) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445881521099733975230) (lf 9224065669270903930894) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342651529) (lf 3408193) (lf 9932668948) (lf 11342651529)) (node (lf 130303739125901) (lf 9298122869240100470812) (lf 1098989367538040900) (lf 130303739125901)) (node (lf 119310502125705) (lf 738678858701897736) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 6051207670890045292552) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 137449020801046) (lf 82209907429036952849055752)) (node (lf 133602945179827) (lf 9298059825442386935848) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781587041621250719886) (lf 1157559254183215118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 81373255860236) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576596) (lf 9150485859658302554128) (lf 7305676355290286866468) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 9298122879135705120814) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 945846092506480676) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936701104186) (lf 1125976880844406796) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319065) (lf 9371864807339775852568) (lf 909818389160558630) (lf 1319065)) (node (lf 4228309039) (lf 9372080998813587701818) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 1157536168196784198) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 91268994875406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614427) (lf 3195211) (lf 7748326147769501958166) (lf 614427)) (node (lf 97318524510375) (lf 7895990176750040891422) (lf 1108016358136594500) (lf 97318524510375)) (node (lf 1679437) (lf 1157509776025010188) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 8781388844198808289288) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1243022086335823893) (lf 3408255) (lf 9002758790178584969242) (lf 1243022086335823893)) (node (lf 103915996995749) (lf 9372080988917983051816) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 1157554856539291668) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 7305604284502109274124) (lf 8389566517) (lf 8389566517))) (node (node (lf 102265185861787) (lf 6420169582758764707864) (lf 9224173767756588924964) (lf 102265185861787)) (node (lf 67623924949035) (lf 9371927873127721943092) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076770979996205891734) (lf 909818394999078950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052310303523002) (lf 130851279847436) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 127005338443943) (lf 9372080980121890029592) (lf 97867943788586) (lf 127005338443943)) (node (lf 516157) (lf 9372026965513663807564) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 1157560357721391178) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 1071934784022282254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13758603405) (lf 3424599) (lf 747680006079299606) (lf 13758603405)) (node (lf 8781442908838841073806) (lf 9298059819944828796958) (lf 130855440597066) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1062938032141598732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 9127362568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 1062934181703090202) (lf 47830836387863)) (node (lf 65424633258023) (lf 7600869301964008489006) (lf 65424633258023) (lf 65424633258023)) (node (lf 133055538430163) (lf 738678859909857306) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684412239320891446) (lf 9076536751577721241612) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8117288054694580748428) (lf 9297870665461944008728) (lf 9224263839749136498724) (lf 8117288054694580748428)) (node (lf 138001528610971) (lf 9150512902146787754038) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 945849391041364010) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 6051207674188580175886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 92919941079177) (lf 6715398554930970476572) (lf 129753781469226) (lf 92919941079177)) (node (lf 1548449) (lf 9298276019115222040654) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 1157555961956515948) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 7748308132271480815636) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1122313) (lf 3309875) (lf 9224110708565712601108) (lf 1122313)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 137450899849266) (lf 24741897609229)) (node (lf 1035945575865450695) (lf 9372063014101892137072) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827033) (lf 5534662808028219293704) (lf 1827033) (lf 1827033))) (node (node (lf 113261375897743) (lf 3482023) (lf 1098960780235669526) (lf 113261375897743)) (node (lf 16174686381) (lf 7600878305864728363048) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967695) (lf 88520216051726) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 639588117464072204) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 7379481334988652527632) (lf 747687702660694052) (lf 84628054252200188107210760)) (node (lf 7010591510958326464662) (lf 8043708253324154880046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 1157560354500165658) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710125068344) (lf 801717704049704972) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122606218043535) (lf 7600878297068635340824) (lf 9076870031144286797860) (lf 122606218043535)) (node (lf 12685107357) (lf 7822320309438543102010) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 108862456250436) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 738668408778031118) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187435657) (lf 3522881) (lf 7748542319452104507412) (lf 110511187435657)) (node (lf 130303739076749) (lf 9372026939125384740892) (lf 1062964968028782660) (lf 130303739076749)) (node (lf 118760746303624) (lf 88519813398536) (lf 118760746303624) (lf 118760746303624)) (node (lf 958573) (lf 693629113969360904) (lf 958573) (lf 958573))) (node (node (lf 97316511015049) (lf 3244411) (lf 738675005847797786) (lf 97316511015049)) (node (lf 133053122248883) (lf 9298086847040151207976) (lf 133053122248883) (lf 133053122248883)) (node (lf 1712209) (lf 738678859507204116) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 6272568601973985820684) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612379) (lf 9371873810140984098832) (lf 8707628904894762926116) (lf 2080612379)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 1157554857613033508) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229403) (lf 7748542315054057996300) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1315079681447624741) (lf 9298086838244058185752) (lf 1071947978161815590) (lf 1315079681447624741)) (node (lf 8523341871) (lf 9371873840927309676616) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 1157555959406379078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 765690006542303246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5167521805) (lf 3457359) (lf 6125057705276382412822) (lf 5167521805)) (node (lf 131403519221927) (lf 6863008537417445982238) (lf 111063962566726) (lf 131403519221927)) (node (lf 59928551661581) (lf 765700456734605324) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 6272640657369000624136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 3539327) (lf 7748398207562563272730) (lf 99516339658901)) (node (lf 134702322573461) (lf 9371783753541599313964) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 1157516373765963798) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 8781343810401557757964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119859250970779) (lf 7822122132363240767512) (lf 11006410788) (lf 119859250970779)) (node (lf 94905178124558541550600218) (lf 7896044233139708969014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401685) (lf 17248337958) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 8781713105571002810380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1035927981531660455) (lf 7822131141761518780444) (lf 11409063978) (lf 1035927981531660455)) (node (lf 1056829) (lf 8855392031758801862734) (lf 1056829) (lf 1056829)) (node (lf 14832803997) (lf 1062964971585765458) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 108861181181966) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1171471) (lf 3375457) (lf 8781397859094644441110) (lf 1171471)) (node (lf 1450033) (lf 9298086841542593069086) (lf 9224444004624952574026) (lf 1450033)) (node (lf 61028331806791) (lf 1157559254048997388) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648379043718479918) (lf 1125974681821151240) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252047977422454807) (lf 7600761199080276983824) (lf 1125984577425801242) (lf 1252047977422454807)) (node (lf 101717107957927) (lf 7600878309163263246382) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 765700457674129434) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775440055) (lf 747674508521160716) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 8781559996377811468324) (lf 1302559)) (node (lf 138001260044443) (lf 8855392018564662329398) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368537) (lf 1157555957527330858) (lf 14564368537) (lf 14564368537)) (node (lf 69827243728991) (lf 7748308128972945932302) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 828759099802173604) (lf 7895990175650529263644) (lf 137450362978346) (lf 828759099802173604)) (node (lf 2105529) (lf 9298122900026426048596) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1157559260625666158) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 6272586620770541846548) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 40134926082057) (lf 3359031) (lf 7453250299084138692628) (lf 40134926082057)) (node (lf 97318390292645) (lf 7896134290838605381660) (lf 1062958370958917700) (lf 97318390292645)) (node (lf 126458200178887) (lf 141303216980001) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810649) (lf 7748272096877392019464) (lf 1810649) (lf 1810649))) (node (node (lf 44531361898509) (lf 3252619) (lf 8781541974282720559126) (lf 44531361898509)) (node (lf 8855234388183685070992) (lf 9297978760649094119464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491851) (lf 909815644944941070) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192107217) (lf 8707502790911056789516) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119307280507029) (lf 9297978747454954586128) (lf 91270471270436) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 765702107411333156) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 891789696731480076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 9224480012531250675748) (lf 8191210140627843104910)) (node (lf 16980091061) (lf 9371873833230728282170) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 129749620391969) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 90169483231246) (lf 2105599) (lf 2105599)))) (node (node (node (lf 122893) (lf 3162439) (lf 129752305074196) (lf 122893)) (node (lf 8707709976289488437388) (lf 6715371534432717832222) (lf 1126015363751493700) (lf 8707709976289488437388)) (node (lf 6107553867) (lf 17248092168) (lf 6107553867) (lf 6107553867)) (node (lf 958501) (lf 6272631650169745866760) (lf 958501) (lf 958501))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 90170288537626) (lf 7674638256168252850316)) (node (lf 33538661834773) (lf 9371900844932887904296) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 765700457271476244) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 82472767504396) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959676955) (lf 9371900831738748370960) (lf 9224137738959569895460) (lf 3959676955)) (node (lf 16711622837) (lf 7527091336166825705524) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 1125990077601628196) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857147) (lf 9002920912068589207564) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 12148121765) (lf 9298113859841822457880) (lf 111061815083046) (lf 12148121765)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 945866983227408458) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 9224137726864941989902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217707533) (lf 3277139) (lf 7453223278585886048278) (lf 42334217707533)) (node (lf 105015105904783) (lf 7896026205547059920926) (lf 130855172161606) (lf 105015105904783)) (node (lf 130306960629963) (lf 76974471544844) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 8781415865796572561416) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 6420151563962208682000) (lf 9076563780872066908186) (lf 117110136316053)) (node (lf 134702859460757) (lf 9371873825534146887724) (lf 134702859460757) (lf 134702859460757)) (node (lf 1522266157846528083) (lf 909815645481811990) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135041812513849524) (lf 6272631652368769122316) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736280084) (lf 9371648634557661675544) (lf 1107975676206022692) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 9371783759039157452854) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 1157560355305472038) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 9224470992137856385036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1384489) (lf 7379454319987958022172) (lf 1125993373518823466) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 9298122896727891165262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 1157560358258262098) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 129751902421006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43432789811215) (lf 3490145) (lf 7748398205363540017174) (lf 43432789811215)) (node (lf 7583703087) (lf 9298113863140357341214) (lf 134156257230956) (lf 7583703087)) (node (lf 43435743043599) (lf 725160913396727822) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 9224281838754483224584) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171548823) (lf 7526983229984559317008) (lf 9076743924857162055706) (lf 118208171548823)) (node (lf 135802102669479) (lf 9297978763947629002798) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 141297579491354) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323383) (lf 8781397853597086302220) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 52228882915343) (lf 9297915701458217795608) (lf 115459727441956) (lf 52228882915343)) (node (lf 9224227824150619963546) (lf 8043744286519220420662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150562459341049888920) (lf 97867339956274) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711701987074490430) (lf 6125012664882062114830) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 828759099802157192) (lf 7822230220953321111580) (lf 11945934898) (lf 828759099802157192)) (node (lf 9445588753034933305504) (lf 9372081013107238862932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 1157562559563251828) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 9076491719979493965844) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1188989886728962057) (lf 3391803) (lf 97866467393556) (lf 1188989886728962057)) (node (lf 95119232770189) (lf 7896161312436369653788) (lf 1126008766681628740) (lf 95119232770189)) (node (lf 48933166964745) (lf 1157506477221642248) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777873) (lf 6272559592575707807752) (lf 1777873) (lf 1777873))) (node (node (lf 44531361882121) (lf 3408249) (lf 129752439291926) (lf 44531361882121)) (node (lf 168228903354419) (lf 9371783751342576058408) (lf 168228903354419) (lf 168228903354419)) (node (lf 131405532684431) (lf 10805690382) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837104) (lf 9224011624975863758860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715094446217) (lf 7600959357463881646096) (lf 9076545771971115532324) (lf 101715094446217)) (node (lf 8120639543) (lf 9298113871936450363438) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 141298250580004) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 1062926485121695756) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 93469628776486) (lf 270361)) (node (lf 1564735) (lf 8855419042361449857082) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 141303216980036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 9076536752677232869390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221199) (lf 3293511) (lf 9076897043945958047764) (lf 221199)) (node (lf 61026049810471) (lf 9371720695450234617886) (lf 16509747268) (lf 61026049810471)) (node (lf 119860593524939) (lf 1157506477490077708) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040911015) (lf 7453223270889304653832) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 3506557) (lf 9224110711864247484442) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 9371927866530652176424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 891801246838079508) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 6125012663782550487052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 9298275985030361579536) (lf 97867541135396) (lf 102815008792731)) (node (lf 9150418326558640242840) (lf 9371846808334429126708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116066455) (lf 801732003941990438) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513274) (lf 8707809035685718540300) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 161631296618535) (lf 9371909843336049639448) (lf 134151559610406) (lf 161631296618535)) (node (lf 17114325175) (lf 9298239987019668127816) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1062960573539254346) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 909805195021025294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13758505101) (lf 3391829) (lf 8781388851895389683734) (lf 13758505101)) (node (lf 131404458746023) (lf 7600959365160463040542) (lf 9076870049835984470086) (lf 131404458746023)) (node (lf 130306960629901) (lf 945844441829752844) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554371571884) (lf 9076599799773481287688) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14295670933) (lf 7822104113566684741648) (lf 9002812833374113513498) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410953392339) (lf 1157555956185153558) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 90169349013516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 103914386186389) (lf 7600770210677578252312) (lf 108862657576996) (lf 103914386186389)) (node (lf 105015911276699) (lf 9371864823832450269238) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 93469293445162) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 7305577264003856629774) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174537) (lf 9297915703657241051164) (lf 111062083518506) (lf 31338833174537)) (node (lf 1564833) (lf 9371927887421373104206) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 17248927854) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 9224480000436622770190) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43433863667727) (lf 3260783) (lf 801723201607843862) (lf 43433863667727)) (node (lf 7583703081) (lf 9371927861033094037534) (lf 135255903092846) (lf 7583703081)) (node (lf 61028197523471) (lf 738678859104550926) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 9076861008551869251592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117658348617879) (lf 6420223621556246741008) (lf 137449289236506) (lf 117658348617879)) (node (lf 135802505322675) (lf 9150422825756193669166) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771155) (lf 945844442769276954) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363702) (lf 765688907030675468) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86441664369572614550798358) (lf 7379481339386699038744) (lf 130852890460196) (lf 86441664369572614550798358)) (node (lf 4094124061) (lf 8855419040162426601526) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1157536166854606898) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824415) (lf 84671925010446) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1342104577880981547) (lf 9297978754052024352796) (lf 1125997771565334578) (lf 1342104577880981547)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 5682227753418909384712) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 738671707312914452) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p38559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1634384aa8e031c043158704a65f1ac4158532d868e0a8a43dc7af10f54cae0d285d300d605aa994c87110bf22e442f48778f5a21dc3054825904a230e46288c2a64f10ec2d647c7915a1f1a992d17b0b0245d2991c2bf07ae204c45c8826a64315c438c531f8692471298ec4cd0d45312e1b082fb0d6a0aca624cc4b18920fda69cc28b072606c41194d379a6e34e41fb531b834e04a431083f6a63306c40fb53178d5a18b216ec1b107260b7298ac6450c594c4e1c9828b07ed048e0d38122a62315ac2638432996732cc65a83f69a7734ec69e83f696e313745b887c68253069c094419183460edc0c8530f96e21fca986c63d0c594c161c49304a61718ec316481d918a2072984c36b04154c1e31e917e8eef1e3c3bb53058f2217041eb815b104e22e43ed530387ae2234447882aa60322e444452ff90aa22be44b88aea5fb1ac43164865918a219297dc887118a213297cc7f70f9322043e452f78f3a1e643cb8beb0cce2f8a644c23f0486322297ac6250c36000423552f38b064b62978c62507ea0fcc03180b6966f1abc59b52dda5ba100a977c86d107d4bb617181048f471e8c68247a58ff613743d2885a8fe31fb43f852eb9b7a01246b547a38f461e643cb86b50e7e0dac0228d6aa5d3001411952e78f4a1fea972c7fb25c3101c49fc7a510811e8e49f81bb0f3a1e6c3cc87970c36184c3d186ad0c761cf439f8b370d0a1bf437f8579068216b4236851705c6124c97082a31afe20246d487a18f424b8e41c8406a5c3360496b8d7aa5a714ec08247a3927e1e743cc87971b061e8c342868b0c5608e439f83411a1e0b9c6f14d0fa5a6070a3d1cd8307c224fc3ce87990f2e0fa43d187430e7a0d041b8862b0d0e08e412d92cd1a1e00fc65452cd85ce4b3495952dd907e21b43fc47a388da360c49f92dd0b46124c6d68de30f3a1e643cb82e725c61e8440482a306821cfc31586870472070c3fc87a3107e4b82971c83925c3101c96fc51b1b994b7668280471b794b6e68f8406a5b3146c96bc4071b47137468fc83916e322b4429493f8f321e5c49f87430e7a1a9c35686b30d6a360c30d86210a160fa41f0837103760fbc18883411b9a347c6f08da30f361e5c95982e7101e1e8c42c862f16e2366a68fd2c11a3e3684967c6391a69347e31b86351a3d4ace17382a296e313cc26c8b710dba2dd249fc93f256527e635a862c927f1e64315893f0c3627e43cd8621259e1b4436982cf0a194b3e6f086351b2924fe49f8d82a5831e743cc92c0927f27e42bc87990f2e4acc315873f068224fc9628dcc96cb19ac3338b64a58b18ac3cd8799258a136c27586d11bc14b16315879b0f3221643d1880f05420ad43698de0927f24fc6ef52a785ce303628d8d7e97cf1b0435f8bc98542349426d4ae390da216249fc61b0c2616b46e68579127e203c3d1885909b613cc5714b3180ae31a2571c62f254d24fe14c83e907c20dc41a0861b0c2616b40dd879d0f361e643cb83f305424b0c36386c3181a304c333866516622f9c100826b010610ec32d8ae3127e2f2402b865118d2002469748579102215a960c2210cb54ace4fc862d0d4e378430d86130b5a18bc31a92a79bba1e743cc865908b633dc01c8c589beb37d46d1c6351b4535fe26e82a31a4b2164436880e96df090c0e149f98d6627e43164b399be211d46d94b378f361e5c1f783e10dfa1bfc29e830e93f31e643cb86b30e7e168c959836b13f233cc0238d7e93f31acc2d187990f2e1cfc959836b259e349495386b30b461e643cb873f25660dac96781bb1a4a4b1400483ef07c22cdc188800b0c92186c312846707d20fd40b5862f1a1a37146378cc90896054c4fc4b37966e1acc2d187990f2e1cfc959836b259e4b04692862503764b1400483f50f3a1e6c30983f307c219042518b390e02137c29e8195000a02ec044826b16de378436286c917114b560e092d38fe61e8440482a29677030c6644b398df64b442724b378d66168c3cc87970e7e4acc1b592cf1a4a192430d862503764b14004846707d20fbc1f092d300160b7c9538b3706221bec2724b378f3a1e6459b8b390c9a2cea953c2e305ce0b9495386b30f361e5c380853d0c5e33825b7cb6115e219a45b752d3a59e4acc69292c525a3188430d800b0a294b3e9598d2506824b143cd87990c420fd41f786d10da64afc26f82b5036e0014103812b04720a6c3cd879705c60b9c17287010206338a14dc29b259b070c965d29710114b261728ce2a58b4b1c31786331a6934963ce8799258a370432d82211a4a4b1c31b8dc48fdb22ac3f652c78f361e641f783e90da64afc16d52c58f3a1e64023803d1a12311c113865aa5870aec15052c19a16011c6e152bf8f361e6428286d0901b220440652b3a56635aa95ec0491b794aee3718b32a5731b8c95bc6e117d14ad63cd8799059a1b4a424c86d10914ace022804919f94ac64558832a55f02a404552ad81aa04aa955c2e303854aa629d8416a54f18bc6fa52a59bba18bc6f052a3842234ca950c8ad10714a7e6858dc30b02374a573c79b0f322b9c58886c116254a765ef866717b54a6e37e83050a854a6629d84e8a52f22b43f9529588ea101a949c79d0f2e09543435291847e070a947c79b0f321e5c38082a50da54a3618186430dfd4a2e6e9823f1a954a2625c827f0d25) (ReplayFast.packedGroup 6 0x22945ae862507ea0fcc0078013017624620bcc7970f3a2e1c4528b5d09721e6c5c58799171a05dc566864f0f1a09ec34a888d0f5621d4415888b0f521f4c44487a710061f6c9b986071bd21b0459e838701a2265c194819f255a15741f783e9042a06ac17080bd01ba04340bc8a0082ef1e5c3ce8b870c0e1e645c6817726fd1eee05e851482ef1e5c3cd8b8b01a2265c194819f114a2d742ae879d170e12e40bb8813009601ac0318a0112320a049b787bb0f7a1efc3d387a90f561f6c3e9882b10ea05e408748138c0e0e0e312861b08d505de3cb80d1132e22945ae800f00264db448c40d1a55a1e5c3cd8b8b114a2d742ae86070f322e343c683f307d22d7c9bd9381017a035c0688b3d14020e0c191870f02ee227c11b87a70356204a9c0d373255a188430d8514a6f74dcc95687970f362e2c3cc8b8d0c42186c3608b3d01ae14525afc7970f3a2e1c303879926f62e320bbc04b0f2e1e745c3879b171622945ae855d0f322e343c6936902ee193448c806316bd4dce35d87970f3a2e1c3cd8b8b114a2d742ae86070f322e34312861b1bba193c3268acd16be11ac025806300d624645008177064e0c8c54c937316794dee566864f1bb94ab63cb8b750c36189430387970f322e343ce8b87114a2d749568b5f08d63774327806915994ab632683f91b352296452800f269d05de3cc8797171a0e242e0879d170e12f414081a10f362e2c3c683f50e1e227c45087a70f521f6c3de887302b2028c305812d02ee01bc9a08a5a82f3038c3cc8797171a1e3430983f507c217041c4860b02b20f5c0bc812d032a296a452c6070f2e1e6c5c5879d170e1e645c686250c364e14327864d159a2d7c9c088a508d6012c031806b123228040d082810b820e249b787bb0f4e1f6c0ac815b26f615844cb92f525594e063cb879b171618841fa83ef06520c8c9c18997167a034c09548a5986e1e5c3cd8b8b16ea15643cc8b8d0d7e1e3438788a50f561ffc45087a90f7a1e745c393850c9a2d7c3278acd0c0e0fcc1f4938126de08dc0d58de103c21b640d88a98a6df012c031891903424dba9c2c6071bb94ac69588836a7070c9c1948a990066265a9c0c27f05022a640188918a55b18841fa83ef25594dfe5af864d1bb94dee09686070f2e1e6c5c5879d170e1e645c6878d0c4a188430d83f507d202f428a81690d762804387936902a62284327864d0f522b345af87bd08d6018c48c828126df12f405346078c921e5c3cd8b8b0f3a2e1c3cc8b8d0f1a188430d86130cb61964303936f0c0a18242a985590ac22df45ba89970a16143435d80d101ae280436983890d4a1d5c2a288b702261e9c9b6888912320a0434a536f8c0e1e643cb879b17162e34310861b26de1aec35f850b16e94dde2c28db8a6df4dbc05e86490f2e1e6c5c5879d170e1e645c6878d0c4a0fd41f99377140206742e0838926d21d5c1e88327065222dc45f8a99132e1e9c3d688890fc21a540ad84b9097a012c5ae8919006602ea9bbd36f017a1e743cc86590cb619243cb879b17162e1c3c693770e1e227c45088a70f4e1ea43d688b711161f549bd8997033e0444007936d12324df614084bd0d294dee3cc8797171a1e3406880cf16ea2cf42de937987061d5a9bbc3290646265c0678b3ca6df181c3ce87990cb2196c3cb861b07ea0fa49b79377140201ac0b653778c921e5c3cd8b8b0f3a2e1c3cc8b8d0f1a18841fa83ef0b820e243ab9369116e0f4419383290f4e2a644cb888902561a5401984b916b94dbe3cb879b17161e645c686210c361aec35f850f16e94da61c485c10e1e1d5c44f885f917222da303c79d0f32196432d86490f2e1e6c5c58b87171a1e3430d83f507d24dbc54c832704fe217c05e937726f21c3c44f88a10f4e1ea445b888b0d2a181c25e875712320e240319368a6f3217c05e87970f362e2c312862107ea0fbc2a9855d0ac22df45ae8997024e14ec21453778f321e5c3cd8b8b0d7a2e329bac0d702554db631283f507e64dd242fc78d0f321e5c5c6879b171613549b78a99064e217c9b6537580c602ea42fc6bf0ab216f438784fb10be227a9b6c7990f2e1e6c5c58b8d16ea3314282936ca6df1e743cc865b0f364dbc35486d326e706c49b84cbd8c7232f29b8cd2b0c7236529b7c7970f362e2c3cc8b8d26db1af46f0536b914622ea3ebc7af0fad4da60b68a00a6cf06c40f7536584fe1a526b6c7231a2134be6b68c69041e34ba9b1c36905594d860058236a6bf0fa41f087a306e924fe359893ea6bb1ad41b682b2a6b735b46f3823f1aa14d666da84751be54ad635592b4a6af0d1c6bf53558f3a1e643cb86850c561cfa9a9c63d082d4d460c28148a69f1894310843291571894310800108651ece45587b2a69b186c1fa83e909ce052402d80db02d924fe3cc87970e7a169c3d147fb8ff624fc202534b85ca343a9a4c57f09b54d1e3ce87990cb14d163cb85fb0c514d0e14593188e0b184c3cb8704a6830f843098196a653182c99484fca67f182c3b988c310dd204e40982be838b0a140e281f4a67b01e403b895aa6771a9c316531d8f3a4c7299cc6ad062532c62e584628d471e743514caf996232bc1fb53378876129299ac95f00ea2602999c82707ad4cc6075898e94bf138c27286b30b61290652f807900ee290252fca5f00ea2c12412c82507ad)) (q (ReplayFast.packedGroup 6 0x10cc3cb879d07ea0fbc31080bd0256270c05f8b490c4a0fcc9d380bb127a2f0495680990362014c570417d8f2e1e7431283f307ea4e9c05d893d0f3230442e0819d0c3605f2386c7970f3a18941f983f5274e02ec49e862107de04ac60f801313850f263cb879d0c4a0fcc1fa93a7017624f445b87db0f3230441c485c1033a1e6c607878d0c361afc3ab8649012e05f650a805502f711ac32540978f3a1e5c31083f507de02f4060809681331e5c3ce862507e60fd49d380bb127a1e6460883890b82067431083ef02b6306c05e8013012f04ac4e1402d8f2e1e740ce93a70f36303c312862107ea0fcc3e8802d13861584194810f001e02ec49e8095802610cc5e0402d8f2e1e7404a8b49113e1e6c60787990c420fd41f783e1005a049c9cf80d719c22fd41678559012e0c7c06883130d4a1b4204bc3f507de1884093939f19c20f843cb879b0f3a303c3c6870b0db60c4c06893730d524afa016c89f274e1e5c3cd879d181e1e3431283f507e602646008553012e24f405d8113005a2b0c1938c65198a1c340a9817c812f1e5c3cd879d181e0264600855310e21f943cc8c110b8206749d3878d18860f24193831f158603440bd80f502262a0c2f2860b0306026c04b8c1a98871e5c3ce80951692026460080d30f2e1e743c6889f0f36303c2a9862107ea0fbc1f4812b000a0b8435d870e82f70fd41f7862101ef009c09540998f2e1e7404a8b49104e1e646088389033a4e9c3cd8c0f0f1a18941fa83f301ee03e454180d1063e0ea41eb8099022602ec49e827d04f22b0c6d88ae081331e5c3ce87e5033a4e9c312862107ea0fcc1f7812b013224f405b806f198a31940a9817a81331e743cb827d004e2b0a04ac8270fca1f443cc87970f3a30441c4819d274e1e6c607878d0c4a0fd41f983232762270c9d986010aa615642ae8c0117ea2f0462180f701f22a0c06883a907ae060c03780b7127a025404c4c438c420fd41f780d5024d02563ce87970c420fbc1e5827d012a2b0c0c18033150603dc09440998f2e1e743cd8c0f276615745e08553180218043e893b113860c8c41387e50f3230441c4819d274e1e3462180f701f22a0c06883a907ae060c13e8099158600cc60d417d90e21f943cc87970f3a30442e0819d274e1e6c607878d0c4a0fd41f986e101a203d454185e50c1605f40378097016e24f29d9c7970f361e7460783230f323044360878d113e1c3a9d8c323033a158405f810c9adb04cc6b653af8f361e5c32183030d621bfa3ffc88f0ffd4e6e0cf939aa75b14e418953ab87124dba9b9c7970f361e7460786210c26338c2a29372a753228c3e953a780124e9a59dc7990f2e1e74608879b181e188430d83ef07d22cea9d3c3f307de00040fb800126f24e9a69acd3519920ae46c4482990520f5a9d3c8ab25592cee28a82e117ea2cec5a453a58fa6228c3de53a397ea03745a453a18c4a18841f983ef03ea10c495648638f5a218a9cfc7990f2e1e74608879b181e1afc3608bf501ae2d2240dc7af10354dee1208d52902f231440b53798c420fd41f78007000204aa9b7c78d0c4a186c3ed88b7142a1d5c02593198c9211aa5e1c3290e1604445dbc8a7167f21e43ea47bf9a8a358c11f8dae8f3f1884312842b0f3e1efc3cd87970ca62f0c5db8de10d82037c59f4bbd9b5a36f423a8dde955303e40944a158712056a419c6c126f11e7e3cd87970c4a188421586530f3e2f0a329c6531b291e7e3df83f307de4e143cb86210c4a10ac5db8505270e111c35d878d155236b46ca8dcd064e0ff4419879f10a213642a9851b26d2378c50a86a526dd1efe3cd87990f2e1894310861309d61efc35f80030856378436886a50d5215046d68d95186e378c6e6841d0a362ef26d8c3f307de4c624a0c79d0f32196a3dfc7bf12812d2e9ce886e9283000c4a049c58fa6228c43949418f2e1e6c4e286250c420fd41f9842b1786001c05d937b12811efe3cd87971b621b240698b4a8f571eac3df4db189d6034c3cd87990f2e189431086d91b4236c4001842b187210745e1539d918a1f8a9b5d36b10c14e6e088888d02b54e66374939790124e564568894a70f000c9c3539385d203429c8c1c10fee4b26406829e8ca74b2461b46518f3a1e643cb86530ca230429c7c79b0f321aac16786d2a71b15fc9ab538b817624f29c3c64b268e4e1c9c4c0d30f361e6406a86d8a70f0fcc1f78de9270b002c0fb4de98c4a188421987990f2e4ab46ee864d178a271c6f48ac6a7070b640038232a703005461b537f8f321e5c312862108662f149bdc013186d4dce3708c00a6df1e6c3cc86d301ba1b42328c65115c9194e3ce87970ca54b2620e8daca55b1e743cb89c315862f046f4c017186d2f1e6c592c91aad194e326865315c12e2e135820a96771b0459d4b5f8f361e64310861b0da61b64354850c96bb18941fa83f3006202ea566c36f0f45246617380d08c974d1c3cb879d178e1e645e5864b1bb922962a9870e911b1f6c45c87d090871eac446481387e60fa40db8001046d200e0fb81d28c0f223c421427b8172000405b421587e60fbc0bcc1ef02ef00140fa40d18f3a1e6c3cc87970f1a188430d8b8d170e2e2c4528b5d09721574956937301a2265c0cf832902ee2b3413d864f0d2a222c3d487d302f21eec088417982f2012c3cb80d1132e) (q (ReplayFast.packedGroup 6 0xfd49d380bb127a067431080c107921e9c3e880950221027e31086130a8a150c3208412810300b407187970f3a188430983f507e60fbc1f483e10af2027c30086030bb6177c2ec8be5150630040cc806f0102021424a893d165e150c2a482750d5e1b6c27380bf275e1c3401680e3033a1e5c3cd879d181e1e34310861b07ea0fbc0078003014a049c28a87bd13861aec3d4832911421c2a05fc79d0f2e027c2ec8c01005a038c31086130bb62f941f083f50bbe2a0c0cc84950a8613543cc8c110b82025c09684350c0601bc040893d010a2cbc13a80bf0f6221a42c5871d0a921abc2bc84e702a2053430d83e906e6081c3cf8221258e145400183a6817f00b407187990f2e1e7460883890b8206741f983ef07d20f843dc87d9014a055c00781092636270a04fc579012e05440a68579012e04b401680e3274e1e743cb87990c42186c1fa83f307de0fa40b980bf06d21134093809f138603045fa879f0a2a4ad4119865a889b15e404b8173017e0da409684350f321e5c3ce8c11071217040ce93a70c4a186c1f983e9017a055c3ec87e10f621eb443488bf0b0e1354226823515c2002c23587ba8f3f4e9c312861b0a1f11ac221444d8f321e5c3ce8c11071217043cd8c0f0f1a188430d86490eae1aec35f850b17e902fe04b812d005a038c0a893a70f3a1e5c3cc8c110c260fd41f983e907c20dcc2228443017e027c0a48199010a1254103800b000608dc1d3c6490f3d0c7e18f83a707ad027e01680e3274e1e743cb862107ea0fbc0938c3f013e270a05fc02d01c64e9c3ce87970c4a188430d83f507de0fa405e8127138602fc5a482db258211aa0bac3ef07c20c3c321831282e715e404b812d086a00b407187990f2e1e7460883890b820674310861307ea0fbc1f0871d06da162439e88690d5a1acc3d883130a8a1f640688c0102ae03a405e809d824e270a04bc435005a038c9d3879d0f321e5c30983f507de0f840ca8a83012e301c09985df188e02744e180e501a2027c05f8b4902e634443a1873d054a4ce20b9c7990f2e1e7460883e907c21c743918ba301430a941ba409f8f2e1e6c3ce8c0f065215843cc8c11071217040ce93a70f1a18941fa83f302ae1f6c3d387d110e20444305800f013e4e2a04ec7970f3a0f84309802d01c60fd40ca8a830bbe04cc3cc8c11071217040ce862107de0fa409380bd273e055c68687d90f6221a42c4871d0e462e8c9c78374812f00b407187990f2e1e7460883890b8206749d3878d0c4a188430d83f507de025c04e89c3024e02f49cf81571a1a1f849c387ad117e4c643ab409d812e1e5c3ce83e10c2600b407183f5032a2a0c3cc8c110f36303c310861b01ce039460080d1013a02845fa84df0b5e1514379873e81430ca42b083890b8206743cd87990f1a0fbc1f084eb0d7e03046868157195a1b6416787db01420c4a04ec02d0f2e1e741f0861301c60fd40ca8a8301ca039c3cd8c0f0ac2025c2bc879918220e242e0819d068202645fa86bf018234340ab8cad0db20b3c3ee8cf30f5235fc43084fa812f1e5c3ce83e10c2600b407183f5032a2a0c1f4817502622e8c0b98bf5089a270c060809d0e3a025c1bb444d805a038c1fa862107de04a4001812682e71e5c3ce802d01c60fd431083ef0132270c09387970f3a026406a89c281331e5c3ce83e10c2600b407183f5032a2a0c31080e701ca300406884df0a8a1bec04c40a18f4e1b6c44f870a813b1e643cb879d18220e242e0819d274e1e6c607878d0c4a0fd41f986bf0ab21d4c45b88bb117e1e9c3d487ad0fa221c443087e10c1613f450a844d0c9610ec5f284b5096224f45e080bb16ba00bc0078ac313860c9c08840978f2e1e741f08613005a038c1fa8195150604c45d1817502e606743cc8c110f36303c3c6862107de02742878bf50d7e15640508127012e270c00780e501822f0c59d80d10db61b64152831281431e5c3cd879d181e156401680e30f3230441c485c1033a4e9c3c6862507ea0fcc1f783e907c202f400180bb26360f2449e89c30f4e0ca43e8882710e204441eb80a10c15143e3cb879d07c2184c07183f5032a2a0c3cd87990c42186c28780d501be270c0738c0109be16bc2a2850b0d5a1b4a287c7970f3a0f8430980e307ea0654541879b0f32188430d83ef07d2049c4e180e71802137c2d785450a1e1ab41b582db0da5027601680e30f3a1e5c310861b07ea0fbc0058005024e270c0738c01012e2fd426f850c812f1e5c3cd879d181e0fd41f7802d01c6188409389c3065218941f993a7017624f43cc8c11071206743c683c9012e1e9c61f8c1f104e02741eb47bb87d20fcc119879d0f32192c33086511a5d1c3698d93a081331bcc316402d8f321e5c3ce8c11071217043cd8c0f0f1a0fbc1f4802d0f4e22dc04c870d0c9220cc3ab8b490d761afc17080df17e91c3638693a707051c3604c93a70f3a1e5c1f983e90c964d1c11b8ae10ca201646344099800a0262191c4670ca2192a15fc53d060a1c020bec6c106460afa04cc02d0f4e1f6c3cc87970f3a30442e0819d274e1e6c607862507ea0fcc05d893d07922fd404c86bb0d822d240be8a1500a62b840d8934f17824ab406b870c82fb1e743cb83c917ea188430d87ba81331e743cb802d0f4e189445b87db0f3230441c485c10f1a18843ab864902fa) (ReplayFast.packedGroup 6 0x186c1f483f502d61e643cb80810e820c8c10480bf026a04c468887ad044204cc5198a2b0e46281a098c1311456281c09d89d4826b189430d83f50e1504ce3a08323017e1e5c312861b07ea119c30193411a0a04c60988a5d02662e8205fc61b07d20fd40b5802d0f3a1e643cb864b270e110c32c8343074e193409a80be868700b43cc8797146628ac50387230c9a37b209acc0b026a2e9a13ac46304e90c8e040861b0c2616c42d786a90412082c1e4843b07d20fd40b586bb005a1e6c3cc87970f1a189431083f307de1b4495f862d09be11ac32284110c9208840f784330052154c3a98a31146628744f08957070212cc13f819f1a0a37941a183228ea71e7c3a987ad99d218e467b479f87e60fbc1f483e118b218e4624475387e60fbc1f483e102a632f465745d998ca34140a98cc48aa71e6c3cc87970f1a2e9c5d28a07173a2a7c2a9832726d10f261f983e108821254249862d0c8a09aa040c61b07d20fd40b5879b0f32189430983f3010217643a085af089a1aa41e486d3000a06dc24080bb04691d063cc87970d4e1cfa386c025017517661f483f3256a08cc355861b07ea05ac3ce87990f2e0ac416784810c9619843dd8651074e2792240c6250c36250423543c987d20fcc119802d0f321e5c386408187d200b43cc879707e60f2404092b5046612042ec870d974e2b3c32789411a5d17661f483f3256a08cc30d83f502d61e5c31285d914562b7c09887bb0e174d0430184628bb30fa41f982330f321e5c1f783e1026a28cc4f287231aea31d41078d3689030fa41f982330f321e5c6238cf11a2233a41078ae515be1c8c56743c98f321e5c35387408103186c1f483f502d61e5c31283f30bb211345d08081016e4d0448d8a5d0266311c63e805301260f249748c2481031e5c2268ba10c360fa41fa816b0bb2188430983ef07c212046888603010233f42bf8d010b16049c0ca8ccb1336297407280e701a24eb45ce448180de1e5c3cc8ba7071217045d086bb07fe00b43c6861307ea0f840998a5d032a162c3858dd90ea616042be88b51b921ec424a884d172e12cc240470b8b0a160c6dc8603892a11122c5c6a925311136226858b06920d2c6ae45d98f321e5c5198a2b140e1c8c226858b9aea0d146c645878f321e5c3a145598f5e1faa226ccf11a220d1c67943c98f321e5c5728a3f15be35b456742358f3a1e6432586610ca208d21d3cd0918d2054c6634323864e4c0c34a4131826a04c453f427587e60fa404c42358f2e0fcc1f48c69046a015e02b88f300b2243202bc05500ae279204acd4f1bc60b9c6c140818c4a186c2319386805b1e743cb861b07ea0fa49d3802d145e05b40018095274e09d40408c6e84eb4e9c3cb879d005a28bc1f4861b07ea05b40d8c79b0f32036406d86d8810302043cb879d0c4a0fcc1fa93a7017624f404a861b07d200b4517816b0c4230e40498ca70362270c0098bc108c610ac24a8445028202220d8d3a70f2e1e740168a2f02fb0fa430d83f5013b03340b6409587d24e9c30d83f50f2e1e740168a2f02da1e64608879b181e1afc36093a281031e5c3ce862507e60fd49d380bb127a02049a3861b274e0fa41fa87970f3a00b4517816d07e64d82040c64b274e1e743cc879715c219843288b30805b4e9c3cc87970f3a30443cd8c0f0c4a0fd41f983ef07d20f8401680e3012a02ec98d893d138602043258055183604240088c3f15864e1c63786c1169202740b9c6610ca231a204ec3f307d206c404cd347046d020631293a70102025e30d8462812b02049d386250c360254231864a812b06743cc87970f3a30442e08389001e02545fa8097013205649d383f307d20164570809d000a08da04ec447268d02663cc87970f3a30442e08389001e02545fa80970132270c3cd8c0f0ac20ca404e80bd0c42186c0b986bb0a2905ce3ed87a7113e1e5c3ce800f012a2fd404c89c30f36303c2b083290f1a1c3a05fccfd0896311a04ec19d02e5026604b8081005a038c3cc87970f3a30441c485c1033a4e9c3cd8c0f0f1a1894310861b07ea0fcc1f783e9024e4e7c06b80bd1692055c3ee87e10f521eb440a88bf02fa1d5c0d58649046e0c8a04bc081005a038c9d3879d0f2e1894310861b0c260fd41f783e1025a0654541813102662e8c60385b10b5a1cec04c89c3024e4e7c95f8c6f1b42371423184490c950256040802d01c61e643cb879d18220e242e0879b181e1e34310861b0c260fd41f783e10d7e156404a812d032a2a0c0998c070b6216b438e84d50ea622ec3d4886109f602f4060809c812b1e5c3cd879d181e15643cc8c110d7e020401680e3071217040ce93a70f1a1894310861b07ea0fbc13a89c3024e02f40ab87dd0fc21ea43d68861117e13f43ab84630c964e1c2278c6e810300b407187990f2e1e7460883890b821e6c607862107ea0fbc04b812d012a003c0408bf504ea270c05f812684eb15640ce8329018205ce088888d02ad02fe00180948103025c3ce87970102301c2d2812d0f3230441c485c1033a4e9c3c686250c42186c286850b017a1aec9c3815708d61f8432487ad117e1d5a04ac79d0f2e025c04a8bf507e60f841f483ef005a038c98d8081180e1694310861b269e4ab40fb800b0a1902563cb879b0f3a303c1f983e107d20fbc01680e32636270c19485610c4a)))) (q (q (ReplayFast.packedGroup 6 0x19c23d6c79b0f2e1eb24a1c52319b924f66d78cdf1b0e148c1a382e9169d246e6ef8cdd1b061db49c9490d97b2199c5e947ad8f5a243436f86dd15e524363cb879b0f5a03443708b2891cb061404748c580d2118a45bc3ef07c20c4404a80d0914f37c411f8d56914b4b940e148a1811e0514444489f85ce3602446c62b0c42184c274814f030a1522445cbfb0e422ff2444c62b07ea186c1f783e907c20ac41598317030a02240a3805b0e8121a614c8826909b18943108428906735446f582e71b091c963cc80d116a21c7c5aa47238e4a1c8c01942138c560fbc1f082b3029e061418b4211841a196c6ee8213042231940048d2a904f37746c1862f1bc218cc95a8d2a902b01a411947fb88c619623f5c79700662cac3918b028fc71e6c3cb80330d7a2cca233c79715ae189421a861b08ce1e745688ad51592199c22547e18c4a184c31f86450945112e636844b1bcd1f76335866900591f6e3ce879714e229b43338a428fab2c145d7866717591f4e3ce879707e60f8434586850c7e098a3e8c19d01820c9408847c181b60e643a947bb8f2a4d923dcc6230c2e0e540b647b1851a02da3d7c5f10f151eb657a92bb164910be17e82b3076e03f2216c42d0c3e10ba3d4c4bf266d0f360c087e3118a1ee43ec80a3079a05623d3c4c70b8a18a2349c7950d251e7e13b86908eab1b3c2e687648ea706940b6474181b205b2385c3f7058208ca228c3890ea90fe61fc84b708a119463058b4b0305056e0ce838500a6056a227c6a90a0a139a20dc60b138a0432062c569024d00ce1f483ef0c3618841fa87970f3200cc328870b0a2a113c20d8bf702da28cc0628b4d000a0b82385c0030ca1106e32880331992001420d46518f2e1e641fa80330f36304c31083ef0ca2271c09580d3169a03545fb86c51bc119463cb87990c4a0fcc1fa844f01764dfc4a1444f80020024003844e8bb31ab439f455d9bbe08fc6a745538ff60702290c2530415113e01987990f2e0fd4310861b07de0fa4170812b083614545a689c71992030c5fb441b80661e643cb879b1826188430d83ef07d20b8428a8b4d0d8a2fda205c5a50a810f26001851487072244193c8790f81027e14084bd014500ce04f87990f2e0fd4310861b07de0fa4019816d064e04ac4e38383178a30dc009805b12850e0e1fa809f07d2186c01988ab02d90c9e1f4809f0c360fd4019800102d9055666e851d1b9900ce3cb879907062d3404f83f50c4a18841f983ef006604ac21989c7178a0f2461b403380020c9c3cc87970f36304c01985610652003c519819d0d761e3438788a710f21f5408780e31142228c439809f08161aa46ca8cc507062d3431286210c260fbc1f4805718ca10a46d68155178a106c3058521042a30140f38549251a0b6a193c7990f2e1e6c60986bb00660ca42b0878d0e1e2284451888b1b2a00b431286210c362b1c13f800100ae31942148dad178a106c34a8649089e11ac5e54033801e1e643cb8a33033a027c35d879b182600b43c683f50c4a18841f789c7024e154c214802f0066015c4a18ac700960a0425e8327014e102c3e0853b10f2301445388a48aa71e5c3cc8383169a1aec3cd8c13005a1e345e284b90aba154c563827f064e1c3c45088a311161a5432488130ca24bd45e545538f2e1e6401389c688171e643cb86210c3614340b98bf68793005c56381b503ed0e0e15a809f16bd05ce6628d9509ea373209ac6a9258d027e001809f0f321e5c31286210862194c5e2409f800e015a02cc5c1142a0e0c3ab4057813e015c240938680af027c040879d0f321e5c312861b07ea0fcc1f4816d026a1204325866102e6015c05b80bb030a1e5c02b802100b206c629d80fe82e71e743cc81730c9504d630d809f07d20fd40b6813509020fd41f4861b02da1e743cc864b0cc2194463480598ca2374466387970c42186c2868d9b09ea288c02c8ada826b027c040879d0f32184c1fa83e10902192c330865118d2366c2248dc10b4a05243018198813f0fcc1f4809f026708cc0058132826313ac368409f810204b435d86250c360fd41f983e9026202f49c3800b0362000c11b80bb08c6192404f80e3271204d2191c19f065215840868bb70e1d04d609a802d0f361e643cb878d033e0f241d38c130646250a1e4c02d0f361e5c3c68a3111e60c8e194832326f90e9e2e083890eae055c1c1c8bf068721e43f04323833e1e6c3cc87971112222c3d387a90fa60434302856118264eac5184135805a1e643cb878d11ca255c4e381a1097a0a042e083890d2a4c049b7409f8c42184c09a84450b4a05ec04f854508160c7e352862c82f71894310813b8866104209ac61307ea0f8424a843b03320522099c1b716bd04c60408131044204cc325862107ea0fbc00281b3025637a2099c221070504c61f4861b07ea05b41f781330c8a18b4355813082670fcc1f783e102661aac1b4862d028e0acc10586410c7a0c5c0c2826a82670fbc1f4813185b62d7a040c6bb0f361e643cb861b07ea0fcc1f783e907c205ac040813106ee0dd495a86ab0c5a1914369938f03de0a940688133040208dc32481351a9e17640de89f2826b00b43cd87990f2e1e3456289e1158e2a340ce85c1071209dc18f875710be209a099c6250c3625046ee865102f504c635387a30c5a02fe3228d4e8103) (q (ReplayFast.packedGroup 6 0xdc42d485a70946328447289e582ea150c380455d813a27942ae4a6d96c61b7c5ea4a57945628fe6d4851f19a928ae28d852319b508ee315879b0f32188430d83f307de0fa415781cd036a08ea4f2c7970c561e6439f836d153d229e1808104900318ac1fa861307e60fbc1f0808f0116065418082af039a06d43d2c02303ed15762ae86450c7e1e5c3158799013a1cf42bc873f06821894310861307d20f841b885a9028a169c25185410f4a2b444008dad1b06373466e851b05d235fa400c0491b8d1e9631086130a821894251879b0f2e32a46518c95191a326464e84750a362f545ec86df1afd15763cb862b0f32027439e873f19421e9440087eb07e60f8413283ef07d20c441b88145011e10342ae88a18f5a378a400c7970c561e6439f873d0af21e9440088a106da1e8c0228cec91430fcc1f082650f3a189430983ef07d20c441b885a9094623943a080d116ca28ac5778b391b8d20061a083ef07c2354c6f887a3127e0db46e983111b0e0b9c6bf85170a3e2b9466f47a58f4a1fae3cb862b0f321cfc1b687bf8f46353a3d2c63d0f2e18ac3cc873d0af21cfc1a083e907c20dc42d3816c8e8329b46678bc705d235020b6cd831b5a378c04a8131981a373204ecd6b0f4a027409886450c8605b417181cb06023794108c2111bbd1c366eb851d19c5084630986210a921e5c6d68de319ba1db4291802d16521ba4334889b25de101a0b6c1310c86191454f809d0f4a4bac31582b3055e0d04108870d02da192c5728de51bbe1d042bc8dad1bc633746e6876d0a461dba3a0c3f50c360fa42228443010a052403387408edf1cac97f84dc82db0fd4310861b0c260fa42a085490b4a061407e814901a64de40b6470d8c560abc32186450f361e64310861b0c260fcc1f783e90e1a07342a481b50c9608ee0fb80030a1a1b4417042118262190c3228a9f0f4a4bac3cb86250c42184c1f983e11956328c1348ca9095632543b684450b4a32742a0851b0f5a1f745ec4131813a2a7c3d292eb07e60f8413281311942190424a88a1088904c61f983e10f4a099454f809d25d604c46508211060a1bec325855d1bca377c3ce87990f2e36b466e8dcd0a3a2ca45918b270cca1c840ff421187e60f84132862b0f361e5c31086130e020acc38685170682150c2d2844508da15740ffc79d0f3236b42038839115a200410881fe82630fcc1f087a504ca2a7c975862b07ea1894310861307de04c418b823b030a021c2058541159e03fa205c5a5269908ee3cb86250c42184c6558ca3190a32a42558c95047e1db422285a5193a150428d8b2882630fcc1f087a504ca2a7c04e92eb0c561e743cc87970c42184c15987eb08161c342a4823b02621eb46d98ce30c96375c28e8b2916462c9c33286bd8e3e4b5a325c62b0b4a13a2098c6130c421524315879b0f321e5c45387bf0fba08fc3b68ccf0066192c291840717b2300c41c843b115a13a4429928b0d7a355409884d88477184c3108549025a1e743cc878d182e36bc6a98df119be1eb429182eb047603445bc8b7b0ede1c7c5bb85a5028a374c52b84dd0302214c3f488ad10f220e43f98891080a4a240e0440b8c4a18843098ca3190a32a4255823f0f5a102c22247eb8c42184c65589e51bf21eb42a4870d830a28fc043409d953e1e9497583f50c4a188430983f307de0f8404e86450c82099418887eb12321254222844111ca022c2d285450e1924661f083ef0622328c6428ca9191a22363b689188fd7190432286210c2632ac4f28df9092a1eb422288e50b4a151204ec3e907c20dcc54f87a525d61e5c1f78ae10c8637943f581cb062602746518ca9191a2bcc3b68347160502763108613111a150404e47eba5d61e9454f83e907c20dcc5708de50c8618843098aed15fe2bec1f983e104d21fac6544affa5d61e9454f83e907c20dcc5708de515da190c310861315e62bee446854115ca2bd648d8de295e7189430984ab191a0d1c56b4aed8c8618843098ca3127a22342a08ae5830a041204ec3f50c360fa404e4ae1a5d61e9454f83e907c20dcc1f982651bca2b7e3cd87990f2e360c2ae834716062c0457f871f15f616946e68be725891fae31086130eda1eb420587ea95b706140a7488d8b4a223204ec185028e021c07f805b013924f66f886210c26152449e4ad78fba1e743cb8b950cce2e5a56ac3f50c4a186c30983f307c2125422284410116023c2d781950a761c36208805f0e19193631582b28c9700b4019879d0f321964325864d26b529fe3ce879b0f2e2be45818aff15fa2bb436f86651be11e966b5863f0c7a18ec975879d0f2e328424d868b088a08e453f8a9f0b4a22240a287a51a9d2b461fa862507e603fc0448acfa6f22b2601080ba8f4b11142bc86210c2615046f18dad1b9a146c3d281c305c60bac0828cdc958b21b442c84dc953f01146824a7f893611142bc863f0c7a18ec53f85a51bca378c6d680951b063734546c347181929fe31f863b0f3a1e5c3458239089a2972536cbc705ce0bac6684a5d9a9e0254521cd0f1b0528fe31583f50c420fbc15780fd01a600840954a318e422dea517cdc71b4e1e5c310861311ca33642a48523165128ae31286210c260fbc1f084a311ca152418b87ac940f189430984a3177a360c1a38af893cb37cc11f8d58938b377c5de899b8eda) (ReplayFast.packedGroup 6 0xabc0e688132685102631280810c7e184c322809d04a6082c1b488010946081c30d844300d211ac5a6809c8423020404e862b0c36184c10885af06d208ee10581cb0565084604086430c8a188430985410c7e1e5c31282111956325465184ab1952327454f876d0a362ff2108c081013a094c6f2823b06020b8c32186450c7e0842040c09d0c561e643cb87bf0101084e6a083410c561e6c3cc8b5c81031e84320863d0c56186c30983ef07c202041888725042620fc27284e908121044444849515ca16c2444c3e107de0c441e444098c42186c204817b000a000c570483f8c820f841f783110c7a14ec1e4caf51bc9084e32083e107de0c4431e879d0f32186c3098213092a11142d783c9107e37e46f88d571b1622243a087eb0e422e143328b6891130614444483f92321db46f242138c820f841f783110c7a186c30985ab042620fc6f88d5716ca2b940c2840d1113022456480fc907f0f2430d86130b5619041f083ef062218f46f282758eda09d21e4c641116d09d66a98d871ba6370c1738b5484270fa41f083750c36184c2d58de50c820f841f78311172a02545af40818f42190404e86250c42186c30983f307de0fa41f08213157e22242d88275010232ac24a8ad508820f2418b853b082210cc6d28005107d0f26315879d0f320fd4312861b0c260f8415982af0402196c5cc81950112017c23542758f4202fe3208de281032dfc109861b0c2602743d088890b622afc3b68ca11112190431586210c360fbc1f0849515aa110405f83170a76139420888ab02f602041e440bf8c561e743cc82b3055e0344100865b017e2e6413a48898c7a0fcc1f0836911122e2a5ccc62b07ea18841f7853b02064bd49ba84e49113190431583ef07c20da410582b311120c5c2068085168f03fc0be8146957f190431e861b0c260fcc1f085af0b560da4105826b092a2222109c2131bca1e8431584e90a762dfc32083ef07c20c5c370cde30d8f1db40688d4f04eb0bac66e42138f42084c22284951941084e6f2809d0f4218f4320821304ea378a109c3f307c20da4105821304d509d65bf809d172a37343b687970c4a186c10a8abf1a9e1b8436382a5041206dc69581db186e000413a46c78f2e00cc315879b0f321b4c5a386c71bc11b863b6862b056603441a086e10edd2e565c193771a012e0e2c1857f19f92dfe3d089198c7a377a392c91919551c8e392872316bd2d961f083ef06221d046f280d10f3a1db46c58dd71b8e15fc5af8b7f0682199c68746e18f361e5c3b686e118112d7e3cc80d10e4a1c845c14b5581a21e6c3cc857f17062e0439086dd1afd1e8604e8b550f412d7615082b50da6355415e92c3196a002c68a4b558f2e18ac3cc87bf8e7e0dbc3df4b538f3a1e6432c865b0876080404747a1813a1e845a8c869169b4b049b84b4b9a0a00e463247fb8f3a1e64312861b0c260fcc1f484a3011601743fd82368fab1e743cb87d496931e643cb8bd717b21c7c5e84b3ba5ba070a3f9c7990f2e1fcc3918b9d0e3e2e6a59ccdd30a3a337a51fca3f080d225e515883a90fb225c43e48058f3a1e5c6f88dc71bae11d42bf8804960b2c149ac8dc896574b7c6f14b059bf237646888dc90b024b6257dc0d10cca2de2568c3f307de0fa41f08d370c7236924f2c76d0e55222e69986391b3d20fe31c8d36900b4a7458747f38f321e5c4458b988f43027465088051b5a20fc4f2879b0f2e1e840c287f30e0203fc171817d1592051c04383410472290e5218d4e8fe706143ce87990df62b3c07e817d028e05241a082010af2196c3f98d8295934de41fa862507e62b223f9cdcd1bba18bc962417da6f205f23d0c83f0c761e6c3cb861b0c260fa41f083750b5e1fcc17187010a2e37946c1879d0f2e377c6828dcd0692160c5d084dd173e214c33287a08fe70fa41f08375041608e459c83e907c20dd410582390c561e6c3cc83f307de35646c687f3038527963cd87970c42184c4f2483f9b5a18ec3cd879715f62b44380853d160a145c6a78ddf1b0620fc1a08d0f05461f74580d2e110212b4631d86250c261bec0ba864b030a128c5684afb8c561e6c3cb83e907c20dd4104820b04722bec38082e309ca2c045958b399a9e2cce6c18d0f16630d246824b2b9a2200e463a4b018c42186c10f800715c12bee1f483e106ea082c11c863b0df614f457d8b01160b353c6c182e519b92c061f483e106ea353c41fc0d10a2e082c11c879d0f32070c3fc886d107e101c3328b53170a2bfe3908de495f737cc6a98d871a16337c1a4934a900b20143234af387c20fbc18887991be6354c6f88d871ba60b9c28d80d116f61c84576c71f1afd2b8609a85148fe71fcc4568809053e0ad43698df70c5e0aec6f692c11a6d22361f083ef062236bc6da8db31a8a22346bd4a3f90761db4515c89710fa19c2402c3e1194202743ce879707d2096c345820b08da0d0457083748e1b1c3451f8db28e1b28ac3864245848a1fa443c880495c30f841f78311159e353c6f18d8319ba4acc40488ad1b5a148c9714acf87ea18941f9818501fa2b3c0434a9f8af215fc2228c988fd71e743f5490d8f3a1e5c4868b0c8fd7343c5b280d08abb08e4687409d9ad602742ae8a9f0c861faa54fc3f307c21574321863b04ca19043cb862b0f32027439f873d0f361894310861307d2))) (q (ReplayFast.packedGroup 6 0x80432d86fb09ae193c6f641778c42184c2a087990f2e05dc58a8b13161e1c7c20441ff8c26186c2d786210a821e743cd8797047205dc2048b9517ba2f6c5ef86dd0cce37c20bbc90d09ae37ca0b6c0810c561e6c3cc879702ee05b431d86bd153e200439f83410c9a04c40ff85171a9e360c380883f85c6343a400c08102da18ec35e8a9f00de0f841f9826b02ee0fa41b988011bca35ac56f8a0690030fa41f081770d7a0dcc040816d0c762a7c03783f304d6184c31284ab0c3611342d78af9088a04c235ec7970f3605b435e85170e020b8c040806f07c20fcc31d826b04160d040bb8a43100205b235ec08100de0f841f9816d0c7609ac10581770c561e643cb86bd0e7a0dbc2bc935f1a8a352c57a92d68d7b020403783e107e605b431d826b0c26189425587990f2e20046d68ddf1bca373423f8b150d7a2c4a400cd4f010218ec565416d8c8e05dc0b6808100de0fcc1f0826307de0c4431086130a8220fc450464d8c561e643cb83e907c20dcc1b885a90e7905b637d816c881336d44008df884272b446ab416d8c42184c2a0817707c20fbc188864d11421a0410993550f3222dc0b68de5012a28c2109c1770c561e643cb84090e7a0dbc2bc935f1a96137442c886d101e084a327c79d0f322f4c5eb864f15a519363ce879704721a2c105846d0c9a102437dcb2b1b5919360bb862b0f321e5c39e836f0af24d7c6a28ac91aad10261a0817702db0f841f783110c42184c2a08799116e379404a816d0e3e2dea0bbc1770c76102457085170df619341a08ae703fd2bd66a2847f1aa52b9e6d6808108fe377a0ffc081153e07fc6b54ae1810205dc31d8409153e01bc1f083f304d6184c31284ab0c561e6c3cc87970e020c1456a8ae10e7e2b9c57a8dac95cf1e643cb8b1516262bfc57c4ae1810218ec309862500de12ac3cb879b0e020c1456a862b251e0a945708ae715ea01046b14af588fe2ce2570c0411ae12b563ce8797161a2c8c5948acf8cca377a204c08100de0f841f981770c7609ac30986250956186c52b820b06d216bc2228131159e2b52098c409026236ba56ac6130c3616bc5878b951bc92b3e309861b0b5e189403784ab0f3a1e5c5658d451aa6352c6ac847f17064a72565c2431bbd05de0bb8de28fa70da415944d78f321e5c30d861317b22f5c5a487210b5e0da45c941778c42184c2a0808100de0fcc1f0817704c61f4c54f8acf0f5a0b8c3098625010201bc255862b0f3a1e6c3cc8797161a2c8c5948b27164a19946a98daf1ba6070c23b87f91b8621b422288590af2135c27586bf0da237ba54fca9f047a090c6b74a9fa6f634f23e9c177010201bc31086130a821f4c2368a9f05c62b2c567c041159d2b466a2851b1a952b3e6b4851b1ac52b2e0408dad1a9e20fc4524ac9a5b2352a54fc3f307c2020403782630f5a20fe6a7823d1ad505de0bb86468a1f1d2c019440988f211fc6d341778812188430985410c56143c41f8a9f02ee08240db82b082ef0fcc1f78201054a05dc0dc4a9f810201bc31583f505660da49a08104907f143c3408a5708121884309854107de0f8418b883e94af18ac3cc879711570dac39f483f94ae4b04326879d0f32186c3098369040216bc222883f15962de45bd8b770c9e2e546f6483f8c26186c2d787970ff622ac5ca8bfc8a1f1024960808100de1e743cb86250c36184c103820b26121a2c10f8369094a16bc287481385d6336c9798cca8813184c040806f0c360fcc1f08409047209ac340883f04120dac1b485af088a2b241718813010236b46a78a9f1b792b261fa808100de4d0430986210a82041452b80811a9e33746de82eb1b5a2a7e23b88a49157184c30d85af0f361fec36f8b9517f120fe1f9808100de0f84204826b0d0208e431086130a8208049aa864d05c620fc2bc88130c561e6c3cc8d4f1b9a34ac0e187f910da216426b84eb0da218dc6f0483f90261fcc6f24813a5be36b2400c51b1bb11fee6ac82eb19c91026103820b26120da420447e19b5e146c6e94409810201bc309861b0b5e1e743cb86250c8e1a2c2528211888601a45a5413188ee370a04ecdad1bca34149798dcc810332843cb862b0f32084439e80810c8a18fc04e83f50c4a0fcc12982070262168c3f087fb0116001410f80ba826302043218de3010219143cb862b0f32084439f8341013a0dac39e857908120b8c098440b9be236bc6c38c0d1ba51026309809d04221e5c31587990e7e0dbc30d873d0b5a020432186450c421504129820707ea0fcc1f783e1039a06cc0fb80270812040c0ca41319b5a04c46c14409813a020412982070f2e18ac3cc82110e7a1cfc1f983e9010e2d4c05482368423020432186450c7e027431586250c260fbc1f483e104223284129820704160dd420488010626061447280870816128a400c6430c8a18fc3108613039a2b3c0d985490c961fea204c21107d20f8404e80811942094c10583750c861914310861307de150420487a18626061407f8ac9010d102604082111942027412982070c8a082c1f483e106ea190c31086130a8218fc0e68ae503662bd456842119942084404086430c8a18fc04e862b0f361e641fa86250c42184c1f983e907c2094c103820b06d22004251840908764d1c3d08301054a15240ca86d309ca021c96887bf80ba08da3d0c62b07de) (q (ReplayFast.packedGroup 6 0x1e5c3ce868704721a1423692931461112e3a0870d11490a7636286bf168905ee07a8de5042a1adc37d86210c26085435b85410f2e02043ce86850c261a1c12d809d06d20a643f987a9268e209a04ec0812526353c6d687a301021e5c3ce8687013a05ec11c879b053a145c38082e31666379215fc58309b50a763cb80810f3a1a14236817b013a4a4c59b87a3080e20e445688531b9a379404c8d04846b02043cd87970dfe1bf41718517114905ee040929302f6353a10ac0810c5905ee04092930f2e1e743438239013a1e8c0bccde5057e360a04ec081013a05d635b862c82db148c203409d81021e6c3cb86210c26027409ac6b125361bfa04ec0810f2e1e74342846d01ea02746f140f58f321e5c35a88aa817f229440987fa8133160c26e408187e60fbc05f80810c8a05e2040c0bf02da0204037879d0f32189430d8613042a18fc0e384ab02f6290c14e81310132079c0d980090cb6194c23187d51752112c6e140998c261894040806f042a18fc25580bf0392071c0b6817b148604c4321809908f205d436f80f50f3a1e6430d83f307de0fa409a81f7000600042318dbd0d7a08cc3a98659046a199c6f38467254635ba0bdc3e907c211e404c817b06e6184c312808100de085431f84ab017e07240e3864307ea18841f983ef2682113453f8ad71ade37cc49e80fd004e4e1409540998c261894040806f042a18fc25580bf038e05b430d83f307de0fa41038681148606cc0fb800108c6026223cc0bf010201bc31586250c260fcc1f783e908f208543228643038e072425582af036a07dc0008b51046612042208131111635ac12086df02e9085610a80be8c9b29c403a892e88f302fc1f983ef0c7e05e213dc79b0f2e09ec95b80d084f71b743718b6682f705b431587990f2e0fa41f0873f0e7a169c1b840bf817e11e404041759b8e01246b940f587ea18941f9827a817f05b4040806f0c561e643cb86250c2602fc31f86450c8612ac6f188a101ea08e40e58681148605d46f2836f0e7d05d66ef8dad0eda05ec4e240f5817e19143098625010201bc31f84ab16a2190c6f188a1053a377c3cb820704161f54340836f1bca1db45588b1502ea0734326892f00ea4e043ed80f5006905d60ba891a8d03020401f8d0482f7034444192ef02f50a76322884c817f353c040806f07c20fcc05f826b0c76378c0b6893f010201bc1f083f3017e09ac31e863b0d0208e43cd83ef16a20c446d68de51b0622dc04a829d08ee36f452182bf9662297214eca07114905ee3cd87972572101a05fc17b017e353c0bd820b02da020403786250c260afc9af829d0956290c04080431b790afe0bd820b06d20a743098625010201bc25583f5268205b43cd87970c8e377c4508d050fb605c415f8cdc853b18ec6f1417b82da24b414e817b0d8e24fc6a7417b8db60fbc1f08317062205b429d820b010201bc1fa8369268224640bd46c78c7a05b43d6853b1bbe1b1c6f2491982da1b6c315879b0f32188430d83ef07c2103427289190f59295e3698514948716942224a31812a229236fcaef0f361e5c58a86df1621281e36e8b66925b353c040829d0c7a2b2a0bdc0ff02f6104214ec6db04160204037879d0f2e189430986470d1611b42528b51053a353a325c5a30e790a7636d834102da18ac3cd879926be192c28b8dad1b0602542038899107222b4404829d056a1b4c3618de09133101c373883d1103220444c48b1910222c248cc317054a1b4c28a87e381aa03fa326c3f50c4a0fcc02e80b682db02040b6847882f700a40bd41778486353a0b6c08100de05b432283e107e618f4135820b02ee145c320862b0f361e641f7864d1a9e090c6f187ad06220a9452b86d31bca37843b687e2900316a43d14177810205dc23cc0411ad505de0bb846d010201bc0b6864507c20fcc31e826b04160d04320864d08f236f46e684450af220046c180951afd20060b6864514ae2afa326c91902d905de040806f02da19141f083f30c7a09ac10586410f2e05dc48c8d4f1bc6090c58a876d159a37920bbc08100de19141f083f30c7a09ac320879707de10346a78ddf1bc6090c3d68b2906221db452b8de482db05b432186fb010205b431f861300de1884321854107e60f840bb82690c261894040806f0c7e12ac450863f121a377a0bbc6210c2605b43218541010201bc31587990f2e0fd430d81770e7e1cf41b785ad26821bec32646bd87de0fa416d879d0f361e645f08be316861b0469a464d8c261894040806f0c7e12ac22086430f3a1e6432681cb0402196c45088008c9b0204037820715aa4bc43268a6b00ea24b20bbc16d0c861bec0b681770c42184c32185410c4a0204037863f09561af4450cddf08fe36b235ec7990f2e2e4c5ec8aff17ad0f265368bd882ef05b432186fb02ee0fa41f083750c42184c0b686430a821894040806f0c7e12ac3ce87990d7a072c100865b100204c42228145020a0f22400c79b0f2e2f645ea8b630c9e1b7c6f546bd82ee0fa41f0837506821884309816d0c861504312808100de18fc2558207047604c4220844525e2051456a864d80f201fc47d423b8f361e643cb8bd917aa2f5c4868df11b0e374c6f986df15d905de0b6862b0476295c310861302da190c2a08625010201bc31f84ab0f3a1e6430d83690b5e111409881ff02ee) (ReplayFast.packedGroup 6 0x35620bec6210c26150407a809501021e6431283ef095608ec129827503a2082c10382e3068203dc10a86a705ba360c6f186fb1b9a37841518809101e22b4436889510b21b9c14e84d881ef094c10583e907c20e941ba40f581be03d46f2409d81be020404e827b1bc9027604e80bf01be05f404a87990f2e03dc26b8de507920dbc3a185790df64b5c6e643c981be189404a8613094602fc0be809d01ee135c6f287970f32186c2d687430c42150437d81318f3a1e6448682010c9e196c6ee40f78c4a025430984a301020fd41f982530116074407b8206813b02fc06f817d012a02046f9827b012a37c407a87990f2e1f846e983c9194604c496b8579013a4a7a1e4c625012a184c251808104a609d4233820b05c64a7c1a0840a82fb189404a86130946020431083ef07c2354c6ab8d491ab211d407a831102fa150413dc6b30c5905f613d879b0f2e0f2206fc0950f2e189430983e907c21c740be80d101be08ec2ec847906ea082c12984ab1b06378c6828ca10eda0d2423f8b968bb305f4040817481bf184c06f8625012a128c05f8d4f0426176206fc095017e189430984a31a9e037c38e83e907c20dd423385d99b7a010c65040df817e05f40688625012a184c2518d4f0e3a188435b80df05660c042a4821309ae12044a18de28a1f089c10444d7826211d464c44818f321e5c5eb8b930e422f6223cc0950102189430983f307de0f8452184ab04a609d41d2820703a20c4c07d81b30899119e04083ef07c209d42048312889b07dc225c023010d084e04083f50c4a0fcc129808b0406074407bc05d004602ea06fc6b701020fd4310861b0c260fbc1f083690b62139c2748549060209d40e982af032e037c07b80fc82fb1bec0be80d10476084c31086130a820254312844b0fe6082c2bc8253095611343cb8bd908fe3282225c6210c26150438e80950c4a0fa41f0834106ea0e9425584450af2112c226c76d1bae32a423f92d688971e5c5ec847f0ede32721d2c08107de0f8412987a104e9084e068817d0c42184c2a0871d017e0254312861b094616ac10986fb0749102612988e4874b189404a861309461c741f483e116921fcc09887dd08ea0dd464c8dc704a61db451742138c36184c38e85ab0c4215041098d4908ea2d220bec0810c5a034411d817d0c42184c2a0871d012a020431283a50416082412984ab08121c34180810303a60ab40138db088131c74650847f09ad0e9604a80810c4a186c3098369055616bc22284ab04eb094c0ea417d8c42184c2a0871d012a02041fa86250c36128c2d582750e1a0c040ea81050206094c9a0836902fa053213ac61b0c261c742d5879716921fcc23a83691b8e2e543b68bfc847702fc6a741ff84a618b415581d482f712043d140bf817e02040bd862c82f31e643cb85d8817f02fc49f8de5017e020431686b701a2378c0dd876d116d034604a8dde817f18843098541012a06ec0fc879907e60fbc1f081ff017e0c440bc812d041608e4135806f15ca1d0438680d103862d3c5bd87f9074a1c841c0886d069e1f2c40f88b90fca08ec6d78db3182a33543b8818101e508ee0dd874107c20fbc18886210c261504386879d16f20344567844a82f306ec3d1820b047205e205fc23b017e36b211dc0f503fe18843098541037602541f983ef07c2082c1358275062e08ec6f24275830a2d1a11dc613037607fc105809507c20fcc13586210a822b943708dde817f06ec04a83e107e607fc07a820b04d608e4309861b0b5e18842a0823b088a11b404282751bf2102405f92ed114909d60ff80f50c26186c2d7862104231504108423b8c26186c2d786210a82025458282118df61fca0ffc6210c2615040dd80950f3a0fcc1f783e103fe0c449af836f111a2bcc108823904d62b943a0870d15f6112a108c1bb012a4d7c1b786210c2615044468af307c20fbc1888341042209d4222814504761f7423f87ad0e4a362c57287410fd508ee0dd888d0c42184c2a08af304ea0f841f7831104760414386427583760f841f783110c42184c2a080810f3a1894236870515ca1d04386844b01a2199c5bc4211837618843098541111a2bcc1f083ef0622189425182111b1a37e417387ea8423186c30985ab03762bcc1f083ef0622201413a87ad01a21f7423c823a83ff36b43ce879903fe196c43441ff8c26186c07a83690b5e020431682ab04020844456883903fe111423686fb080d07fe309861b0b5e18842a080950c4a128c58288050f5a2ef40ff42118c26186c07a85af10a60844309861b0b5e18842a080950c4a128c5828b95100a1eb40ff87dd1ba61f8426e409581024a4c04a8d4e846b4a8440440959b5a1e5c040879d0d0a11b43438239012a08d40bdc6a51bc24a9431b92c11a5502761b78742812b02049498d4f1b5a18943cb80810f3a1a14309868704b6129404e848108ce1694221844d040205340358095195600dc63a4095889a18943cb80810f3a1a14309868704b6129404e84670b4a08041f0929307de05ec18880950e451136312879701021e7434286130d0e096c252809d0902119c2d2862d0d5205ec6f2879d0f32196c0409293089a37d41f083ef06221e6c3cc850f01a21b745c0871f1711143e41982e70dc6143c6c444818f321e5c1b788010e8511e628d889e88cf05ec37d844d8102))))) (q (q (q (ReplayFast.packedGroup 6 0x196430d86210f0a1adc28586b50d62116c04b865b01021e5c1f983e90466002c0d981d107ae37946f181730eda2c821ebc3f307de0fa41f08c8907ae34ea449c7bd0d6e184c31087890102104c35a87990f3a196422d865b0c4a186c1f983e9088a16bc44588610465222e1b4820a8f7b1e743cc865b0cb2189430d88c48f1b199457e47858f3a1e6432d86590c4a186c46287990f3a196422d86a50d4e025c3c486391bca34ac3c2803b18e61db402b4785a58235aa04bc79d0f32196455f80971b86116c6cf8c6d0c7234cc960803b1add1d3603184628ac309dc3c288871122224c461817910ee1d343b84097957e1e643ce865b012e08bc4454097886a1e743cc86590c4a025a1ebc241047e3212016c79b0f2e1e3430d83e9005a2fa449789b1034212f405283290ac21ef419393a907ae04441c480bd0ea628723c4cac91b7a01243c44acb88b61102564c79d0f32196422d8c65012a00ec6b54abf81021e743cb86868d2b0a0425e88910d292a7e34184a68dfb0cc424043d18342182c37e87ab275202941e8811094ff0e3c0b54a6d8b8616c252ec08514610b2e35a82ca94630f040cb4a2f991e32443144a158d66169c2734a07811e27160448943850e02ea49fc0091e3924f621986110a8924b611a829e92370cac1894919820a243607e8569025522e642f933285970b2c15848218ed2208245bc5a7107122b617482a2915718c48d548a3832a023a450c39305060fda44fc63d082522566308c5f07ed1a4e24192fb0d25223e35386cf0e892236318862f2479220e173829e90f7132435147f38d6a0b1c3f9487991021fda43ac0fd0ad21502439c631245921c620e8e3090df0a5426886a290db147c17580f290d7146c20248698986104a412c8250ee1219e16682ae90c30014219485988ea05b2427c7450e7e0efc36343198e8e1cf41c884d6862b0c641ed83148f8b08e43e2484d85d60b9c7b546078846181c305484b8b1e166431448458e8a135c1ec84a690731acc27448338c5e4552418c3dd07d60c4a0b1c149034a058c314482f850e0992416c2eb038520ae3b587429053021c26284a2904f1f1c07948238eca0f5a40fc63122911f2e3e58406903308f40e148138c5e4472408c6330c62453a402c6b526191ff60eb81d28ff7061404347f386aa0ac23f5c1d503a206243f4c32d06251f961ad87e481870a7c06184d88fcb0d9c1fb47e18baa0e743a9424f8c7e093c3eac1e303a11f4616787a88f9b146c28f90548f9711b437487c58ed61a323e0c27710511eee13081d08f6f0e6c26b47b5800e409a3d8c30126b91ebe31e933a8f5b0b343d4c6b506da0ac23d2c23508091e8631991bc8f3f1a44421860a879b06741e6470b87261c2a02cc19d00b10e9e0ce83a68f274cf499a478b833a4c123c4c0951ad51e1e2ad87d08f0b1e543cf43238f260c8a1fcc5bb07f111463c884508f07067450a477586664c4a387c7930e1d05660ce815882af06740ab47738f1e1dca3b8c78f0ee91d463c88750814f068405340a38342028a34ac7950d2904460cf8110821b067c086410f833e043a3abc7910ead1d3e3c8874e8d231e54348476990f221aa3b3c87910891d9643c87e88ec7208c408475590461f323a0c8230f6d1c9643687ca8e4321b43e2471f90da1ed238dc88f109d1c66447884a8e2f228c433470d91462182382c8a31031182e43a860a8dfb21cc30546fb90e2182a370c86f0c150f5e41683d68dbf20ac1eb46dd8f3a02043cb868482ff066c0bf418183360602052c1a10149060e0cd8182897312e43dd406580ca1f02363c7970f5d1afe3cc87548d431e6c990469f83521ec2062c1a70189027e0d0809e8d3b1e549be4681898e32c2329c7dd25ed02ee0d480ba816b06a405a40b9835202e20b4c1a502d102de0d480b682cf06940b34165834a05920b5c1a502d506660d18198832b068c0ca464f8f3a1a82325c79d0d3d17663ce869c8257069c0954125834e0492093c1a7024d135e3cc8768895b1e6c38d44a78f2e1e2a240c79b0e3111e63cd87168327068c0c941978346065a233c7970f11102e3cb878687eb1e5c3c243c98f2e1e0a1d2c7990ecd0b763cc8764853b1e643b1426d87324caa133c8a30ff908ee1eb860b10f620ba0bec63324c905e61eb8831105d05560c28088826b18f424f84168263146c09a40f5895a184425340df84ce0f7413640d18d5218b204ac0951b590276129808e812b020404e8095017f1abc3164095813a02fc040879b0f321e5c310861301be025435681790e7a1bfc37e83410af20b8c28b8543061a35046bf8d4a812b0254312861301ea12ac06881310a2e37946e68ca108fe4b5c2bc857f088a36f2098c0d10476184c312809501ea12ac04e879b0f2e1c041868de502aa328423f8131090104d62bf92d681eb027406f808107d20f8407a823b04a609d410582e3061a0d041ba80f708da360c0aa8b01054503de2228145011d03d604a80810c4a184c1f983ef094608ec12981d1040e022c0d987a481bf02043cd87970c42184c09a409d8f321e5c04e80f501be1acc32540df81be379207ac09d01be02540be84450af203d46f285a901ee378c6e68ca1042711fc96c40f79a1600fc65140f5813a05f422286210c26150407a80df017e020407b823b04261cec31640f781ee) (ReplayFast.packedGroup 6 0x14dc5d74ad78d6e0ef456b8197175f17cc2744ba98ad6158c20a44a98c1a18642544ba7845a08a41bd46f9877e17dc37c84a68d7f0e5c35f4ba5892a1102434cb1b10d2193a5d1d31d10d21a8a5d0c6451112105c2b28432973f0a244498b1b11111eee31f87ba973b190c98b4b9b893611025ccc30703a92e5e28e84d8972b075c00e4b938bde12aa5c5c21f04112e26219841497070f142ff81969703171c1d24b7f898a02ea5bdc1e5066a06e25bcc3a50dad2dde104820b043a085c5b3c25106f52d962618893040e085c11086a296c7088432e4b4b8ba22d2a5afc287010602da5aec21f044211aa5aac60d08d52d4e2f8873908152d461e183b904152b3e1dd8ace969f0f0c54f4b4d8e861d1c35384d696971dc41d2839104112d261df840a968f1a1434682890d452d1622084450826105c579c5ed15e52d0e26580ba9673088432f4b378bf228c2599c36f02992cc61048207076a0a141bd4b2b8ba61d4a592c5cf0ea52c8e2b18548963b110432d84530c9d2c6e266864e963318fc13081d49623480420e91f6961f087410444698afe1372232c4690c321192586c56709592c162fd8466953f17ec54f4b03867203f2580c1eb03992bfe32281d495c3094c31f8ae10a412bf62d1883895f7082c1c6820695f309541034af58c7e1a32579c5650c992bbe1128aed86b20822575c5c508c52ba6113850f00da0e3c0a1800702d12b9e322820b15c3074410383b3065a2b5256fc20b15aa081a56bc3bd01f617e40cc4ad585160e341bd4ad38b0a1caa568c1cd159f0ecc1054acd834606941b48146959306a40d18abf84a6021a379c6410de5287628e92d692831adc272492f8cb619741cb88c58ba20b72450c8930986193c25180f5052a17f40434893898619ec144864e9113191420948618cbe212e32d88018992193a3f2c0f3080e1f7e3aa88408fbb158c3edc5f507ed1efe31c90048f7b1ad415847a7876e17cc0a281948f470a343df479d8d6a0aba3cdc0bb0f330a1c10347978ace12023c6c53d0d5e13923c4c33b09591e162fb83bf0df2102a3bac20b040e0e3414682368ee30e6c32b83a48ed315d419e812a8e770a5405d47238aea15a4380470b8aea049a379c53f082d1b762d184428d931ab498546c184aa05ea35ec207076a082234ec5c50b96139a016c02d1141058e01681628d2b00b44254653805a1f92326c02d0f4d18a6016870a8c4b00b43ba43f7805a18a21bdc02d07ed0de61bc83d906f5176632785d90512188610d82068c3700b410381d103aa086c19683f68c2715e42eec46d088916e62f583b1267d161e1d88770847717ac1d8823a8a172744072895087e7272c073894887df0dbc10443e98f561f7a016c02d1bba18c46ca43e1870208ea1ebc53f06210e0e06a8102855705bc11c808e85531db43b742778b4a110a10ac2e7114900b65a68d6b005a4af2108c46d114904ce1b7850e812b1adc159402d9b2a18d40164081804a022202bc495159500b613b8de10f3a1e641f983e91282196422d802d012a04ca016c02d0dba1e643ce865908b6085435286a90e3a0204310861300ae104c20b854507060844155876d05510e0e312861b0c260fcc22285af030a05dc04442a98dba0aa2155c2150d4a0aaa016c7990f3a196422d82150d4a00b404a8493092a015c10882a90eda0aae01b8ca8855300dc651421198da1db4639402d805a0fcc1f082110926125413442118f321e7432c843b0e3a0fa41f082150d560dcc35286a90c42184c10842779bc23794040933a82f7089c103402d805a08520bbc025017505ce42f86fa813f1a741c1809e812f051c02d8086805b00b46ca403386de082a016c7850f3a1e6432d86590f1219243cb86210c360fa41f087bd086a116c019802d02e64b040bb871d0d66142c04b843b092a1d0c9788371025a002c3a9817b16422c6c4f68b19122216e434a85dd0ed216220bdc17b1baa13d4664417b89e613e4661409782ee1acc0b992c1005a00cc3de8785012e05ec39d844482f7186c310850b0552161c2d4827702f62be213bc27709e635a46c083451a010aa63ce879716422c6c3328b0a84ef35c46c483451a1905de0b987990f3a196c0d9817682f71e743cb878d160505de01983e907c205cc96083730f321e7432c87bd0f0a1e2455f80810c4a18840e8817b0d722184040817682f702040e8817b082a104c379853f0876353c6f28d8319ba0b94391417b8c4a18844304177882a14ec44441738f0a05ca016c7bd0f321e7432c845b005a196c1f983e902ee06cc11941778f0a1e643ce865b044205ce31a92ce805b025c3de87990f1202043cb81d1005a353c40087a302f61d0c1eb849501ed00b604081d10f1200cc3cc879d0cb21ef422d8785012e196c1f983e907c205cc119820b06ea00b424a83ef0c723452016c3e907e608cc10587dd01021e5c31286210826194c22280f708660514978800f0fb60eb401480030d7a199c13b864d005905ce04b879d0f32196c32c878925820f5c24a808b000a4db2019c7bd0f0a025c3c480810d621ad435b8893092a05cc10582ab05520754019817719410fbe1218639190100ce30d86210a161e6c3cc80331bc20fbc2798b1d163e1b0457443ef9bae1db46ec40338f2e00cc5758b210d9237820b9c7890f7a224c24a87990f3a)) (q (ReplayFast.packedGroup 6 0x310428e8c031afe23ec6268c0f00e6095452343e78346069c1f34071983606940d18147068230345668a09034e01c41f3c3e705c6040428b92d687cf306c0d281a3028e0d046068acd1412069c6098d7e80e300dc1ff84d50c4618542a18c790a3a24746bf404d980210ec0d884d50c4618540d181a50c4e0fc40d38579009a01c444a8c09183630343228493159a28241f38005001628d442884db10b61d8c0a3834117920a8c15e82e315fe03f4100864f086618b432e84150ffa151401b86a519491ff662a863118cd0fb611c899a87cf06c40268071112a303460d8acd1412302432283ed034606941f881a70af20f9c51a81470682000c3fe80e109d6136c42d876305460b8c40147fd983606940d18147068230345668a090c46189c15a82a1101e2b8c26e851717110f9e038804d112a0f9c0d88c0d18362b345048c090c8a13542bc82b90ffa21465fc803717d11ff626d8bc910a2216c1a087ed0ec6082414f820d05c61ff40d743e787da0f9c1f883df189200dc63f48958352068c5fe8abf182d01c6004807117fa25b21ebc51f055101c6311861d001218543138071181628ba038cc01034a001c004804d0362068c2bc803f008201c42498d8f1a4232fc67c8d6109ea051c56683411af20ae45e440718c4e185460084ab007e10ec0d281a90002002403681a307e20f7c038826904022f840a3889480e319141f683f103ee0742026cc01087606c41f683e707e20f7c2bc8dab174a124c135804d190600dc01f8041189a33ac69d8acd0012082c6a180071a7e344c1a08cb300a30ae427a8bc8809b300421d8ba507e20f7c249826b03620fb40d481a3034a069c2bc807118363034566820b14120d041eb830f17a630ec63c82e51afe25241f980e700a2013447b4949834a069c4c6805112912f4e01b8c1f18d528d661e803718ed01c61f883df04d6135431183ed0c3a0024003800103da14346118be50352069c0388c7f1a3a309c12184f51512260c008891080e306a40388a35120e24440ed8243183928d626a81a917f213d41218c2f03b623fa038c4d503462f4c5fc84f5048601c461781db14692f4e0d18bd303b628e4544863917a92f4e0d18c1d17a601c45224c239b3a18e469843d787da068c1ef81a701fa0f5c07f4c1f8346069c01b82431a1e4b3417182e518e2310429f81009837306c01b803f1889306e61d803918f525b64b68d8e982f358401d8c5a9803300464f803718c62b2c6c986311bb530366068c4f008230ea027c04f17b5305628f8d7e9827145c07f4c0f8352068c0d3807101d623ea606c03b006e321a605c63918fd24760d481a3034a069c48e4c0998b600dc6494c038a3a0b946bf4a0998a200dc645491d8a16013447d44618442081a0d8c1b108c2372c2d28d02809f06a40d2804f123a0134504446188c200e46314c018352068c0444bfd8352068c5efc495011111860d8846117c200245ef86390c6234b25efcd1d0c6636624b6c6391a411186230803b17b5225667a86311a0d211e67c841d184511860d88d670b4a33bc01c8847189d06c60d88461192e00dc6048c5c88c306c401e80431876002463f86230c2a189c30e8639145d06c60d481a317fa06c412d8086836318540d481a30c4e06c42518088836311845fe83ed0352068c0d283e707e20f7c0438ac9047225b401e804717be313444a8c45036231040a38acd068230025efc1a903460694004806d0402051c5ef446188c22ff66018bfb97fa2fea601cc03181300246c886391a45300e02488478012357c31c8d1688c306a40d1808908da021c11c84470c2a189c2bc8ac904b6128c4b680471806211c0d88460980f0ae415048478012185430e8cff0b56349c1b7850f0c66373a230c1a90012068c564808908da111c2bc8439108e4a5c2308d130c72350a230c1a90346021c11c81c3037e002430a86270c3a0004230850f18120b946038acd06d616c2604cc2103b63332603cc2d03b6346a601c047007a0fb41f383f107be313444a8c450362310421c8acd108e314494b82e5038525b611c81a3034a36dc6a381b119ae25b462e803919f6051c5668341269635f24b6c1b1000200246918cd71a8e18541f683e70c3a0fc40d38c3303da300c0ed85b1000e2b3466082db1afa042415c896c8363068c0d381b09807335c0048d231a8e0fb41f883df034e30cc0f681db18060dac1878d7d000e0b94660810912dd300e0048d230a1e18cc6df4c01a69631425fec049007631725fdcc4f007a35923eccd61083a30aa0abc15702fe4e743ec4bf98c461854313861d145e13d464d4be987da0f9c1f883df112a13d462a4bdf97be33d25f3c5eb076206025f2ccbb07ce0fb41f883df0c7232ba5f0c1a90c3a116c5744bdb97b6318a0acc15907d2028a5edc00917b52f7e31c8ce697b72f6c6c94bdd8c7233325edc6391a512f5631186150352068c313861d047201d40438a2e97a706a40d1823900e6021c60e4bd18d560aba5e5c2a505b5013e0d481a5009e01444764bc7865e074a5afc4c516bd04860f5812100692f16199832b03a52f0e1bd835306252f060c28adb177b051c5dbc5c90ea505c67ad81711fd923ee47d80e511c12ebe157838b0565152e9d280a48a8f152c307854695af15942a041c5865a07120c8c6b715ae0acc0c883b7032e) (q (ReplayFast.packedGroup 6 0xc466dccdb011500c624f82610f76022c01884129a23081c2aec3410ab93436571889a9933111464c8442988f2ff46234d0b892a2ff45a24d0985ca2dba579c44515e61102683c7f9101e33840e14d05847e343a60ccc19038534063d3808e95e710ec4448af3188133fe1748bf8988f2e9424a8889188e310267ec4f709b533ee1db819499f3209c1514cf784b605ea67ac03b008a3b0a679c5fd032933c66568d1f172d05960b2838f07330e641044cef92da096c24d80f699db13d4279903899d713d42798ea88faf1f5c4604ce9901e0a82673c52305d21f92672c5a90889338e27f84e099c330641514cdfa3ae43bc1a291fe99bb075419681d099b70a446664827904e202266cd2db09b1335e17b81d499ab210442d86128aa70b9c2a94cd38a3a368c6564cd18a3a4d5a667c253185933360e881d5065a07da665c41d080533264298d7f0f8e04dc0794cc785d24e62662c30d03a5330e15e80c899831d8c4594cbf86d6082265ec60d0c32128a65dc30304e932de71780451ca532d67fa8045203532ce28e92db172d32c611c92aa995f0f040ca4cad8a3a1012655c2ef03a932a612a81d4994f158c2864ca584320822651c45f07ed32862f78a6c993f14ec20a4c9d88aa0fdc24284409937111422085ed0b8a16ba64cc49108a91b0622d86c11595325e2b1851498db11042f785ae8d8317bc3608c6d192b18642554c9387260e2c104423b833608ea648c30526b9323e69284d8991b0eec0164c8b8c3e1522641c143190531361d9837a88ab11546264c89892214cc09d4c87883a1012642c1d50fd207420b1cc7d02c5320e1c7816899031ccc1c882dc8fb7111444a87da96070bd458181d298ff1834307851498fb186430f851498f71de439e4c799efa3e0423a8f7a98ef3dac7b483451ec931d6197812698e7139463984e88d2f0f040cc448b89161a5c57f40b9850e02e2639c5c30a2922a62ac88a898e3095457d4231846208ac1bd4c6f883a3862636c5ef0d822ba426284aa98d70d042874949892611144a4844098d30c041574c6786060aba632cf9d09e63e52631c28304d531862e185cb0885317e24384550881317629584e48c27101c30984dc98b70dac61e46dd8b461b740d4844498b30da415845138a7e1052288c5130c2e144262ac36f0e8d30661a08c1895db088c5764c518a3a313e1a485831afd313622c83f685770aec624c3490b062f22623caf3088931162368aca98870864125820684771e3c11d479f83421e7a5e1c3b3178516e60cd85b89877172c61d48038d6e200a57fc63d0d1101661c4805895a30944568479b931a1e6a573cae715fd0e9e3c883a6981312f460441f38d6e13a20f8c1f307d607c2570cae116312bd612a8af488a3170422847838b821e0a60fc3b9183d03ee1de80fa8d9b0e6436644ad8ada12b2620c645082d19fe1e2867e987f191420a473b89a21cea385c33d0e152d4e1dc8b528ee317443b84c3d8d6e0ac2032c5cf00c9219e3558866838b08840dc8005040e07141574b6783a607540f281e316cd30ee286861f08d530e61cd8c378b9a0e9261ac2d5037116d61a8861c8b6716d430685b29867148c2024c2f90fa1fd2616c643061a0752615c6b1060a0aba614c6ab0da9309e2e382dc984b0e4439882dc98470a4c3ee4bcb87d60f945e54c21837a043c17688170f9d307e39c85f108cd1d5e2e08756983b190421442058442081260dc6430c592a7e3a287430d5a2a7a60cc2390415305e1108208982718ec18f4c0f8d5e14e42744c0d89361112605c6b126153026140869097f71f74316479f850212f43cf4bf98eda1ba25f4c45b08850fa61f480a697cb347c26c42158a3608522c3c5eb0b0d2f8635882b297bb0cac18b4bd597520fda5e9c283046d05c60b88fe097132e2480584f522a92e2627984f71ffd2b361a982b0948f23ec5c44a35986a076c6a64a2f84a60742504c5c902d503ee07d85f903291b360358b2a895b0cdc36684ac931b0a3405d496d84b6082a4a4d35315e6227a48ec30d163123ee20a84c1082d23de1cd82830465225622184bf088921462298276908f1a9c3ac874490070b741c887fd858e0ac23eec6750986193a3ecc369041119fe2ff840a8c4f0b3435586d68c3b095c124837a87cf1b4419b86d683630ac419582b28277183c308813a835312fc359869d0d6620e43ee84e6834f13d426d40738a0214ac271407189b64bfc39440518d4e1d643a2873f0c5a0f0c33f86c6809f0f641b28b51169901362bc861d034a068c30a81b109aa01342d685ab00a2013c5fd4051834606940278009000e051c1a0836d00e201246be8d231b22014466040719abe345c6ad8051196d013e1b78146809b15e40d88c01009a013c038846d0346069c96b85170a3a03fc5ee4071809a300423681b10346069c2bc92d70a2e14743ec404f809a300421d846d036215e4004807100120ffc31181a90346069431381a7000a10ac0278073007200ec1f38d5f19ea2afc56681471a8635dc1a092d71806145c3ecc0ff19a50f9e1ff81a9034606940d3841d108e1f645668147157e30b41a08c2925ae300c28b80ff184101ce62a841d183101c63138615180201341ff84ab08da06c42bc8c0d18362b3450483ff09aa188c30a81a9034606940d38147068201c461d83e70a86) (ReplayFast.packedGroup 6 0x3c09b8f970486342401b8d0f0ff21fd43fb83410e3e1c94571887d101a082c6e7829f050609ac1be839f07b62b3c1e081ed1bee053c2bc84dd034e136c1fd8ea903ba28dc073801e83bb077c0ee93229d531e543c7866c9bef42e42ae8ebc99330f041354827904e167c64c4d699f220b943189161006e157476d48279932164c64e413d801640c209bcd69001204dc02280391e0d04de09b8827027a37dc6fcc03f00723a526fbc77700723d2a6b4c0451ace04f409b88271bee00fc6b44df78eee37be31c9182827b37bc09b813d001200e47794def826e04f46b24dbb84aa18fc0e847e984ea28bc290877707661fa2632c23d26952e8e5b286868577092c1bd4137857604dc6324aff8c6a3f62018c64515fe1eec0188293174504de02381369b571a9c98a41379bde36ac09b4d2b959234aa6d5cdbb007e34ac7e84137808e46dc6d5813724d537d630785ac9be70e341b84def808a477a6d5c641262e46dc93682e50b060d2401c82a31e62203c0038ae3034e40c2664c7590e79319615d8047249d0aee15d8c65199200fc62386450c6a3f6c7ec851f05d2313c99d8fdc9993319415d86390c6218d492a925b1b56457c92c851f05d2313c01f925d1f9e33243ac8ae104423652632c2bb18ca00fc62386430c6a0c7c7ec4d8d804a2f7a632c63918ca33260228039224e00247804c65857600fc7e787778c86094c5648cd71be50aee15d8c6519921ddc31c80450072442c0048eea99f3001472847778c7233e401f80390eee3e2267cc495088a15e48e0851f05d230546278341041618c431a91bd237e01448e14c658576011409b925b23da04dc31c8df505ca2e94688803900d23d2a15dc2bb1992190498b8c65007e3e9a632c641025a13546f746f19f16342489842bb9992190498b863919920aec022803f025a13548968fb30c8212546f684130a5a001437842bb8c82342c17293170c5a1a94688803f00720aec10f8e94857713547d08c650575332631c80391baa457a378c6f1086504f628e82e5199204f409c8cf8826f147c6c6880f115a04dc09e8b709beb00e401f8f9f00123a7209bc13710d937ce51782531ba62b7a15dc349057e00fc42d876305460b947c482bb1f5137c611082090cba196c22b8c249bdf125464d8ded892a105a6f5c7590cbd206617388189bd318e482d4de78cb219cc39e4de58442378e3ac865a90431a9c4104de18af2069a6efc63922bd377626c8ddb9a3e10126c0c6a71b0137663188db1044243e26ebc22107dd209e28e82e9199204f409c88271159332628e8cc909b91c2636b86d1056a1c2414f93970dcd37560048f2a9ba70c2412e81d49ba3476401e8f009b9f066c0cf80ec9b9b1e3c3c887269b9715fc23a8a1c9b934bbc5718cad07f62e5a6e3c6432509371628d82a89b8744d46e0c0091e1536fe6de850f17d2171c6124dbd844e208a6dcc63524b136de318925498371a9460d4729915e1ca2360c6c117d130561748c149b6b146c04c4b4f969e00ca6d9c7590cb1122e28f848a9b6318e485b4daf8c7244fa6d6c22506ae08226d4c6350c7245126d3c63123cd369631890f89b4721e45fc4da18bee0f22245c2eb1a1900c624f813504c200c42098565091610ca6cfc6ab0c5936763158759108e1cfc43083dd0d8d366e75b800920b5366631a90a29a2334441044d95840e09244304cc199821caa6c9c3910cb520863ac882097cf18d4939482388b6197a15bc2270a1e2fa422d87330cbd042e172851f09b2214c42d87c7252e4e543b1886d01e220b40e086e9110622b40cd83a3021601ec139878f17ce0adc4114d91868e4b326c6c51f1b19363e1e284a69b1b1c94571886d02721372410c6d70da631844104d8b844e116c32e4d898ec21b626c3c6352325361631a91329a631d6469888469b07109c2084d818eb21b5a6bec2e716dd20d60e181fd0545106642d8835034e13642bc851708861054223841907f934362bf8bf91a1a13726bdc10901e135e631892789aef18c493246cb8d96196a6bac6391ae135ce31a91ea9ae318d48c04d6f9fae00dc7a24d6d84422be26b5c63922d535a631c8f969acf18e48964d658c72445a6b1c03b1d21358631a92689abf18c48de4d5d8c6218e48be4d5b8c6249c26acc63922ed355e31a863124ed355631a90fc9aa712142488d4507ed354631a90389a0b0b941a38d049a9f18c484f4d4d89f2498a15dc4f30575352e31a90d49a9318d483d4d478c6a431a6a2c4570b26110a6a1c7490cb520862b6850c8b131bf436a434f8b1220841a747298e921ca26a0c16b01c1323e4408bf88eef002474546f18c32184426385af087d188e01e8ebe8c2b147c64788ac8ab3447c352911c87e3095457343df8eee060c2ac88ce84c7124c4a484170c5a0f7c1f886150c462ff413185450de21a3269fc341041534f636a8c3998721b4a69dc37b0c3a0d8c1014d37898e2e8269ac2eb038134ce5e2802c9a631cf4697c3b9094d34b62e8846a95ff127c1308afe9a57094c5734d298dae1b44693c3370f2d34961a28349226d2c161e186831609348e1a082a29947087c6888b8a8abb05ec2ae850e88bb11746514d2187ee1a5428184e09a3b324c5e282da9a37127424683f69a2f16a45f44c558b52110a5a7cb4f0b52315268ac0391d21344e24f82610f76)))) (q (q (ReplayFast.packedGroup 6 0x2d12573c04d15cd186e026861a805b01340164695809a1a52329c04d0ca51936026864c8c53013431452cf809a4d12312c04d0c490fde02683f686f701341bd486d905a4c3c26c42ab90da0aac4164be1860a2f82963c06313191e660c58a068d3f02dc34f8798a58b06145728d0381fe2a1e197812a834b0eec04641a38a1627f2026c1a3034a01345438d02a587001c23152c18d6e141416786d696fb1db45be52bf88da290a95ec1b705b52f6e1b58094950f00e45ed496b83ea06e247fca8711fe004c4b54a8b95162abc03f8a3ca5771d6436952b983b606fa026c04d02912d6695c8b5901ce294295cc0e901ca298a95bc63f0c59293632281b303a5084611c821093eb0c342a0412f949a04bc4fa4c7b8d5a31ea95ac01711bd4ab632092fca5571ac415752a587720dda092c56f0249233e0f282c1119d15162fa8544a54718ac0e482aea53f4a340ea83c106f54a761668c289adf1adc1db8d6ea53749cc09347df8fbe1012949c5f103e54a3e0f98f6b0ac617d42a4429d853a135c2c785cd1ed52c3635b928f159212b41668b0d12814a3e24087970ada1392946c1d3050a0752945c29d170241ec1d25289866a35a2939c5690ade139206bc56f01ad233e46781d298cf1ac46335265852202ea92ccc130c9d49561a58347215947662b185cd07ed46ee1dd83b507b60f6417082db0d560aca0c9c3bd0206064a8a2c39705b9246e08181948f7b0a9448d435586aa1ef2241c401090544c62648462a1ab132c23150c7851a08ca0b5c3b317810186030816aa1670c3c189864303a1428e85185210eee0da418950a3861e0c5c1b4888b265e00b410440ed8f8e03b206ec2a51ed603740a6509f872a1d4a592c395164941ee2818bfc85770cbc15d5039875a0602626c32b189932fe11f81be8fab09343ea4c8d865632fc64693089163266c3b688b0a0170bcc16182ae84bf097c5cc45538a36154a554c6ab05610aee2b48aa881af035c093425984b20aea7facff5217e42d42bf90b29feb4c942c2858322d13fb617d830103293f661778b0083ff07fc2904bd597aa12aa7d4c35d04a2082a7becc971ed53dee17d81cc9ed71adc273470998c21c227afc5c5087616c2780c2cd03713a8e29e8305020922c639588b110fd3a6e31d86889b9337242d94e1f85de2c0c6fb88ce97bb02545ee8c3c96e32dc407943998732051a6fbc2f11bab0cd407e4dcf8a8e15142b284129b9316bc6e1c5c508811a8e351868a9adf0ef41594cf3810e33cc0454d698d6e0aba68cc4d10c9d233e31582ae9037206c467416b8ba605aa670c3010399033e067816884070da41014cb986ba0dac2054c01842e091c1034bfd8d52139a5a7c6a70dae1b442b883370901252608480c8906b14bc3ffc12b01f91efe32e86590736173416e47558c56110c27384e90b961c262b187da8de3170c2b185ed07ed1b7e266865886fb1c542ba810301fe0ef4188432186560cc436942678aea0cf4240426382ba052211ec23d048246ea0f0c5fd0955077e5a78ce483bb190418f407b892a339200fc01f03be1ffc28e81ab05ca04dc66a875525ce1d8c6e780f101e607040e1829f05460c841d18273047201ec1a0820b03ba32cc6ee85e9083a06040f082670fcd077627a84f305ca0a7c151837d038206ac00580051c3e32e40ee41df83be007c131849380763752131c63503be007c09b8263106a00ec00580091d4d098e00f82630c8200241a7c03b1e95098e00f8d0b007601040048e9d063e3a6a0efc1df069e007c31e84930dbe18f407184d50376098a36fc2e51a22341c22284410442087c57185790b8a13742358517098e103a20ccf5f006e3a8a0efc1df069f476c00f82e51a2208846db41df803e04dc0ef834f1a16002c670883520350d3e0ef801f05ca04dc21a863523d23ecc5b782430ff21fdc687872515c620344408037053e0df420c86df0a3e33fc1a746df8356338418f8dc288330024784434f869e13bc26c41df803e0b9409b84d51a220874110821f0c6a18c46b78d0b092a2e9400581b70c56111461d8dd924ee16a45c086d6803f18e400f87ff0dbd007e31c801f22be07e409b80e309aa06ec20c81df0c7a098a20ccd0b092a4c1c22290b71a0a372200fc639026e007c08590b1224e33bc6b4410b9292124c600401f8c72457c09b801f09ea042c3848d0b0de21062384c6412305007e318863505ca04dc00f8bfd1a1612545d2862b0c8211142e290b70f7e44b48c0917d2306167c2d48d1108a6147c3b883f70a0e1c2200fcd191bee007c7fd80071ba700dc76b401f8376007c6e94df783763e2c00f8f9a9ba700dc80480071dc537262d491849a33390c00190048bbf019c06c8b2a869f03cc26e83a30bbe0d3a670c64123d920d627a810a8fff0b946e487f9101e20d236fc51d05ca04dc66a875525ce1d8c07880f31b9e070c0e0829f05460c940b783ad047209cc1a0837d0416346485586df029e1ffc2bc81e1083a334a378c2e525ce1d8c0e18ce10de134863598d209a2718f4689479f8f2a1e7a2dcc78f0b7101663c8805899af190c6e94cbb8c8632ea654c64319ad2b8631f8ca895931abc63345138c82144a2b0cac915c1136e3c8856083db116c5748be883bf18c4020803b1eea3e6c7cc8e891a0a116c62a8fa0803f0b9468886350c62) (q (ReplayFast.packedGroup 6 0xc2417b837aa7830b14164837a911f169c50a87a906da223a9c8c5f3123529fe1678aa92626141422780e1000e4e442e48a7e9983330445653bf8d5e13a206bc33501ad4ef61b2837aa777096c103896f01154ee61f1822326794ede32281d0a76b001c00482daa7670b9c0e047b784121d0c2e887b6995f0224657808aa7631abc98553af83b640424b4c99701d625a2810c4bb0df53fde07380e914a93fae814903520423fac09b8ff6a5d7066c0cf896091e306840ce88f0a56b0d6c39f477f8ef61dfc24083eb0c9d20961d683de8e330a4c0f7460ba29e390c20e915e8b771e3c41243f98b76155c305871907f12a6e572891a922b237c95a892091bf0054008899e81cb24dc47c88df122a0ebc07283de92e33e3c0ed8e14920306e400592ea80272a6c4b8801312010436060810ca75b1ccc5c043b187621dca2efc3950bbd4bc68f3863325e14eae35b8301273e0aba9d3c6110c3e150a9d2c56d095a1bf41574703812a1c0c380863b183d4e8e2f785f3011d33263538cc8a6db1abc9b653a19ad24e7e9c98094a733165c99b539790ce1bf494e5393a51a07545e29306a723137c0a180e0a71f14ec4a4894082b709e40ad538b8c7238da838c6a90e6641c25e5cbcb18994e26181935ca70f18ac36a486d8a3e21b29c2c4c1099e0222218c6ad0c5a19042185381891211022a2c4150a8a104a9bfc5fd010a1a5a9bec52b0236040a9bdd35115b60e3c3a9537982061da43814083898a020a496c51b09b122661678bd08d8b146c44c840719b21b144964e178bda16c2709d3070782051a707ce171c1e384c09b8e10839f190c0f282f7039d4dde265865ca6eb2b949b9c0fd0a6204aa9b8c31703c60dea6e1c3dd05f607d2518c31307b20b7a467c2ef119d16ce2f98a310b5e16cc0428dc2946317cc518535b8d6a4d6a9b7c51702094b7e16192dea6db190429c936989d2139420b88fb0bde170c5d483f6821b0c74074810c989b0e2c62653658bde12fc1fb5361842e2d441bd535f849a0732995c63b26554d6e1b5935985624d34159535782f6362c4498acaa6ab05b411a88aca6a71abc27384e50b1a14a41fb534f8bfa290a05cc14f02920e3c5954083810602e29a6c32b04160824567802c854f0a94153884ea6970bf41ae82aca68f19140e95345820e006a9a0c08724ca023a5cccb99060e0f0407e487190e243c21e5c14907960532032ca150b4e0fbc1b7806502994cf6104820706c60d5c99e533f86de25b2599c5a916654cf6123837a9a83001c6a053398b46139a99bc1f30e123daa970c16d0a4620f44408cfe9d474b840c88ea2a66b0ac40d8802ca6671ad49ae8c8d18b10f1e1e283c68dc7178c37143e985260cb41bd40a187160ecc050415b82b6014c1f44789852649643c4532b8ef21a1a176c31b037a0bb220dc19f0b7e030420d43df8bd601fc33583de8d2712cc3495325875217a40c153238c3e159c61f84aaa6430dd41bc83b5040d4c761e1840a9d873b047618ed291ef196447b865ca637076c17390028a9718ac31d86d70da20b4424043d587662b521e9c39106f50f461e883d307aa04462a58110a6330cec1bd53138d521414272475787121d5a963c5e7096221da0b9c19d0b8205cc2284b1b85262c6a215c4671826102a09dc42b093a04ea549c19b096a01dc51dc5e90ca11cee30f861700be4b1c235873b0cb50cf619e857502510f2e1db8198878f17fc0ca415987960f1c0ac4a378b96131c1fb496f89964b1a371c6e30ee525664ac8a3712e603ac4b74a3781ca039c5494959947625640748a368907178424147c18f2a1f020abc5e501d6055a8cec023017514d6357853509d13e96299858b0be603fa11ecfa5047a4672983c38b076a0dea655c63f19554c1667280330b520dbc54f530398020dec1b18b76a6030bac29180f0a4cb131493252ff831a0614042820b15f60dd297dc755112a14ec08584950922138c6308bd4998f331c45652f79b0e455a8bcc18501f941c626f86d6a0d744fc0ed91a2a0d341a4838851b20d544d62bf8c02a0070ae49c84b898c7244d20c9c193032d13e65c4914d22f213e480152f58c72471278acec31e2a0d147694ec386960d1c76152f18c624492053c015014d4bb6899863522494bae1f283eb05bd048e19a8122a5d3169c9ae80dd0f510e0e186853d07061e32971c5ef02752a1e3228c4111f617bc1fb494981fe04142b78a868f87061407f40ed9292042407687c2a5c33a8c29e8be1028a07ca96fc369041600b43ec52dd82920e3c1b945d58be617e40f9439d85ca070c97c80f287330d5c1cc40c39012214c0614113822603fa14dc2e7053507ae0f481eb06f505a62ea839d02d132862728ca109d14b6e2b18540a20318c488052d1883a33c2851d2e5037d013602690a29a6701346994259809a09628ecc04d23b11c2602687088fb701343ed4755809a1d52646c04d19191bc602686f0989b01346264bd5809a2f5294fc04d253d209e026882688bb013422e43f1809a0fc26a9c04d1aa534ee0268d3a95e701345794d21809a348268dc04d1a351b7602686dc88ab013422a4c9d809a3272118c04d04612d9e0268b668b6b01342da4bc3809a2f0a5bbc04d16ed2e9e0268ba68c3b013430e41a9809a06a256fc04d15bd2cc60268b3095ab013456a4b45809a) (ReplayFast.packedGroup 6 0x1d3a0bcca1b1466274c4f889ff07560f7a053c6a70eb21b442b885750c1e37ac0518cc90b8a1cfc03084d50cb6360405382cf0c4e0db41b085ad2782116c1498295019f00d400640a78d4e1d6436887110ace15c42ba854d267637ac0518cc90b8a15e46c0873f07160d04030865b09920cdc15a86490d761c749da85df08c605e42d4843b01c60dc444f87a70cc61a6431f8677011e31341bd8387073e068c06780a705b2000c0f789590bd6218c2c384fd036a0e9c4388bba836b038c26a8137007e41ac70740cf817a0b6c0da80cf0bd505e638885670ae237ac2e28579068213543ac865b0992118c2d4843b06e2227c34c863f0cee0dec1be8207076e023c84082a11012203c94b8ae309ba41a40bc8f65208620648264179808a00e475740cf90c605e2053c4d51fd6305480f40a39bd61d6432d84c90d4e1b446c080a30b8a17c41fb87111b3a18b2051cdeb0eb2196c26483370d4e211c1c583b906f61a64051939f1a61018635380610c59028e307877e80c31d6435386d100c21d1439f86eb1b39018635387590da2196c6f584c91b020e2c06782cf00c215d413386eb0d9233242e280a707ed018603085170d4e033c2728d8107161d64368865b1bd6132419b86490e3a028c1ee83b906ce0edc92c87dd199212042e2860f0b5a116c50483b30a2e0404285909a81473604167838b0d4e1d64368865b1bd60cdc1bd8699037a028c66441bd89924b0c1b840cf9b020e2c35387590da2196c03085171bd6132419b86490e3a033c2e28739190608f44a082a506da0dac1b0837b0d320a4c144829505ae4e4408084fb011a08ec84d851712b2142c07580e90902256c60d81bc8477145c9c889410d4e1d6436886490e3a09c41f9850b07ee175c2ce823b0a9625a44c888d9131e26543c784b50a9e05ca2a5c0c11fed142e2a68571070d13ee2e285ef264d0b5e2ba870b020a17cc1fb427192824e4404681011ede3f9c84e9077048225f457880c113cd08f66f58d810d4e1d64368865b019e0e2c0308517066e0b6c11e85750e2209c434c86750c7a0dec6268653076e040416b4387870e03ac074895f12ba251418e8966870f0fcc1a185e501ce25a44c5898f132a1e3c1c2c4b102e50d0e5298a5114b20c762f084b10f2205ca16bc60f0a2e0024002873b195e139416b831d1d6a00e4823431d8a46494a16bcfd5007e43da138c5c50992002423185a906e108f66f585c51b020e2c3ac865b09920fdc2a580a78b420dc2030cdeb0eb2196c26486a70da2360419b864900c2033c2e280a726ca1a541fb85a10be217cc2f6859d0e7e0e2c641933b09021b6c60d86c924b21e24377826f05120a541b8808d0e3a0dac082812704f208ec11e80c1145227bc50b89fd13a20ebc28583de847b26144c98973037b06f411e423ba032012481740a79bd61d6432d84c90d4e360405383e50716193c39f86730c59029e6c086a70eb21b4432d8061019e18b435387590da21c442b385710aea15346f585c50cb613246c083370c921aec38e8d9d0e7e320c053837b0fba3134983864f076e198c16b8bef17e22b6458b8bb11366287c5e68b6d14e60e2413885c104750b5e431885d02f2289c5148a0f12a2278c4f78a1713fa27441c38271047712c418e823a82f3067406089a1137e26f44d5878f0e9e4b1c45f40a784de0a4c144829504f2218c0538bbb15ba26f455d8939144e0c9400b8053070a03049cd40a78f221d3c45d88bd11821c343d584fb014e25444f189dd13de067c1c3832502f20ebc51440a7818226844bd88e112e6014c25d80a684f32fbc4788bf115b22acc58b89b3143e1e441c38325075e22e422840cf866e1a9c664884707720e2c1bd86990c5a028e37584810c1e34c2030c7590d4e1b446c083370e3215340308cc9273e1202030c7190c0a18042a68d8105ae02f46f587590cb6132435386d1066e192435d871d0b8a0fdc2f885f30bda01845f78a7317e21d3c45a88c309021b6c1d84061899215342e283f70b3a17b42f985a126ca182430283370d4e1aec38e85570ab6056c3a788bd117e1eac1a1846300961e0c35080cf00c225ec4b189ab11c201dc13c80a28d43283c3168c1d0d41056e19b8bbb15ba26f43508431019e00bc0078a2702b624e238ccd81059e0b5c64687188b770c6c2dd47199b020b6416782d7017a37ac3ac865b09921a9c36883370c921aec38e93c30b8a0fdc2ba85670e2213943168d9d0e7e4b0c2d6837108b6198c31f86990cee282438c837b073e0edc2f5885d10c716fc2de8a2690bb161c27d45eb962e4bac5f78a7317e22acc4d98ad904e60e1c2f583250b75161e42e8863118622fc3a78a7b0b0e30121b8c64f07ba17641b852c38b8a16a49614d9d8eb2196c5a986731b394f0e6c082d70eb2196c35386d1066e332442383b906f61a64253939f8dd618b2646cdeb0eb2196c26486a70da2183c646877f19913236307860d1bd61d6432d84c90d4e1b446c083370b4217c42ce873f08c6120492c83dd051205ec1b84ac9802e399a207c6410a72103a256c3050a7a12b2381cac90606190c9cf44ad9ad21adc0f98941095a1c0a62dc5ed0a92185c2d84bdb97b6323462d533586d2222c99a820882bf0c040c28e1f01fa057c184835f06f64d7c1268291010d0c2606982ac82bf057c1a9814685ef))) (q (ReplayFast.packedGroup 6 0xdec1cf86bb00c601645398bef17da2db450f819b0f221d5c13f831b071222e2031c063063605fc3b98a2316422fdc5fa838905da1c140ce87c082ff231c464885f0e0a0bb44f68451163d018e5ba8a5515e220945b0405987260cdc1bd839f0d76038c38580bd05b208cc025806302fe27ec02c8b7282ff03ac18d88f9139e29dc53a82810f1504360868ab3152228e4075823c821b04343b988c7119a217c3b283cf15762a5c51e8a8b155e03ac992410d957a2b1c5588ac313c2153c3c880e5896605ca030cd810d4e1d64368805307260cdc32c871100ee028c1bd877d19921cfc1b385ed0bae184460d936704da17149b283b7260e31341cf86db0c921aec38e806101ca08f40868773157a25e45638ab1158615540cf817e821b231c464885f27520f3c55d817912ee043454b423d956e28e454488251555039636d871d04e6067c16b800f002e0044218896f1246247c4948925047a039216bc32505ae0d0c08787cf11861dcc52d8c2114950d0e2aa855b14e50b5e19282d706860ec446493a9021e15542ad8bcc86870c945ec8b1516d6155461042d7864a0b5c1a1807f03061f9c9d48705021e0bb42aa855b16d90d0e4f98b3516422cbc3c8855b0966106a16bc3b1104a23249d4810f0aaa156c58b427384e625144a3894d104a255a139c27305ae260c4dc882512c10b5e0ce85bf05ae0e1c1a1854f137e20944c24273833a26bc4d88981131e26b41c4866704e616ea1c3c4b3138620944c3434384e216e44e342d785ae258a030cd810d4e1d64368805307260cdc32c871100ee028c1bd877d1992166439f83670bda0e1c3208611260e4cac2e28c1b0db61d3403042d792ce25944af823d8966050a0bfc4b304e101860298d8107261a9c3ac86d1066e0dec39f83b7189a33242e29365260e0d94046823d034606dc0f7895900c200d45ac801702fd08f66c086a70eb21b4419b873f260e014c1c9837b076e0d9c1368c4d06ca4e0c0b8c08d020209e403a8f6100923d7203bc45308ae0fdc2ce877b199101d6046834302e2068c11e807501820b5c03b4343811a03a41d4834318f2054c74883ab80923a321d4c3a913564cc44af43a98a9603045e64075834608f406089cd11de01d44f54077939201dc47543438346030411e42d7834608f403f80790182239a0bfce55008238620abce21275e4012051c6a70eb21b44051939f0e7d050e2a7827081471a9c31681570146014c1458283045208ac35387590da21c4436d86591b020e4c19b86490d761c7437586410dde1bb4664806105ae16540a19365025a0db423182db095e02f40bf8bef1776301443185570b7105fe0cd83a713ba283c50b89fd143e28944f78a290636155c2f483a90cd2136a0abc0a300a608ac35387590da21c4432c86490e3a4cec37586410dda332403082d70b2a05140a1936508c629e453589d114fa298c53d8a73095e1e542f3855702e5028e35387590da2196428b82d7273e360402983930d4e1d64368833704520db416d80bd142a04b4146828b050609bc38886db0cb2192435d871d1992028c2ca85a102860fdc9b2864d095e055c377862c82af0fcc2a78157080205fc1a183ab0dc6231c465885f0e360f3c5338a4914de23f403c866b090510062a7819b0bca03ac1388b5b16d22bdc5c28917171a100433580750d25055e2a781570686066c2f2827116d22bdc4128b8c86870d0c4e5415782ae05fc1d586e30bc6153c46388c910be1c5c29283cf14ce100453743cf8b7a1d3a0bfca85074e27520abc54f033617941d4827102fe05e49ce85bf02ae0f3c37043f387e6179421480eb075205fc3f387650e0a23343718ab705da2c82214c9fb074e2dca1f9c9cf074e29da138c7910b7a09c216bc053043608ac1ee86a70eb21b446f9894125fa0b5c3758cc887bf185c30f8462870f0cdc353837b189a0ee466487070902185c6fa437d8e8a1cfc2f885ad0c2e18642e284810cb21de41b8c28f0c9d018603084c70dbd0b5e2e285ad0c22118a13cc393045e08c41b082da84e31bec42f874e837b06842a89020821b153c086415b878600b2053c7590d4e0a3c329837b0e7e1e043be864f0c3e1202051c7590d4e1cfc66485c50be605142d6409b8b8a17b41fb40618ae210a2029cdeb014633242e28d810eb21a9c39f838b00c2196c26486d1066e192435d871d2676029c240936507ee1b6c60d92590f12190437786ed0bae16842f9859d04de0a2414a808d037a0b3c313836b19060b5c082805302b605c40d1823d033e13b427880c102f21e443a788b5117622fc46193a910ee026c47383b111e5026e04d84b5021e0c944ec423d81ca08f45348075161508f603b80791489039649580e51221068e3c988dd11a601fc46b41719eda01247b4415b847a13b427880e9018205c44df89bd135623843c7815a82e325a43c7817101d616e446c84b5131d05c6469896712be056e25a817281d3068c1f980eb01d22512029c08d0e3a08ec11e8053034614747f980452029014e264871d0b7e05c4304854f0aae156c0ad897b11c2014c02c423d84f23fdc4b080eb132105c64ac842908c600d41c3804b1c4201649d7817114f508ee7f180491fc906f66f580a31992171405387590cb613241fb86a70da2360419b84810b421b2439f838b06e106d62de84fd26d6) (q (ReplayFast.packedGroup 6 0x44147837b00c601d61e183b50e7d018e0298d8107261a9c3ac86d1066e0044147837b00ea1e0439f8361014e1a3431d84810c2e332469383650c1e018a03ac053002236041c986a70eb21b4419b828f06f6029c316864f0c32184430f84810efa1bb439f8cc906c20d94031d2bd07260b642728233159616b2030c5f3076e05140cb40598bee34ba00bc7450be21cfa00ac4bf26ca4b3c6644013854e213c1d9831080231d6432c8d8100a60e4c35386d1066e192435d871d00b212041338d27169e187c307854d00c2056c031807700ea116c57e8ce504da01fc0088015006a066c05186631a62363c2538739011a0f745a883bf046604044ac82d9002e004c47f8c7704823f8c75781532085005e7128dfd02a6386a00ac62516a234e2008c26d03ae00d40088015033e005c05b80a501d203042f084b104e201e449d40c1943203945f14079833e17841388a2d165a16fc060807907a103a65128bff01cb1e1c3eb8450814b24cc5108bf317da2f3c25d8791014902de00b8325097239e47188e5d1cce224409b8b3f021d00560eb803501ca12ec00a894f136a26dc4d989a90f2a02962f08172802b12ec0d08015138226ec08689ac802b005425d827d03421e5425c8e7d1cf238c4733889109de0c9c3b38877014a10842be847d25b10046136801101ca267c4d289a1134626740d0814280ff0a3405b837b078a023a008c19f04da01fc07480110c5a18fc6c7407f833e09b40748011078a0f1c5c18311153500460088bb312422ec45d58bb5160e29843ca85c100fd00462df80c1002224945dc8bbf175a2c24532879100ff0eb40738a9280231e54008890f123e23d425983ad00fe248c0cf85e101ce1942008c27f064a004452084bd022103a64768a111416283c5098143141901de0318d810d4e1d64368833700a601840ad8059090215343078b4f1a4e099c32c83930c921aec38e82cf0c4e18b4366807707720a941b6836b04f21894253891b218e198c31f80350146055c07480eb129623b45088a0b141e284c506819f028712f4086c5e1028503a6080810d002e05c40748e2a82e3005c70481531c61043604680e50346005470c40778eb219640298d81059e1b34353862d0c4e1b4402c8d270532018c19b806102b612042a6860f0c3e185c5a782670726192435d871d0e8a060c22d820b0b5208cc69c90c707ba09bc01a86c70cc618fc31e80770146055c086860b02e2054c7048017002a03920b8ca3502e203944a68951129e12ec2f0814312a905c631c8ac8821b03ac4a588ed1422282c5078a13141a27a4501819f064a1e5425e85e10b7a0e841f040eb82e21e443ab80eb021a236a0b8c9a501822ed2075c8bb117a4ea44218c0913462ecc00887868147066c0518903154e2a8c5528aa10b8203aa051c0a302f212ec3c8875702e622f44218c091572178455640a39212241418e890a80ef00d403b80a302fe240c43881708147055c0ce80c101ca36c4051419d922a38bc31c8e2c80ef00d40cd8077033a1d441e78381140906764aa819d142501de45a88bd103a210c03b8c09097223b203bc95300ee06764388ac8833727644eb88e913b627744ef85e1096206841384183928216b49ae83bf0462118a0bfc179074e0e243ab88b5117a2074421817f181203044ba417f953a2a241d0834c82f32ad455d8aaf158216fc075417191d22354483890b018206d2086c0c1126224ac49a89210bc20e1203bcb91161201dc50840a38146237c00a89a51342268c4ce85bd01d717843cf40e591c2234446e88db063a238a051c0a3137627044a989b5135a268c3c885bd08a2178442f81bc814712f43488887112220743b38423133225fc4a5807787420dfc1a6406380c21d6402c8d810d4e1b4469383370902196402980630e8a10ec03a89410c5a0df433e884f26b901d66c0805307261a9c3ac86d1066e4ed41ef406380c21a9c3ac86d11b020cdc02c84810c1e0ee4253867d0c5901863538d810eb21b4419b80530cb2016469384810c2e183c39f8cc9169e01d4030826700c60f74114821b05160a346f98035059e0032031c6a71b021d64368833700a6196402c8d270902185c307873f199201d4030839306f60d94031407599921d64353873f1b02014c36883370b52194c11583de80c706dc119406188b613942d640598eb219646c0805307261a9c36883370db6306c388807701460dec3be873f19920d9c1b28c4d260e0edc2e2936504da4cac9b380590b5a193422e83f70f1a103c119862d09960b64376870b006a01d40b8823b034600fc5ac88711fe101666c086a70eb21b4419b805318361964388807701464d9c1c9837b0efa1cfc1b3826d199217149b283b7260e31341b2839f0db6192435d871d0bae17b4030810d00b205fc07280eb01c6018a075c54f02f206742df80eb03062a1459a8c1100fe1e542598a3a83071e3c3b988c9119a1c5c3b288770a4a11c42598183150103ae5b48beb16261dcc40d82ec81cb153c1e788b511864e7440b88650ee608f4072819b01d6060c138852505da11c458a40e58f22275454180e514e108f63c88b6b140203945c3417f87260cdc1bd839f0d7605fc071823d079e22d4461939d0ee62f6453e8b2900fe060a11ecb2714f630144128bd682ff0e4c031c70b05b2205202cc393066e) (ReplayFast.packedGroup 6 0x30f245cd2c1089e4c4c3af8e16916b00f476248a3807a01247604275945e09d41968acf06251fa651787e904ea094c17a830715bd1c66616830d0de61c642fe8a5c913f147c23448978c6a437a30dc25304ea2bec567861a912318e487248878ec20dda059c5330a4e0fdc3c0824d0166022a43dc0ad195d21e66fb82e090ef0f740fb487388ea04c2438c63721f919a63b6866890cb19fc04748639b62439242fc63522091f9e3f38414830718e40c1485d807a3b2a422c0fd166e040a421c8cf174e3c0241acc8f107919de33b8bf8895f312c257437d8d620df2417c51b190d20ae9e08aa8904b4be469a481d805a082a25ac5b506ba12d240dc1070205206635b82cd10ce30f41bf83b304761ccc3b081c506ed205e0849300902b1fcc1bd47e78f02104a3ebcd1b08211f3e63f8a6c85b30884688427d859a1aac433837f04fa0c0416c839105611f0694a8475112d1ef627f870c8f57163c83d479f88862254696479d84120184222479989be329a3cac2711282138c2d293208f2701247984791868e4b520adc5ed02b51e3e2bc8347254d1e2e96e814e8f1319fc343478787ba0dca3c1c38b06e51e062938d1a8eff44ec3bec63923e11dee17286048ee717ec1e44605a5ca0702252c5f50c0a12920c9c19301fd1d9e35784e70e124efa3b2c63f01a1067666485fb03391d5e1da82648ea310941fb474f91ca20bc0aa474d88da266a39dc3710cbd1c6e1cd8b8108851c6629f81048e2f0f94135470d8d5e4d4c2cb84e68e170ed403f83768e0b0eec34546fd872230da1eac48907a91bee29b818f12911bc635b831c8ddb4acc96593b28acb15ac2b289408dd7041c00c46d18882110c24383808903340c08243378c561b2424083e3066e2de2364c62b270e1b2436846e38522132c02f919c8dc335bc0ca46df8d6e4d62366c76d19811b261cb83a488572d4421545ff8bfe10aa363c4e909c61aa463f46bd87020fdc34e843e8d271adc34993588d430fdc63093528d2b32bc08084128d27103c1a8835d15aa2cc2348cfa906f519de44d87251af50c6618c8059108919d61a0882a8cd308fc2d64539821614e2333ccaf0176250c1ee88a28ca317041f086510881026e22b845301361f6a328c4850701189e8ff876d23f5182e63a9289024d14e629c805882ef2394044828702ed18265d285c50c05181629783f68c031acc1fb86950a6e13a2184d2990a7618ac20b42ad830a03f456d8147055a0c241ca8bb6863b1914272831d09d117c62d287548bd7164c22245e98c6242e22f3c635237d179631891408bc7490c31991588afb399c2be91aa8bc318e483245df8c6a44021c0c5970701175e439922e8b83115c22983f68b7b16f45a345bf99be0d2e2df834b068e436a2dfd31f219516f698e840b0d120f7443d45bb868e31922d6c2eb0b5a20b22dcc2eb1a6a16b643c86e88b3318c4317863322a9161e02080451ee915f60ed914e8aeb18c4897455b83c607941bd4555859e2aa22a8c63324e1153e14593188a9b0ccc19c80e08a970d741bd45259736303424d85c511ca023c0c785ae8a170b9c68344fd805215cc219402d8492095c0169307041113ee2ea8cfa89df00943cd44ed807e3a2a26dc04700863a1a268c24706a20dea25ec5f5011112ee25f846289730ac41598bdd06560f6417044b586a212ce310837a895f4f041f943558d6a1d1214ec29d072e0d52250c36d0f5231542d485df0299123e28b8ae4890707a49af40dd9ed6025461e814d01ba2c9223ec477026111c631c8f1c88cf041c07e44518a363352218c6351e9110a62d4814e82cf059c2e4907a86c30d8415743d3876a0f4a0c0c5e90301108e1cd865717a5108619a80d30255106e60f8e9b16a5103e19683331ad10eb61ee83ac8803116c5cd427384e60aba1f9c3550f3a0bbc1bd43e1912a110c22b83f687ab12641fb43d18c6241721e7c4ff0a5213821e6c3870a4211b41a09354878f455c318918881e3030c07843b985ca0ba488f43b1808a00ec76343ad852233ca1d4c339178d0e9e0ea8cdd199a0f7418943a184a20dea0bfc2e502fd0e7e17b8b6687132d442334387888a02743d38520870b4c8410443818b1a0fda1bfc6d30dae15b437e437d98ce0c0c1b0d39305650d3641a810486873c547618efd06923c32193c0f125f2070a09dc13b03690c961868104863b170c5d48a8686370f74709413b8c2204ea176c57126450b66196937085af0cac5184281843a4d8213fc6110f3109f61ed8dc284f3233c586427386664d0a138c6b3267109be1d987bc84db17bc7af425f86a22c3a120c32d07a908f624f889e84770e449d641bd8b8a4d920dac56b146d068e2e38c80834318fc12f419f8bfe363a0acc159079906763538d308337091c3104197973e4eda0c1c63321cd05fe17491b282f34e9c3784173808a05c602490f282b7159c1fb41579d4e00ec80d414381be0a1c35e826a82230f041dd80fc821f17d42fb868c814b0af4052410d89a24dda080c565099e0fda075c2e705d241ba029c0890942014a074cfc70c723e6a072c63923f903068a7863122f902de14a8d18814f18dc94140a585724632051c49b19c901fe1f2826480f318e491d40778c723c7a031c6372489014e24783f680231a9c0298011051e2fec35387591b02014c1c986d1066e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfce62583f2827715ac09d42ed8c1e0bb2451c5ed25c51e6602388a289bf170c3cc44db807a136a1e7c6af079d05e626f817886fb190c1be49e38c8633124f0c6b12015129e0d584a680270cac00949df92ae44fa4eecde9211127664ec89db80863e5a4ecc0431211275e4da91168d9b161436649d58c6e492a4e9c633248527463548d84939f1f4c99a83bb11152736475912c9397236489649c987220dfa4e3cb1b032d270e2e391d91ed527066b8914e937f18c48c549bda22e26ee31c91aa937318c488c49b78c7249024dac6390c6e46c24d9c59120f514fe47c913e8a27190429f85130f8623ec27e40258c7a127c11e825b0d12022c10384cd004a01744c649b1929200423e4c47525b103c641e92a10f9203c24d7d1e70c62473a4d6c639247d119e171846693573ccc3188f189353042400c49a58002394a3dac7b51e39268e01c8862934300f4789499f80ca26624cec5a7142a25fe4c1897e8f6b00047334471800e11c23bdc6390f6910962128410835b14741728475252a1dec41e81ad2591262e02488df807a3c1a253c98b094e18e446f804710c604cc4c94999808e218a4cac001132700f478e417782ee373a4c8c6390092473a4c7c6392111262e31c804f239e261e0249222930b13ac27b8011244d085623a82148fe306fc3f881ae9307036c9a8498188da428a4bfd3510b9e4dea4bec03d1d5d045e08b87c282ef06140bb497b8b42062c0a445cb8b9614324bcc04500723c0a39ec73d00b21d12031c63900c525de319927492eb00e478c49738a361474848496f808600dc78c46058c6639fa21bc1c10c0a1fe421b8ac492d3242402184a7809e06a203acbbd029d005e3ac86a706de00cc00b873f00ea129a1aac84700b23322028c36f00a200ca03ac6a70eb201d214ec5a7111e1ea49ae836d25d20d5419582e10eba0a724b3c6311ee5259622793130aaa0b3c83849638c6e18e49134961929213924afc63d04f5257631b908e8bcb4b9c3b185e492b7145c9b44959a61e34d226bc73f0b8e135a4abc63724152556173855c92a71ad416788990eb20dfa4a3c2e305f20c2c688821906f512de31c922887f312dc1fc48e78c6e498a2f2c2e718324aca29cc6370c7248f222cc1dd24d506a631c9222814718e48e5406b89ea13cc8194069808e00fc68a404f8dba013c8bb804f0c7201a42d48ce518aa06a49164069809e239c36e90f4809f14e40348ce518aa345c2d4846d08b2254c02780a30942254403585e5224a44e48a9894720a517962f2801f07a1254e22c853900d231542d48ce5009e128424a8951229244ec00f90548aeb007c828404f88b2453c22c853900d2345c027863100823e62027c53900d206ec02784591a2e15d2035c36f00660fbc042806b02952546033935088b314e40348d1711c1013e62a84590b52345c6728aed06de00cc0278ca5169a1a0c135494f98aa2ccc03583ee922f146c6ee4069922e01a24a6d0e1021643a249cd0cd0216434a29cc5391272252e01d8ede927314e449c8423225924ee01d8eda80d301a485b493980d214e485b48d39eea00dc75e453991a6245c6728c550b52108c29c84a1127218e449d894580763c7249dc00308da471472981db127605242e983d5128a41cc28e877a928b045c3e180fd0a2e0b8c302493991a6245c250853919ca11b421185a918aa18e449c8944928f08fc452493988da02e40b7818500763c3c49c8eb0928b471405c893b82de0614839893985ca1f9628e87e48a73245c4698ce5092a14e4469891719ca125421186390076472249ac0411d292296172851d1149234e48b842311a5246e0208908922f01a444844238b5231541b7803307de108c98283c30e85244601b8ec4856f23447d780371dfd01a60228935000e239c0348911056e030248ac49b27762e6a488d1251ff624442ba8acb17d211b42bc881f9996347c0d34069922a24d447389391236239c48a8935122e01a4498881e80d320448b09189174a0b9c0348d109237246c892493988b60adc5d291268c432bbc1bd861d0c4124d6473893380723b7a498c6411a1524ae213864c925300fc7cb4925807e3e2a285c9210a15207e40f9160924700e401f8e8892432b8c977851b0c25247e022912c922f239c48b913e9237457c5d2845b008a15d248bc8e7008a4d6c8964915807e239c7cb4911800238da487c6311f31242e9e086991bc5242631c8fc2920f18e4319908a920718e4481490588da15e496c48e791e6239c46d49038c6647e247fc045239d23f602091ce91df18e447748f98c7247da47ac639204d23ce01c847091e318cc93c48ef8c6e48ca476c46d0c0923ae31b91ea91d318dc8f248e78c720adc46f48e38c824c5a470c63911bf18cc91c48dd8c7200fc7e148db808a236631c91ce91af35cc8e748d58c663f5a469c639239e23460208fc2919b01147d948cb8eb20b8220dc41b0d15232631c8633242d199654a8a8f0cca2a623eec639245908ae3ac8deb0cb208ac3ee427195fa09c429985270b81231e31585a3118e111444a840d09223482463c52719c5230e31c92148a7318e478b43198c7218dc90d427184e22bf435985a3181e14cc18c85cd0e8a14e439e48c184b6081a45fc7591b2922f6282801091734b04227855511720e445c048bb8486266a40ec4b5103a) (ReplayFast.packedGroup 6 0xfc4075817f1bb21c5a0bfc6c300fa169413b85f11486225400484910796174c2358b5d07ee36b4104852717521e52075c3f10d8629049b6810b00fa05fc8d791fb248e03ac651874b806e3c820bfd36d00fa05fc00486e5806e3c920bfca5307e21b0c0bf90670dca41fa0bfca530eda1b0c520936d07e20c5401f817f2342436c121882d14861fd42368a2a82ff1db4361936d021601f40bf877321861d2c2f88a4310a235141108d531b5a12445ea82090a4e1e523b9c2430bca22144cd846d148643923a5c6c326da09c408590c3235a09dc2f88a43169603443b98b8d0e9646c2529c27100fa00242efc0371e4d0fc601f8a4104e201f432280e901a20fc42ef8a1e8ca30c24002800b1912163452a81930c5619143b4927309ca1c5c21086511872145238bc20704120ed438b9320949710442cb892a948300fc5258a530d862804520807c94a7109402090429403169418448fb91f64aa464f8005086612445004a4b80fa038c212803f1483002420644258d86042c212443d8cba19641168c26881b00dc0208ec081d31b0c08580e882530ea409442718d86262413d85a315fa09c4206843c93131b0c463933a8d87262436149d9916e169c1aa4989931227649b6926a9313276403e89890d6e29045298a099ac228242d6498993b2480c52989d9131201f41738a4a94a7276402091de94970b642d64815919e20524c4c9d9236e276432280d10b7525a64ec85bb9ac2488a2d6cd772445064635f865880fb01f47cb890900fb16ec4b4807d032216946079182832325a403e936d01cf00fc85e40d5808a42fa03ec5bb00fa291403e85bb0216037c4b48a5301ce064406a905a8323013c36d8a4901ae00fc85d40e78b7601f452289690b76294c027803f217d037e35b81911ade4d3c2d292990331035e17580e303761adc121876d16de16b43fa8517115e07cc4a085790e560d0415886df01ae037c4c480e71495294e4b491170ad601f24b4c63912d129266d09293079129162d2933693a31adc4e7936d007e43b24dbc04521c925a62dd807d0d6e18b42f8887f807e4392268c6b70c8a0d8417786df09a22b9a2ddc9d9148a45aa03ec07d13b216ec085916a8b77276403e810b12c61216354930c81ab295431580d480fb01f429f40e98be225a203ec48500fa03a2242c07d13b216ec8b7848520be295431585f101ab03543aa448593b245bc071803f217610962d282770be221fc5a240d58b2e163429d819309ca49cc06a8381193a0034242842492d3169413b8af310ff22542488a588b7701e403ec07d0b763e5a361c9d91fa116ee484807da6da01f42dd83c30dba1b0c8c291830dcb090c1738d7d0fea1fdc43e888113362fe423685170822105c3158755088213942cb81b48d87445c3228a5512ba19c635493148b770f0c36e8671230a16ec524467187864db4338911f22ae191431a862d0d52464a338c2e9007e19c488790a90c6a17c4068911c8ce31b748c2876d008219144b48ae7168a18b411c846d0d5219c42cc8dbf110a21fc3b18881006e0a7c37286c31dc925a689289d126290f0e4ec916a80fb01f4522898f0a762954315875509ca238429c859709fe194203eca53048625a40dd936d01c6342417283150fea00dc020887d0c7226dc68791cf06823444105828304d60f041e1807d11e2296e2ae8f2480fb1db44cd807d14b5295629d88fb193e4aa424883090b4a28041c04a5393b2294c5308a5494c72ea42714a61807e18e431b90c3236229762f880d094b30f2c2e98bd507ee149c2714a558c72469a529c6450c5a1aa429c4a518c7248aa2ddc24301c616ec17286351a1e0d041a48db10b4a17c4521814f0c5a124434b86a9041644ca524c2431a120b943fa8d0f10fa4db41a49157215e4afc4cd4a458c7229064ec9222947b18c42ae916c94771acc98a4785814644a2062c3a901891c1635b82b317ba1e143824a398c3231f42d88f6a946f28d41d9831707c60dda25cc6b7097128d61578baf12cb0b841ed83769173259445c47cf83e61f3c4a04a338c623d124ecc03d008627640048e9494632bfc7e14a2d8d6e219c1668c3d07660c5c1f1928b064105d631e817494533a3c3188e96911b22347eb4a27a09618d48224a25a4e61452511c6352205288631a9282943f223491c4a1b85ce429250cc9e723ed285e31e8d9e878f23c41e34a139ffe18c480348b99172155444c8a7f06be0cbc18b40a7814e4bda408c81111c245f2508d1410c6244e2507c03d1d11283682d918522fe341489649ef8a7227024aed05b0c7225722ccc59913dd0fce17782fb07e60dec1cb82a6941730041bd82c706a230f21d5c03d00860eaa40ac24f10291ff63fe837a8df31adc2d388b706da4d7437c87468b13141498985270d6e2264167858894130b340e24a058d6e0da43e98acf17b928062b9819293ff002c80849fd80123d124fdc88d24ee18d491c49f3a40e18c48fb49f192123e5a47ecd5d11f927be93b863722f927b63178fd693d718c47eb43f1980219141f882210c5a21a432d865d0ba2309458782dc93d3012489249d593aa45624f3c6352415270e0048f068ee3010c7d34271821609c238dc7710e350eb614283ac86370f6c18d4309a5f60c222ffc60d13850f161e285fe89a3094426844ef899e13ba2b5c64502e9)) (q (ReplayFast.packedGroup 6 0x11c13840df80fa03142068d2b02e2037c26885d1801246dc2b8c03d1de505c603e8495148605c2268c07d1a563592206c0df00fa03146958d5e836b191413a40df80fa037c0624101818a04041738d11094e019409c81b521e610342ae8221082b00e476e440d827216b20dac065133e0024023885c8203031403e8d2b004a040406bc4e10c6218e48de80d7222d040603e80df9a5646aa06bc221117d031606284151431031606b8101018a042c0da40c5818a1034080807d01ae04d428b810b0c7a127c212804924da0d1c06f4485944248fa062c415018a138220ac48501ad10364af80d68203035c24288d681bf0b9466387c51a1d035e06b80df238e28641ce810081bf035c06f840d23ee011444b440d81be035c1a281018092480a06fd1c701af035c85080d7214a040406b840d082a037c11f895d0326002c2248d91214d112635988b70b4e285464b875b0e7910561ce81b520f1103606b80c520d9040606b9079008a412206bc0d7082a47a4224839d0092499a06bc0c5020215c426880d709c23414024840d250e18d4926440d827249aa06bc07d05d2138411f80490386343c3fb8341101a220406b840d0b47125452140d78a7204e406b916a8ae3040406284d10ae213840228d05220e18d48774571827205ca270c5e72355134608088d682e311043018acb08a6165c1c086670a4e360a09cc07d092a168c2224101818a040409c8171073a10361848d0509c10e764d986a900fa17c42d28277081a1f9c9888bfc861301248db4171916e169c36e8355061104e609c8171238201146829108868b15c4268417182e2011468290fe82e343141a288ad101622bc0b891b723861db4569417180fa15c46854139808a4cec2b881708203031409c89b30d52174432881010be2467c8ef91cf0c72283400488de820301f49b487e70a2e149c2998781020210cc9c2808b02de08e41ce919e8ca322dc2d38355135d17464d986a90002001420685f111be1e1209cc1390ba215c603e84950c06182422088c70b2e32bc26583810a4e13fc20884270ae2199c56586c88ba3434402391de89a31aa403e84951bda14cc34a858d0a0610fc2e88d288273031418a933b23da0de4868813923dd0fc6912804923a10316322807d1a1601f401880c5241201f401880c524fe031403e80312142134403e8031018a0fc420ad23b0c6a49f21f8ca3b05d2105403e80310c8a1aa44d993690f021f9c1f8851717424e140b780f30f8e2024024932d24dd1786024922489a3031403e8031089347a402290fa882b01f401891e881bf352483940c582fe031406f81b58092426206fd079018b06d451d80df082a00240058005241a05fc90191f700fa198c32286351cba483c80f8f1324161db408484490d5226cc9b487810fce36840628ba1098e269a20ac53f036b28ec0bf81b5000a105426884248b0b012401d8f3889a305fc32284d109c3012493644d18eda0d1c6638cc10a2e15e45318a46882b47b4002800b0c8a0ba48e7863523de406c72a91eb0cee1aa44ad41b589a228ec4e580eb0c8a06d431a8639230a46041a386a912b6174a0dac6630c8a01f4920876d068e174c66085170af2105c20a831d09c612744e386a9036a1efa268c64501a227ea212c04924d510361f8936881bf037c03e86451a1643cc02490d087e314cc293807d0ea21f9a184c0490b5909c66d290e481af22dc2d3814d0012002c28b87e101ad037e0bf80df008a41e2133c5e12125064e6a7908882ff1914685807c81bf011406f817f23c200f46e0417f9476471c8f783490eda33042c291de81d737bc91f40df808a037a074c04722d5037e06f8b8923a9037e06f92f52245037e51d80df0c8a03a435493690a2e18e469285d3226d03a631a86392265037e09685bf23ae471436691ca81af0ba445686750dd101f603e86c301d61adc06f936d01ae14ec500826681af064c361810b07fe035c074817f081a288c4a640e981ae064c361810b07fe10947c080411271035e0c9830902fe103451384d100fa1b0c08580e9061203ac138936d0012064c0bf840d1492037c27083f101ae217c4e844e1806e3b4a184c193084a103418484d19f0618d47bc430981d210942068193144e09c4075936d03261b0c0858a4901be0c2402090c101ae435a206d36d01d61b0c03e8819266d0fc66a390c28613010486c40e983264db413880eb00fa191426886f1274203a4004851705c6002c0029049081a3e147c38f590cee3842133d29901fe250400588190b1a28920c9d36d0d8603ac03e803f266e04b440c8a3081d71b0c07583f114023dfc1f884e126da1b0c03e853b15fa280408586510e2e0014184800b04421c6c6448a55036e16340c9862b04ce13949398a568ca303ac46644e18d86280429d807d0c8a23ea1f8d36d07e203ac2128f7e87e303ac7dd80eb0d86042c03e83f10072002474c43f181d61944361810b00fa138433f413986921c743b683f102723302270cf7106921c7409688cd0e2e3f6c3b685d31982145c51885790d52110c44a84e10a062d7233fc0eb0ca201f433f8fad1fbe21340228fb7194600e474f467f81d62624518465181d619140688a308ba71db466343f185d21db4527867f16ad03ae361810b00fa290413880eb0a76280432840eb807e1b0c52082710216) (q (ReplayFast.packedGroup 6 0xf7c2ec8b631aad035e0ba80d7094e35c40804175820200c403e853b0d66139441c858f09fe180468d8411099a131c6d98811001218c40b8c03d1e89035e080803100fa03ec29d86b3063a04d406b4101806214ec359831d116e46ac253914f00121eba07dc13901f616ec018853b116e19d407d8101094e4bb4018853b116e01144314101806214ec359831d09c203ee03e80310a761acc27288390b1e04e427f86011a36104426684c71b6616b4018853b116e19d403e80310a7620e4359858f09ca13fc68d86010822131c2668db310210316022912480634db401840b38c7245ca018c0b300621212059c0c50d6e16241a281010166020407d800d053a1b0c30c85030bfe34a207dc0c501664d6c338878481670d1401880b30012161407d91e08203001405940fb809200f478540b381d600c606280fb073a1adc05980311412040406280fb26b60e7435b80810a66149c059800b037628143c28a3907ee1a742ff8b39081903ee01880fb0b4605d40b88d6082eb03ec25c80b300fa168c06280090df204040dd82cd10ce26cc0ba8c3d07660c5c198929d09fe346c13f87bf0a2e05c48ef909924da19a401d8f3482e302cc004898a81f704040dd8031018a02cc00480fb001615ac0b885b10cea35822b5c031016604040dd80fb02721b346b040fb818a03ec3f34101818a02cc080856b26b61e14270456b8ad603120bfc049007a3baa080c07d018a02cc00486b702021c140bf86950b47168c03e417f80fa031405981010d6e1c14024919e8203031405980090202002c366817f0fce05c42d886959de200ec8cd45b18a66149c35b807d092a1af46578193899611020bfc0b3001205fc4bc90f2820301f406280b30b62138407dc07d018a16c440c80fb03e500c60628031032612e43ea80b30012002c08086950ffa07cc2d288048ffb1ff4402cf190076472a3fec5330a4e031435b807d092a0d1435e85a518fa3daa080c07d004a0e7404090851cc648ac81292250a2e040234ac4b9018a02cc00487d50016064c01881bb0fce05c428b90892446042c34a417180fa07cc4a087cf0b1a2e9463e817108d51a5617589b70d291f9e35b82cd145a219c61e837f0766221a3eac1930272488a0c9c0c50166002401881bb032628143e2c049007a3bfa3dfc94103e601f416684ff187a346c1fb87a7270a10420c9c0c50166064c0058435006206ec35b87810a4e14cc366878514720fdc2ff869d1672287a3d7c04711691e1635b82cd038a28b23c0c1f310321f3a0c9c0c5016600249ad86f90f3103ee062807d0df24d6c16688670f5e1eac61e83b301f61e0418b808f07d60992018c0c501661e143df800b000a00c40c991a680631adc03e86450de200c40bf83610a2e48ac8429225204a398c17186768f7f01f409c85b1234d1e16062856b0f091e5646782fb14151e160598751801200f477747058c8a233c1b087d517860bec3fe46f9900a1be2366c0b30ceb00243cc45b18fe6233c625837b0c8a1f5225cc0050165020603e935b0d6e07cc4a085c3139e32842d884110baa020445140b3818a02cc1ce84b9053a18e41ce80e981d2218a2f0c811044e365227dc2c5055d0e7603e86b7092a110422281710dbe273c2cb84fb195e023c02f84cb073a250a25cc0c501660a74431849f808e488a14ec6b7139d08f6023914a82030bac33b40b3816606ec33a80c500fa04042f0849f047a18f409a856508661334299829d0e0a1b3450b84b88d9b13341af840b0d09178608080b303760a7436687510bc21dce024916a8bc302cc0dd8101053a1b3431c85e08ea302cc0dd8101053a1b346b385e08d9b031403e8495068a290c25c45e18166031433a8101239e1d4414e81bb0afa05cc00690890bc2145c0f985910d9a04922f0c2eb1a6a17843fc87f70e4a22046bd8bf920551d460248e62853b02cc06284a7053a1ba648f8862820303140038589139a049401d81008d2b475c80991d120e619dc72940b38d2a445c34a89cb138205fc05981728d2b1a541a2817f09c112e635b8a3709711a5631c86948d9b031403e81f31282228c27f83f71a3602b40448d6f0f4e2f72059c0c50d6e01f4322836105f60bbc37889b301662f0c9e082b08d2b1a544e591ab211219d409280c50d6e01f4322836105c61bc428b80310b1217840248e63245619dc81246958d2a272a361c07d0a4e14cc3c0887b07ed1a56062829d02e519d633a8639225a19fe000894a8ceb003c8e7803b0f69037e76a86391ddd031606280df0326480c06f80c509a300244d0439d80fa12545d286030c12165c521846b016232ba06fc53f018b037c062839d032705c40c9439da4d6002433a40c5873a037c06284d1214a05c493582e50aba19d601e8f4a8ca30b9468844d181be0f1a1cec0df00fa031469591c0832701f424a8d0b174a180c30484d0820318d431c8ee481bf031406f82e702020e7416c819289a3165c2f88caf0012132c235439d93ba040606f82e7018a04042ae81711a2208841ce863922d60f2601e8ede873b3c7401e9222836b3b6401e914a824b14e48a7410181be0b9c03e80c5004a06d418a81011022002c1ce86310c6a49d493d903724ee1db435480051cf6042433b851709ca13a409288a30792265a1ceca1f09a216b41a2c39d068913460048992881b) (ReplayFast.packedGroup 6 0x3fe2233c185010e025c04883410036119c1514323830a023c0aa805b01561d5c0a3401d830a00ec76f8007003a0c8c236917709f2336428b851b064a464c31a878486472b2c2cc401d80763b7c3e287a1093245dc35d87bd08da001c0c287bf0472020c00e8e1d09ea336428b851b064a392a00ec06f01c60ffc20e8ccb106e20ec3d9887d0cde18c404f801b003a041c0eb87c313c6145c2a08ad70ace336449384f506451efe0038185185a021c02d93510af24b64725881f20191ef62368007030a1efc3de47c598aa16a44a847bf847211b48ac8b050f7e0c34352864301fa1da437f47bf8f0a28fc8ab47bd830a30b4043878500b64b5c2bc93508f43055402f84408f0b453428d91568f030d041a38adb0b523932370d3a30dc2023a0dec4cb037a05521c1c3830f0117e629e93be82f305e42a485f902911e0632186af061a14f49bc472982be0c040c28ae51c3e2432382c03d1dad1be601d8edc8de3145c66c46cd9dba21cc77346c387aa111235ec1850256120435e84990a811af60c292c504fe27d407e46818a362fe233bc03b1d7903c61728cad0a3a03c233aca35056519c62918668848711fc1218a3e8bc311fc45d458986d2143a161c6b724e614041618d408967096425945558b821b4227dd15f0b1245ac29f91170bc2013c605918309f619c48c28f97229e30340018d710af2390c355855511320b3c417834106fe1ca441d46718182453c6b880410aaa359c1b49357126642da27dc0c109f63e5c8a784011ae23b7c3558039007642dc4e78d6689f7302c8c1851b018240148a784f519b211b401b8acb1dbd0bce17984fa8bc3178429f460198be17fe3b387bd070117868bb8a45216e17847cb80c1080224ca2f0ca45007e42da15dca7f2626226400182ba8b1345ac2c491170bfe44fc85b891f009e461485b914f0c6a460435593590682160c8a7803f1f2e24cc003900509ea01c43a485e08bff162429f914f0bfe44b430089ce8bff19fc2ff46018d5635c22ffd15f229e390c20e80411f2e35c406086ab22be18b432385b120b6334c01d857917d23b7a2d8cc2b060a06146fb82cf26e9168e4a181548b1345ac2c49177148a14fa2c4d16b22ee14fc2c4858f925242da2c4c6b7229e35c42c480c08b1716342cb86470b0a187c3de4589a66e18b42c685970c8e161429484ff128116161ea85c1088115ae1ea843e8a77204c88c42e985d2147c33b41358c72140c29d81f90c6600f409a8f1c8a7718cc02481350f8914ce42d84688a4f145c96245038c7246ac03ec639132234ac03e44fd8c72399a266c3570ea6052225cc51f0b71127e2bf91fe891b0014040916b0c720204911440d8c7244a21cec55122ed0d163d0911681030014040899482770b9c9c64135a39e48fc4aa923882030ae444140fba24a455c4aa915081af129c8a74081800218e41e4407d80863f0a018c02902aa105c044818b1b9d00be31c849e805700ac0148d58805748b4014c07d006214ec0158941005212545d2839d02761042014c0310a7600ac4a0807d005204040148031005614ec4a081f301ae12e2014c031005614ec0f989410b861bc435b80fb01ae01f409a8001005202046508a6d0822063c34092d301fe001417e802f011a099414488f70b5900ae018853b00fa00ac1a284951bda2e94208862b027613921a2c0fb00560d142dd41a58c6a18e48b8402b805603ec1ce85ba80570e7403e80310a764db4015840d03490e76018853b00fa12543018a4b174903ee06b80310a7610d41ce81f3128203ec24684b9914629b2246c0fb006214ec1ce8941020201f207dc0fb006214ec1ce81f31282170c21a80d726da00a4431800b0f0100a6018853b00fa1f0c08d80290fad03ee018839d0a7625040f984350d6e03ec0dd80d700fa04d40968ca114da0204208818f11464b4c07f8001000a0bf40178681011a099414488f710210e761ce84b9091a10d41a289e6891b10d41ce84b9068a03ec0dd848d0c6a43f41ce843509720d149b68a21099a10d41ce84b9068a03ec17386350c6249dc02282d91ae513361ce8639086a12e41a28d70897312e41ce8639000a35c21cec4cd01f606ec1ce848d086a0d1486d89df001200e478744cd81f606ec1ce848d21ca4db491f80fb073a10d41a2812505ce287c16c88fe891b01f4018936d0a7606143e18ae5065e0c441ee83bb0766023c0438097091a02ea1cec07d00624db429d80fb03761034002839c897301f4018853b26da03ec0dd840d086a069606b86a90b1613946508a6d0822063c7d292d3023200bc0d28310873b10d41ce8124881b06143e18ae50232008418883bb010d0e76018853b01ae1aa42c584e5194229b4208861109fa3e92080c1850fc64e3a07dc43501f60d1408084e081f7001407d8d65020310d4080802b806214ec61f8c4100fa00ac01493b7010a03fa07dc0fb086a04048d5434581ae00c429d807d0d52162c98984e5114629b40c28948863b1f0c5728175865e2b3c188413985c62b92080c0310a7601f43228c41187e291c24e8617175215cc3e18a5e81f7001409280310a761aa418e91aa81af00c429d8139116e035c87980fb094e45ac00480391e6103ee01880d70a761acc18e8139236d035e018807d01f614ec35984e5027204d4080817501ae00240058c7318fa)))) (q (q (ReplayFast.packedGroup 6 0x5d400d812d031e15a42c183490db6145c08282e305462024407880b1aca4a8457188af1a1e0afc39583fb0cd6100a36dc583025a313c96b82e308da326c082456980de24e42b4936f05c6344401c8ee90446251a2b4c0391dd200040038e4d201e107427a8ddc803705d485b81850732006c28b8ae5159e0be41bd861d10ba081a00dc185073233543a087630ad203f43d081071c8610746ee801b09ea024480281150db5217614680868f43046401086db8c3a021a2b4c2e305f20a8c30e8d3e82eb1b6c88f8175217a15a428b87a105c604140c7c18f25fe1f6e6e484448f4300e41e3855d1dcd15a68cb90bd0b064b5c01c846d1dce21744664175a23e0ffc0c285690f42145c08281750f851e860c283ff19aa4b9c2038c8708da392c0478cb1103d15a69778d07078e0b8c2b446db87fe146c28591210f4242a449086db11362fe431882e3223215a60c28ae50f0a351407e85690b3e1f6a2a7c01d229e1ddc6f7801d229e37a429083ff0f7e0d9428d83410fd2094c57d82070eee33543b182a305420b8c15a81cd15be153c19c810301fa063c96d93871ae11efe1298afb040e14843df8acf05ea0dd41bd8185051a2afa3dfc25315f6081c29087770f7e07341ba828b07b60edc25e81f692a30bac490889b0d01233600388cc929f3ea40ff8253060218ac1038ce10c4a0aba4a6c52305d620d40b6494b9f520c044e7888b0fb24d8c3158d3292871aac4e7485f8a3a217a3dbc7b70d4e1d1a49cd0652242333c7d047c9a32e1f248ba43b981c60a6418a83b9003a147466a92e70ec60a8c1a0820b0472095c0e183f5223e2df4890423797a608dc10583dd06e924ce4cc836f0066061456d83990af21874247d2d705f2123a493c11b0a621f0a48fc3d907ca09ac57d490d9f3a00dc77248ff8bde32542d748cd888a326c6e4860f0be61202463c47508fe3e4a45ad1971b9645ca42fccff1242226a10ad04f042a415a384c709141e3e4a211c94f08451efe20484990f091e862c183491b891d3e82c906320ca21cc82b47098086178601b8edc8b9b148c2e9444993b2112207cc899262603e453f401d803a45fa1c1cd7d185e178200ec01d225901ce42f80731169009e29e830d13c6009c1c145018d5213a627f8c5c871f414c89c91591a0a443a00ec04900390d56359883909ce0d5439e85cd192d03360c28adb26a2221c1c78373001a0ecc06680fc803b00748b540d5853213ea00ec01d08cd019e7b58b2303e5007600e914f00ce29143a74067803a1efc8a7806701a905e629187a081ab035402290ac81ab1b7406a92550dba03540bc85011a0a37bc6b28643117d05e63b687090af213a4354817908891c266608501808a4102274c4e90e12139a033c7bf229e00742f880670002231c46685a507fe14043b388fb0d52361a280c3ff0db6140447dc5a509ce13a42b185490bea290a466c6dd00763ba2033c01d0be21b748a788cd118e00748a787bf00cd14d650691168a031aa428040678b4a019c29a844f0ece361a29ac5a5001a2fa41e386af277e14d4273856308aa10fc1ea89b30b31019e2d283ff00ce113c280ca4302f311b4970895c81b7139c27480db0a0205e2033c6db0b4a00345f485990d5226cc5fe84ff09d20f540bc8067087d23362f8863501a2465243dc97f09cd1efe8b5887b00021efc43d8001003a000c45a8676804f009c08148c781a236a245fc0d11ae122ee38484e8916b16940c280b904ed225e61e80d9028d21ee43d916a910f061456d9351071e016c1b983b5010d21ee8a7801d10f6010401d85871d1216945f4890e90f7011443d885f1b6121ee006867700e716944bf935100e6138c0b087da90eb14d422a485f8b4a254413b485d80023b9a00ed12d0cfe0072426c87300863e82416d3c117a1207e0c284bc8cef011433b44bd81fa041408d8021097a1502409c30d185a278c3218813251a009c5cc818504d1204e18689e3004e03f2402cc550b5202e200ed17f225a012400e47fd8afe46123f3c0911729098e82090ad003e42a200ec01d04c51f167ca803f21691d3e0228db084c7011485b401d803a452c8b48e3f00823e4c131905725a213d401d9001000e3b72131c01d229638fc20e91690e9e061471f841d04c51d3e0c285170a361f14572917322260b8c185823f167611b43a74263880a20f401d88571dba136426e84f50af2098c80047c58a2e146c1929172803b00743e247d7988a28fa3eac2e30d011f168a7894b000e35643e28e1d1c4e13d4659846d0c622b2c72247c58f8a2b2c5f4846d0af2287482d47c587a24b4427a8a128f430d1c2e9475795962042121c51b0485030e1be84fa803b007414c83ff0f421efc06184fb06fa001c3e28e43199620f402088571f2a3e7c3ab8f5a8f8b11b423f8acb121d1efe020803b1d111ef601d8ed88f43007414c83ff0e5213ea3c2c18510ea2b923c0cff9223e1d5e27a892c855b06140478155050e09941af83bb055913e69a081d0803b0074233c0411f2d030e0208f8e803b00744a5832322ee11b44a58007229e030c71c8e1d1c6a1e0427a823f1a1e3364171848e8187001c20e8ccb106e20ec41e884125421ecc43e880d10ae4b9c31880c322823ff46f08be88187001c025818500de119c11c866f013e006c08387c301fa145c17192910186) (q (ReplayFast.packedGroup 6 0xc7c4e042a985524b3422740fb844e19240fc8513222e344407d82e71bdd0bb669589da85533fe482782e9223d091e0c282a883db108c8b5811103da091c00688270c2e050c0604247892a1d5c00641ed8c8a2b9c5798d1d010600345798ae7160a091c6958645104e4ee430b82ed175207b41d286d905ee1ae498a42f785ee14b438041038c8a0ea429782f502051336266814e82230444024912c871f17242d541118222119c89641118a9e45ac21184950aea04441c785351b5d04464728155050e008408882648aeb108c24a8575001a2b2c50845758846162c24a800d06460e3c2c7912b0aea442a2c7c58f20b2341488a458f892a2b2c1e8801f13710e3e1c791248b1712548bd914722b2448400f9065064600322a7d16b188e108e02e915e872b168c472405d80ba26640ae801d053a006a04bc6b706d231640c281b115b6051c44b8591213e0e5430e809680bb057414c83ff00ba13ea04cc3db0131017602e916b0036057499b85a50b1d01760ae801d00ba45aa02dc05b030a2afc1548023084618ac51740a5814a0a820aed17f003600740ae899f02ba006c36e916a882b030c2d28be887871054431415d878605744ed43c382ba007406083c302f6143c1da854f04d60a246c5916a8a9f00741ff86c122d50f0e0ae916b229e0f0c00d44e39b5a290c2d2827710a22cac0a4934f09550f0e10a85f1117d057689f83c3003a03042a7815d0792089c88b865120b5113e8318651223d05761e1815d02eb00041e4415d803a006c8a783c30182153c0ae8649086a113c025800702f6143c11c834109c6162c3c685f905fa05d22c5c47500de392c88f841d19962cec41b883b008e0b8c3d9887d10c619bc0c2809f268a03f2271c475008e28fc45888630a2e15e40c2894909c5113e8a7801b001a113c29e93131ae1113e00d801d089e15a601e8ee6889f11d421a83ff008e218c18e81850a2e14dc51f8239105223920aec4752242162c7268569083a057459d8239089d162e000803d1dd115a623a8e4d007a011c6658ee9217e210417e85e5232d153e00e80c10786094c227c17b0791108e204818510f617bc55f80b109450f0e00e914f0036108c06083c322d635c4001844f01a24c4c282858d0b2e161430f8567270e0b4c016820b02f6081c3d3898d010d11fe0c6837488470f0c060842322d6453c00d83ff1ae203442c587548847007400d82530a42186c0bd8afb001a45ac3aa85f10f4e0dd455f802315a10fee2918cfe8787453c6b8801b018203548b542fd800214f43c68185000e2522154c09d157e0a0e262879a80b7061404e8abf098a016c251859b26a1090e2cd84a2809b14841b18253040e0fac145804d039905d637d8a6c82bb4484172906481cf16943b340d58d5203443aa858d0b2e13a42c240c38b4a290c13b8895095618349a785f5029211ac0ae86c6803745fc00d917681330fac178882c8037006c00e935b0132030c00d914f003a035407388631fea05d450e804720ad05d614c801d07fe11d44638cbb09f5039e35889cf003903563a788b501aa3fd44d187c91b8a1b34635817481ab18d406a8475050503564a191708133030c00d914f003a0ffc04c86b1060a1f4c431804706fa035204cd35b0132231c21187090486218c1b4850f02e902669ad809901ce218c7fa87c904874bcc023917281cf4d6c1b4818515b6051c2e486350b5617bc0739171232621cc8ca4099a6b611b423a917522e6146c31a91710d56039c4318ff501320aa44298341272a1f5415940e78d561f4c62c815511ca0bf414393c08187006c8a783fb01ce10d414c83ff0185039e00e824326b611fc14180e70a9e0f0a141c9cf11161aac11c8d870a3618d451f9194848701bc00e935b0506153c01f90bf2152090c85e454f80de0ffc10a803f0d8217a2141c3690fb2273c44586ab0506252c48f826b07b60f049a5814705c2057431a890c87f73e5c00e801b086a0a641ff805d09f50f0e9ad851b19b218d420384eb09ea0f0c41e86ab1b3e215c9ac835d07f63f843c08951201d0fee1678899270e0cc418b43c3a0c2464c8ca8951223901767d4894f04a60e1c103888b15f633cc244828d00ba02ec7ec837a8037006c1fd83c2884745d4426919687f7007400d83b9079b4d5c40843b99f2e0afe01b8ede842b248c469414397d2089c22d817b02862ba20c7c443088a22545aa84aa8037006c8bb40e3906a4a5200dd13f0036453c00e80e30a3a04dc431818f06de00cc290823922d611d43e08a1d114a18d4318876b0af244746649118831f006c071916b1b964612071c01b01c6063c82d801d22d611d4499418f803a038c3bb905b229e063c0238863003a06141cc8475222e357410a8ae50a2e1ff496b421585c60be41858d1104360dea0c7c01b22d5038e00d914f003a038c0c782bf08ea011c4318033077208e410a906287730ffc0c2836f00660e6456d861d0af2168496b87850a2e0cbc3e142bfa2e6444c131c5e51082216c43583fb1259063e00e8253006603a2071c01b01c6453a0bac9bf0c620f1c439916c81c746146f7887322d5006e8a78daf003600748a7801f01c61ddc88b40e3a29e006c09b80e3003a0ffc2a381750846098c1e690bc82eb038c00e83b9079a37ba00dd14f1b5e00748a7854f1bd2006c0278d648037) (ReplayFast.packedGroup 6 0x9fa0eac1d5190a0ef427c444d8146001c226433b86760cc40e6444d8b1611322fac6392392012490845eb8f16097427c45e98c6e168e31c91d300763c8a25bc643185a278c581824d03ed113633182738036457a133c1950139028e05181ff1a56099a0ffc25305da253c0ff862b0a42081c57d835d19e60a341bd82ef160209cc0e6426784ce028c2b084098fba108a133c0a30ac2108c133856100f1099e051826707af094c1058afb06ea0f6c1ee8ad1076e1132133c0a30eee099c25b80a3086a1024290834107ae496c6e590a487af15fc43983d7212912de05187770146099c21a840904ea14841a08dc70933497490790a708ea4d52133c0a30eee028c13384990812026c2908341096e493c90185cd2131102612985610812061465e8087098a128c30785ef0bea133405492c48933026c05187bf0eee126446142678146099c6e387e884cf026c2d180a314a2094c1058387068211b41338639243e4d548ff45a381461efc52840a3814617a42d1807d8c7201f491145e9988e028a2e4c63913a5168e051809b1a2645fa051c0a3097b230c8af42f7803644dc8918b19123a0b8c6289050823701248ba40a3897a046c2d182f710c6011c05142f78b46046c25e82f72155168e08d84bd02e5163e89e917522e6146c62744bd8b1e236425e458f823612f42c3c049035114be0249228897b45dc896801b097a2c6418082fb06fa18fc1308cdd0f760a4e4e0852f05220a4c3c48086897b006c08d84bc874f1eec31f8261199a0e9c14887fa897b12f42c1cc13138112f658c82e32306146c8c2853f271a45aa08dc179097a05e402e88d9023605e402e8639136d046e0bc811b097b230c211411b82f201743ee811b097a05e402e85830b0e00042c5c639128a473a2c3c00d15962fa42368579143a263a2c1c17911c2017225ec37d0602061425e87288a5f2f0c41542e98fbe35ea08dc17902360ba492b41798c7e05e2174c05d023601e20bcc49b04c214bc5cd411b813612042c1811b0002026c0bc863923e2484c811921f1cc2420c174921c82f3026c31c817915962fa423685790b0e421c91a923725c247d22c3ca1d25b242420bcc6390c664bc448188f1211605e492145838236026c44385790b3e1e1417188c3013614fc31c87dd2482473c546923e8237026c08d88c283d3431c11981e9006914d6241837a8237026c08d84810fba126631c8535247d1206321831f0a71113e2cf8584873b17ac235844083db335c65481d519b642ca08dc09b0cc6061424c859f0b2607b4409881f05ea0c1c24088e10b0a046c22787c325b61e5c6c4853883db026c0c284990b3e15e40f6878505c60bd418385830902122421d83e50176021c44988f7073a23dc31992f124f6481c54692788b0707b41ca861f0d7915d601d8f188a9f14745b84535a48247dc42f90888a5f022c37181d08a5b2e9c32e44e3810e499405d88310399126605c844289030dcc03a44678b5e184424c8a06889f1ee43c18146884f183430b8541090104de19981f70c4a0b841498de281d3368c0e1409b813600a433184228137198c04d813726b6198c07489290cc6109c85b4137a25a04dc3b942ad80921be209bc663055a013c88b86630136108c15686b5262903a6213842301d204dc088442781360ab41928d9f1381080e1b486b1265e1f4c0d882ff04050c9631589ce86470da49ac862b1a150ab68bb912d08ce1ba48968049225a108c1928323055a109c498916a884f445c8c184158a3e19a2156d05b08460c9404d916b092a0ab2191c09b201e45d48908495047e0ab483283231262465a191c86d09ea4562156c32305590ea60209128864b026c21193150d56270210cc3971195080e16493c10c3a086410142ed84a6222a099cb9d0891026e2118133091a026c02782ed222d04ce09989db0649065e3228197052621a2192c09b064a108c04d82ed9b562702099c42305da026c1d48999102204cc00643a99a560c9217bc04722510bb604d82f705da2664192d16b009e445a17bc09b08460bdc186cdab13990bde21186451a161dca176c09b084644b403d87728553021405c42518c8a342c8b541ed8c860614186832516064dca0cdc029082a138c061409b80ba026c090c02922bd026e09081ed013600fc01c80011d11026e2118121091a026c09bc495088a326c6e484110be63632090c09b024204dc7c6803f215904de090809b026e218c01f80471f2504de090809b0f8a0484211809b033646140f681370e2e00fc01c8f8f1d12089c48741378692160c5738af3047211b4458803f1f1e3e7c09b87191ecd07b604d90b68337048404d819b008a24920cdc58721550486211809b01d2044624a86031146372207dc863008e0114894409b822203ec21191850136123409088111a8a050c1dc412190224d5c090409b891a12545d28c470c0624c42bc859f1256104429f8517013613748bb409b8a2e214c9ca80c12306026c67f8bf90a5e0b9c82741219b5a2b9c579819b04a22d7c6a9837b084e048207dd13f084607b4088802b001a0bb48c282a9008603ec7c78f890c6218d47cc8f9d0aba07741738f9e855315fc70e8e3b034e18c431a88551c8a3924457850f03ba0d044f28e4a81f707b4211802b022200341769185102205ec287822704720d0407d82a90c82))) (q (ReplayFast.packedGroup 6 0x15840f684350052016c13a85210682371c24c928084a300a4461415d8046236402481ec804707b40ae80231331057600d802902b907de04d916281b71acc01488b7142a169c4ec873d0ac6058c3ad80db0a2907b640881f7003607b43b285ba83db20440fb801b005206a40f6422b830a051a0fbc01b0dba07dc31b853f003607dc0bc89ad04560f5c00d8179045614e431c8179003600a435485bf0c5a1d5490a9241247616342cb85cd0b0a13a44c7422b8c7200a403985f1148618b423686a900c60c6484792e1249507de00d802902f205760ae915e82c722dc50a85a7030a267429b852b1306058a0f6c15d22b5021631f827a809b01cc47d401b809a006c32289f9009a006c322931703da013400d80851b5604d44ef41ed809a006c32280851b56342c4b14085810a013400d8d2b061902160248084814f026c8bf408584a2006a035c09b22dd006e026801b0ac201ac04280a703da23ba053c01b00d615840fb406b80d6006c408804d0eee07b4053406b80362044026806b048e07b60f6822a848f0c648af422b84a614841b2862106764c243f4862b04de091a035c51b00362044129804d261208ac035853e83db094c98487e90c5614841b28afb0eee1d640f6406b84a600cc431852106ca18841a0826100062c0417182a31afe203c2c08ae300d61362130c2530066218c2b0805d0a420d94310833b02f64c243f4862b001a0984137c2d32575098631b804724d1091e129852106ca188419d93090fd218ac57d875906421b4c09b81cc8457013400d881104561584129805d006618dc123825302f600e47a4422b8a42094c984817b0fd218ac1b28afb0eee08ac3ac800d03db07ac00181cd17960dfa00dc01b009a07b431f89f883db006c02681ed04de09844e6426fa5e207b600d81ed009a09bc29c826186fa312c35a84af00221d6413083e5274a1b4c1538483026e4d7a137c1ed04de01240be426f803609bc0f6428b8e661e7a137c04d094201140c141ed83da457a130c37d12a507b602e863f009a27e400dc261003607b4895863f009a4cec47441ed84de098400d81ed009218fc026933b11cd09be00d917684c3006c20441f78aa2021200dc53f003612f2011c2610f7609bc0438023074d006e00d88d9009207da139c75d256907de00d81ed035101ae275801100d62614812401b83da204400d804d225a2c643dd826103ee1ab466b932b0ef20fa43ae873f06b605ca0fbc1f702e609843dd844b04df18fc130826e83ef2c64171863f04c233743dd81f70d320a2c3448de308da01248b986c522e108ae00885070a1216142ce86c282d305a4036c0b700d907b60f6863904e607b402688e10b162b2c22d822b024909ce13981ed009a4cec31b80450c72474a139c1ed04e601344708d17267621c2139c04d03da4cec2f4426f830a1faa123c63921d507b60bc8272827f026c8a9411b8c4e47f207dc09b2321028e2bd9328813b146c28e8eb8809b0274015809d0fba013404e84b710c6011c8b4409d848e18e4026809d10c6028c0038047078502766238247009a12dc04e81ff0c7203ea04ec2470c7212dc137856103da12dc0268ff504de2c6417188630ac2046c04e891d027e0bda04ec863008e027208dc561023512de0bc826f848e18e4139424784de07fc026824701451136024857484df013413780a287e3011c4ba4293808e25e2137c3d7048f001c107c15f03ab432c01c8efe82bf011401d8ec4828343bc02291d6827f01248ad913d19a2415a04ec58f22b5013602680a3013a311c09f863905da174a08dc11b226d04fe17680070253261c094409d813a028c026800705da162a070c03b239d02760518007013a01341be80a302be0bb407082610c7e2c643dd8cab05f60a4a070c01b055a449a04ec0a3009a0bb400381790036153a026c04d005602742b0804d08110276026802b013a0134051800701c10276026809d225601248b440e18c72473401d8f1a813b01340bc8408810b006c8ae404d809a34ac02680850146001c04e86390ba5027604e80e102533bfc01e91ca81c306ec2818574813b27a48a54085988e013629f80850eee02140518003000e091c1298561089a02740c48521009a2bec1a0813f06f609bc27580e124be185484b40e18ac20fc2042c0a300061134051808503aa001c3218579014617bc25b854d04c22c643dd84f905c6075c0b7814101c20ad414f88070fda04a42a78639035e3c5c10791c88a9f24ec89341298a9e17ac31c907300763ac2070c1790b56185c2e1812901c117ae828803b1d5515361f89256896f061425b41d58146001c22681d50a9a075422683f180f201720eac2610c7e07540c284f8810b0fc404285f503db449c066c04922b502161f880a3019a001c0428cd70f1605bc321844d0bd601e41308b1903da0b8c23685f88c4b237c8ef45eb8146174e00382ad22590fc60518007010a113460683f10a9b477401d8f2c87e33034240805c810b1134042863f24ae162c02e4085819a11340ea85eb04c2021422283f123ba012492843f187e2138e31c805c889b028c22680070006091c3bb844d0a420d0431285d3118509be2a681cd04de0cbc070409d84a6027455f84c509c5174e31c89ad131e490428d85d28c4b198c00d916722ca41543e685d28bf31f944c745ef8bde) (q (ReplayFast.packedGroup 6 0x3b2a04ec09d00763caa0b5c3df0b95054604e80f102a23c4c79587931e9a0d1c020816b1d2a011400f810b1d963adc7a38513047e061e9668f4a82d701041a3810b00523a4c7a08495047e341475a92cd0de63d0a0a8c03b01e33c1c0b5809d00b6471c01b803923b6369c86891e31f66007c24a80cb20f1027604e8e090076395404ec187013a002c0788f070dba3c4c20e804902e60bdc75288b7133a145c11a8eb281e300ec0c3809d238e10740058151007a0eac1499017133a22dc0789074830f061c17487931e0e0ba601d818702d508d617282e8830f02740c3823507fa380c70680411bf615cc2d28073181a37f46828e0a846b061c04e83fd1e260cbc2d286351486039c186846d1eae3d546658347046a4aca1fec03b030f3c1c04e8151807218d48f580d10be24342078c2e50a2e0ba204ec09d05aa0ff204ec3fd0292002c04e83fd030e054420e862109ea18d40788ddd0a2e18c401d804902e60bdc7598f331e6e06144d841878016188427a818706850ff68f1809d1caa002c783816b203613d43138187883a339462a846d088e332c95883fc8197061c220409d813a0524065409d813a0544065409d813a0d0c0654573808a37fa1a1c03b065f0114765409d81960274188c03b0f250276065800b013a0b5601d8e08813b007c20e862109ea18d401d8f491e9a0d1c0208ddd0a2e245c0dd809d18263a547a38eb715ca08fc41f409d8a2e027474e8185258a1f0c5728949065e15cc18883b3171d032e8f191c70196189c78340cb9e0e032c0b5c03d23bd032e01b800b0196395400f901b09ea06ec20e8ddd122e145c6d38d731f6605ac3529079030a1f0c4a487690da905ae83e81850f862b944a48769065e0c446c4816a830f114c1ca40cb856a002c0c380cb05aa00ec0228ec885ab0a4c67a862109ea00ec1a182a1179220240228579254237fc2ee8cca8197061c065814980763cf2065c1870292032c01d80491e21032e16a84f500760bdc02480cb068e3cea16ac00b031300ec0248ea48293061c0a4815180763c4a0a4c00b003e188427a803b126a032c1a083471d7618d45e082d51ead032e15a82a11792203c2bc8721019605440a68149071606241b9462180763a9a0c3c2b50016061c3108f050072433a310c6211dfa00e486446218c4213d43138f0d18923b02313c03921a1188675080391fdd061e31091c7001617b46b982d505a2061c8f1901b01e241e20c3cbc10f0e061a310cf070c3700dc7d9418786f6061c03a8c4d1231134e22086a309921a2a07ac64b01ea134a30ac043007a3a72309c2e525a901a603484db21e517e6497864f100218648a28b388bdf0b9468342c38c3a0b0a141c08f0506021a161c20b0586081a2f6c41d1ca916ae4ac889e82c304548bc411395b6061411581610b5617b408985ee8beb00a490a45eb9b7248522f4c0291b7112de021803d1d29101621a896f0809102620484b71d1d17866ad85d68ba72f9c91645cd8c5e48e22cec97309b90bde17b83aa89af135c3a3458f809200ec797458385ca160a1dcc03b00923aca149c2930f3243ca1d5c3ab07723ec22c1cd070a3a153a2bdc2590d150b0e10b836306f50446014811084fb0f8c16140f981f222e20f3c1e704f915160148544837b187c0de40678052019a0bfc17f0d2915d600d91b88a6725dc8bf451f80524a3a17bc04105ed07de02e81f685e71a9417945098c3601f21e1c00500f90afe02e916284c3098403e4023804601f200dc01b00f9098e28d85e50a6503067cb851f0182457c13180a7000e0afa131c2631382010c085914b0c7a367c89e83c3182645ca1e1c2e7147a1782131c10b0785030606091770a3e010c13143a9809e45aa131c07d0aea098c1d488fd0a122fa4565857908da4b648c1426387fe13ec2bd914b04c645ca2bdc50b230515d62c1805c8a9f2b8c97786128a9b1ac44e74215892e1112060c0c10d5227020b6c16d0bca2102060c0c1008244b4021862d22d64d5c2f882148a3f01f488b45098082374a281c61108d513e6014925a89d300a446444d98052493a25ec325079912de01c8f788953010401b8f0a894b17cc0cc44999b3e14e21e6cd9f12c501f603e83cd1f2d120629187a5115901f603e83cd09020104896448184820172225c5790619102601f8910879b0f34484427b8eca09ea202c03d1d1d0f3602083cc87af1a9c2d48ce5256e2e740ce43cd91b2010c03e81a90c720ffc47086c1006e3c721dcc0371e050e9e46e889086cb39dc20e922a80fb01f41b283a7224e01047c843a780fa0d94120842286cb0e9c03e83b9000e0d9412083c31f1601247c943c380860ea21b2c09b06ca45ba1dcc3a7021601f400380a6874f01f41dc436580863e6a186c6a911762ff2120c25515f22b846dd8241041501f6461807d12110bde0248d6280fb010403e8908854f147c67f407d80fa236401b8639079a3c72151c4a9094909ee5ce89d884eb026c80440bf8c8602fa137d295080a395c20e91d080ef18cc03b426184c21204011426180ba008c9d8801a83db0124382415d918607da06dc0030135016e01491da8047006c011808503da008c4cc801b01b62042011c53f0036008c128815d03da0f5c13085210682158400d8029086a016c129881102f600f47a38f4b0b9a3ada130c01b02ba) (ReplayFast.packedGroup 6 0xeac20c84b701da0ff411080e70376137c0348207070a092400281f587c607d226fc0ed07fa0884073800b05b2194417182e7044200146d68f31213249ac01b86a51fa20b0c6ca818515ca0b44389875f06e2329c36a44b7875616b220cc3b3075603b407383fd0b5a0b641738c1324d50ece0769203075703b40b883ab07fa0ecc16c82e305ca00f478e8419008e3d1c23a84b71e7a3adc7658ae509ea1bc220cc0050016039c17281bb0d5203440238647096e3adc76584df0f190ece07380ed07fa0b6417382211182304c30a43ab807a03b478943a5844200441d582211bca1eac8988dea862f0b443898d3c82e305c401e83118c623c7211dc0ed13e5039e005866b001208ec18b80ed0376039c08589fb0442081c10482dd0492180c0d1886085bb081c10483b504d60a1448040e78ce2039c16e823b062e0884104803700720c440d18391088623141f790fc862308841038b390cb60a24400825b14610b76073927701ce18c491e40e781ce08ec18b89fb05ba18d490a42dd844208241a08207047213dc0768311057a194431a8d0f05420b8c40787210a9e330c28b881b21110aa61b78ce50b5200cc3cf818f04ae2a7a073c0e704760c5c076800b037627ec325824b8442082410386dd04960aa41d2838516ca364a154c2a90335092e36e8221042a15541258617148636b416e8b650cb50aa62d282770552290a073c5dd0c6a08ec18b80ed0b9a088478e91f7040e082415e823906820a6c01c923f01ce43921d2c4450442081c10487170346092458e424b8442081c1c2800504960f8c649896a86d7315467285a906de00cc34187b6842b165c10a43438102396a18bc5bb00120c5c01e8f48862f00f431a8f1c862318d48fb42c1800239ba11dc00903ab0ff4076c00b03aa08ec160831101da0dac60b4311859a208400480f081db002446b823b01da12841a1418986f61a6429640ed800a002446b8293062208ec3f9800b03760db403a816f03121ea415a935d05c6324402480ec862307542c7418985ee0db43f98bc103110b0611d935b058226ba145c28b0da50b0611d82c1094200241a142c184764d6c18841898fe64d743d4836d00ea0b041de831681db00ec226818919d63acc0768e06862326bc4fd823b0f5a05ca11dc23b06221aac166862d04be07160e282cd0d56219c554832f0dde4a7437e86d2865f0b3455488670d560dfc37e83a50c2e4e5a188c23b03aa002c0dd89fb044200243ec80050622081c104825f04720d7419783b10372075c5988339065a0a140e28845255609ac6f88663021619ec0df84450ff215e49778ae307662f9c2ce86350b8610621d9c7d908110ec616083b1125d0cbe12f8221040e2454124861d058207146f885d910024e02188c23b13f608843ec8009062235540238d608623439401c8f1c847700141d982cd0d5608ec18881d50016002431686210bda478c433864f15520d0435581bb06fe1d243348647203613d478391ef006e01c41978fb28cd3042c8ed464f8c82476a2f6c621076608ec3278867059a002c355862d0bda19a461586ef253a13ac67890788cd317b480d84f5122e47b2327c23b0c9d188611d91ce8767235c11dc009001618843348311047619cc4a2886705c600ec0858f47047e01040e187f915c6069c74a832f8af2180a11dc23b0016188211dc673059a1aac3348311000a219c11d832e872b3c5c7908f25047e146c074432f8376251427a803b0356382479592d10c5a366c615864684772aa41d986ab18260dfc020839106ee08ec01d8e9484770cbc6068b9b093603dc11d87a708a627120c9c39503260552339c03b0ce310c478e45b3883a245a233c32f181a2e6c29285c50b66119a2cec1a719fa167490d466b9aa2409a334c00903aa0522327c1d523c5192e5f392328bbb18d491641d58d6e07544e785dc8c9300a4024924e8c5f012401d8f288c4f17a42fa44df90f6061426f89608bbb0c4452281d486230024312800906210eb61638acc83ab17741d681d50d6e18d487e82cd038a09c22eec3ad21c9172e0148f2a87630a2498343ad83aa2f6c1d881d500121adc2e58867059a30f40e2825f06ba4a2c190837f06f612b410b8f01075a37e22e5c03900123d221d8c635001207543d7803926b61aec35b8f19266e097c613862f1e3e08840e284611672196c160825908a617620eac00503aa002436e829283ab0ec40ea90cb1a9606ec2e541d5876200240dd81d50072172c78441d58c6a0ec400481d4876317740148009076117764db8009008a18d42ee841d0376189c331823f008200ec7688e8710ce0b341718c3d25222cec1d983770e161fe4236838d186a022c38f87e68c4f0024020803b05263b447438ecf181a4ec440c45dd837638cc2e5c867059a30f41d9837707ca0f8c1c681f583ea30d22e1d03d1c463fa420e8c33181640fa223c9c906ed0bfe35b82ff088d15ce289802918b61f3a2b6d229244a19c491545139ed631fc03341f39efa07ca223c35f05650ff6002809c875705ac6f543718d5e14f44b0432f89362e6c60681bd07290916122903885d325f483a423580763c3a0a8c747033e052a078c6a70c5a1d64008816b1bd636cc0db86d30ada143430c85c306e219cc664409d813a3c74070809d81e2054404e8311007601040228e9500f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c07e80910dd5027e16087d71cd1006611f8633009601bc4788e6d01f243b456581db0a2e11b465f87c30ff21fd4083871f10fa006404f866e8213491c4bb8be9120a2b2a069c4a712e6034c11f80f90212076c851846d1596241c20a85c8821338a420a8e6e81f323c47368acb03b62602069d247211a25dc73582eb1596076c47640c9894e032431b803b01263c947938f21072a3c8c28d823f008a0b8c44c8a3f1d8a45e4006846d00420552064c4a700763c947938f21082a3ac2063c94508022382051c987094e07e404986b118161f740518c2b060a2f841c580c901a603e44a28001084216c4952872281471ac40378093128a000403c823f09fa076c65f80450ff21fd4977871f0e421c94571887d1d5227740ed86330c6e012c253851d214611b423d846f159632b40638b9709ba17246cb841f014503be04989dc819310bc8bc8376818f042419382e3055e26a407782b50192031c278815881f330ac5f080f90716259207ccc2b17c206141c58878809b01348fb409d812614fa026c0e7013a075425380f9009a29740ad815f008a000425390ef1c5e43a40ed823f197e1fd40c1887d0e9a2b2a0afc04521d9056e3548c0d09362e6c2008c5f0b2e163422a85bd09fe13940ad86c8825716142c683e0809b1aa407c804d02bd03e60ea88c302e611340dd80f903aa129c0f0812b009215b4842412b936600043548099030a258428b85370a5604ac1fb9179015a0b8c0aa8211010d07862268001037603e40ea80530a5e01247319025210a076c412881683ab024c8a7405380021aa44d9818512c214dc29583f7015a014a058c3f70162014a073c09313dd02760ea898703c208d404e80e683c3075435781e10a0a0b3c53f8003095a0cf436a41e183aa0bcc4c386af03c200049cc84ad2536057c4d985a505fe03741e7835307aa0fdc1bd843f0162131c0458285006907860f0809d136d0786049800c83ab024c092413d8126277a076c0931021039e02290da813b26cc2d2809d079e15aa04ec5a5079e21d2049c009013a075409e822104120d0404980e7040e078408581bb076a03b400581f5062e0dac135828503720ad40ee823905360cb20f0c1bb001603b4073809d027a075411081f5012607841438d1105ce40b412b9034858707d418b8221000a0b6406581851a8a2d94266843b16c50a1e00581e101ce027409e81d5037603b40fa831705863a9c01b8f6283c3024c09e81d5044207841438d1105ce0cb67a580371fb50a1e04e813d03aa08840738005037603b40fa800b062e024c0f08651040e08241da82d9049236b41bd82d103720ce41969179143634420f0c0930016039c04e813d03aa06ec07681f5062e08841038209076a0d0460982c30e2e09ac142828903722d8c15a845303ae0a1c27a8bc90af211140f080b8850f3f4c01b8f3c83af0e9478e4093801603b480f81bb01da039c04e813d03aa07d4005831703ae07740858221040e08241da83f5000a47dc1b5826b050a0a1c14481b90cb61b3c90284f524124834789920f1cba3eec3b68093126d0dae11080050412180c5d282d9028a114c3cd8bde83af002c073809d027a07540dd80ed03ea075c18bc2210412081c6f2882105120b4498341d7837603b4073809d027a07540fa83170442081c11c8209240248141b581bf03ae30d40dc82d104b24c1c32382890d9618b21b5c7f91242483218bc13d037603b4073809d03aa002c1618f13006e3eea161c6a503ea0884002820705b209246a28dad1a760b4438986d503721434653832d0c1e10ac38041f58442001410486dd14ba4c841f281f484af0274005850b207504f604e81d504ae039c18b836b027a1a9c0ef8384827b0dac09e809d062e095c073800b05860ff21b5ca33062f02740ea825701ce3c741b586a703be0c5a1b5cf1d013a095c09e80e700160e94161c0291a162e943048c3b08d6187c19b42a9821648ea12bc13d03ba039a09ec09d03aa04f411d82571e8a18c409e81d5013a08ec78e8257807209c211dc36b055104f61d582c3027a027411d81d504ae142c6ad42578586095c6bc4311807243b2161c13d013a08ec0ea8257247e142c2eb413d858604f404e80e701a217c41c2413d813a075407380d10be2095c0dd8647027a1022161c09d0476075412b82c3062218c479f850b1ea10c4678d850b1e490b0e073809d0476075412b80d10be20b0c1d986311e9e3d4c7a883111d990ece04e80e701a217c47938f211d8a3c94188c3490bca22cc22589e48587075404e813d0585095e188809d01ce07541d983fd04ae0e121fec631006e3f5a1d9c311013a0754073803921ca095c1d2c0371f850e16318803921f10c5e01c90e4858737e476542578d4a0b0c103820904ae09241ab837b05a21c4c3698b810f3d0b0e352821d062e0b0a16cc207070a09240fa41718c3a023a09ec0051229027604e813d0012002c04e803d1d4d027604e83a5076605c417382d882e303b40b89202874b05c41d2845901cd0ece0b885ac813b002404e4187910a22cc33687270d1e350a04ec0ed091a02720b8c009007a05c407683a5091a039c04e822103ba082410383410472061c7894171801205c2188c3111e890eae6db9214874b00241d2924f074a00f479543a58016039c07683fd07560e9425b43ab8766) (q (ReplayFast.packedGroup 6 0x10fe1e18e1886fb37ec74e8e8f06fa3a120f3c86703ce0bec421442f9d2a00ec7d943bb87764d1a1a6d29f06990eee03e93b7077609a41148900885718d47e1437d89ea16ca16fc1b9178a0df416f44299a6e2222210c1e5178a06e220fcfcf173a3f0c7e98fdb083e146c1e18e1917ca20ba20fc4eb09e600441ac441b86922974197435586f60c84416434986aa3e9c518807d06921e544334355812627c21a4c29906aa09e47d380c91f6509e6354807d0606219c166827905f62aa43698c2906ee1d8437e432f9f763dfc0148fcf0052002c7b1832f001e10b420d83491f8631bc3188fd706aa002c0498fa70012059c74a838102a60de4501441b86aa3f72197c0051c310c0e3548867059a2b3418182fb065e079c421435995fe3f221aac359173a0d521acc41f08360d641aa807d1f8618c47eb84490012136a20fcfc30c623f5c45e8a3088371b747e84359810a0d567d383518126129c0604205876630040048221040a0fbc1fe800b03ca08240dc8c4d05a22e741a893470e660d542e9840900d211142368db919da32ca102cc0106b208121d0c17900f908166008205161e0e8220cceed006e3e8a142c3b5050a09aa20ac0331116451a208cf0f006e3ee2205c4f51a990ff6129820687f300241d9424f8402110422286550835068612781a106f60bd41fc430785ea0c1a1fcc63f0342156c0e943f5807643020b1c3b1051a1fea029c5a7142a26740b1898300a50f4e1958dd4876323945bf87fa84ab11ac0af421184aa095c10842819802097c467869084ab0ecc12a8af918e20e541058b510502233c1ba425989523ed2028c0510412082c1128258872b0ecc12a863f17462bd21c0cc011ada0884103820906a20f4c0f281b905a217e21a8c22110962ce2108c3950c7e2be412a821116a20a040e7840a823f06e478083b082334cdc2cb86df06a21a4c1c0861f090e1b4432684cb099200d408c860b1816047c1fa411986a23a8c08c83f5997215ea1f6d0f900723d121c0d3370d3e0e0435b86930aca49cc01a42db99260b6a1f0cf21006e3f1a191c32302210f3e30484950c060c8c64d85af082217cc2778bde85e333bc0aa825b181a126c10a86e101161dd4158855505e24df2158c2b1096a089430e820a8563081c2da8208805b12d4105802d05610ece03e877703fe008a1d2cc01074908465d18210831b1cdc39a872d0319013e049804e8757026c88d43a596ee0d661ac93bc87371acc1cd8c7d09cd0e6e35984e7107231fc8ec43958ac201f21c5c4a70126013c182912883d3006c35b807d266e16342cb858524e615940008179087618b40f480b7184600d20f4c6590cba0e6c0f4438598962052183c307174d0dae014800500350d7613081ff00f90cf600d910a8673376c234430581ae0c9c182432d81262662193c4a701260174060825b0066266206bc305002f035c00b832685f3024c6ef4017812610d425382f9000e06d404984a701820be400380250c6a011c01e88631dca077400b42f98126129c04d8093094e030401282f881af0cb404984a701ae461c04d8007007a3b8206bc6310126035a196c093094e030401283278e3a0a6a182c4a705ff024c89642f98126129c15f88e3231e0b9c2ae82d9807a3b8a160c63901810abe14c80c882c3096c460896d0ff62bec1b1828d06f60be40b042638c56379a12bc49703c3167c22241d581264524253921e80a30d441ae84b28033078404982570c7a18ec31580eb102200646ef86391ab207548b580471b6201246b38051139e4614131913e83ab024c31c80c11ab218f46ef863f086a013c0aa8c0d09f646143c78d6680330784049881103aa1f7400c81a9055e473c0208fc30802162a157c1d503c21f7400c81a90c7a024c90a863b01d618ac0aa850b1f8647dc01f89cf21c9006625392410c7a024c90a863b01d6146c408847d1f86006446c88c10277089c4c94019827600620eac1d503c10a6e049915f094e49720f0c63f2356078431f829b1aca13d44ff429b8c7e35940f082af053624b442992a1105e33e2157c63d0c7e46d214dc63b0c7e4702143c0091379078631f91b882ab096c4b681e1050d017e02f8154850f126c60685251a01095e31f823593de088e04984e08423081c345828f09a507865cd849b181a096c46087390d16022c32a886e831b082c222874316a22a7a0c1cce506de00cc9bf842882bf110c5c9844082b731b422140a9815226ec0d5801b0c861424014826111910566493844e828714641fc41099f5600dc77c41079b5a2f0207ec0cb030a11b41f68282815306ac01189bc810705ec6de845b17d22b2c2e38ae9028602a404140f981f23ddc01b8ebe81f300e427640d39886034a074c70d09fe1a82069c8c112da088c2a540c9819218e404f80c9128a23440249223092a2b2c47040c9812644fc04f809301820324085849501a62b2c003809b0a65034e01d80931dbd032604980c901d2001c06940e981260ab2069c09b009245ba064c09f0c7a367c07340c7812636ba051c60102b5027e00c8639012606ec02484fa809b024c6ae401991a20274026801903a902465d782b3020a2b940c68376803348542538987014648b406380c90002034c3198109047e011400c851b013e076c65f90a30ff211b438f8acb0b92439c074818502aa) (ReplayFast.packedGroup 6 0x24005819d236e081c10484950c062e94124808911462d0c0888caf09c24d6c1618d5e833b00242b8417f937a08846af40f9818203e410f8fa7021300dc77940f981823e9c0ce80f9008646da07cc10b040e082414280f91e02179a07cc10907de03e2084c207021608241428341047206840ee81b9056a10647d382a1006e04243b18efb1dee1db40c3817e8343042c16e419d801203020cbd30306ae2dda0c4c0c1181a07da0bfc6311de905de014920082df00a48da416b9802190c1cf40d78c86035a0a6c0c1004a01aa0a5c0c1004a04fa099c17b1b162b2c33d80828247024c0d4410387720ba206bc21d073d027e175852317f1021627080c911d501ee11083fd038d01960378065010a1b741d2800b00f608846b6831708c208142108b7b039621146cc4085801201941c0863107d901ee01f827080db31349a6406580de00242044059831e23fc2208dc90b8a140a02ac6bf184e3daa029c00b062d00561fa8ebe8027024c04f912280230044029805500f60054253801322d60ffc02480d68027004c029853e80ab0d4400a40538126005600883ff00aa052a008c10300221b74036801100ca1b74009871d0126129c1a8812307160a6c00e8053055a22dc50a85630b4e001c02c839b18fe31ec2a4401182061c74008829b23690046099810300da33942368c5508a6115c68b85a9010a0044664933b002a46e427585070cfa17ec659880509560614836414b8206004c8d141178a62045a099c093094e017400c933b13dd048e04983728207040c1eb80848207004c10c8009010a09ec117816a81e318343a9408593de024c2708b9d13de024c0098a1900aa138408180f107fe02140918a311bae010446b412380122b6c0c285a90456002c03a87e1045a0542042c0091bae194c1b3835b00160bd40f281a1010a0734134800515ca45e40c2811d084e15043a9897a8207004c50c810313de024c270800900aa048c2dd8ce5173a11b4005848519ce05bc402412393de375c02488d681e308a407841039b324222078c1e3120101b6143806c80b3004445b84ff00b101b64de8dd702fd015603688e300a900c6014803104fe104c20b84cf02ed01560368055024601b402a80f1020646dc09a800b222d040e03680550c7a052c27040f180da01544de806d0c7a040c014813301e2052e67285a9033904ce036805509c1040e0368055000e345c8db8103026a04cc31e8009075504ce036805502474cec270410391c601b202ac0550052006c004836b085212fc08183e5045a1d741ad865b100219e40858aeb0e85040e014801b11c60024091836b085219141be8dab00262cac09985a91a16042c6a98491029a0eec1e5810303c6194a099c429097e00a400d864507be2bac2198545148e06849a882a2824700a4005801a80ab00a400d800b0052006c322862d00120154210865f0cba1d743f087310e5e052c0cb812303110156014801b00120154014801b0c8a0df44c5405598aa36ac8188055057a49a202acc55206231549118029003608b43228dab002600242888c5511c60dac205813304b23cc430b861f0ea6263413982d713ee2d0402a891284e700a4526801a826700a400d822d06d61914183934703ca0d32036d1b504e601b42f583d7026501b603683d70bd508be00581338026086413d822f01e101b6036804b242a04cc139c01300160862099c085003605ac6dc4085810a04ca0b5c0111bd6002c0b5406d802601b4795800708be09cc14b80090036008c50a88b70a52145214bc27b24a509ce26a82638012006a036cf2b1bd6004c00380090036008c50a85a7116e14a41cd85150cc231ec2e7806c80b31d640688847199217dc37a805908ba098a10ccb9d0045048e1ec83bd253d004e00992e906da0b2c00d87d126660a644eb80c9094e4bb2009c44b0f524d74195933309421ad41b68123089a086439f83bf002605441c98629051e0b846d9816b0021054632f865b09922baa009d35d06da1ad43d4832b0246086439f83bf0896006c0a880130d6a006431641518f524d74195823102461ad40a88779121609cc170415186da1ea49ae832b0896048c00d86b502a20dec1cb844925f9054619583e505c21d64224831e824700243d68093089e112c3d685110fe61ea49ae832b0d6a0db422a8459070a312c1f99315109e11e40028ba70ab6151c3ad87e1024610b40a885770c5a16841fb81cb0d36043414b44598f5a088a22ac7ad01261ec4270444fa7121382226c7a926ba0cac35a836d108e1d143ad875d05c211340048752889b0db40a6444b8d6a0db444785a707361d12224c0130dee1cfa221c1db0c2510fe06492f4885f1ffc2a440f7883e3c6c0d68eb0811303dc2228249028a2d0c044442b8992176220fd07f23f647d48f98dcb23fd0dce0649122835306a48b5432f803626f20c5c0470c45053e2cd818b029d051e0a684a5028d0bde02e911080ff0ed403f8372856f042c2464259948e24f42a241c788560d6403e825906920cbc52e800905ee08840688207267a071c16881b884b301f40048e9504b201f415b800900723dfc217837d8442108499e42b78c8a3f3a12cc3ff083e10ac1ac8fd3183601f4005800907860df401d82b7087e01f41c08258856f01f40048381056d10fe21f882f107a215c49684f51ec5))) (q (ReplayFast.packedGroup 6 0x13c07a86190c22187c44a84530712018422084c50982130c32e820d04360414078836306f61c4c3528033012606ec28686d5056a01b419983350e0200d428b86390afa06bc91692150a9e1fba082c0b5006606ec48f8083009e024c0cd837507b62b3c0f780cf01ff14f408240f58bfe02d40af84570d4a18b406180330376013c05c860f0e220e2405d84ab06c611140a280f502120fac13582070cae0f9c19080fe821300cc04981bb05b60c3c9c380ff994e1c0207ac7110066024c298870117964e1c2b780fe817302d422b80330126170428680b90cae0f9c16d86d6817300cc0dd80b50106013c38b80f50b3e02e2067c0330126049c06740f58bfa1e72078c61908a6056a06fc033012618e409240c381860e9a06bc0e70065030e01981bb123e02d404187d906d2222c10d8c9900e902ee019804f09561f6a05ac0ed006502a6019809311ea09d2044c51701f101a617d82b280a7010c7e240338112014c05d8033003601f41ae802903fe02a48ad81f7007a001c76d40338012022405a80331802014c0c18068816b02d4019808900a60f6c1f188cf00120dd42908068816b00cc0448053074a0f6c0f28009000a01a41fe8253039a0bd4679898d0c22131413340338112030c1b7852107862e2c1d283e307b60fbc00880330176002c03a80d7033e02d426b862b045a051c0788696816b02241f783db06de2e2c06b819f0a42300405a801103ca00cc02982d10d4e18b498a874708ca072c21685a10b2a03d40cc83f7023a1c5419f40c38112030c1fe8053267a07940dc82d112d1030e0448c010442087c00280c305da094c1d880d7036e06cc51781cd15a218ac189833104bd030e10f822100a6030c7e880371355030e01e8043145102ee120808980a646dc0618089007a037a044c0890186062c06040898186047c05d811909c21aec04483ff0212014c8db818b221a0bdc00c933f12da096c8e1816b068215fc827851d182a1dbc6bf911f0ab21dac17187070dfe043c2b38542831702ec054416b830a096c4608399050605ec3d187fa81bf000406f411f80a646dc023818b0012218a05dc4e100a646dc35589bd017600240c5408980a646dc3b8822f023e014c11d808910c602a48db858126b6470c0c684e100e31aac01683db07d60f8c0d882c5105a0d541a083310e921b542758070811346d4044816b0151063611d834482d70c946cf89b4823f08ec084857480630da4192803115b608ac24e838e823346e4084d1ab0212014c8db8631137a46f411088c10ee1042601482290212014c3a891b6821300a431c82f70187014c2e840bb859a3162032c91500020bc202cc2f10231014e05d805900ca014c8de40bb80b20194455407b80723bba029c05900ca014c4de406f8d5213fc36a856709c9014e02c80650012002c029806f00f607d4125407b844208241038693023d01be02c80652371014e02c80650dba46a402985e680cb0ecc037838100f60044032406f80de0e54108818d256d01be1d983f90502178403780c30fd217c405d40c388362232037c3b300de030c03240bb87660014600825880b304240e284d5003630041fc80bb070208440b5819700b2060e1fe81b3043a2b441bd416b89aa006c05d838102d6063c0c1828103ca3f0c3f483fd04a607340db862b0e360dfc4fd418f8306135400d80bb0702306c3bb888c8307135400d80bb070208441fc816b038a01bc032818f032e002c2bc859307b60f8c0f287530306306c32189e305be073c1008146830701bc01b83e11e2e084c79240bb89aa006c14083a501761fa499d822d030601941ac807b13d902ee26a801b074a07945ce83f9000a300431581df00ca01ec0e9888d07b6094c05d81cc83a7135400d862b03be019403d816b1f860e9416882530a420cec145416b84d2135400d8249032e0f8c1ed81c507f2002c10c83810422063c2c98bb704aa187c286827303a6051c100842102d609c20e9c24909aa006c00583f9038a08641c082690422063c2c982550c3e14340cb81e513c60bd413881d284e7135400d8249038a0fe410c8381042209a40c7859304aa187c005819709aa006c0e781e509aa14340e88271866e27ea134c4d5003609240cb828100de1fa41fe8253067601ec0db862b0066097e69e89fa8493135400d8c0107f20014124825987fa094c0d9821d15a207341bd80bb85ea0e1c67984890175092626a801b00ca01ec4f541c589aa006c62381c5025a01940e389eb1f85071626a801b038a092462380651ef10926004800b15ce2bcc322819707c60924210937f040201d20e2cc4709aa006c0e28249032e01947bf42498c8a08b61f182f516cd071626a801b0012002c5738af3188e19149bf8631038a065c1cc8075040210820e2c065038e43e2084c9bd02124d6c12f84e10d56367c16681c48213468c084822d047706ac117c089236904268d5822d053208ec11781091ca218c427091bd0016404416184f525a241b211dc005045904267d38109045f0024116c22d053202a2116c4d50182055404482f6845326ec17b4113800e044a10cc0110475032e56580ca818700a40614217812625c206bc21701ad005e1938016840b185c13e41e38126218a0d0cd050191067604991b682ff002c15d801a81f3008c18e4089a35603e40bf9117000a) (q (ReplayFast.packedGroup 6 0x40aa04fc09f0eca019405cc04d11b1027e049804d013d029e05381a8816b452c253922a814f1d940ce409f8eca467a04ec04d00120a4a04bc0932369019602682ff221501660008f2680a317540ca404d809a014404f83490066024c02c809713310136028804300ca24240264065809a18e402c8033009a129c02880650d52027481380030a0a001c05380b5030a0e6430e82d3022a45e419886d4816b1ebc02840a7840e082c57d816308fe0a0a04ec0bd00d6230409d88e080cb019491e405980b2263c02640658c6e013202cc09d014e019402c803300a202a6049854d1331019604f8051007a029c04e8033009a014404986390c66019403682f3103a3c7c4cc82030691029e028803d0532027405386af261601aa053c4710099027e0218050813b00cc0498051008e218c14e803d009a00a404e80a705d6027c90040a789f2027604e8033012603aa04ec04d013a00cc0498051008e218c14e8663008607e417585230c6e01b42f785e502da4bbc392889d08e64c0407986e7014e30cc2af83a303020ca4454870e814f0bac3098d0f198e07641d78244813b00cc0498051008e218c14e8051009a00cc04e80a701ca129c17585230c7247fc07191fa814f0274028804d014e148c01982e5007a129c0498639015215740b684751e4102a62e480e30a65029e01982e500a200f402680930c72296c1e3409d813a00cc1728051007a0134014809f8c7213a42ae8f16813b0134014877c80cb0d247dc404d809a00cc04980c1014e017412d8051086a20440bd81b4809b00cc04980c1014e017412d804d02f60f24028404d809a00ca028c033012602a404e805101820174032809e80b304f40194051817601b404e80b9042a00cc04986b7139e02d49ab80510aaa0164102800c8177027406b830d0b4a0e9c14c809d013e02e605c809d006606ec04180ec8173027431c80d7061a169447990e481530944053c0330126048204fc033009e024c460896d04b633bc24d8915071a093c957823680d7027c03c806a813f020403588c3006600d404981a900d6027c01980810c72129c0548001014e4902054c03300d6020404f80a90c7202e431982b9094e02ec1a084050066024c023886309aa00f401984a7006a01dc08380f6817711d4150803d1012203c62b8c531e4e4a844248ae30afe4a54201843902864d22053c03308ea15fc96b85170086024c0238863017206b405d80a71f8502ee0778032817300cc25384d5006a024c8f991ff083e011c23a80430afe218c7dc803d25ae3c3c28b8001014d027e036803300d6129c31c9241006a01ac04e87dd00d618e4040921500d600cc31c8093008e218c04f8811008600f44848f1d05fa089c32889dc813f00cc03580a9057218e4040803d013e20f4420880d0bca0a844788c6b1e49027e01992950a2e024c054804710c611d431c8043007a027c05c80a50002029c70a931b1f95029600080a4817300cc42c82e50aba23c2053c035030a4b143e183990c3e183c08e84a302e10296848931b1c51027e01980931d1e3c9407c894d1d6102760918032810302d40198093006a123400680a900d605ec287822704720d0431c808105720a84404929700664ae427e40818066129c72d91fb23fe076c0df92e712ae061c0ee811a80d700d40548033012607e4035809b03ee04fc8a1802b010213d4182800d01f64d24318885b230e1d8c2f2850f231e0d040ee80a4806b00cc0498035014d01d66a283d503c2161201ac09d00da02d401a8033015201d404f81bb01ae191c6cf409f813a02d401a80d700da0bcc158409d816a00d404e8639013e1d9c2cb812b0c6e187c074923c813f02a405a8035013a18e403a80330376020c3ee80330126230c78e85830072422487281851a8a00340ac84cc813b18e401980b50c6e06ec041809d013e49247928a5d0621027e05a80a90572027c01982e7053e202494b82990376020c02780930386344411c8225041602ec0b2837501720f6c56783b705b604ba05dc033012629744f740b98066013c049837521de0f6c5a88acf0eda0b6c59e409f806606ec04180631e42297401c90e8813b00cc05480b5006a01d40dd8083013a4864923850b2461027615c80330532024c04e921d1e4a48d42c18311212236b407c8bc10a2e0d042a78ce8813b00cc027829901260b9c14f8809272a02749098f1b246e027c5fc8039210e145c07c90e2813b00cc17382990126142c0ea8f17054e2fe401c90830a2e03e48704075806606ec041804f012600a44988495079e01b415c863901d601e43ee8f1d24820b9c44188090f8e4a5c9ca82ab17f200e44ee851701f24392036c09d006500d606188f9006a01b40ee80d680db02a401980b50376020c31c82b900da202494b8075121235f43a540758dca3f2a036c093110603aa01ac0b5006a18e47de80330376020c01b8f16806b030c01a8033016a06ec04186390821018601b8f0e806b037c01a80b5006606ec041804f0c7201b403083e080db00cc7e5850b081229747e040618c72177c31c83830dc900d601980e7018600cc0dd891f016a020c04986a5006a0824105821b04d60f6c56791bb078207bc03a80610ece165c03780e90b82110426280ff0982033a030c0b50066013c07880bb02be183c05c4035816a030c01981bb123e) (ReplayFast.packedGroup 6 0x4c35b8027086a02f40578acd059202de0148246815f004c35b80bd00fa031405f870300520dec05380b7187a019c04780870a3e0a34057859b268201f43dd810d0945019e2ea87a700cd02de00980bd00fa033435b80c50e060a9406e814f0b2203543dd80b701160a3414a90d50cb902de00980110052228425180b7097e06444a040d58022004c05e807d019a1c0c152814f16921adc06280bf009a00a40e48d3907d20a4404580d10d0e128a068c013002200a405b84bf12821afc33040cd8d6e0314381809509064d7c148934101161e9c28f40c5817e31a41808729030a0f4c5d78534817b004c35b80bf0022233c1d68303174e156c1bd80bd0372338402a82890cb502fe1af8068817b004400983030d6e0eb400588cf0e062e9c2ad81b900aa05442894027804e028e26c8097948a004a013c027005243c2032c01300b71adc95b4027808a03aa00ec013266e02d400e861f0b1a165c0bc87030022079c00288030cce10ec39d843c803b004c00e9336804718e405e40138046004c0148097002600a490a80130052377a011c01300520194011802700b61dfa032c04d0052004c8ed8065002605da032c06500260024062406580ca01fe02081c680cb016c00985f501aa004c2f44021809a473a009c0210026016c130804d00ca01fc00480a301aa235a051c04d0c4901fe032802104c2071c0268037138501ce0028e5480cb004c010826100b6010402480450076071c0048ecb00e63cc2010c01300fe013401080a30182024c7d38041233d00860098065033a024c270809f00421dc2032c07f00ca01240d440a380b6008460680b5003b1404066401380fe007400980a323f61d9450c40a393ce01fc00e80130eca4822009c029009a004c8d1401d80fe0134331801d0022028c00480bf000a396c787804d005210b450c8b110016297480e83790b7e059c86d8153140502fe03f804d0cc60074051800913ce2974789803921b9028e901807f009a198c268801c80ff013405f843f017201fc05f80a30356004402280490c7243bc9158a5d13a9028e02093b1121200ec31c80a30f6901fe05f804d11b201fc48d40c5809a00a43178dd0816f1844645409d80120542008c0b700221b7404e40b78022013405b886301a2031205bc4a7016e26f2068c639009a004437440b7973a008c625807d01a218fc06f83e5016e038495181eb026e0b3c4f740b78dba1acc05b828d0156197434e90d481c300440118c4b00fa037c1268ce119e5037e01184af13dd03464fc8022819b27bc2cb80b5019a14ac03986dd009a088c50c86b7114e3fb404840cd819a05e411a40cd8c4e013403980cd003a002406886351e9200e487e40d1809a083a010c0210052191c03f80d109c1033603f8299017f06ac13089bc80ff008402d804d01260174253807f00e602fc17386370b0e01cc02691e923be47ac8f7898b01c6140400080070a4d02fe21291ec80ff024c02e8021009a01fc0008007135a32d498d84fc80ff01342c54021817e024c02e84a70042224402688da8043016c013853d0f1a0a6402682fd030a2b943e187e306e20c2c010808700fe09941f28bc0817f02fc022803b00b6009c77982fd218902fe02d802701bd028e022834700b6076c02486ed21da01cc914405b8532028c02d8261001203340518029007600e407080ed017e03c447d86a9007601346b940f1809a4342077c04d135d03b6066803b007a01348ef40e1819a013407040cd819a013478340cd9e3a0a64051805b04c2001406683471c12028c02d80ef083a120405f8f4a819b1e4c36e8f4c80b7033402d85ca819b002402d82510146013401491271db6001c0fb83a10199029e126825d06f5016e026803b00b5028e07680eb01de029c05180ed01e203d407bc029063103d602280290c72297487040f1809e024c0268029224e03048b381a1057e30342d28045216103b605180ed014e028c07780f10002013404980f308b609dc02780f50c72050207ac04d012603c4079845b04ee18e414c834b088632da079c0c108020072078c093009a03c4060801d181a169410786771acd03c602680f314ba03c2079c637009a168a078c639041d028e05180de816b165c09540a3819e002402680a31f4e030431c80412331028e05386dd02de013405a801d0802028c29d40b5814e03a431c84e1008a297486140a7816a029c32440b581d6029e02680b5014e03c472780f3000a0192079c0b501d203c605a80e7809a236417f40b58612024c07780e7013e0174253863900f2068492040a781de029c11a809f0092003c02680df05ca0bfc0ed900303821fe4977826f0a2e4c4c80d40a7833a46dc2dd80ef009a029c02e8639239602d40d0922481df03c484c80ef211203d407981c712cd03ce02080f281eb03bc079898f0182024c004803b1d5903ce026907881df013483c829901de03cc130800901e903ce836809312ba013407b9073008a03ca07bc0f701de41b404984e281ef1b7402680a320f203d601d8eb681e7297482240f181e210d40268009020503c6026804920e603bc21a86350c72013400e809f20c103be014909481d7013402d40e9809a18e48cc40e58c6a18e48ca40df809a467a067c03b1de5030e2ea853712c102f6026802923920abc8d2409f814e012404f40bb800e)))) (q (q (ReplayFast.packedGroup 6 0x3c31a8599034a03948c9918d0b12122c018906080c70034028803326b600a404981e31fea18d431880470066024c060935b22ea45c4038916c80b70134956802280a300cc9ad804d0046003c0498323058100a600680290065013600680330126356431c8033083a013402381e3001e0144019809300ba03040b5905a80a300cc049805d0182096c28e8cad06724bbc2f78414809b0034019809300ba03040aa916a8023473c008800b1acd00468e78011001a473c46c833d000a00248cf8e551e0e35cc312804d2036473c27a8c1b23da01440d3892d0af2008c301861a80a301348e78853254220bc0118c470c35013600691e2804f12540c94023801a009c011801b2369008e011849323b5009e04988c305f24522011d21505f200ca009c013000a008c006832e8027008c01980131ce6012472a40238046004c006804d004e39940068001007a3c6a026c00d0053024c6ac4027801a4982011c0930026008c013802923e6398c8a580011e3200e425e90f28053009c00980290046024c026805100b644e425391fe80b71c74098887308da00348fd801904b62194346405180a20cb49ad809306d225b402e85c910e60da44b68e6b0002015601e8f2080a34d6c0498051008e078c4a189d480a315fc4398071065a024c1b4896d00c60172026c0270026008c0498343229207542bf88c90c6e01c490d40278026008c049804d00020154013800100a1015604986391c7d0146049804710c601441b4896d09c5014604986391c71013600980230126013417c804710c6138c4b683691b5d0136049804d0c72456a026c0930c7244f402e8edd12da0da401c81e280470324049804d0046000420680930c7207b2026c0c9134a04a2014c013005200040269229007a3c92026c04d012618e42b4404d812602ca014c0c90126004c72f8e591cea4d6c741857f1c9618dc74080710c09009e31c8e3c80470324049938a8043000c00a401d8a364bbc571886b080e24b426e85570962176c2db8606802b003400e4013801a004c13180130002394406480148027004c00a800d0376006c0198072802b0054010809309fa390a010c00d086a000c00284fb11b200760aa8034802b00cc8cf40138192033c006801b000a0b52008c0931acd003600a8009001a2514008400d8c620054009800d13f90056006881080270034026803b135d0046077800d8026008c00e80150e061d940f3805d0c72003401480210022012478c401180760082006c0290026014400a8703003a079c008804d04f21adc04b9337004e003405a81e90a0201bc37082c9014d00a60148013003a00440268051002a000438181e70d6e025c013806500d20bec1184029804205cc028801500261c0c00e81e70022013413c800100521d9435b808b017e019a028c01d0576004a00ac02100260abc184804d0026014401082af012e011400a40518026002401082af1379009e1ed83e306ee06c200ec02700a2004c0118299009a007478e805b010a012e00480f2803b025c028804b00aa01ec00e89ee80f7025c0098021055e01ec861405580260084020834880a3009c02880550862016e04b8009011901560098021055e1382028c01300420abc270804b004e025c0108d75003a01fa013c5bb00920086073804d233e004c02d80210c6a009c02680e701d2445c0048eeb007200f48608097236d009e011802701720172014c07d00261ca402a402780261c0c02681e723d5008e01380930052013400982af224e06ec011402780a2028c028816f004e004c0438001000e023403482ef05f608c426c806580ca116c41181690cb90236000800700aa004c38186b70022013406686750a260bbc17d858d0462208c0098011228a068c61e405580fa004c35b8011009a0c0402a8674810f00240134051804e002421a816f004e019400987030d6e01f4028808d017e0314045806786a6019c043824d014e0bbc41640878052021c04780ad0486147a045c0130d6e031405f80650e0600a461e81b1029e20ac11880ab049a022c25188a101a10236028816f004e01f400380010026015403482fb011a20ac055824d19e50236009816f004e0004028806905f61c0c00886b7009a0284223406980fa004c35b8011009a35a45d78095058a029c1bb88770399015600987030d6e0044026802918d20c0406180910a0202641648095085e35bc1bb405182de00a40138065000e03dc0fb4027802605bc0138435015e014402a806902fe02da034c027086a02bc0098d69187a004402682fb06ee0e4435b8c690e060dfc066405580261adc63487030016079c0664051802600a402882c9058e091a028c16f004e10d40098703005201440f3817f013e0572028c0af00261c0c008804d00aa027469c806900fa431c119824d07ba0a3c67080510cb20234136851e80d3013469c80130d6e233c5d38069076a3dea04ec011002601540578027086a027405e40cd802600442b9409d8026002c35b865f0d3a02740f940bd817a18fc06640bd80fa004400980550d6e4eac1b08bc5017a0bec05383e906f601443308291011a1a7425d40cd8022004c02a86b710c224bc32f869b0d3a118a05ec07d03a22f1405340af804e10d400986b70022013405f80bd00fa02bc1f583e3081e0bbc41682330f7635a402a8860815f) (q (ReplayFast.packedGroup 6 0xbc0078017002200e400980291e39004e007803f025a005c00880330376102409988d4801f003c0168014801f005431b800f002e48f2007c025004600c40088033002e024c01580150026003c47090e500d6001c78e803d006e06a4484858300ea045c4c740319826004a012c1dd0025005600680110066024c0608013001e005c8a690af2272009409f814b002a4cfc460896d04b6008c8a5915906820d5c1b1857f1806414c3fd88e5051a11b4247837a804b00440198093002e030400380250046190468581b4804b00340078017002200cc0499139229a030402e933f12da05540b091590682452c89a90528027005c00880330126004c01290af000e00440198093002e455c0da800d001e005c0088033012644e48a680c10376013c2858155004245640119153004e1db42be84b920a50096012802b801e01b40084025806a004c0218031000600440198007004a008c02380170056076c702803d1cc500ae00680110066001c0128023008e0b9c25393b30fee20340158d23022500ae008803327661fdc40684a7002e4acc1a0896d00560154912402b802200cc9d987f711020b9c015851b0aa61a0421b83648057003400b802b246d011e00680110066129c00b850b02aa008491b8e652462076c31993b3245e1fd43fb887d110203f4015c3fb210d0096003801100660b9c2538017001e024c0dd8003026a00940158027092a2e942be81f1062a09fc21583890cca01e2015c00d002200940018033094e005c049802b2456398c91281db27661fdc406888125660a9c1a081132109010e0098007002e075a009c013001a005c9164013802e003c009803523ee0034008803305ce003c03585e50032009412d8841113a008c28d87ca8027004c01a801100660d4404980c1001e005c021802300a212340238135093d010e008803306a2024c0608017009a010c7e6857f1f7d010e00b804312de0004023404d802200cc04980c1002e003c2858fb912064d5c0304013802200cc049800f0026014401180350a1614fa01ac017247d004e00b8013004600d491480431f9500d600880330126030400b800f0a364b6426e885b0ec600d48f98101204900d6008803301260304007801708ee10147dc895511a9004e0088033012603042468013006a011e0078017002200cc8f990252636398a01ac0110066024c0608017001e04d40218fb88027003c00b91fd026a48a2007c00d002200cc049800f0026009406080190931004e0068017002648b2016c00d0fb9004e01a8011001e004c9ad805b064600b201ac011001e004c02d935b064600d4445804d25be036418d4013802e488c00980470afe0044019809313de01c4408404780224d6c00b92408027004401980930026218c1928047002200cc04983cd0181011e008803301260304319801700a616242024013825a00b2007c011001e004c4a1802d802e21fc7e1400f8022003c0098943007200c2009c0d70021003e00680130022008c0198017012606ec007815500ba00b478d80830aa100b600680110066024c0aa805d03b600549ad8017037600b4158808313c23c9c7908f250a361db431b85b91e460264758402d801a0044019809302aa017403b80110053001c00a400f801a004401980170126003c8a68f1b2442154400680170022162402390e2801f004c00880230066024c00780290d6200b417989ee805300a4008803326b6005c03180650b1205ec018823925721fe40238ae3245636d491440659e4e3c6479288731e41018e00880171182089c78e4029802e0044019809300ba33dc76c400f802600440198023002e024c0318029001e01748a5896d008e0da40f1400f801e00cc011809303b623c40be85ab008e21cc48381e302d625da031c0110066024c03289e100c6005c0088033012601740698ed880cb004400b80330126019409f8ed922a2034c179883280cb0044019809300c701dc2cc817d0406011c0184029802200cc9ad80170126178a009c299002600a4008854d00220084000801707e200c600881e3006500a67338017802200a400b8063006200cc14c8093037618e40608065002613ec054803280cb00cc04980c100020094001814d01360b62031c033012600c401082c080b7000c028c10b0069013601981bb26c62b3c3ec8c63111500c601980930c72390a00bc0290022005c01886390066024c8a180db1c7100c60088033012618e40608031000600542464031802200cc04980290c72005c02e80231c8e026c0038e01006200f471f4031801a00cc0498e410182013c018801f1c4d00c60138110802f00c431c800d0066024c0608155002e024c6b54017801a00cc04991770066024c00b80c112da0d040128023008e078c0268e4d0afe300c0b58e26809b00cc04981748063031c01940298022014431c804d004600cc04980c1004a016c31a8031000e018c0ee8028806300cc0268023012603040128031010100a601e80291dc5018e01e8ee4805300cc00b802901260304018803d1dd23b9c173848b1a1a26640448eaa80b700cc04980311b5d014631c80110066024c1d48011009a008c0198093018200940188029001e014401a8111000e009c89f801f20b501460088033012645aa018c05b0c72018c4a1800d009a008c019809301820094028935b0052) (ReplayFast.packedGroup 4 0x3c3c88004802b13f40014013801e0104001800503b6398c10b80571cd1002e00284a70005002600280c9001d001600289bb00050016002800d003500160d580038006005c00a8005002627aa002c013038d000e00a8003000a003c3228009003e342c3c94005801a003c00180090292005c0018015001600140048021001e008c16a800f069e004420e891709ea055a010c643063e0024007863500763d22003cf25000e40a200fc03b001d00664a2800e802f000c007803b127d0056001800f0012024c06740138082003a001c00d0006006c88b4003801a45dc00780c10026000c8a58811002a015c3de40158022003c40880030026452c011804b0f79000e00780c90182005400b804f003e008400180190046042c318853320ba026c003802680330034060805d09362e6c1e8805f08cd000e007800d0042032400b801f009e030400a80010006026c01281f70312006424d8b9b04ae18d42c9839d0c3e13240de80b10d0a0f148304025856e14ca010c0210cfe003a010c00f0022003400b80c9003e013c06080150042008c02e804b08ce416a010c495019637a200bc01322d500560f18045001d004e024800e802307e4007c0110066024c00b800f002608f400680110066024c00980c1001e04b4027802102aa04442114013801e))) (q (ReplayFast.packedGroup 3 0x39c46188013003a008a003c00f002201249148003002218cc93c800f001a00440018009000a006400080450076015c5658be9004611b42bc92351cda001c8768a1d25ae076c05285170272400a000c00f0076000478e400b800618e4007800b002a00ec05d8f26802b000c00580110c72006c00a92848037003c005803b00b100560048003000a002c98d86391cdd004600a80010021005600a8011800600442c540158012003c00280030c72007c00a81db00420ae400d82a103fa07ec3f84021801602ea00fc01b001e00240018347180e1dea00dc005001e000c00a81db10124a5c65f800300f2304c29c40178012) (q (ReplayFast.packedGroup 2 0x140048011001601040038001002e0b9c7e54001801e001400380010082085a003c0090006001400680010016001c173801703b639e4004800f000a002c1a38007259a08fc00982a900464acc3b184508027000c0078009001a00140058347000e4acc40588af1b9a203c173801703b6006400086330092) (ReplayFast.packedGroup 0 0x18639001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38559 : (runProg 6 (evenMask 217) (s38559,get4 s38559 0) p38559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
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
  have good : Claims4 f s38559 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3519,Z7207,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1070,Z5137,(R (R Z7699 u52 52) u116 116),Z1070⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z6717,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z335,Z3823,(R (R Z7347 u52 52) u116 116),Z335⟩,⟨(R u32 Z1221 32),Z5308,(R (R Z7839 u52 52) u116 116),(R u32 Z1221 32)⟩,⟨Z1999,Z6116,Z1999,Z1999⟩,⟨Z2832,Z6881,Z2832,Z2832⟩⟩,⟨⟨(R Z561 u73 73),Z4788,Z7480,(R Z561 u73 73)⟩,⟨Z1400,Z5540,Z1400,Z1400⟩,⟨Z2166,Z6324,Z2166,Z2166⟩,⟨Z3048,Z6973,Z3048,Z3048⟩⟩,⟨⟨Z748,Z4971,(R (R Z7554 u52 52) u116 116),Z748⟩,⟨(R u32 Z1523 32),Z5699,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z6508,Z2313,Z2313⟩,⟨Z3252,Z7078,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3595,Z7246,(R u66 Z178 66)⟩,⟨Z1128,Z5174,(R Z7741 u98 98),Z1128⟩,⟨(R Z1843 u52 52),Z5966,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2482 112),(R (R Z6758 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z372,Z3860,(R (R Z7384 u52 52) u116 116),Z372⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5374,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2023,(R (R Z6148 u52 52) u116 116),Z2023,Z2023⟩,⟨(R Z2891 u116 116),Z6905,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z611,Z4861,Z7500,Z611⟩,⟨(R u32 Z1425 32),Z5571,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2207,Z6366,Z2207,Z2207⟩,⟨Z3109,(R Z6997 u98 98),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R Z7578 u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1574 32),Z5746,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,(R Z6560 u98 98),Z2337,Z2337⟩,⟨Z3320,Z7094,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3651,Z7293,(R u5 (R u1 Z206 1) 5)⟩,⟨Z1164,Z5225,(R (R (R Z7758 u52 52) u98 98) u116 116),Z1164⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6038,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2615 113),Z6799,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,Z3879,Z7411,Z472⟩,⟨Z1335,Z5413,Z1335,Z1335⟩,⟨(R u112 Z2061 112),Z6202,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z6934,Z2959,Z2959⟩⟩,⟨⟨Z648,Z4902,Z7517,Z648⟩,⟨Z1466,Z5618,Z1466,Z1466⟩,⟨Z2236,Z6408,Z2236,Z2236⟩,⟨Z3154,Z7018,Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5052,(R (R Z7621 u52 52) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5785,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6612,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7130 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z288,Z3710,Z7317,Z288⟩,⟨Z1193,Z5270,(R (R Z7797 u52 52) u116 116),Z1193⟩,⟨(R Z1971 u98 98),Z6076,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2786 u114 114),(R Z6839 u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z508 u73 73),Z4745,(R Z7444 u98 98),(R Z508 u73 73)⟩,⟨Z1359,Z5505,Z1359,Z1359⟩,⟨(R Z2130 u97 97),Z6284,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3009,Z6954,Z3009,Z3009⟩⟩,⟨⟨Z704,Z4930,Z7534,Z704⟩,⟨Z1505,Z5680,Z1505,Z1505⟩,⟨(R u48 Z2261 48),Z6458,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,Z7045,Z3202,Z3202⟩⟩,⟨⟨(R Z1015 u52 52),Z5087,Z7665,(R Z1015 u52 52)⟩,⟨(R u96 Z1647 96),Z5832,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z7174,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3555,Z7211,(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5148,(R (R Z7719 u52 52) u116 116),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1797,Z5867,Z1797,Z1797⟩,⟨(R u48 Z2465 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3827,(R (R (R Z7356 u52 52) u98 98) u116 116),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z5333,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z6124,Z2007,Z2007⟩,⟨(R Z2836 u117 117),Z6887,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z567,Z4793,Z7488,Z567⟩,⟨Z1404,Z5547,Z1404,Z1404⟩,⟨Z2181,Z6332,Z2181,Z2181⟩,⟨Z3052,Z6979,Z3052,Z3052⟩⟩,⟨⟨Z764,Z4978,Z7559,Z764⟩,⟨(R u32 Z1535 32),Z5705,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z6524,Z2319,Z2319⟩,⟨Z3261,Z7082,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3616,(R Z7255 u98 98),(R u66 Z182 66)⟩,⟨Z1134,Z5182,(R Z7746 u98 98),Z1134⟩,⟨(R (R Z1865 u98 98) u116 116),Z5978,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2487 112),(R Z6769 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z380,Z3864,Z7398,Z380⟩,⟨Z1287,Z5381,Z1287,Z1287⟩,⟨Z2027,Z6164,Z2027,Z2027⟩,⟨(R u113 Z2927 113),Z6914,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z616,Z4866,Z7504,Z616⟩,⟨(R u32 Z1432 32),Z5576,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R (R Z6378 u52 52) u116 116),Z2218,Z2218⟩,⟨(R (R Z3130 u53 53) u57 57),Z7001,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5029,(R Z7590 u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5753,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z6576,Z2341,Z2341⟩,⟨Z3333,Z7104,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3668,(R (R Z7301 u52 52) u116 116),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1177,Z5233,(R Z7766 u98 98),Z1177⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3883,Z7423,(R (R Z483 u2 2) u9 9)⟩,⟨Z1340,Z5423,Z1340,Z1340⟩,⟨(R u112 Z2070 112),Z6224,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z6939,Z2965,Z2965⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4909,(R Z7522 u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1485,Z5649,Z1485,Z1485⟩,⟨Z2240,Z6420,Z2240,Z2240⟩,⟨Z3158,(R (R Z7024 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z971,Z5059,(R Z7643 u98 98),Z971⟩,⟨(R u32 Z1628 32),Z5814,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z6628,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7134 u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3733,Z7323,(R u66 Z292 66)⟩,⟨Z1198,Z5285,(R (R Z7805 u52 52) u116 116),Z1198⟩,⟨(R Z1975 u98 98),Z6084,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2797,(R Z6843 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4752,(R Z7449 u98 98),Z522⟩,⟨Z1376,Z5514,Z1376,Z1376⟩,⟨(R (R Z2135 u73 73) u97 97),Z6296,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6958,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z720,Z4936,Z7539,Z720⟩,⟨Z1509,Z5685,Z1509,Z1509⟩,⟨(R u112 Z2275 112),Z6468,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3210,Z7056,Z3210,Z3210⟩⟩,⟨⟨Z1021,Z5105,(R (R Z7674 u52 52) u116 116),Z1021⟩,⟨(R u96 Z1651 96),Z5836,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z6680,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,Z7185,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3561,(R (R Z7221 u52 52) u116 116),Z158⟩,⟨Z1102,Z5153,(R Z7733 u98 98),Z1102⟩,⟨(R (R Z1813 u67 67) u97 97),Z5871,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6733,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3831,(R Z7360 u98 98),Z353⟩,⟨(R u96 Z1244 96),Z5356,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,(R Z6132 u98 98),Z2014,Z2014⟩,⟨Z2864,Z6893,Z2864,Z2864⟩⟩,⟨⟨Z591,Z4819,Z7492,Z591⟩,⟨Z1408,Z5563,Z1408,Z1408⟩,⟨(R Z2186 u98 98),Z6348,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3081,Z6984,Z3081,Z3081⟩⟩,⟨⟨Z771,Z4995,Z7563,Z771⟩,⟨(R u96 Z1549 96),Z5713,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,(R Z6538 u98 98),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7086,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3620,(R (R Z7266 u52 52) u116 116),Z186⟩,⟨Z1141,Z5191,(R Z7750 u98 98),Z1141⟩,⟨(R Z1869 u116 116),Z5997,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z6787 u52 52) u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z386,Z3870,Z7402,Z386⟩,⟨(R (R Z1305 u73 73) u81 81),Z5396,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z6180,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2934 113),(R Z6922 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z621,Z4883,Z7508,Z621⟩,⟨(R u96 Z1446 96),Z5584,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2225,Z6386,Z2225,Z2225⟩,⟨Z3138,(R (R Z7010 u52 52) u116 116),Z3138,Z3138⟩⟩,⟨⟨Z920,Z5035,(R Z7594 u98 98),Z920⟩,⟨(R u32 Z1582 32),Z5768,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3697,Z7308,(R u5 Z256 5)⟩,⟨Z1185,Z5248,Z7772,Z1185⟩,⟨Z1950,Z6058,Z1950,Z1950⟩,⟨Z2750,(R (R Z6812 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z498,Z4733,(R (R Z7428 u52 52) u116 116),Z498⟩,⟨Z1348,Z5473,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z6252,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z6943,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z671,Z4915,(R Z7526 u98 98),Z671⟩,⟨Z1497,Z5658,Z1497,Z1497⟩,⟨(R u48 Z2247 48),Z6432,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,Z7029,Z3180,Z3180⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5067,(R Z7648 u98 98),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1636 32),Z5823,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6636,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,(R (R Z7146 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z3759,Z7330,(R u5 Z302 5)⟩,⟨(R u32 Z1203 32),Z5291,(R (R Z7818 u52 52) u116 116),(R u32 Z1203 32)⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R (R Z2813 u51 51) u53 53),Z6856,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4761,(R (R Z7455 u52 52) u116 116),(R (R Z536 u3 3) u9 9)⟩,⟨Z1389,Z5525,Z1389,Z1389⟩,⟨Z2143,Z6304,Z2143,Z2143⟩,⟨Z3037,Z6963,Z3037,Z3037⟩⟩,⟨⟨Z735,Z4941,Z7543,Z735⟩,⟨Z1513,Z5690,Z1513,Z1513⟩,⟨(R u112 Z2285 112),Z6484,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3228,(R (R Z7062 u52 52) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R Z1038 u116 116),Z5113,(R Z7688 u98 98),(R Z1038 u116 116)⟩,⟨(R u96 Z1655 96),Z5842,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6696,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,(R Z7192 u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3575,Z7231,(R (R Z162 u2 2) u3 3)⟩,⟨Z1124,Z5168,(R Z7737 u98 98),Z1124⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z359,Z3855,(R (R Z7371 u52 52) u116 116),Z359⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨Z2018,Z6140,Z2018,Z2018⟩,⟨Z2870,Z6897,Z2870,Z2870⟩⟩,⟨⟨Z599,Z4848,Z7496,Z599⟩,⟨Z1412,Z5567,Z1412,Z1412⟩,⟨Z2200,Z6355,Z2200,Z2200⟩,⟨(R Z3103 u116 116),(R Z6993 u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z775,Z5002,(R Z7568 u98 98),Z775⟩,⟨(R u96 Z1559 96),Z5738,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,(R Z6550 u98 98),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7090,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3644,(R (R Z7280 u52 52) u116 116),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1148,Z5201,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1148⟩,⟨(R (R Z1892 u33 33) u53 53),Z6020,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6795,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z404,Z3875,Z7406,Z404⟩,⟨Z1315,Z5404,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z6187,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2942,Z6930,Z2942,Z2942⟩⟩,⟨⟨(R u5 Z633 5),Z4892,(R Z7512 u98 98),(R u5 Z633 5)⟩,⟨(R u96 Z1456 96),Z5594,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,Z6400,Z2229,Z2229⟩,⟨Z3147,Z7014,Z3147,Z3147⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5041,(R (R Z7612 u52 52) u116 116),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z5775,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z6604,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R Z7118 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3704,Z7313,Z267⟩,⟨Z1189,Z5256,(R (R Z7784 u52 52) u116 116),Z1189⟩,⟨Z1959,(R Z6064 u98 98),Z1959,Z1959⟩,⟨(R (R Z2781 u114 114) u117 117),Z6827,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z502 66),Z4739,Z7433,(R u66 Z502 66)⟩,⟨Z1353,Z5488,Z1353,Z1353⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6264,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6949 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z695,Z4921,(R Z7530 u98 98),Z695⟩,⟨Z1501,Z5666,Z1501,Z1501⟩,⟨(R u48 Z2254 48),Z6448,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,Z7038,Z3189,Z3189⟩⟩,⟨⟨Z990,Z5080,Z7652,Z990⟩,⟨(R u96 Z1643 96),Z5827,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z6652,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R (R Z7160 u52 52) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z310,Z3763,(R (R Z7337 u52 52) u116 116),Z310⟩,⟨(R u32 Z1215 32),Z5299,(R (R Z7835 u52 52) u116 116),(R u32 Z1215 32)⟩,⟨Z1993,Z6106,Z1993,Z1993⟩,⟨Z2821,(R (R Z6863 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z548,Z4777,(R (R Z7474 u52 52) u116 116),Z548⟩,⟨Z1396,Z5534,Z1396,Z1396⟩,⟨Z2156,Z6314,Z2156,Z2156⟩,⟨Z3044,Z6969,Z3044,Z3044⟩⟩,⟨⟨Z743,Z4951,Z7549,Z743⟩,⟨Z1517,Z5694,Z1517,Z1517⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,⟨Z3248,(R Z7072 u98 98),Z3248,Z3248⟩⟩,⟨⟨Z1042,Z5129,(R Z7692 u98 98),Z1042⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6712,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3528,Z7208,(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5138,(R (R Z7706 u52 52) u116 116),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6720,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z336,Z3824,(R Z7353 u98 98),Z336⟩,⟨(R u96 Z1229 96),Z5309,(R (R Z7840 u52 52) u116 116),(R u96 Z1229 96)⟩,⟨Z2002,Z6118,Z2002,Z2002⟩,⟨Z2833,Z6883,Z2833,Z2833⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4789,Z7483,(R (R Z562 u67 67) u73 73)⟩,⟨Z1401,Z5541,Z1401,Z1401⟩,⟨Z2168,(R (R Z6326 u52 52) u116 116),Z2168,Z2168⟩,⟨Z3049,Z6974,Z3049,Z3049⟩⟩,⟨⟨Z749,Z4972,(R (R Z7555 u52 52) u116 116),Z749⟩,⟨(R u32 Z1532 32),Z5700,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R (R Z6512 u52 52) u116 116),Z2314,Z2314⟩,⟨Z3258,Z7079,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3613,(R Z7248 u98 98),(R u66 Z179 66)⟩,⟨Z1129,Z5177,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1129⟩,⟨(R Z1844 u52 52),Z5970,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2483 112),Z6761,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z3861,(R (R Z7385 u52 52) u116 116),Z377⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2024,Z6156,Z2024,Z2024⟩,⟨(R Z2892 u116 116),Z6908,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z612,Z4862,Z7501,Z612⟩,⟨(R u32 Z1426 32),Z5573,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z6370,Z2209,Z2209⟩,⟨Z3115,(R Z6998 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5017,(R (R Z7582 u52 52) u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5749,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,(R Z6564 u98 98),Z2338,Z2338⟩,⟨Z3326,Z7096,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3656,Z7295,(R u5 (R u1 Z207 1) 5)⟩,⟨Z1167,Z5227,(R Z7762 u98 98),Z1167⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6040,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2616 113),(R (R Z6800 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,Z3880,(R Z7413 u98 98),Z475⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨(R u112 Z2064 112),Z6208,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2961 50),Z6935,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z654,Z4903,Z7518,Z654⟩,⟨Z1482,Z5628,Z1482,Z1482⟩,⟨Z2237,(R Z6410 u98 98),Z2237,Z2237⟩,⟨(R Z3155 u117 117),Z7020,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5053,(R (R Z7622 u52 52) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5787,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6616,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3413,(R (R (R Z7131 u52 52) u98 98) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z289,Z3713,Z7318,Z289⟩,⟨Z1195,Z5271,Z7800,Z1195⟩,⟨(R Z1972 u98 98),(R (R Z6078 u52 52) u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,(R Z6840 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4749,(R Z7446 u98 98),Z512⟩,⟨Z1360,Z5506,Z1360,Z1360⟩,⟨(R (R Z2131 u73 73) u97 97),Z6288,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨Z706,Z4931,Z7535,Z706⟩,⟨Z1506,Z5681,Z1506,Z1506⟩,⟨(R u112 Z2269 112),Z6460,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3206,(R (R Z7047 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z1016,Z5096,(R (R Z7667 u52 52) u116 116),Z1016⟩,⟨(R u96 Z1648 96),Z5833,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3557,Z7212,(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5149,(R (R Z7720 u52 52) u116 116),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1799,Z5868,Z1799,Z1799⟩,⟨(R u48 Z2471 48),Z6727,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3828,(R Z7357 u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5338,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2009,Z6126,Z2009,Z2009⟩,⟨(R Z2837 u117 117),Z6888,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z568,Z4797,Z7489,Z568⟩,⟨Z1405,Z5559,Z1405,Z1405⟩,⟨(R Z2183 u98 98),Z6336,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3075,Z6980,Z3075,Z3075⟩⟩,⟨⟨Z765,Z4992,Z7560,Z765⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2320,Z6528,Z2320,Z2320⟩,⟨Z3262,Z7083,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3617,(R Z7256 u98 98),(R u66 Z183 66)⟩,⟨Z1137,Z5186,(R Z7747 u98 98),Z1137⟩,⟨(R Z1866 u98 98),Z5982,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2512 113),(R (R Z6773 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z382,Z3866,Z7399,Z382⟩,⟨Z1293,Z5390,Z1293,Z1293⟩,⟨Z2028,Z6168,Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z6918,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z617,Z4876,Z7505,Z617⟩,⟨(R u96 Z1440 96),Z5580,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2219,(R (R Z6380 u52 52) u116 116),Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7003 u52 52) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z5030,(R (R (R Z7591 u52 52) u98 98) u116 116),Z883⟩,⟨(R u32 Z1579 32),Z5761,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,(R (R Z6578 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3335,Z7105,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z247,Z3675,Z7304,Z247⟩,⟨Z1178,Z5234,(R Z7767 u98 98),Z1178⟩,⟨Z1934,Z6048,Z1934,Z1934⟩,⟨(R u50 Z2745 50),Z6804,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3884,(R Z7424 u98 98),(R (R Z484 u2 2) u9 9)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨(R u112 Z2071 112),Z6236,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R (R Z6940 u52 52) u116 116),Z2979,Z2979⟩⟩,⟨⟨(R Z668 u69 69),Z4911,(R Z7523 u98 98),(R Z668 u69 69)⟩,⟨Z1486,Z5651,Z1486,Z1486⟩,⟨Z2241,Z6424,Z2241,Z2241⟩,⟨Z3163,(R (R Z7025 u52 52) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z980,Z5061,(R Z7644 u98 98),Z980⟩,⟨(R u32 Z1629 32),Z5816,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R (R Z6630 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3428,(R Z7135 u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z293,Z3739,Z7325,Z293⟩,⟨Z1199,Z5286,(R (R Z7806 u52 52) u116 116),Z1199⟩,⟨(R Z1976 u98 98),Z6086,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2807,(R Z6844 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z531,Z4754,(R Z7450 u98 98),Z531⟩,⟨Z1380,Z5520,Z1380,Z1380⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨Z3030,Z6959,Z3030,Z3030⟩⟩,⟨⟨Z721,Z4938,(R (R Z7540 u52 52) u116 116),Z721⟩,⟨Z1510,Z5686,Z1510,Z1510⟩,⟨(R u112 Z2279 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z7057,Z3211,Z3211⟩⟩,⟨⟨Z1023,Z5107,(R (R Z7675 u52 52) u116 116),Z1023⟩,⟨(R u96 Z1652 96),Z5837,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z6684,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,Z7186,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3564,(R Z7228 u98 98),Z159⟩,⟨Z1105,Z5155,(R Z7734 u98 98),Z1105⟩,⟨(R (R Z1814 u67 67) u97 97),Z5872,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z6737,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z354,Z3832,(R Z7361 u98 98),Z354⟩,⟨(R u96 Z1245 96),Z5357,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2015,Z6134,Z2015,Z2015⟩,⟨(R Z2865 u52 52),Z6894,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z593,Z4831,Z7493,Z593⟩,⟨Z1409,Z5564,Z1409,Z1409⟩,⟨(R Z2187 u98 98),Z6350,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3082,(R (R Z6986 u52 52) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z772,Z4996,Z7564,Z772⟩,⟨(R u96 Z1556 96),Z5726,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,(R (R (R Z6546 u52 52) u98 98) u116 116),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7087,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3632,Z7269,Z187⟩,⟨Z1142,Z5192,(R Z7751 u98 98),Z1142⟩,⟨(R (R Z1870 u98 98) u116 116),Z5998,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6790,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z389,Z3872,Z7403,Z389⟩,⟨(R (R Z1306 u73 73) u81 81),Z5397,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z6182,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),Z6924,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z4885,Z7509,Z622⟩,⟨(R u96 Z1450 96),Z5585,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z6388,Z2226,Z2226⟩,⟨Z3141,Z7011,Z3141,Z3141⟩⟩,⟨⟨(R u66 Z921 66),Z5036,(R Z7595 u98 98),(R u66 Z921 66)⟩,⟨(R u96 Z1599 96),Z5770,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,Z6596,Z2346,Z2346⟩,⟨Z3351,(R (R Z7112 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3699,(R Z7310 u98 98),Z261⟩,⟨Z1186,Z5250,(R (R Z7776 u52 52) u116 116),Z1186⟩,⟨Z1953,(R Z6061 u98 98),Z1953,Z1953⟩,⟨Z2754,(R Z6819 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u66 Z499 66),Z4734,Z7430,(R u66 Z499 66)⟩,⟨Z1349,Z5482,Z1349,Z1349⟩,⟨Z2079,(R Z6254 u98 98),Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z6945,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z676,Z4917,(R Z7527 u98 98),Z676⟩,⟨Z1498,Z5659,Z1498,Z1498⟩,⟨(R u48 Z2248 48),Z6436,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7030,Z3181,Z3181⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5071,(R Z7649 u98 98),(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1638 32),Z5824,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z6640,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,(R (R Z7152 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3760,(R Z7333 u98 98),(R u5 Z303 5)⟩,⟨(R u32 Z1206 32),Z5292,(R (R Z7820 u52 52) u116 116),(R u32 Z1206 32)⟩,⟨Z1988,Z6096,Z1988,Z1988⟩,⟨Z2818,(R (R Z6857 u52 52) u116 116),Z2818,Z2818⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4767,(R (R Z7462 u52 52) u116 116),(R (R Z538 u3 3) u9 9)⟩,⟨Z1390,Z5526,Z1390,Z1390⟩,⟨Z2144,Z6308,Z2144,Z2144⟩,⟨Z3041,(R (R Z6965 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨Z736,Z4946,Z7544,Z736⟩,⟨Z1514,Z5691,Z1514,Z1514⟩,⟨(R u112 Z2286 112),Z6488,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,Z7063,Z3234,Z3234⟩⟩,⟨⟨(R Z1039 u116 116),Z5114,(R Z7689 u98 98),(R Z1039 u116 116)⟩,⟨(R u96 Z1656 96),Z5848,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6700,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3579,(R (R Z7232 u52 52) u116 116),(R (R Z163 u2 2) u3 3)⟩,⟨Z1125,Z5170,(R Z7738 u98 98),Z1125⟩,⟨Z1819,Z5956,Z1819,Z1819⟩,⟨(R u112 Z2479 112),Z6748,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z360,Z3856,(R (R Z7377 u52 52) u116 116),Z360⟩,⟨(R (R Z1275 u9 9) u17 17),Z5363,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨Z2882,Z6898,Z2882,Z2882⟩⟩,⟨⟨Z600,Z4858,Z7497,Z600⟩,⟨(R u32 Z1418 32),Z5568,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,⟨(R Z3104 u116 116),(R Z6994 u98 98),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5011,Z7570,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5741,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,(R Z6552 u98 98),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7091,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3645,(R (R Z7281 u52 52) u116 116),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1159,Z5202,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1159⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u113 Z2612 113),(R Z6796 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z405,Z3876,Z7407,Z405⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨(R u48 Z2048 48),(R Z6194 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6931,Z2946,Z2946⟩⟩,⟨⟨Z634,Z4899,Z7513,Z634⟩,⟨(R u96 Z1457 96),Z5596,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨Z3150,Z7015,Z3150,Z3150⟩⟩,⟨⟨Z936,Z5043,Z7614,Z936⟩,⟨(R u96 Z1603 96),Z5777,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R (R Z7122 u52 52) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3706,(R (R Z7314 u52 52) u116 116),(R u66 Z284 66)⟩,⟨Z1190,Z5257,(R (R Z7785 u52 52) u116 116),Z1190⟩,⟨Z1960,Z6066,Z1960,Z1960⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6829 u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z503 66),Z4741,(R Z7434 u98 98),(R u66 Z503 66)⟩,⟨Z1354,Z5493,Z1354,Z1354⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6268,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨Z697,Z4923,Z7531,Z697⟩,⟨Z1502,Z5670,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z6450,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3192,Z7039,Z3192,Z3192⟩⟩,⟨⟨Z992,Z5081,(R (R Z7654 u52 52) u116 116),Z992⟩,⟨(R u96 Z1644 96),Z5828,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R (R Z6654 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R (R Z7161 u52 52) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3764,Z7340,(R u5 Z314 5)⟩,⟨(R u32 Z1216 32),Z5301,(R (R Z7836 u52 52) u116 116),(R u32 Z1216 32)⟩,⟨Z1994,Z6110,Z1994,Z1994⟩,⟨Z2823,(R (R Z6869 u52 52) u116 116),Z2823,Z2823⟩⟩,⟨⟨Z557,Z4778,(R (R Z7475 u52 52) u116 116),Z557⟩,⟨Z1397,Z5537,Z1397,Z1397⟩,⟨Z2159,Z6318,Z2159,Z2159⟩,⟨Z3045,Z6970,Z3045,Z3045⟩⟩,⟨⟨Z745,Z4960,Z7551,Z745⟩,⟨Z1518,Z5696,Z1518,Z1518⟩,⟨Z2301,Z6500,Z2301,Z2301⟩,⟨Z3249,Z7073,Z3249,Z3249⟩⟩,⟨⟨(R u5 Z1050 5),Z5131,(R Z7693 u98 98),(R u5 Z1050 5)⟩,⟨(R u50 Z1726 50),Z5855,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2435 112),Z6713,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,Z7203,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3542,(R (R Z7209 u52 52) u116 116),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5141,(R (R Z7712 u52 52) u116 116),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6721 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z346,Z3825,(R Z7354 u98 98),Z346⟩,⟨(R u96 Z1232 96),Z5312,(R (R Z7842 u52 52) u116 116),(R u96 Z1232 96)⟩,⟨Z2004,Z6120,Z2004,Z2004⟩,⟨(R Z2834 u117 117),Z6884,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4791,Z7486,(R (R Z564 u67 67) u73 73)⟩,⟨Z1402,Z5543,Z1402,Z1402⟩,⟨Z2172,(R (R Z6328 u52 52) u116 116),Z2172,Z2172⟩,⟨Z3050,Z6975,Z3050,Z3050⟩⟩,⟨⟨Z761,Z4973,(R (R Z7556 u52 52) u116 116),Z761⟩,⟨(R u32 Z1533 32),Z5703,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z6516,Z2315,Z2315⟩,⟨Z3259,Z7080,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3614,(R Z7249 u98 98),(R u66 Z180 66)⟩,⟨Z1130,Z5179,(R Z7744 u98 98),Z1130⟩,⟨Z1851,Z5972,Z1851,Z1851⟩,⟨(R u112 Z2484 112),Z6764,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z3862,(R (R Z7386 u52 52) u116 116),Z378⟩,⟨Z1281,Z5378,Z1281,Z1281⟩,⟨Z2025,Z6158,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z6909,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z613,Z4864,(R Z7502 u98 98),Z613⟩,⟨(R u32 Z1430 32),Z5574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z6372,Z2214,Z2214⟩,⟨Z3121,(R Z6999 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5019,(R Z7588 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5751,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,(R Z6568 u98 98),Z2339,Z2339⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3658,(R Z7297 u98 98),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1172,Z5228,(R Z7763 u98 98),Z1172⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6042,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3881,(R (R Z7417 u52 52) u116 116),Z478⟩,⟨Z1337,Z5416,Z1337,Z1337⟩,⟨(R u112 Z2065 112),(R (R Z6212 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R Z6936 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z660,Z4904,Z7519,Z660⟩,⟨Z1483,Z5641,Z1483,Z1483⟩,⟨Z2238,Z6416,Z2238,Z2238⟩,⟨(R Z3156 u117 117),(R (R Z7022 u52 52) u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z967,Z5055,(R Z7633 u98 98),Z967⟩,⟨(R u96 Z1608 96),Z5788,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6620,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,(R Z7132 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3716,Z7319,(R u66 Z290 66)⟩,⟨Z1196,Z5273,(R (R Z7803 u52 52) u116 116),Z1196⟩,⟨(R Z1973 u98 98),(R (R Z6080 u52 52) u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2795,(R Z6841 u98 98),Z2795,Z2795⟩⟩,⟨⟨Z518,Z4750,(R (R (R Z7447 u52 52) u98 98) u116 116),Z518⟩,⟨Z1374,Z5508,Z1374,Z1374⟩,⟨(R (R Z2133 u73 73) u97 97),Z6292,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6956,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z718,Z4933,Z7537,Z718⟩,⟨Z1507,Z5683,Z1507,Z1507⟩,⟨(R u112 Z2273 112),Z6462,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3207,Z7053,Z3207,Z3207⟩⟩,⟨⟨Z1017,Z5101,Z7670,Z1017⟩,⟨(R u96 Z1649 96),Z5834,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,Z7180,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3559,Z7213,(R (R u66 Z87 66) u98 98)⟩,⟨Z1095,Z5150,(R (R Z7721 u52 52) u116 116),Z1095⟩,⟨Z1808,Z5869,Z1808,Z1808⟩,⟨(R u112 Z2472 112),Z6730,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3829,(R Z7358 u98 98),(R Z350 u69 69)⟩,⟨(R u96 Z1241 96),Z5339,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6128,Z2010,Z2010⟩,⟨(R Z2839 u117 117),Z6889,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z588,Z4812,Z7490,Z588⟩,⟨Z1406,Z5560,Z1406,Z1406⟩,⟨(R Z2184 u98 98),Z6340,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3077 u52 52),Z6981,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z767,Z4993,Z7561,Z767⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6532,Z2326,Z2326⟩,⟨Z3264,Z7084,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z184,Z3618,Z7263,Z184⟩,⟨Z1139,Z5188,(R (R (R Z7748 u52 52) u98 98) u116 116),Z1139⟩,⟨(R (R Z1867 u98 98) u116 116),Z5986,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6779,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩⟩,⟨⟨Z383,Z3868,Z7400,Z383⟩,⟨(R (R Z1301 u73 73) u81 81),Z5393,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2029,Z6176,Z2029,Z2029⟩,⟨(R u113 Z2930 113),Z6919,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z618,Z4877,(R (R Z7506 u52 52) u116 116),Z618⟩,⟨(R u96 Z1444 96),Z5582,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z6382,Z2223,Z2223⟩,⟨Z3132,Z7005,Z3132,Z3132⟩⟩,⟨⟨(R u50 Z898 50),Z5032,(R Z7592 u98 98),(R u50 Z898 50)⟩,⟨(R u32 Z1580 32),Z5764,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,(R (R Z6580 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3337,Z7106,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3680,Z7305,(R u5 Z249 5)⟩,⟨Z1180,Z5235,(R Z7768 u98 98),Z1180⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨Z2748,Z6805,Z2748,Z2748⟩⟩,⟨⟨(R u66 Z496 66),Z3885,Z7425,(R u66 Z496 66)⟩,⟨Z1342,Z5453,Z1342,Z1342⟩,⟨(R u112 Z2073 112),Z6238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6941,Z2988,Z2988⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4913,(R Z7524 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1489,Z5652,Z1489,Z1489⟩,⟨Z2242,(R (R Z6425 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3168,(R (R Z7026 u52 52) u116 116),Z3168,Z3168⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5065,(R Z7645 u98 98),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1633 32),Z5817,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),(R (R Z6632 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3430,(R Z7136 u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3756,(R (R Z7326 u52 52) u116 116),(R Z297 u69 69)⟩,⟨Z1200,Z5288,(R (R Z7807 u52 52) u116 116),Z1200⟩,⟨Z1977,Z6088,Z1977,Z1977⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6846 u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4758,(R Z7451 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨Z1385,Z5521,Z1385,Z1385⟩,⟨Z2140,Z6300,Z2140,Z2140⟩,⟨Z3033,Z6960,Z3033,Z3033⟩⟩,⟨⟨Z723,Z4939,Z7541,Z723⟩,⟨Z1511,Z5687,Z1511,Z1511⟩,⟨(R u112 Z2280 112),Z6476,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7060,Z3222,Z3222⟩⟩,⟨⟨Z1036,Z5108,(R (R Z7676 u52 52) u116 116),Z1036⟩,⟨(R u96 Z1653 96),Z5839,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z6688,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,Z7188,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3566,Z7229,Z160⟩,⟨Z1121,Z5156,(R (R (R Z7735 u52 52) u98 98) u116 116),Z1121⟩,⟨(R (R Z1815 u67 67) u97 97),Z5918,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),(R Z6738 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z356,Z3852,(R (R Z7364 u52 52) u116 116),Z356⟩,⟨(R u96 Z1247 96),Z5359,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R Z2866 u52 52),(R (R Z6895 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z594,Z4842,Z7494,Z594⟩,⟨Z1410,Z5565,Z1410,Z1410⟩,⟨(R Z2188 u98 98),Z6352,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3094,Z6991,Z3094,Z3094⟩⟩,⟨⟨Z773,Z5000,Z7565,Z773⟩,⟨(R u96 Z1557 96),Z5728,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2331,(R (R (R Z6548 u52 52) u98 98) u116 116),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7088,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3641,Z7276,(R Z192 u67 67)⟩,⟨Z1145,Z5194,(R Z7752 u98 98),Z1145⟩,⟨Z1871,(R (R Z6005 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6793,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z400,Z3873,Z7404,Z400⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6184,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),Z6925,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z628,Z4887,Z7510,Z628⟩,⟨(R u96 Z1451 96),Z5586,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2227,Z6392,Z2227,Z2227⟩,⟨Z3143,Z7012,Z3143,Z3143⟩⟩,⟨⟨(R u66 Z923 66),Z5038,(R (R Z7599 u52 52) u116 116),(R u66 Z923 66)⟩,⟨(R u96 Z1600 96),Z5772,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z262,Z3701,Z7311,Z262⟩,⟨Z1187,Z5251,(R (R Z7782 u52 52) u116 116),Z1187⟩,⟨Z1954,(R Z6062 u98 98),Z1954,Z1954⟩,⟨Z2776,(R (R Z6823 u52 52) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u66 Z500 66),Z4735,Z7431,(R u66 Z500 66)⟩,⟨Z1351,Z5484,Z1351,Z1351⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z6946,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z689,Z4919,(R Z7528 u98 98),Z689⟩,⟨Z1499,Z5661,Z1499,Z1499⟩,⟨(R u48 Z2249 48),Z6440,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,Z7034,Z3182,Z3182⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5072,(R Z7650 u98 98),(R (R Z988 u67 67) u81 81)⟩,⟨(R u32 Z1640 32),Z5825,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),Z6644,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7156,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z308,Z3761,Z7335,Z308⟩,⟨(R u32 Z1209 32),Z5294,(R (R Z7833 u52 52) u116 116),(R u32 Z1209 32)⟩,⟨Z1989,Z6100,Z1989,Z1989⟩,⟨Z2819,Z6861,Z2819,Z2819⟩⟩,⟨⟨Z544,Z4774,(R (R Z7468 u52 52) u116 116),Z544⟩,⟨Z1394,Z5529,Z1394,Z1394⟩,⟨Z2145,(R Z6310 u98 98),Z2145,Z2145⟩,⟨Z3042,Z6966,Z3042,Z3042⟩⟩,⟨⟨Z737,Z4948,Z7545,Z737⟩,⟨Z1515,Z5692,Z1515,Z1515⟩,⟨(R u112 Z2287 112),Z6492,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,Z7068,Z3235,Z3235⟩⟩,⟨⟨(R Z1040 u116 116),Z5115,(R Z7690 u98 98),(R Z1040 u116 116)⟩,⟨(R u96 Z1657 96),Z5849,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z6704,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R (R Z7196 u52 52) u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3589,(R Z7238 u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1126,Z5171,(R Z7739 u98 98),Z1126⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z6750,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z365,Z3857,Z7379,Z365⟩,⟨(R (R Z1276 u17 17) u57 57),Z5366,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2021,Z6144,Z2021,Z2021⟩,⟨(R Z2887 u116 116),Z6899,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z601,Z4859,Z7498,Z601⟩,⟨(R u32 Z1419 32),Z5569,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R Z6362 u98 98),Z2204,Z2204⟩,⟨Z3105,(R (R (R Z6995 u52 52) u98 98) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,Z7571,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5742,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R Z6554 u98 98),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7092,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3647,Z7287,(R u5 (R u1 Z201 1) 5)⟩,⟨Z1160,Z5206,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1160⟩,⟨(R (R Z1918 u97 97) u117 117),Z6034,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2613 113),Z6797,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3877,Z7409,Z459⟩,⟨Z1317,Z5407,Z1317,Z1317⟩,⟨(R u48 Z2050 48),(R Z6196 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2957 50),Z6932,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u5 Z638 5),Z4900,Z7514,(R u5 Z638 5)⟩,⟨(R u96 Z1458 96),Z5597,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨(R Z3152 u117 117),(R (R Z7016 u52 52) u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z941,Z5045,(R (R Z7618 u52 52) u116 116),Z941⟩,⟨(R u96 Z1604 96),Z5778,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R Z7128 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3707,Z7315,(R u66 Z285 66)⟩,⟨Z1191,Z5267,(R (R Z7786 u52 52) u116 116),Z1191⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6833 u52 52) u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z504,Z4743,(R (R Z7438 u52 52) u116 116),Z504⟩,⟨Z1355,Z5497,Z1355,Z1355⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6272 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z6951,Z3005,Z3005⟩⟩,⟨⟨Z702,Z4927,Z7532,Z702⟩,⟨Z1503,Z5671,Z1503,Z1503⟩,⟨(R u48 Z2259 48),Z6452,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,Z7041,Z3193,Z3193⟩⟩,⟨⟨Z995,Z5082,Z7656,Z995⟩,⟨(R u96 Z1645 96),Z5829,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R (R Z7162 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3821,Z7341,(R u5 Z315 5)⟩,⟨(R u32 Z1218 32),Z5302,(R (R Z7837 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨Z1995,Z6112,Z1995,Z1995⟩,⟨Z2830,(R (R Z6872 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4782,(R (R Z7476 u52 52) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨Z1398,Z5538,Z1398,Z1398⟩,⟨Z2162,Z6320,Z2162,Z2162⟩,⟨Z3046,Z6971,Z3046,Z3046⟩⟩,⟨⟨Z746,Z4967,(R (R Z7552 u52 52) u116 116),Z746⟩,⟨(R u32 Z1520 32),Z5697,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,Z6502,Z2308,Z2308⟩,⟨Z3250,Z7074,Z3250,Z3250⟩⟩,⟨⟨(R u5 Z1056 5),Z5132,(R Z7695 u98 98),(R u5 Z1056 5)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5856,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2436 112),Z6715,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,Z7204,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3553,Z7210,(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5147,(R (R Z7718 u52 52) u116 116),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5865,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6723,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3826,(R Z7355 u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5330,Z7852,(R u96 Z1235 96)⟩,⟨Z2006,Z6122,Z2006,Z2006⟩,⟨(R Z2835 u117 117),Z6886,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z565,Z4792,Z7487,Z565⟩,⟨Z1403,Z5544,Z1403,Z1403⟩,⟨Z2178,Z6330,Z2178,Z2178⟩,⟨Z3051,(R (R Z6976 u52 52) u116 116),Z3051,Z3051⟩⟩,⟨⟨Z762,Z4975,Z7557,Z762⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2317,Z6520,Z2317,Z2317⟩,⟨Z3260,Z7081,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3615,(R (R (R Z7251 u52 52) u98 98) u116 116),(R u66 Z181 66)⟩,⟨Z1131,Z5181,(R Z7745 u98 98),Z1131⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨(R u112 Z2485 112),Z6765,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z3863,(R (R Z7387 u52 52) u116 116),Z379⟩,⟨Z1284,Z5380,Z1284,Z1284⟩,⟨Z2026,Z6160,Z2026,Z2026⟩,⟨(R u113 Z2924 113),(R (R Z6911 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z614,Z4865,Z7503,Z614⟩,⟨(R u32 Z1431 32),Z5575,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7000 u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5028,(R Z7589 u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5752,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z6572,Z2340,Z2340⟩,⟨Z3331,(R (R Z7101 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3663,Z7300,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1175,Z5229,(R Z7764 u98 98),Z1175⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨(R Z2626 u116 116),Z6802,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3882,Z7420,(R (R Z480 u2 2) u9 9)⟩,⟨Z1338,Z5417,Z1338,Z1338⟩,⟨(R u112 Z2067 112),Z6216,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2964 50),Z6937,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4907,Z7521,(R (R Z665 u69 69) u73 73)⟩,⟨Z1484,Z5646,Z1484,Z1484⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨(R Z3157 u117 117),(R (R Z7023 u52 52) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z969,Z5056,(R (R Z7637 u52 52) u116 116),Z969⟩,⟨(R u32 Z1627 32),Z5813,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6624,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3424,(R Z7133 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3719,(R Z7322 u98 98),(R u66 Z291 66)⟩,⟨Z1197,Z5275,(R (R Z7804 u52 52) u116 116),Z1197⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨Z2796,(R (R (R Z6842 u52 52) u98 98) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z519,Z4751,(R Z7448 u98 98),Z519⟩,⟨Z1375,Z5513,Z1375,Z1375⟩,⟨(R (R Z2134 u73 73) u97 97),Z6294,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6957,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z719,Z4935,Z7538,Z719⟩,⟨Z1508,Z5684,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z6466,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,Z7054,Z3208,Z3208⟩⟩,⟨⟨Z1018,Z5103,(R (R Z7673 u52 52) u116 116),Z1018⟩,⟨(R u96 Z1650 96),Z5835,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z6676,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3463,Z7181,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3560,Z7214,Z141⟩,⟨Z1101,Z5151,(R (R Z7722 u52 52) u116 116),Z1101⟩,⟨(R Z1812 u97 97),Z5870,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2473 112),Z6732,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3830,(R Z7359 u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z5355,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2013,(R Z6130 u98 98),Z2013,Z2013⟩,⟨Z2840,(R Z6891 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z590,Z4816,(R Z7491 u98 98),Z590⟩,⟨Z1407,Z5561,Z1407,Z1407⟩,⟨Z2185,Z6344,Z2185,Z2185⟩,⟨(R Z3078 u52 52),(R Z6982 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z768,Z4994,Z7562,Z768⟩,⟨(R u96 Z1548 96),Z5710,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R Z6534 u98 98),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7085 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3619,Z7265,Z185⟩,⟨Z1140,Z5189,(R Z7749 u98 98),Z1140⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5990 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6783 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z385,Z3869,(R Z7401 u98 98),Z385⟩,⟨(R (R Z1304 u73 73) u81 81),Z5395,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6920,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u5 Z620 5),Z4882,Z7507,(R u5 Z620 5)⟩,⟨(R u96 Z1445 96),Z5583,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,Z6384,Z2224,Z2224⟩,⟨Z3137,Z7009,Z3137,Z3137⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5034,(R Z7593 u98 98),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1581 32),Z5767,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨Z3339,(R Z7108 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3684,Z7307,(R u5 Z251 5)⟩,⟨Z1181,Z5247,(R (R Z7770 u52 52) u116 116),Z1181⟩,⟨Z1943,Z6054,Z1943,Z1943⟩,⟨Z2749,Z6806,Z2749,Z2749⟩⟩,⟨⟨Z497,Z3886,Z7427,Z497⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R u112 Z2074 112),Z6244,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z6942,Z2991,Z2991⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4914,(R (R (R Z7525 u52 52) u98 98) u116 116),(R (R Z670 u69 69) u73 73)⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨(R u48 Z2243 48),(R (R Z6428 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,Z7027,Z3179,Z3179⟩⟩,⟨⟨(R Z984 u81 81),Z5066,(R (R (R Z7646 u52 52) u98 98) u116 116),(R Z984 u81 81)⟩,⟨(R u32 Z1635 32),Z5819,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2387 112),Z6634,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,(R (R Z7139 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z300,Z3758,Z7328,Z300⟩,⟨Z1201,Z5290,Z7814,Z1201⟩,⟨Z1983,Z6092,Z1983,Z1983⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6847 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4760,(R Z7452 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨Z1388,Z5524,Z1388,Z1388⟩,⟨Z2141,Z6302,Z2141,Z2141⟩,⟨Z3034,(R Z6961 u98 98),Z3034,Z3034⟩⟩,⟨⟨Z724,Z4940,Z7542,Z724⟩,⟨Z1512,Z5689,Z1512,Z1512⟩,⟨(R u112 Z2281 112),Z6480,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3223,Z7061,Z3223,Z3223⟩⟩,⟨⟨(R Z1037 u116 116),Z5109,(R (R Z7677 u52 52) u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1654 96),Z5841,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6692,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,Z7190,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3572,Z7230,Z161⟩,⟨Z1122,Z5166,(R Z7736 u98 98),Z1122⟩,⟨(R (R Z1817 u67 67) u97 97),Z5938,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),Z6741,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z357,Z3854,Z7366,Z357⟩,⟨Z1250,Z5361,Z1250,Z1250⟩,⟨Z2017,Z6138,Z2017,Z2017⟩,⟨Z2869,Z6896,Z2869,Z2869⟩⟩,⟨⟨Z595,Z4847,(R (R Z7495 u52 52) u116 116),Z595⟩,⟨Z1411,Z5566,Z1411,Z1411⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R Z3100 u116 116),(R Z6992 u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z774,Z5001,Z7566,Z774⟩,⟨(R u96 Z1558 96),Z5731,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,(R Z6549 u98 98),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7089 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3642,(R (R Z7278 u52 52) u116 116),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1147,Z5196,(R Z7753 u98 98),Z1147⟩,⟨(R u5 Z1886 5),(R (R Z6008 u52 52) u116 116),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6794,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z403,Z3874,(R (R Z7405 u52 52) u116 116),Z403⟩,⟨Z1313,Z5402,Z1313,Z1313⟩,⟨(R u48 Z2041 48),Z6186,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),(R (R Z6926 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u5 Z632 5),Z4888,Z7511,(R u5 Z632 5)⟩,⟨(R u96 Z1452 96),Z5589,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,⟨Z3144,Z7013,Z3144,Z3144⟩⟩,⟨⟨(R u66 Z926 66),Z5040,(R (R Z7606 u52 52) u116 116),(R u66 Z926 66)⟩,⟨(R u96 Z1601 96),Z5773,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6602,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z263,Z3703,Z7312,Z263⟩,⟨Z1188,Z5252,(R (R Z7783 u52 52) u116 116),Z1188⟩,⟨Z1958,(R Z6063 u98 98),Z1958,Z1958⟩,⟨Z2780,Z6825,Z2780,Z2780⟩⟩,⟨⟨Z501,Z4737,Z7432,Z501⟩,⟨Z1352,Z5487,Z1352,Z1352⟩,⟨(R (R Z2104 u33 33) u57 57),Z6262,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z6947,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z694,Z4920,(R Z7529 u98 98),Z694⟩,⟨Z1500,Z5662,Z1500,Z1500⟩,⟨(R u48 Z2253 48),Z6444,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,Z7035,Z3184,Z3184⟩⟩,⟨⟨Z989,Z5078,(R Z7651 u98 98),Z989⟩,⟨(R u32 Z1642 32),Z5826,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z6648,Z2401,Z2401⟩,⟨Z3439,(R (R Z7158 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z309,Z3762,Z7336,Z309⟩,⟨(R u32 Z1210 32),Z5296,(R (R Z7834 u52 52) u116 116),(R u32 Z1210 32)⟩,⟨Z1990,Z6102,Z1990,Z1990⟩,⟨Z2820,Z6862,Z2820,Z2820⟩⟩,⟨⟨Z545,Z4775,Z7472,Z545⟩,⟨Z1395,Z5530,Z1395,Z1395⟩,⟨Z2146,(R Z6312 u98 98),Z2146,Z2146⟩,⟨Z3043,Z6967,Z3043,Z3043⟩⟩,⟨⟨Z739,Z4950,(R (R Z7546 u52 52) u116 116),Z739⟩,⟨Z1516,Z5693,Z1516,Z1516⟩,⟨Z2292,(R Z6494 u98 98),Z2292,Z2292⟩,⟨Z3236,Z7069,Z3236,Z3236⟩⟩,⟨⟨(R Z1041 u116 116),Z5120,(R (R (R Z7691 u52 52) u98 98) u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1658 96),Z5852,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6708,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,Z7200,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3591,(R (R Z7242 u52 52) u116 116),(R (R Z165 u2 2) u3 3)⟩,⟨Z1127,Z5172,(R Z7740 u98 98),Z1127⟩,⟨Z1827,Z5964,Z1827,Z1827⟩,⟨(R u112 Z2481 112),Z6752,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z366,Z3859,(R (R Z7383 u52 52) u116 116),Z366⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5372,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2022,(R (R Z6146 u52 52) u116 116),Z2022,Z2022⟩,⟨(R Z2888 u116 116),Z6900,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z605,Z4860,Z7499,Z605⟩,⟨(R u32 Z1420 32),Z5570,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R Z6364 u98 98),Z2205,Z2205⟩,⟨Z3108,(R Z6996 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R (R Z7572 u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5743,Z1572,Z1572⟩,⟨Z2336,(R Z6556 u98 98),Z2336,Z2336⟩,⟨Z3318,Z7093,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3649,Z7290,(R u5 (R u1 Z205 1) 5)⟩,⟨Z1161,Z5221,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1161⟩,⟨(R (R Z1919 u69 69) u97 97),Z6036,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2614 113),Z6798,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,Z3878,Z7410,Z471⟩,⟨Z1333,Z5411,Z1333,Z1333⟩,⟨(R u112 Z2058 112),Z6198,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z6933,Z2958,Z2958⟩⟩,⟨⟨Z647,Z4901,(R (R Z7516 u52 52) u116 116),Z647⟩,⟨Z1463,Z5616,Z1463,Z1463⟩,⟨Z2235,Z6406,Z2235,Z2235⟩,⟨(R Z3153 u117 117),Z7017,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5046,(R (R Z7620 u52 52) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5784,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z6610,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,(R Z7129 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3708,Z7316,(R u66 Z286 66)⟩,⟨Z1192,Z5269,Z7792,Z1192⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨(R (R Z2785 u114 114) u117 117),Z6837,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z505 66),Z4744,Z7441,(R u66 Z505 66)⟩,⟨Z1356,Z5502,Z1356,Z1356⟩,⟨Z2110,Z6280,Z2110,Z2110⟩,⟨Z3006,(R (R Z6953 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z703,Z4929,(R (R Z7533 u52 52) u116 116),Z703⟩,⟨Z1504,Z5679,Z1504,Z1504⟩,⟨(R u48 Z2260 48),(R Z6454 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3201,Z7044,Z3201,Z3201⟩⟩,⟨⟨Z997,Z5086,(R (R Z7661 u52 52) u116 116),Z997⟩,⟨(R u96 Z1646 96),Z5831,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R (R Z6660 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,Z7172,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z320,Z3822,(R Z7343 u98 98),Z320⟩,⟨(R u32 Z1219 32),Z5306,(R (R Z7838 u52 52) u116 116),(R u32 Z1219 32)⟩,⟨Z1996,Z6114,Z1996,Z1996⟩,⟨Z2831,Z6876,Z2831,Z2831⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4785,(R (R Z7478 u52 52) u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨Z1399,Z5539,Z1399,Z1399⟩,⟨Z2165,Z6322,Z2165,Z2165⟩,⟨Z3047,(R Z6972 u98 98),Z3047,Z3047⟩⟩,⟨⟨Z747,Z4969,(R (R Z7553 u52 52) u116 116),Z747⟩,⟨(R u32 Z1522 32),Z5698,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6504,Z2312,Z2312⟩,⟨Z3251,(R (R Z7076 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5136,(R Z7696 u98 98),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6716,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3512,(R Z7205 u98 98),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38559 ok38559)
