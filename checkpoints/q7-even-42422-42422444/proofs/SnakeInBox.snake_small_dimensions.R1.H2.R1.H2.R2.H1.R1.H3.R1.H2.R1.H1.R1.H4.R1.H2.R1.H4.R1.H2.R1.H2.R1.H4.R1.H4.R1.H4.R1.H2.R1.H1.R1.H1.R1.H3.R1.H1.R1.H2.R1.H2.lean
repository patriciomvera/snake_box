import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s13979 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 9224317901636362715206) (lf 188431) (lf 188431)) (lf 51132995625029) (lf 3383707) (lf 97861098684438)) (node (lf 1400875) (lf 17114587355) (lf 137447141064716) (lf 93461307244580)) (node (lf 135252682399922) (lf 1675405039931916340) (lf 891790796242862094) (lf 1071954575231434790)) (node (lf 1630279) (lf 3227943) (lf 1125993373518610452) (lf 8560199070791429079082))) (node (node (node (lf 113261375897743) (lf 130855977467986) (lf 113261375897743) (lf 113261375897743)) (lf 122609976631495) (lf 909835981346619425) (lf 909835981346619414)) (node (lf 1433647) (lf 1925349) (lf 108856349327372) (lf 1071950177184858148)) (node (lf 103916399583387) (lf 9445854497302006923448) (lf 111060204470286) (lf 1098987168514752550)) (node (lf 15638012103) (lf 3359035) (lf 1098989367538040852) (lf 945853783786160178))) (node (node (lf 119859250954395) (lf 67626072629275) (lf 127550328307724) (lf 1071972167417741334)) (node (lf 16174686377) (lf 7449960491) (lf 1099009158747635724) (lf 909835981346619428)) (node (lf 12685107357) (lf 69827243729007) (lf 135247849242644) (lf 1126027458379579430)) (node (lf 14765654221) (lf 3227987) (lf 93461307228182) (lf 9002956961756329164850))) (node (node (lf 1319065) (lf 9224371956382669815962) (lf 2550431756) (lf 84666959052826)) (node (lf 134702591025331) (lf 1144046262788145326) (lf 9529638926) (lf 801734195516096550)) (node (lf 17114325175) (lf 3178773) (lf 115454224154644) (lf 9224173771055123808298)) (node (lf 14027448525) (lf 3244399) (lf 311318) (lf 1071972167417741380)))) (node (node (node (node (lf 581655) (lf 9003083073541012045894) (lf 581655) (lf 581655)) (lf 48933972254741) (lf 8657354764) (lf 1044932977064558614)) (node (lf 1342130966965354539) (lf 14967038111) (lf 945849385739436044) (lf 115454224154660)) (node (lf 16711622837) (lf 9298262528114529304756) (lf 1098956382188912654) (lf 115454224400422)) (node (lf 1468220762757857351) (lf 3244331) (lf 1071954575231434772) (lf 9224281857446180896810))) (node (node (node (lf 1243039680132513813) (lf 134156391448686) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1108007568553951430) (lf 78069889089548) (lf 1071965570347876374)) (node (lf 91277957943850287122137102) (lf 16443580645) (lf 909835981346619404) (lf 909824986230177828)) (node (lf 138001260109995) (lf 13946306040904549089338) (lf 130851414065166) (lf 1071967769371164710)) (node (lf 1486246156383649867) (lf 3178821) (lf 1071984262045827092) (lf 1098976173398458418))) (node (node (lf 121508719730843) (lf 121510733439131) (lf 137447140917260) (lf 15972810774)) (node (lf 168228903354419) (lf 16846282987) (lf 801718802353127438) (lf 945866977925742628)) (node (lf 16980091061) (lf 9445881521099197104318) (lf 97859890610196) (lf 16778215462)) (node (lf 114912858300559) (lf 3391835) (lf 111055640756246) (lf 9224443991430813040690))) (node (node (lf 160532187643941) (lf 14832853197) (lf 294924) (lf 1098962979258679322)) (node (lf 134153036538034) (lf 1153054011328954544) (lf 693632410356760590) (lf 945849385739436070)) (node (lf 96718788214909369626001440) (lf 3244315) (lf 134148203528212) (lf 1044928579018194986)) (node (lf 16174948553) (lf 3309941) (lf 137447141064726) (lf 15972810820)))) (node (node (node (node (lf 1206988891270283277) (lf 9224317903835385970762) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 134155184283858) (lf 108856349081633) (lf 108856349327382)) (node (lf 128655344107691) (lf 106390194915959185433296928) (lf 97861098684428) (lf 134148203528228)) (node (lf 67624059232283) (lf 1684415537855774774) (lf 97866064740366) (lf 134148203773990)) (node (lf 14362935495) (lf 3457325) (lf 127550328700948) (lf 9076743933653255077930))) (node (node (lf 118759605141657) (lf 16711885015) (lf 2416082956) (lf 1044946171204288534)) (node (lf 1071961176731410574) (lf 1621361844068098120) (lf 945866977925742604) (lf 1125997771565187108)) (node (lf 9224218816401005428890) (lf 9298289549712696230074) (lf 2550317076) (lf 1044950569250865190)) (node (lf 119860593524939) (lf 3293511) (lf 84664945688598) (lf 9224263847445717893170))) (node (node (lf 105014032031887) (lf 138003676356819) (lf 4563582988) (lf 1108016358136594454)) (node (lf 133053122248883) (lf 16846250155) (lf 1098956382188765198) (lf 14093533220)) (node (lf 4228341807) (lf 2105599) (lf 294932) (lf 1108019656671526950)) (node (lf 131405532717255) (lf 3162467) (lf 135247849357334) (lf 1071965570347876420))) (node (node (lf 3691372583) (lf 14832803997) (lf 97859890626572) (lf 909811792090791962)) (node (lf 30239992635415) (lf 16443662515) (lf 801718802353258510) (lf 1098971775351734310)) (node (lf 1548473) (lf 3359007) (lf 93463052107796) (lf 1125993373518823466)) (node (lf 185823505580115) (lf 3309943) (lf 909820588183601174) (lf 1126034055449444420)))) (node (node (node (node (lf 113811198828687) (lf 137452510462026) (lf 113811198828687) (lf 113811198828687)) (lf 65426781003799) (lf 135247849373729) (lf 557078)) (node (lf 11068316686594672508940) (lf 1810649) (lf 11945787404) (lf 93463052107812)) (node (lf 94905178124558541550600218) (lf 66528440393833) (lf 945833992576860174) (lf 945864778902454310)) (node (lf 57730333745221) (lf 3227955) (lf 1071965570347876372) (lf 130853293113386))) (node (node (lf 1270064576834289691) (lf 1794139) (lf 4563566604) (lf 1107996566926999574)) (node (lf 11879702697) (lf 1117024664621220008) (lf 1126010965704917004) (lf 557092)) (node (lf 8389107757) (lf 1153060609606975676) (lf 111055640641556) (lf 1126015363751493670)) (node (lf 1679437) (lf 3260747) (lf 1098962979258581014) (lf 9002920932959310135346))) (node (node (lf 270365) (lf 138003407790235) (lf 127550328324108) (lf 1126035154961088534)) (node (lf 29140480991253) (lf 13503584176538449985582) (lf 801718802353143822) (lf 15972810788)) (node (lf 12819325087) (lf 3187075) (lf 93461307244564) (lf 7305712387385840779306)) (node (lf 122609439662223) (lf 3309923) (lf 108856349081622) (lf 13556596804))) (node (node (lf 31338833174565) (lf 6376087639) (lf 127550328455180) (lf 111061009776666)) (node (lf 135802102669491) (lf 16846315731) (lf 1125977980355772430) (lf 891810587452260390)) (node (lf 1459212463857270853) (lf 3260709) (lf 11408850964) (lf 9002902914162754109482)) (node (lf 133055538430163) (lf 3244411) (lf 1071950177184858134) (lf 8781560015069509140550))))) (node (node (node (node (node (lf 319503) (lf 130855172161606) (lf 319503) (lf 319503)) (lf 64327135158341) (lf 7822230220953321111580) (lf 891810587452260374)) (node (lf 32438747504683) (lf 14967070879) (lf 801734195516096524) (lf 4563714084)) (node (lf 3825639465) (lf 1675407238955171892) (lf 945833992576614414) (lf 1125997771565187110)) (node (lf 5302198343) (lf 3326247) (lf 945853783786012692) (lf 111062083518506))) (node (node (node (lf 11879456911) (lf 9003083080138081812562) (lf 11879456911) (lf 11879456911)) (lf 135804116164807) (lf 909835985037639750) (lf 945864778902454294)) (node (lf 25841409253391) (lf 1990885) (lf 111055641018380) (lf 1125993373518610468)) (node (lf 105015911276715) (lf 2056315) (lf 115458251046926) (lf 1107994367903711270)) (node (lf 1663051) (lf 3350935) (lf 1107996566926999572) (lf 1044932977064706098))) (node (node (lf 119859250970779) (lf 104576584825608357357895706) (lf 163852) (lf 15570108438)) (node (lf 16174686353) (lf 8255266891) (lf 78066802130958) (lf 13288128548)) (node (lf 16980091067) (lf 140204578889967) (lf 137447140933652) (lf 15972810790)) (node (lf 1695823) (lf 3277139) (lf 97859890610198) (lf 9224317890641246437426))) (node (node (lf 1319057) (lf 6241869901) (lf 93461307228172) (lf 891797393312628762)) (node (lf 134702859460787) (lf 1144045712696787118) (lf 1071934784021905422) (lf 93463052107814)) (node (lf 12819226783) (lf 3277077) (lf 127550328455188) (lf 891806189405896746)) (node (lf 14027448521) (lf 3285391) (lf 130849265991702) (lf 1126015363751493700)))) (node (node (node (node (lf 581671) (lf 8560235117180634153034) (lf 581671) (lf 581671)) (lf 64327135043605) (lf 111059332055062) (lf 11945787414)) (node (lf 1342130966965370923) (lf 17114587343) (lf 11408850956) (lf 127550328455204)) (node (lf 16711622825) (lf 1684415537923154006) (lf 1125977980355788814) (lf 127550328700966)) (node (lf 118211393167559) (lf 3260715) (lf 1125997771565187092) (lf 8560235099588448108586))) (node (node (node (lf 3691241495) (lf 137454926381166) (lf 3691241495) (lf 3691241495)) (lf 5973401673) (lf 9529573388) (lf 1098987168514752534)) (node (lf 97318524510351) (lf 16376463589) (lf 13288128524) (lf 945853783786012708)) (node (lf 138001260109979) (lf 9372081034555501134042) (lf 134149948997646) (lf 1098989367538040870)) (node (lf 1486246157188956235) (lf 3227973) (lf 16778215444) (lf 1125997771565334578))) (node (node (lf 103364831715482) (lf 138003542139083) (lf 2416099340) (lf 16509747222)) (node (lf 168229171789875) (lf 16040943819) (lf 909805195020632078) (lf 13556596772)) (node (lf 12684992669) (lf 9445881518900173848766) (lf 4563697684) (lf 1099009158747635750)) (node (lf 131405666967751) (lf 3318163) (lf 115454224138262) (lf 909835981346619460))) (node (node (lf 160532187676709) (lf 14832853149) (lf 134148203511820) (lf 1107970178647638042)) (node (lf 134153036562613) (lf 16577896691) (lf 693632410490978318) (lf 1044928579017981990)) (node (lf 1564861) (lf 3277083) (lf 135247849373716) (lf 11409063978)) (node (lf 14027399313) (lf 3211639) (lf 801734195516096534) (lf 16778215492)))) (node (node (node (node (lf 1207006484530167821) (lf 127556905664586) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 134155184308437) (lf 108860308766758) (lf 111055641018390)) (node (lf 128655344124075) (lf 1827037) (lf 891810587452260364) (lf 135247849373732)) (node (lf 32439015923739) (lf 140204310192311) (lf 9002812826777043746830) (lf 135247849619494)) (node (lf 14362984647) (lf 3359023) (lf 130849266237460) (lf 9224317886243199926314))) (node (node (lf 1269787) (lf 14564384921) (lf 2550300684) (lf 13556596758)) (node (lf 3288719401) (lf 1117024664621449416) (lf 1044946171204288524) (lf 108856349327396)) (node (lf 9224227823600260169882) (lf 9372076526007534436538) (lf 93461307113492) (lf 14093533222)) (node (lf 128656686547147) (lf 3162443) (lf 1044919782924828694) (lf 7748542335944778924082))) (node (node (lf 999903581619609754) (lf 138003407855819) (lf 108856348950540) (lf 1126030756914511894)) (node (lf 133053390684339) (lf 15772246187) (lf 1125977980355641358) (lf 1071972167417741348)) (node (lf 8523341879) (lf 2105597) (lf 130849265975316) (lf 1126034055449444390)) (node (lf 113813078204559) (lf 3195235) (lf 137447141048342) (lf 1098987168514752580))) (node (node (lf 1324087980348211239) (lf 16980353229) (lf 4563714060) (lf 945840589646626842)) (node (lf 65424633258023) (lf 16846348531) (lf 78069889269774) (lf 1107978974740693030)) (node (lf 1548465) (lf 3178789) (lf 891806189405683732) (lf 7748524317148222898218)) (node (lf 185823505596499) (lf 3449251) (lf 945849385739436054) (lf 1126035154961088580)))) (node (node (node (node (lf 95668115996815) (lf 9076870052035007725642) (lf 95668115996815) (lf 95668115996815)) (lf 119311441748167) (lf 135248588226598) (lf 130849266237462)) (node (lf 11812577450) (lf 1810641) (lf 1071954575231434764) (lf 891806189405683748)) (node (lf 103916399648939) (lf 136905775554793) (lf 9530015758) (lf 1044943972181000230)) (node (lf 128107132035271) (lf 3277107) (lf 1044946171204288532) (lf 137450362978346))) (node (node (lf 120409073901723) (lf 67626072694859) (lf 108856348934156) (lf 1126010965704917014)) (node (lf 11879702673) (lf 1925227) (lf 14093533196) (lf 130849266237476)) (node (lf 8389107741) (lf 1153060609606779068) (lf 127550328324116) (lf 15570108454)) (node (lf 44535388921925) (lf 3293515) (lf 1107970178647539734) (lf 9224281861844227407922))) (node (node (lf 270353) (lf 9224371956933029675210) (lf 180236) (lf 909811792090529818)) (node (lf 64324987412517) (lf 132507191861423) (lf 891790796242731022) (lf 16509747236)) (node (lf 17114325179) (lf 3252619) (lf 97859890626580) (lf 7453286339975785627690)) (node (lf 131405532684431) (lf 3342691) (lf 111055640772630) (lf 1098989367538040900))) (node (node (lf 57727112241189) (lf 8523604047) (lf 311308) (lf 135250265948186)) (node (lf 135802505322675) (lf 16846315699) (lf 765690004797440014) (lf 909824986230177830)) (node (lf 178125984563269) (lf 3309861) (lf 1071950177184858132) (lf 9076689890457726533674)) (node (lf 133055538446547) (lf 3391869) (lf 1098971775351734294) (lf 9224281872839343685702))))) (node (node (node (node (node (lf 581647) (lf 134153707094086) (lf 581647) (lf 581647)) (lf 46734814781461) (lf 9371783759039157452854) (lf 909824986230177814)) (node (lf 1342104577880981547) (lf 14967038159) (lf 891806189405683724) (lf 108856349081636)) (node (lf 12416639157) (lf 139104664330421) (lf 9529769998) (lf 108856349327398)) (node (lf 5839069255) (lf 3424553) (lf 1044932977064558612) (lf 8781559999676346351658))) (node (node (node (lf 14026940559) (lf 9224444009022999085138) (lf 14026940559) (lf 14026940559)) (lf 1108007568621101266) (lf 78066802081804) (lf 1044943972181000214)) (node (lf 61026049810471) (lf 1990891) (lf 130849266237452) (lf 97861098684452)) (node (lf 138001528610995) (lf 69827243499579) (lf 9002956941965119864846) (lf 1126008766681628710)) (node (lf 50033081294923) (lf 3375425) (lf 1126010965704917012) (lf 11945934898))) (node (node (lf 1286173) (lf 121510733439179) (lf 130849265844236) (lf 1071984262045827094)) (node (lf 1466419) (lf 8255266859) (lf 78067741655054) (lf 1071965570347876388)) (node (lf 12685058221) (lf 9445881521099734106334) (lf 84664945688596) (lf 16375513126)) (node (lf 61029271330891) (lf 3293523) (lf 4563697686) (lf 9224416969833048768562))) (node (node (lf 29140078370853) (lf 8389369885) (lf 97859890610188) (lf 10335076378)) (node (lf 103366442524850) (lf 1974385) (lf 1107963581577740302) (lf 891806189405683750)) (node (lf 17114325167) (lf 3293461) (lf 311316) (lf 909820588183814186)) (node (lf 16174948559) (lf 3482023) (lf 134148203528214) (lf 15570108484)))) (node (node (node (node (lf 1646737) (lf 115462277578826) (lf 1646737) (lf 1646737)) (lf 134705007206611) (lf 1318934) (lf 1071954575231434774)) (node (lf 102266259734699) (lf 14966972575) (lf 1071950177184858124) (lf 311332)) (node (lf 16711622809) (lf 1684415537923153974) (lf 93468018163726) (lf 557094)) (node (lf 117661570236615) (lf 3309867) (lf 111055641018388) (lf 115460130095146))) (node (node (node (lf 5838725143) (lf 135256305746036) (lf 5838725143) (lf 5838725143)) (lf 14564384981) (lf 1125977980355592204) (lf 1126008766681628694)) (node (lf 105015105904783) (lf 1908841) (lf 1071965570347876364) (lf 11945787428)) (node (lf 138001260044443) (lf 9372081034555501002938) (lf 137448483930126) (lf 1107996566926999590)) (node (lf 1486246157188972619) (lf 3293509) (lf 1099009158747635732) (lf 7748524321546269409330))) (node (node (lf 120958896832669) (lf 121510733373595) (lf 93461307113484) (lf 16778215446)) (node (lf 168229171806259) (lf 16040943787) (lf 945833992576466958) (lf 1071967769371164708)) (node (lf 16980091053) (lf 1056895) (lf 111055640756244) (lf 1108016358136594470)) (node (lf 114912858267791) (lf 3375457) (lf 294934) (lf 945864778902454340))) (node (node (lf 3154452519) (lf 14832804045) (lf 137447141048332) (lf 1125984577425555482)) (node (lf 1499191) (lf 16846332147) (lf 8559982882616152113166) (lf 11408850982)) (node (lf 1564857) (lf 3293467) (lf 137447141064724) (lf 1071950177185071146)) (node (lf 1728595) (lf 3252619) (lf 93463052107798) (lf 1099009158747635780)))) (node (node (node (node (lf 1171471) (lf 9224416983027188301898) (lf 1171471) (lf 1171471)) (lf 1761367) (lf 1318950) (lf 115454224400406)) (node (lf 1417261) (lf 1827033) (lf 909824986230177804) (lf 137447141064740)) (node (lf 67623924949035) (lf 1144050661371822294) (lf 9224173755661961019406) (lf 137447141310502)) (node (lf 1646665) (lf 3162419) (lf 909835981346619412) (lf 9076843012845057409066))) (node (node (lf 1270064574955225115) (lf 14564368585) (lf 93461307097100) (lf 1071967769371164694)) (node (lf 3288703017) (lf 1080992018976014504) (lf 1071967769371164684) (lf 111055641018404)) (node (lf 4094124085) (lf 14020102025499227422780) (lf 97859890495508) (lf 1098993765584617510)) (node (lf 128657491853515) (lf 3195211) (lf 10334978070) (lf 111062620389426))) (node (node (lf 999903581619609742) (lf 120410684874907) (lf 111055640641548) (lf 1108019656671526934)) (node (lf 133053390700723) (lf 1957999) (lf 78067741671438) (lf 1098993765584617508)) (node (lf 12819325111) (lf 2105593) (lf 134148203511828) (lf 1126035154961088550)) (node (lf 131405532717199) (lf 3228003) (lf 97859890626582) (lf 1126008766681628740))) (node (node (lf 1384489) (lf 14832738461) (lf 108856349081612) (lf 1125984577425801242)) (node (lf 65424633258007) (lf 16577880275) (lf 945833992576598030) (lf 1125993373518610470)) (node (lf 1515697) (lf 3195173) (lf 909820588183601172) (lf 8560181056392919564330)) (node (lf 120410953392339) (lf 3187075) (lf 1044928579017981974) (lf 7748542346939895201862)))) (node (node (node (node (lf 113260302041231) (lf 9224444004624952574026) (lf 113260302041231) (lf 113260302041231)) (lf 135804250415315) (lf 909820591874850858) (lf 135247849619478)) (node (lf 12617883818) (lf 9445732885817342951584) (lf 1098976173398310924) (lf 909820588183601188)) (node (lf 103916399648923) (lf 136905775325369) (lf 1125977980356034574) (lf 13288128550)) (node (lf 14027399367) (lf 3309875) (lf 13556596756) (lf 9003083058147849257002))) (node (node (lf 102265185861787) (lf 50033349713947) (lf 111055640625164) (lf 1044950569250865174)) (node (lf 16174686383) (lf 8255299691) (lf 1071972167417741324) (lf 134148203773988)) (node (lf 12685107381) (lf 1153060609204125884) (lf 180244) (lf 1071984262045827110)) (node (lf 51132458688581) (lf 3342667) (lf 1125984577425457174) (lf 115460666966066))) (node (node (lf 1319071) (lf 9224371956933029675162) (lf 130849265860620) (lf 945840589646364698)) (node (lf 64324987412501) (lf 140203773255855) (lf 945833992576483342) (lf 16778215460)) (node (lf 12819292335) (lf 3350935) (lf 4563714068) (lf 7748434245155675324458)) (node (lf 8781650092566125297806) (lf 3211625) (lf 115454224154646) (lf 1126010965704917060))) (node (node (lf 57727649128485) (lf 14967070935) (lf 130849265991692) (lf 137449289236506)) (node (lf 135252279746738) (lf 16309182643) (lf 801718802353274894) (lf 945853783786012710)) (node (lf 178126521434181) (lf 3326245) (lf 1098971775351734292) (lf 9224263843047671382058)) (node (lf 1744981) (lf 3416479) (lf 1107978974740693014) (lf 115462009143366))))) (node (node (node (node (node (lf 319511) (lf 137452242026566) (lf 319511) (lf 319511)) (lf 64327135158293) (lf 2550407180) (lf 945853783786012694)) (node (lf 1342130966160048171) (lf 17114587351) (lf 909820588183601164) (lf 111055640772644)) (node (lf 16711622839) (lf 9298276040563618513108) (lf 1071934784022036494) (lf 111055641018406)) (node (lf 5839118407) (lf 3162411) (lf 11945787412) (lf 9076707904856236048426))) (node (node (node (lf 936845490254913678) (lf 130857453863016) (lf 936845490254913678) (lf 936845490254913678)) (lf 1108004270019068102) (lf 801718802353078284) (lf 13288128534)) (node (lf 61026049810447) (lf 16242262244) (lf 137447141310476) (lf 891810587452260388)) (node (lf 102816351084699) (lf 13946306041455445885018) (lf 9224317870850037137422) (lf 13556596774)) (node (lf 58829979623499) (lf 3440961) (lf 1071972167417741332) (lf 1071954575231582258))) (node (node (lf 15944730714125) (lf 138003542139091) (lf 134148203380748) (lf 1108013059601661974)) (node (lf 32439284441139) (lf 7181262891) (lf 78067875872782) (lf 1126008766681628708)) (node (lf 12685058205) (lf 9445881521099733975230) (lf 2550431764) (lf 16509747238)) (node (lf 114912858300615) (lf 3342675) (lf 108856349065238) (lf 130853829984306))) (node (node (lf 160531650773029) (lf 14832853205) (lf 115454224138252) (lf 1071941381091803162)) (node (lf 134152768102578) (lf 1153054011731607728) (lf 1125977980355657742) (lf 909820588183601190)) (node (lf 17114325151) (lf 3326229) (lf 130849265991700) (lf 945849385739649066)) (node (lf 14027432137) (lf 3178869) (lf 135247849373718) (lf 1126027458379579460)))) (node (node (node (node (lf 109962438312080) (lf 8781596046065551425610) (lf 109962438312080) (lf 109962438312080)) (lf 134154915848402) (lf 2105366) (lf 1125997771565187094)) (node (lf 128654538801323) (lf 17114587295) (lf 1125993373518610444) (lf 130849265991716)) (node (lf 1531963) (lf 1684412239320891446) (lf 801718803561332750) (lf 130849266237478)) (node (lf 13826064583) (lf 3326251) (lf 115454224400404) (lf 8781596028473365381162))) (node (node (node (lf 5838921751) (lf 9224480053213180903534) (lf 5838921751) (lf 5838921751)) (lf 14564384969) (lf 1476558860) (lf 945866977925742614)) (node (lf 131403384971407) (lf 66527500509225) (lf 1126008766681628684) (lf 1071954575231434788)) (node (lf 9224227824150620029082) (lf 9372081034554964132026) (lf 2416099348) (lf 1126010965704917030)) (node (lf 1053962173398221003) (lf 3342661) (lf 1126030756914511892) (lf 108863597101106))) (node (node (lf 86441664369572614550765582) (lf 122610245066955) (lf 97859890495500) (lf 1099009158747635734)) (node (lf 102266796671155) (lf 16846250187) (lf 9529622542) (lf 1126010965704917028)) (node (lf 16980091037) (lf 1056893) (lf 115454224138260) (lf 1126030756914511910)) (node (lf 122609439695047) (lf 3408225) (lf 130849265975318) (lf 13288128580))) (node (node (lf 3691323431) (lf 16980353237) (lf 93461307244556) (lf 9076563780872066908186)) (node (lf 34638307680295) (lf 16443662547) (lf 78067876003854) (lf 1071950177184858150)) (node (lf 1564849) (lf 3326235) (lf 801734195516096532) (lf 1107978974740906026)) (node (lf 185823237144659) (lf 3277175) (lf 891806189405683734) (lf 1126030756914511940)))) (node (node (node (node (lf 5301854223) (lf 130855440597066) (lf 5301854223) (lf 5301854223)) (lf 65426781003847) (lf 2105382) (lf 127550328700950)) (node (lf 24741897609229) (lf 1827025) (lf 945853783786012684) (lf 801734195516096548)) (node (lf 67623924949019) (lf 1117028513516011702) (lf 909805195021025294) (lf 909835981346619430)) (node (lf 57729259987013) (lf 3195187) (lf 13288128532) (lf 9224416965435002257450))) (node (node (lf 1270064576834273307) (lf 16711884953) (lf 97859890479116) (lf 1098989367538040854)) (node (lf 11879702701) (lf 1117020815994978472) (lf 1098989367538040844) (lf 115454224400420)) (node (lf 4094124077) (lf 14020102025498824769596) (lf 108856348950548) (lf 1108000964973576230)) (node (lf 128657491869899) (lf 3244363) (lf 1071941381091704854) (lf 8781560004074392862770))) (node (node (lf 270367) (lf 138003407855771) (lf 115454224023564) (lf 1126034055449444374)) (node (lf 1482805) (lf 69826438094895) (lf 78067875889166) (lf 1126015363751493668)) (node (lf 12819325103) (lf 2105585) (lf 137447141048340) (lf 801734196724121642)) (node (lf 131406606491847) (lf 3260771) (lf 4563714070) (lf 945866977925742660))) (node (node (lf 26940786663461) (lf 16980353181) (lf 115454224154636) (lf 8781541976481743814682)) (node (lf 65424633159703) (lf 16577880243) (lf 9529753614) (lf 97861098684454)) (node (lf 9445588753034933305504) (lf 3227941) (lf 1044928579017981972) (lf 108863060230186)) (node (lf 133055269994707) (lf 3219847) (lf 11408850966) (lf 111063962566726)))) (node (node (node (node (lf 113261375783055) (lf 9224416987425234813010) (lf 113261375783055) (lf 113261375783055)) (lf 135804250415303) (lf 11408850977) (lf 137447141310486)) (node (lf 12617908397) (lf 2900074) (lf 1125997771565187084) (lf 11408850980)) (node (lf 138001394393267) (lf 9445854497302812229816) (lf 7748542316153569624078) (lf 1071965570347876390)) (node (lf 14564270279) (lf 3326259) (lf 1071967769371164692) (lf 9224480015829785559082))) (node (node (lf 119857371906203) (lf 67626072694811) (lf 115454224007180) (lf 14093533206)) (node (lf 11879686289) (lf 7449960523) (lf 1126015363751493644) (lf 135247849619492)) (node (lf 12685107373) (lf 2089087) (lf 130849265860628) (lf 1108013059601661990)) (node (lf 42336231399437) (lf 3162451) (lf 2550431766) (lf 8781596032871411892274))) (node (node (lf 1319069) (lf 9224362949183415074970) (lf 137447140933644) (lf 1125984577425539098)) (node (lf 64324987297813) (lf 1144046262788374734) (lf 1044913185855029262) (lf 1126030756914511908)) (node (lf 12819292319) (lf 3293453) (lf 108856349081620) (lf 8781451913285289263146)) (node (lf 5436448841) (lf 3211631) (lf 127550328455190) (lf 14093533252))) (node (node (lf 10920940896786848227366) (lf 14967070927) (lf 135247849373708) (lf 9076870025646728658970)) (node (lf 135252682408119) (lf 66528305913909) (lf 78069889286158) (lf 11945787430)) (node (lf 178126521466949) (lf 3162407) (lf 1107978974740693012) (lf 7748542331546732412970)) (node (lf 48933972369477) (lf 3473789) (lf 1125993373518610454) (lf 8781596043866528170054))))))
set_option maxRecDepth 524288 in
private def p13979 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x64a48ac2d112290e2e08a838a926f21840344935847a07c2499c855019124c610b839e925f03d4187492d86ba022a495c0db10b924a606f8068924f025c44e433f858e0cfc0d443df87c20f7a420c1ef01b62102492c09500cd248e101839e924306fc1ee491f857e24760df885887530ea40be485190a20e3248dc11510ad246611d81f2917308ec45c491786320d04186c30d07de219242ec85d0191245609680929227049c04943ff814a0ffa1b9c09706e524460cb88a285bb0b741a4490f817a0b9a486c2f904ae07e2485c0070c790896143822491b3044c46c4909832a0642483c1fd047207e2482c25711c9240e07a80cc9203051405b817691ff063c117822480c308e403048fd85da0c1419848fb81e601ca47cc2030ad11ffe00587fe91ef00242f146298c521c7a028c05101fd19de00586768c53001c31448f5800e18421fec23d07aa0a7c1db83c507f90f261e4834e808b08540c94013808a004a479c1ef11e3065410a8190867f0cfc1de43e387760fc21adc3e30359094617c81f903ee086c128414386660cac0a1833c820f041c18f410186b60dda07ec10102da03f2433c11310cd23be07a885690e703d443948ed800e1712475c00708950ac618c82b0908b065442248e980161f42128c24704a20a72473c331067a05ac1a448e585f207ea0bcc1ef07820efc1db884303520f9c0bc48e385922372470c1e505cd237e10381ee91bb0bb443745c7800e171a19fc35d010d0cbe19f832d865e0a9419648db814e021a46cc0f307150ad634280090b7d042e15a82b30216235e118831e91ab036c06448d3821e03b406a48d186320c021cfc39f053d233e0878088919b210c0bc48cb8d8a00242e74845874e063a1fec34f035a0f2610a83c887ef08f40c78191038608540d68893069d0fd6044836f80d6043c1b743f383b6063a1ecc0d907b10f9e0ca83e38386063a1c4c389010d0f76102838487b30e5406443cf86320c3e1e983eb061d0f2e38e80090bc10c2e0ca818e85cb1c1400485d685630c2c158833f05ca0b7a1e4c1c303250e9e0e181a887470bec09580d2873f0f140f7438590fe07ba1b8c1a9108a05e21b7c0d701a50d3e11e81f282770d3c09d4337869e0cda1b6c3a3073d0dae1d1836e86cf0e8c1b3436587960db21b1c3cb06c90d7e1e5835e86af0ff41e4435587c60daa1a9c3e306c50d461fb83dc86970fd41f3429f87b20a7a148c3cf05210a061a8828086770d4c19d405f80c60dc2013c063004d012e02f804a80ab017402a405380ba014a173c35705cd018616381aa80630184018433d86a60cf21a4c35106950c861aa8320863f0d5418f434786a20d221a2c351068d0ce61a8834482d30d4c19c407f80fe05a41d383f307090e961d281688737000c27b438b819a022c1c5839a9193001c2e648c7800e172a462c1db0325230e043806d00cd230616182c50f0520d611d81ad0803224c0f943e1853e20d41f043df857a0f7a1c9c40107250dce1b98066917b22f40db48a184aa06da1f7c3e307dd0dce14f88a106e522fe15e834107f120ee120884887f30ca441d83f8917b00ec01048bb812e022245cc3d703e522de162883e916b03c442b43df86820b621dac3b505b20fdc1ef48b3838606b21edc3db053d22c61638858909b0b1c42648af832e05ea456c2410586212a454c14b00990dc605f802685030a041a5433b829e0cea0f3c1e704d20a72026c05f00990cd617b81fa827704ec19a404f85220dc402748a5915205f2437c2a9054d0f3617882a686e30f34200837087d70fdc1f5484190de03220c2c18502f9105e0bf88a500d1103e207841686b70d6c42048ab875205fa1e8c3d1053d216614f8859035122a6452806687f70ff41fd48a7914e05fa1acc29f06b20f42453c3af06fa01aa452c37b075b0f2c1d648a382f60ea614f83a911430fd41e8489f85f604ac06a484f837e213a44ec0df00d50ba61ab81e905d120de1ab82e887ff0a7c41b808687cb0bdc069439187220f941ff46d78dae08f4367489b80720fb61e0836987da0da244cc2f3054d225e16882a687170f8c1c54895858e15e2426c1a9109a0222449c3b70781224616682a6911f0b4c0db488d85a222321d0c40107412236094809291170b24153488987da0fe2443c2f7054d0f4e1e9829e87630f2c1d8438f838621221aec35d071d0e0e1ae8382876f0fb41db43898712019c1ad8376910b080c43b437d86ba0df21acc35906e601aa1c3c861070d220e101888183e221fe0bf887d90860efa1b0c3f506c100de023803690f708540f94879819621bc0f843c587960f121ebc3d7053d21de14f81f107af0f5c1e1c3e3078521d6052808690e7044c42b487183e60334437c3c507960e72436c07b00d121ae0798857853e215c0664869808e00a2433c0f3019921961eb829e90c7036c42d839580d60e54430c3f506e5217e42d885d90ae0a7a42dc0db0195216641a83b690af0f5c42ac3e30735214e41c8088909321240d64851877606b2427c1ab108a05ea426c38d07770f2c1dd484b909206aa418c2c11061212641d83b6881f001c207484782fe21161d9884387ea0ea2420c389011120fe14f8837011520f61f6838890770d6c1eac3d5053d20c64188839853e20de1c4883587da0f52419c0a50582022a418c0a50115) (ReplayFast.packedGroup 6 0x24e1688092941b0bec445451f8006147a505c1db01390c2608a866c860f074c04e415b82b60d22118c309060e04241184a099412177628180010bb9282600184dc940f172c0038688940b001c31744f58b96000427a4a03800e1bba500c0070c6927fe003874c82e30b2c0b849fd800e1a524fdc117116927e600386f293ef025404649f5800e174a4f9c20502f10e26052838893e30df44f349ef8372059a4f6c2c707f927ae03d89ba89c3138400185e0925b044c42b83db00e224b24f4c1f310fa05ea4f3c20511e513a600184e885c70b0440b42258002141205ec2e3017a08924f2c1bf0975278e06f820b055f06fc15749e1857e0f6a4efc0070dfd27760ec81cd02650826422829e83330664104817c89d7000427543c9847a0f224edc1bf02fd0f2615f83c88f330afc163879893b30b1c37643e782f60f9c42c43c993aa0f141e4884893af001c34649d5857e0a7a4e9c2c11331262e0038726906f20dc12c898a87e3001c38e4371822a03320bcc179042a06440c9819503860dc2190c1a107ed087e1e283f0833f087c0cf405d80ba0c824e7c9cf13a3074c02e8952939f001c284c0010a111c86003872091e70f1c1d788f2933308144cc89c492ff05fc4bf81f0939b001c3434999832a26624e5c03b00410d1e18b8161068d0c864ac81d30641272610381f0937f26fc1ed49c7800e1bb242fc2c710bd271610283a892af060c0bd4187847a0a7c42483c5030e0d3a49ac20312690abe4ab8868851b00242ed40b384160aba029c28d00a501fe059807e938701ec02c440382b2014a0a0c0470805012e02581410297052c04848bd92e202bc0ea88bc93830364223457d81b603642be451381ba144a4dfc37d137526f612c81b693770364034499f86fa267a135c11704d50b8e15082e290e300ac4384417840a036420b49b9840a05f24dbc1290121255e4ab817e868708fc15e8876817b0a841a180bd05bd26d6004800b0bc1058e0b1805293671b0c4d8c0090b9926be1bd8845875a0eec422817a935b0eb41e288f391e605f24d5c2a30542048c06a815d012506ce0db81b304fa09a412e4213845a084a4d4c1b304fe09724d3c15d03cd269616083da9347044c1b6802f0199260e43288490786061c0f944cd93061332480c2a31201268618c892e833f067c0c84901843608d40fb485f8226217a289c113019513460db896f12010c0618084d101b2144a499c93306f1132604a810f128d0c0606d80df09910abe4308843069601a40be82af0601267e1b6891a933b06740c7499b821e22a24ccc9910321138e00384e2932f0dec0344951816e02c2136c26704da06d2484c29f075a2644484432192a206da128c253064209440db499584ce04ca4c9c1950751264610a839e931b2634277498f834206424c6c00709a92426484817c8533001c2704211824e034a107c2110532083a4c5c12d0665148629682c30a41262611d82c310ed2396430885511c9261e08b823f10e1261606d852489af002426b4525822e08fc43c44db800e136a26ec00709b905c60e8818f032606cc0b881b6899b133410585249307080c10284d0930321dc455897f847206e40da497d859222624bdc2fd03f50b7e16482de86430b3c1904979824e010a147c2c70351059e16981b4821b059c1474031821a00c24bbc2d3012525d617e80d491530bf4069433b84e222a2130c2770675097e130829304bd0b6e16d81dc85e7025c1ac42dd86620cb417982dc87ff0b041ff43df857a0f7a4b2c2f5044607ea46cc1d512c91af61a0831088030aa418d82b2866b10040d542658476212a09dc26502750c4e168833085ef0bdc06a83130669155605288d881ff041407f454b816e027a02dc05b0aaa081435e405b8406081c2a54059812e019a008c05900b600424b9c2d3036525c616680af0125226e0c881e3032509ae135823f113525be0da81e1036d0d160938946851f0a3c1a248d1840623424b6c2c1053d25ae05680ab026125a6069810501a9246e06c88e580d6032c04a810f012109460f082f904a20be4472891b03f1259e10281f092cb0b2c0db4963812e21a4035835306f10b7e1a182de80c70814440405d80c601740e9801c872b0e540654961812a01aa135c23f03e508a601e826b009902760d0818e8137026c0b9809c844f08a414a822692bf08fc0f84235846a08b40c8495d83de21f40be495b82c20a1c189834892b3074c0d9495786ce0eba4aac2d302ba0554049483782ca0b72171c2df017b0b8c05e883692a70b4c0d9888f12a3063c0c9817184fa05c24a7c1bf02f5253611d81f092970b34047427584ea01321a3c28b068d0b7614582dc8513094c472413f812604fc0474171845e05c202ac15f051201524a4c15900a9251e169809086530904194494583e20d9c1e3491b845a24061428132881f0b1448d432184a606d214ec2fb01a500ee0ac82830076014a05fc0bf013d08de17d80d0846308c41904031846e00c2128c26904da07e20f3c40f120105de207825082e3103c0f34133881e0a72098c40f02ed03a6098816b0265039e074817101cd250e10b8188916f0b4c15343e1822a22da16cc3e105b125061b680ca927f074c0db493d840e21da49dc0dd10b924e6179889690f70b440968090835b0f140d681c310f6064a1c7c215071e)) (q (ReplayFast.packedGroup 6 0x4ca0c5c31b05520bac18a818b08010f06005877686b70f041db835a83f304a4082c0d3020a03520f3c2f503f207dc122821d026504160828977128e25540f3403f807e2524020433b921a095c43d812d067601021f3c1bf07cd18e631c82230c4104ee151813b03f5226612981f8845b25ec116850690e3034c4b481e686670bec44f809904210496092833302c2035236ac12f01d2055c04746c381861c722a7c0070a6d030e00386268177030c05d43a18d861ddc04b84aa85bb0b4c1d0891504b204b416e43038542042a105c17302d60244181808c8397072c099405b80b61adc36a820b0a9d214606f84368f73168406c87b8906f025c23d4835800e17023ebc6ed0f4b001c2fb47358f4a06fc3da472188f61b5e003845a881b025c035414b824e0352090c12102950b7e11d884883d30b3c02e41e383c607a416f422d881a08b204cc40d013119d620689dc84a310341284171881a05c220ac40d12d50cd6206895283cf10340f34177881a05da099c40d026504c62068130827710340c9827f113607dc480899480bf0b0c11d8334804f009c02f813a80c708ec031440d882a1032080c09702020162339c2c3106919c61b280368cbf043c06b865a8cbb249c04b8100882b001c20a44af85f604a406a439f840a25721c8c205073d0d5e06c893286930b1c043433d8582236a0afc851010d056617e815902bd05a60b4833d048e09bc283428186920a04143897a82db0b2447040e582ba055c0b6816b01d6039417880d4823f047c14e424385220d5c12140bb81760b82181c2cd016109de13b833c827702ec0474139841a12ba05ac207128a21a204cc1050432269c4464029840e24a444e886900520c0c05a813901320e4409d465b85e2034a292c5250cb608f411f87dc8cb71f8c12087d68a4b19d4339823b0ce1142e285865f0cba08ec32d450b8dae090411f86c88a131d3c33382410e51141e17e81f8845b09b4116425f85a6023a12ec25d04bd03fe4ba80ff1151052e0a5803c89f713ac3848711040e1572275c4eb11f21582275c20b040a1cd2113c8ff044d097612e826912e5057e0af80d480a7006c029801e89a304d408183a48993049c04644af85de07e2116c22d09a106ae0df81aa879b0aa41e6434386860e821f8c1d307410e6615488cc86870b4441b42e38f320b8a135c2cb11790946167825084330b444db418d800e13aa016c009031a0fc44c5802d0226271c4c5800700021414016810f12e20f243a1402f837e12ba016c23d005a00e41b4839907820334017834e805b00b443841d1852e02f20c6c18d000e0fc41128747043203d44c3805d059e1d220c6c3f10e42001c1f884c9031a22640e8800109f6261428541d1943608541358694831b001c1f8803305a6274445b893905d61424101818d0002074452d83430a0d132629282a109920fc2390c007054201741124525913214921a9c35310d1149639082eb116e001c3a480070a4a15644c2c26b13460b141ed426b84d6261a390c721139e001c52a8a33130a1bd252ac0070ea614942b449cf939e0f1e10183c69467080c0898a3292ff001c3a343c785a60f1a390ca55130a1c82466c09d03421002264c05d14610f1e06d84c903670f1c1d7897e831b07b44478973036608e40dc818d03e2065446683be94b7142c0e9872489f3000c27c42f385820bca1a9c35306c60de44dec39d12350e8616789bc82330e8408c4185840a061252cc20513111c0e3bb82d30fed0b9e15b80c105cd18b6005870287f7001c316433787f60cda517c855145d1c86390862a830b0f441cf88430309295e2f782c50c59295600387248e3f1c7c15e872494a7179c0048722906f20dc48a46cd8d9e0af4366432786820c9a0f9c21903e5069e4b381a702fd29464e884e194621382527c0f70a191f2615f82c30f912936003860a94530a1c19c41f381ee07ca2ffc23b12cd17e651485f9057a17fa525c3d712cd1d7e16382bf0ebd292616183da948f044c16088ee8f1f0afc163878e871f0b0c1c74a45800e192a509c2c307f924b6160892c90ff0bb444b426b805609aa286c2bd14250d1e11c81b9068d0fb6001850c843f0fb401b41b7840a074c4ac81b7037208e410f455585821552171c2e30f05087e43f896683e708ec35e821f03e5290e0df847a94831d2451fc2bd0e8528f607889e781b203241b689e68f2728ec3bf82c30f2528ee16282c7102120ae16282c1105528e63c482bd0f09230651a88c10f35206640c8a3785860afc415481990320af440b4a35858a0b1c40c4a3390b60db44794a31800e0892517c0cd005600e20d6c3bb035926161018984945b01bc064452581b20814292438f84760e3c45c44d38006134a515c0030a5925064a089e6944b28943244a2985820b143294a27837e116a512c2bd0c99288e51182c3057a18d2511c63b057e194a510c2c1058e18d250fc349065517ce00385f293df08140f889ef02fd28561028a1513cd13261be836d00d613240654933926626ea50ec1db061528561be836d142a246a495c0f51255286e0e981929433000c2934a178a1600042f44a15857624224f4c0070be10d1e0c78193032a08544f44315868e0c52200c31b08020adc06088e093df08e44f74a1390ca0fbc35e4a11859e06da44cc2cf1131283e0f982390361) (q (ReplayFast.packedGroup 6 0x1be014807500de0ab418084870952080c16889ad043210f2037c02900ea24a413c8349018a0fb44d688f3073a0d9c1cd892700de23521a4c929005a188213cc2a905da21bc43f82bb01de15d2131c2050b11090e4c8898e805300a403a892904520b1c00383210016189a115ca0b0c4108a6003863283bf001c29c4089858e06ac1d983bd10c20d74044402992520a64114822b02c20b440ef802910b1077e0ef8586845702643d2422980ea08a40038604845301d404c89e883e306fc4414029864623743d485ab01be0efc1b08861069600a20efc23d001608143d78967077e210c0be819507e60d6c15f87c680f30f6c03c885c81df03644df806f10b901b604b82c707b60dcc1ae806d069101e61be806f00d101de06c820502320dec1ce89bb00d601e403b80ee82330eb41e2817f02fa07bc0ef81f081df032406580ef0231077e13c82630456077c12140438452010a11bc20513b5058600385ea8293211c147411f920a095c0b0812b023e052206ac23701aa035c0878069070e022a25bc0070c4112ce50689010276072e11081ca8857001c22a4427857e0c8204cc2fb01310a660018298816b037c05a43ed840a080c2d0439b8b421ee4434432d858e0222180c487096612dc16ec2d111b9026e167817111ba026a12cc00b04fd05960058772829b0964096891510f6053416e81650659092e00386008467001c30183330bdd06be10280d9114d01d600581af00ea0b3c02e85c6835f01d41cd4129840a267c0d940938006109a03ac00b01860b3c02e81af01860fb40b880930a360b3c03a8129049606e400184cf040a05fc1d7837d06da246c2884129833e001c00184df0986139413b84d880eb0b3c46e898f013a08540e3802700ea092c0dc800303da13341c240758342263c119800f00ea000c0f68301099a04a403443ed87da030c0f48171000610ac1ff852887db030c0f483ec871311ac2d4421986f626f2094c37d0365024e0948219111a02dc058816b01250a2616083888137154414482f904a60b3c04d41af84a21ff400181e909b9050e160809710ea01aa04dc1af12ca050c137833101360caa271c00309c5136e00184da8b6702bc4a54089812e02240358137821e035c14e4119826e046218fc507011104261638097037e22a2083c31f020e0424068416d8b7616cc1e785b8818303040b641a5832e24440d2894280c306fc04b88390112141c030419b8266066c0c844af933e0f6a04cc099095d22e60e181d690f3036c1018878871301ec1c44875870e21d2022c1d70386011448c432585860c92422c1bf10890c9610b88b885b30294161883f10920c9416c4933837e22aa498c1bf115d198e0df884b120e22aa283c0d713350266094809901a50ce60fe82390a0d064619c81908b63198c00485b08107020c03949298cca001c2da49278406036c4d6899691ff038432d43398672063a47ec2470271072e09981cb133923e604b85f685ef0bdc29846758d2603642b54339843619d2098c1310e0d0a2e14583388613044c18448e79326063a470c215038619ca46dc19d0265235e0b980b08a4f0bf411a403b81d200ec447429585fa0412136c4bb012e1b420f3c13304da079a0d7c293052e0a5414281ae83d700740f5818e86270b44189815b0655050e0a1815b11cd0cbe087832e813705c429340938136152c049427780f609da125c9730496059a293c22302b5143e4ac8269127d0fae000861e87a7000c2f4435185620f4a18bc52700061ce213ec24f062d06be09981c104fa06ba158c3eb06a20ac2051c7570a1e028c37b451b8006146a28cc70902bb000c28c415585760172046c15d02aa05bc0b5809f0119233e31582030c4522a60bf88a70756035c41e88cf1151018603588a706f607f41dd80610a0d0b6615f82d882631c5411d870880a704c420a802300a523362288a2708a9115e0038456917b0b141e748b7800e114a0b4c00708a1052617d80d506620cb4164895a823f05a40a4811e913f27c44dd4899858e06fc4d7805885030a8c15089ab050105360a6854a861b0c64186488b8b8e1a12438c0010b9921660038534893b127427e47dd800613b231cc0070c610d5e26e850284ef03cc1ab422f8c7220320a7c14f04ed089e00385ec83c708fc4e441d1858a0b1c3ee40bd831e064c11781d1044e078c05e485187921db230cc0070c31175600386128b5708f44e44599800213fa173c0070d050ace17382b2862f091409942f585ea0c5a132c2c304c90c9e15e83268aa30be444c44f785ea099a19ec9a506ba0cf2092c2fb024a287a24ec0010ba910ae27b8097085511ae04b83fe8887001c21741eb845e07ac099440181e603d42f1415f858e057a1d2c20512610c160058598856f100415b885108c90a1e2a880970885046608c83a482b70a1c0ad42f78012157a13fc0070c45092e13f824b038e04ca140c127122621c404840e181c2038c098416184ae24341d1812b113e0c1447e832d02c20b2417b82808803031415b80dd01b610c21dcc2bd0b55087e11f821f12bd0c6e0df895710b1058e09380ce803b00740b1801e856f11ac4e0849c818305d446b82a10606030415b42df87720d5451741d785860b7a0e5c1d703950c5617c888a83f30bec0fc4267844608d60fd81f70326226c13f8267046a) (ReplayFast.packedGroup 6 0xdec1b28119042a18d416483f303b612cc0ca82b111fa18da08cc1fb03ee08e40fe80370a0e258a045c01100ea2032025c08500ea012c04c8604809717c403d80a505120b0404b849505f60354076807306fe0e04430883d00d204dc04540118c32004c008804b000e0b4429e8077840a03bc10c83ad078a069a025c0750baa002c03a842b00220b4400980770096033610289ad043101de009801105a201d419184230842165404080d9040a0d4c03b401180221b5a042c02900ea18c2008c007002201b42f68011010a01b403d8013037e105c2bc408580da00a42fa4011800e058400980750be2025c4e1837b06ee0de41af883d10aa004404281130c2601d4191859d040a102c08c4085819a01c40424161805201d431c4013800e002c0098099089e026401480750c0a180430481bf00f614d4102888102fe08f41d7892906fa249443d41218052190a083c2c706e5004e00985ed00ea05843094013802601d410281210bd6041c3024121824205dc036845a82ef0814014829900ea056c318845500f6025c14488a5143a18d2083c44f058e06fc04b810682b701d431041218242122c1028029037e05fc44083af047a0df449483a301ae21b42fa412180ea17c2009c013024200a40ad416180da11420adc5710b220b1c03d83730871052603d83728027048401480130b0a15bc03d82c706e610da009c443029224a40098532829306fc11e88951095048603a8538809701d42ce403380161f2a014c1210052012c14c807505a204b448a801912e20cec019800b024a03bc2cb4033810200cc191800b0f961fd42ca8423084201da090c00b0241050e13187be824300a40258299025a24541688019010208ca00cc09d0032048402140c98442066a025c00b0292032403a82990052012c0a1890d03fa241406088f50a9e036445b8097037e229a0a4c04b0052047c5264143920a0304084c00b096d032600580290096241414c87770183282c04e81a10181023e00580c28097002c047804b053203240848489087e125c095c0d9058e01e2084c10902561f343b3858f141603640a187e0825701b43b98a0b013a070c10341098f421eb43ae8a0b013a070c10740c9811e012c14c80c902120b1c09580ef0532052414383fe829310ec505844482570a640848491086e0b1c10282430925042621a848301de0afc2428a0b0919032603680c8820f05fc0a083ae8193089c0df80c9040a05fc1d583af076e0db408380d9145a105a083c759141602743af83a6819315cc505809d0af6070c48f408f80960a64014807500160c8c019808f000e1884302853914162884077408f883e1d943ad877f083a01dc2ba404b8016012a009c097025606fc009404b811e00a414c804b08ae05a403a8443040a03240038453013a070c46681488193001c226404b8192012c044c0070c29012e09581bf0be6025c009c089009608e41af80130081032606483a301ae001c30885ed1416050c30d40c98746035c0df80c9040a229c00388f88193001c29b85331416050c29f408f80520a6403a800b0746035c04780c9094612dc505898f042a12c417183908193035c3fb8a0b0f06050c40b408f8aea165421e8a0b0286167a025c38d06f60cb2014c00b00520a64025808f141602740d0898f0fbe03060e682f90322088c0bb8247027209bc06480c106050326195815b0661023e47a804b9252012c0148299020e0b4404c808f141602740d0898f11ba070c0e680c90212058415f891d056e01e20b0c4bd1046278c2d341098f82125c4f18582811f0a6408382d1009600a4084827f02c202bc4b888e3011e043c04a88631009058609282f90cc603bc21d4125857e200a084c0990f5d041e14c80751252012c01481070186282c04e81a1131e070c084819104460b8c1238139024a044c42f886b105904962be80788213081c089826d13ca2132083c04b00ea0a640848a0b013a06844c781c3039a076411582f90322086c1118177048e04e413781fd020e05840a487350931041e083812505420aca115c09d03860a6450580290f1e081c1368141077a2794147420f8f7e125c05281bf012e0cfa103c78f123a1222084c04b0052001c13f85ef021212aa0a0c37d06ba230a084c7af01cf042419c808881930be40c8822302ee091c1378312816b03641ec80c9012a0e74048836306ca043c4348907006d01be11788c4809701d411440298016012c0148929053201bc05a88e301ce217c50587d281cf0b1c089823d10f20ff440240b5858e044c11e80b501ce0c8441887d081cf21e44188828816b0bb4089883101ce200a037c04b005224a414c80b5059205040578971011e04fc087809511c6081c43187d303b601ba103c007059208ac505862a8283282c3bb40b58282081c107823d04f2036c05a82bf00f102d625280b50b2509e63e984270fd9083e168822b005a08f40f6820f057e0c844678876845708f406d893510f20efc087886112c20242107c5ad0982036410282ae840f081c4288762840f08f410382bf110a0c843bc42078f3a220c0df848c82830b74176877701cf0c8415d886e8097002c03a89290052012c0038113053208ac41884b5012e0ffc31a406f817e007a025c029018a07b403a892900de1d9425182d111ba1f6c2c680e7041e012c06d82070281)))) (q (q (ReplayFast.packedGroup 6 0x3a4052864f127614fa074c38b043502ee037809b01ba039c08680bb01fa03a40c880f30aaa16f408a834108090436086813903d6043c4188648821b19242aa85b481cf17dc06ec00701371d1c2f0806f05021bb404d822b021a039a06dc0db01b20372086c139028e1d2c495868e81cf01bc376809b017603d414080fd061203a4202810d058e039a086c72906821cba073c30912060e741dd827303461424459809c81971c3c1a087148137138404d82e30196030448240cb90e6199205dca290516064a037c06f0c16277c037c0cb02e213841f981db03da06043eb816d01ce05dc0be81f700de19641638115107e0284010801f021a02ec17482e083ef1384462821502e203cc0fb8631048e18ea0fbc2c701e61384462821507e60c3c0ca840f10ba187c32b82ff075105f6003817782da039c3eb84e10196231410a81710bc205dc3a88755022a0b142b5847f0cba1a4a0bbc0f504c20b1c187840f0e820c643a940e785de039c06587d702da05c44608177000e219442a864b01e6219c1b885bc82ef0bbc07385e1061205c40bb866b0e261d54396824104fe11fa0bbc30911dd05b63eb84e101960fcc0ca817702fa05b448681eb03fa043c00381f7075221ac30e416d82fa13844628215000e07dc432816d10aa16ec32a85130a8107de0b882c70c6505b6079886b022605b20bec4e10592231410a83f3032a05c40ed81fb03ee24340f581fd021e05f43a88245075e0db442d869282fb240c1ce83ad02fa1c1c388870b058e26820fdc1710bce177c2ed85e5058e0d420fbc4e10e8e0b24462821507e606540ed873b01ea05c40fb82c70e5619e41588113072e240a0fbc857079e044c334417782ee032a0d8c1f70f01053e0fa869c8197032c30580070dfe032e065814f0bc61944322853f04ee173a0c8c0f30b6e103c089865310d6094c510414f8196053c0d885fd0c3a191c16081910caa0f442a080b30ba106c60a780cb03f606440d880a5058203cc41883e1021e086c0f5c90504ae24340208271042506c607985ed0bea17ec0d881eb127614ca0fdc0cb0bc1053e065814f0b76179c49685fc829f053c2f041b185f2094c2f882bf13aa0f3c1dd821503f6113411c81aa829f17dc2aa89288197032c50181b1029e27fc20080070e961cf418c840f0e9e241412982150e520b1c497414f9406053c33f874d022603c442b840f058e20bc129881a829f280c2008007029e094c207874e836306444ff81b114061004003814f8cce1ca408982c710ad032e110820d04ce001c0a7896d075a032c122c713121a094c0fe872d02fe06fc23f414f848a241412b821501ea0b044d2885710ca0db408783ef0082053c136426784ce27e20f5c4e1057607aa106c221041a09ba139c0f5058221cc207866c841b001c10687510cd626941b685130ad509be110826f04ce1bcc337879f057a27ea133c22104de03d400382670de909be4fc800704a61bc413786e684a713840e98253142109be07a82bf12761562110c9c703220882065c755022a26941b6867501950916003814781ea0b0420781470d2908c61a08328844325fc106c007148e19920f5c26f03a622820d8c2ef09c2074c02e8a1b054208840f58245041a06c4139823084570b1c1154281860e138210dc6571276150a09cc13909c1064617780e781ce08d4110821b0322138213fc2df035509e60df88ac84df0b5415f822a84db03d4481832f0621064646d819084cf0af437586f3122e1bc2131c2d304be251c0ab88d70da90986373840f0e5d08ae1158a390582207212ac2550459091e45e8636848721c44c6423380061a0a117c0070c3d08ae1628a38844b000c28b42238a5e00a429840dd81ba1a4206dc54701b615a2107c2c70ed5082608a8830840f0b1c161877083ef0b0c3cb40eb92d203aa0fac2c705861a8a0f2c2bf05861b7a0ecc64d0a1a19220e5c2fd024e052c04680fe834f06fc104419b858e0b0c37a4177862a04ec48088fd03950586000860e8167037c059415b83ca0b6a02bc2d30459013e02b804e828f03d442e80d90ad904e617780e7046a032610d80c882570034376412185860afc3a7403d85fa049c108828112f200f40fa8261028e08c4075411f8b32175a08cc2250bc1041e27780010b7d039e124813881ab13c400085c2817b001c2e140b580522322006c1db07e602bc006801e810b001c2e4404b918e00a605e8085002200a4003804b0c7a0cec2fa404b805200440258085017a001c494890b0bea0b4417c853b000e002c31282670c8e116407980b4817b00a403a80850c7202140258029000e04ac29d4085810a022e003853c810b012c13b8007010a002c31384f70c95021600380110c7d012e003800b009600a414c8085017a022c06a86090c1a01ec46281db0442180407385eb1132113a073c33b015e25c4201802081ab012c05e8603011700a404580d50e4201ec083808a81ab185c0738458817b00443038299010a035400880290c82076c05e8a0c81ab0044311408580960afc090807b01aa0a2404b8085089d0356305808b813217da042c2fb014a0354076807306fe0e04430883d00d204dc419404b802201d4042804b0c0a02642f8808b1252047c317408b80220a6403a808b0c4201bc31a408b81160a6403a815b0a72115417d89c306ea) (q (ReplayFast.packedGroup 6 0x122405981a680970094025406b802e017c014806b057e001c00185c10b9e003426a406b804a012c014829f075a001c11182370895017e30c80178e1a005c23d8019837e0b1c14f88b1075a070c185894e802f1c340658017009e006449c805f037e03dc2b680cd040a0aec0bc405f88661204102823b1486220200cc46f037e035415f819b12fa1bba00bc70d0196005c02f804f00d60064037898f013a08540e180eb037e19cc1ee856c81d710cc52183dc80df158c3a08479040a08ec037401985a221ec48a812d012a03ac4c781a1013a237400c828502b6042a075c56308f21a2c0df81ae80d711bc2ac86eb037e08144c782150709017e027806b0222017c16680eb01ee03362b680cd0d2903ae075846080bf039c14f89ad040a10cc02f856c822311bc37a81bf04c901ae02786ed10f60254012887f09d6036c47989ad06fa0fa4035869311a21a4200bc0170cc904364c788e1013903fe102855681ef0b0c02fc23b037e213c478805e8197032c02740d593e61562065c1190e1a035416382bf01ee0a8406540f782561a3a075c0cd0865035639081bf02f208142b240cb93b203342b240c9804a177200bc0170f6a0324065802d002e18ca065c0170fb1032600b8025101903060128a048073000c290402b800e288a00bc017005600e400680c101960ff416380c8819727b43ab4039807200ac06580c080270afc3e486af00261c02065c23d004a0f2424d814300dd032634b86e1090600a40df82650ec10306012802b0f7900e601587a7057e00941fe87a0805700e400b802b07e623140068195042a0d3c1df884301820ff4163817b037e122a060c20f07f900ae01c802b01820ff415d82c3057e043436c8011802201dc2d740c18f320ff2015c02b007102ce163879300961ba2024c3e100e2103a023c02508ce11dc077843e8073005c01280390fbe009400680b3058e1e3201cc02501820094023870900921f8c08b80388183011c059c025034e12ea030c2c3057e2092027c0250e65011e15f8820807322d430a402b80560ff200bc047002e018450981610a29005e02380b30182032408b82c3005a08f400b81d71312099443283f910ae08040ff81bb06aa0d3413d8153009e00e200bc117058608f400b40c98166011c060802d09ce030401683d28183030408b802506ae090416180168183009418b401790ca21241aa8017007102ce02380b2817708cc27940b3816602ec509851c81770ff416183ea8167009428c4047808e02cc05d80d5005a173205dc6b9016700a424e80b3008e00a401685e0816700a408f406f837e2202030c0250f79012638480290d6d011e0128a08807b169413b881480570afc3f4402589ee00945228746804b01bc2708061004a149c01580c9007a24a4023822909c202640068025103202740e1883b0165011e0378061004a149c01584e1019200f4393806f004a24a42708099001a206404e81c310761d2201ec2fd024e084409c804901d500ae0378061004a0264023803d125200ac0128229017622b40038a26817701bc04c80b3800e1932023c061004a00ac03780250132072c49480470d0e1a5413c8460808f0094393806f09c20264012800d01ce0bf40238241115a0a7c1ea83d10cc621240de81bb075a222423c847d0866101c20481c5033208c419380b30522044419b404780de02643a4402b8056138403780610132003417e823505fa085401e8047125100f617e812701fe25a40ac803c808f001c309861f0c36288c12083410a1a234c1fc403580f61f9a015c06f09c2018404c800d0056074c447829504722904087871501960fe2015c06f0a4e01bc27080610132003410a87070e2a175c38781cb08e61574524850d1252011c1b58241005600d2024c249023a0124020406180de138405d813b0502282c4c7809d042a03040e1806101ee23b400380e90b92112c2e985cf037e0d0405283b5051d03de074869908c61a742e086a10d4606fc07b81a907c61af2030c98f09c202740e180c1042a282c140814704561864140816d00c211ac500416d800e117c22a82d908b9051e14082fd028e05b40bb8a370cc505de3c485f1149e1e120b6c48f089a293c24641478eda1dc452785ec827702ec0378721027602d43d288c9028e28d40b8882a828f11ac030837300f6209c0b8881282771c8405d813b044e23b411782c502921f9209dc0290d7103d60148468817701bc05d872702e2094452086ed0d1a11ec3a18097134a0d641ae831e817701bc386847b0dda1a341638060804b13840e982d312b224fc287824f1142070400ec025003901be05d806f149902ee03786fe81370f44472886480df01bc32580070e8e01be04d80f500de02ec270800d027603cc4c7821503b104ee27082f9112e030409d41218e4e043615f8742817703d4270806f001a02ec08682bb00ba288a086c06f013603d41ed80f310ae217408785cd01b214ec07ec38306fa01ec47d8067014227da07ac007013503a60f286cc8137026c2f040e782421ca415e872e81bb1c5415e870e8137138403780bb001a290404d40bb816a01bc2f080bb04a61c9a05dc0bb09c200343a140bb857e026e07a885d0aca0364346406f80de182c4ef806f80de1384505809b01ba192a04dc09b00de0a0407980dd01ce043405d81391442) (ReplayFast.packedGroup 6 0x1bfc1e580170e1a0f2c4e8803f029a013c2f0802d031900fe1e5809d13a2012c4e8819f066a071c0e7813300be09340b38275007d017e02f80f282530a3438b409d813a005c1e54125853e0eb418d409d8dfe027416984af0ac9042e00085d881bb00242f4409d813a0f2a064c705000a13fa04ec6ff013a0b4c02e80c8813b1c3404e8a41068603ec2a2802d0a61027604e80dd01f6036a080c481057a11f207dc2d30251036e2b382bd0ad9027601282a310fe053416980db09f6027410c899f06c606cc23988690cc102762b483c70ab9024e10e81e680db042c036809d012501b60478101016603ec04e806d086e042e09580608203027408040fb813a0184047802501f61ecc0b887bf08d6125a07dc09d011e00940c0810a813b018404e800307b6001c0928424813b023c03080b3025a0f6c1be812f02e201b40e9809d01f604e40a4838882731104222844710da197c418412f87b604944848205053e0f14014800708aa0114224412d80c20f6c092808f004a115a059c061025605a2052c171002d018604780b300c204b4121817100da0292096c17100b501860b8802500c102ce04780b30d96016c0d388ea8167023c35c86cb04860fcc0ca80b3114504ae1ed8125812e0502010c1d5004104761c6837b012e0dbc45d40bd855202f208cc00b0959045e0838258822308ec0f8410b80261eb2083c025011d040600b808e81ff0a4c141804d00810246093809081fb001c5124041824e010207dc20311cd03de10381d10ec903d63f482bd0fd503ce0b8826281e3002c077c0ef0fed03ae0b880ea80d70b4c03540ef8586201a075c00b09b503a600583fa81c3002c3fd40138346004a06ac2970381033615e82c30ff101be037869e819707d40a782c50d9d03063e487b7057a1eea05ec2cb054d02ee04a810f072902d60df87ce816706fc23440a58046154a051c0250c4d02164d880230d8901de09287f680df0b1c365406180461b4a02dc0230d75011e162809707b60df41ae83f4807b018440882bd101d008e05a86d10046011c04c80768047016c16a803d00de016c16a803d004613a416a805b007a13e411f800310ee021405d406f857a13e202dc2d5020e00f6011803d1366274407489290a160ff40594023848601dc01e868d024e26cc4e880e900de27d402d82f10cb6038c0a58969014603ec20a80e1004622e400f40a38b9a07cc36d405b80b62622037c0a50a9900f6368803d048501b610280c0807b01b401e806f13fa08ec00380a30d0625342308893035501be03680bd0ba501b64d9806f139a074c50d818f042a06540038547014601b434140c19322286a037c9b30b92074c50d818f042a065403740bd8a5e29642e2407780ee26cc00b82cf00ba090a03bc077016b26c4012888a808f011c4d940b38a9a292c35a407780ee26cc05984f500ee26cc36e80b3002e0af4432829f07860eb405a89ef017502d62a38003098902ce4e88016814b266435a40a38a8e08143414085840a131203bc077008f011c04288350d01021650389d713a614ba03bc9b10d4e1b1c34d82090d0901be2e285cb073e14ba036c1ef10fa26e2035c9130a960d1202fc54b013e25dc0b7812e80970b4c0b58173016204fa023c2e70b8900f601e86df05821a8a01ec2c5057a1a8200cc00b0d8100460d180c50021005e00b87b50027005c00c803d0026011c4c7809d042a070c02f806b0096263c10a89210a91012e04e81c3131e0854025406b88ca00a4339849e80bf02740e180810d4a124401480970f5608ec0af80a3014a282c3d34047858e00f402f8047037e01ac13280b50d6101ae0df802900d609943e24047858e11940148047093d017e3d186a502921242009c01700260062025c029124219cc2c54013809600f412581bf04ca017c00980290179004e2c582050006145400680131265017e34b80290ec1012e01e849108ca00a424f82c3008f08ec5258436807b00943d080250d5600a43e182c3034e125a00cc6ff002f004400c8085002d00660088017007a011c00c804b022a077c06c8940809700a42d28a3d0c75011e01286c90052204451d84b1022a0404235807b101e202c505851e807b005c01e8011010900f600880170182006401e804b00be011c50a859b131e085429c80f100da0fb442085a080db0bac15488910731011e02380f10be1017e3c38a150b45012e03d889f0b3900f601480f3007a012c4c789e7042a1694286859f1416000c265404b81e6279c2cd404793ce15d201ec029055a09dc01e85750006132c006859f057a21ac1ed810f01f9006600885d5002f1c9c008c0470022017c00b8019009601b40df800704ca174a025c019002e004416388eb01de01242244019802e017c008801901e9011e008805f002e012c00c804680d701ec44c4047804a012425f4011808e017c035801700de02cc15d82c3057e004416181e5001a13e2008c0770022003426940b3853e0eb41e280b3019606fc13280ff02fd032e21885ff08d902ce14f80ef000e2114217406f91820a7c1dd806f01de08144c486a280df160421a823b0355011e012805f00d6005c03780470586018440f8a0b1431011e14f8845008d01be012805f00d6005c03780b3058601840068a188167009414f83db075a0df41f3846713d610fa037c05f004a))) (q (ReplayFast.packedGroup 6 0x3b406880d700d201ec3ee4019800601cc03d84ec801f000401582d30022009403a89d10046014c025806b013e015c12f802d0536243c4a380190142018c0e18027001e0aac443803080c7000403a80d5111d00c633e83df0cf5003e0d082b90062003a02bc37d012a2274033807b000613b41e6852a80a7004401589d100ae0094011805300c60bc4027852b078a078c291406393a20094082810f009e0eb41e28523024227bc2144057800200ac03a812e805700ac0618000807f03940584011807e0044288805380060002008c03f00460044121403f8056008c01f89d1010900fe169805d00221eba016c2d3000201d401f811d03c203544b7402b80160002011c08b0003178400480010e4e0084011892901b61c72011c0230002005c38e402380021c9c040871d01c20ccc3a48a4300021c9c01080630ac900860998732803b024c44e400180020094169802d04aa16c4000802505ee0004012802b005a015c12782d304aa0a5411c810f0246046c128874900ee294c01180530042072400e4077917e013c338847c805b0004012802b0059004606c801080031ccc08f804f00ee210c1e289ef027604c428280010a6104ee03b8843023e013c1e289ef05ed047e040811e824308fc090411f823e0b92008c2d3002102e60df83ad0776253c0c180b882630b4c0e9893f068e256208fc6e301c2274408f40e18bae1b8c00b8727004a1c245188099001a04c438780e113a903de05780f68273009438e4133804a0f2a096c93700ed016e121800d00b5048609080368253036c494412580da0f02090c369017504760e0803e81ab25cc12e826901a9004e35480130d4d04660a2813d041503de06b8038813703dc08c40118022026a036c01100d90466008811c821700441d241018022049207ec011130503ee008885281f3004445d40f78022211207ac011034d03ce008814080f3004403c40f180220692077c011030903ae008837281d3004418640e7802220fa070c01103590376008892281b700441fe40cd802224f2065c01111550326008884a818300441fb40bb80220f5205cc0110351021e00880868167004442b40af906e1bb2056c011138902ae19e8504813f00441ed403d807a237a016c02d0569027600881868127218403bc01107a101be10289ad009f004414f403d80220f5a01dc011130100e600883588033055c05c80b08023004400c8727001600e200cc03900320b0c00587488073006400880ef00760064008881900de003416180390e4d00ee00c8011103203bc0308748802300440378019148200ae0b8805f009d008e012804e804308b413e8093063a03e417a401180420044075402180ee28fc0088019142e0064515801180de008400c802b01ce008c00b80c10102004400580cd0ff500ae011806f0032003401d803d058600aa01ec06f00460064010803b001a03c437d403b80de0034010801901e200ec037800d004204a201dc06f001a006404082c30022032a015c62d0f610086011806f003200ac1358971015e075401d8020805701bc0158023007a01de00c80fc807b00b4347402b857a008c0378019005600b434a402b80320af40aa80e8804700ac011806f00be00f40128629001623da01ec06f0056017c011801913a2232c01e830501b500f603780190056274402f8023007a23dc38f403d80de00ac4e8805f004601dc01e88e880ef01bc4e887fe807b00f4037802b00be008c15d81b7013a01dc4bb409d805601bc15d820503660df40db803d00be008c05580ad00ee251c47f8095113a002c4044077840a01bc087812700ee087c33b403d80de00ac02f802300321294080803d097a111415d81b7023100f60128118805701bc01589710246049c08d85b3013e05d4029402b80322062011c01905aa0afc15e8023005600f4073802501c100ae01182bd00de0064015873900162744400402b804a006415e80cb004a0af403b4023804600641dc40238576008c15e8019005606dc0658077803203a2015c2d5003203d2011c2d50032039c00c82d50055006600c825100de006403a81f9004605c402f8243025a032403a8077098e03ec27e407782e201d403b80050abd01de07d80050df1008e05980230d1d006600c8121003201dc037401980de02740148243013200340408018813b01bc3468099002e1bfc2b2871d01b20272059c029005901de01489b100ee026400b40198166006204ec0bb013902ce00886ac80df02cc06e8075005201ba06ec8c10166001c2fc81710016295a059c6ed058e02cc39340cb81ba1c92059c0b302e20f2a059c6ed05821d0a008c0c503460b0c008800b0166005c07940b3857e00a406281a30166005c46540b38052090c00685c68023004416180e880c305c4515800d0166032c03040b3945600340b880b3021604e2059c0f701661dc2085c171145600340528a0b0216001c099863a821703143cb810b00d904e60018139001a10b209cc171014a031424784b9058e01b2099c00300f62264296800d0f3504be169805d145502ee4b880bb0b6504b628180050e31012635f876f005201243f9412b8d6600a43ea410b83620b1c0d882c5102903ce34d80290ef90276002850480bf02bc4b881d513962362024c049058a01b2027c04f09ae1402027c005021500fe4d481b4805b) (q (ReplayFast.packedGroup 5 0x1e00c800100460044003862f0002002c03786c280230004528808e801f058c108808d054a02444a889128013003c00b400580021bb400283cb002e001437f83cb02e2002400981150e920fc43a18505014e027c1ae801108f5004e04f835d01f211ea004c00500021bb437f8665022602bc07d400580021bb423d80050026027a002c009018a0012009c35d06fa103407c80d70059002623d800900021bb2004c0090e4e008400980310e19004e004872701361c32004c171012e1d0c055805d03d20a940238748800b1b0c0028505002a00ec00980010052007439380090e461b9437c841108261a1423a80bb012e03ac41e803901f601f400880d7021e054414e80cf0cb613443a480ed0e8a0e4c0eb80e905ae02a2004c01d0076004c3938029001211fc02783ad12621c4a004c7270012175c02783b101e203f200ec0130002009437284750df21a1404b801d0abd009601d80130e4e000401286f30d26106c20c847f0e2602e40254025802600ec3938029013a24a4009803b004a00a401d80130e4e00bc37b810108e100be01783250e9100be00080f7074500a60108013822e00ec00980330016004c09584a1047602d4064401380760494084800b005e02640148012805f008c1028a59005e032a01dc0530076012402c800b00c5012600c87370e4603bc2b5403b80a6012401d871d00ae042c2ad821701ba1d1417880bd056a02ec41e80010ab2159c219804701f20bcc09b874880af006400086890dfa1ba423b8561012e007601c801d00ae03ea01dc053034601b4005805f00b215cc10287030075017e00c80590ee5014e172806d001601643b140498032014c4d980590092017c033873700da1e42033c0531366012402c805f00c6065c03380ad0ad5019e03680ad0afd018e391806d0ef5017e031807b013e0df4033806900be0e82034c01900da0592031c0190e661c7402fc04f078a0eb41d888af032e085c0dc81890386283a024c05900920064031806d0e0a017c3844063803201643b1805f0ecd0126024871280bf085c05d809f009e20f41be83c50016000437b855d08e61b8c46f840d01f2015e32f874480a7014c02b805980be003a02bc0190f2a15dc3ba878b02161da2029c06d00321c6c39f85630e62042c385404b871a0dec02c840d01f20044081813502a201fa018c2fb05e21d240888744805b043c1f2402781e6027a012c04f0e4e1a0c05c8460803300640838138803300244da80a28023025c043400f80562744121800f005627442718000801f0044015800105a62744025806b0046014c04f805704be0284007809f07060df4178886f0032) (ReplayFast.packedGroup 4 0xc00380050002027c1c1800900f2002c03280830165002e0018005000e000403c8071018e039a004c0050006009c0004007800a01b40004005800a000e464868c80031f5c000808f000602943eb80090007013c1e280110016003c0b887d7001a000404c8007000601840228516802300643eb80010016003c0068010801f00643eb800f0002001c0444011800e0572007c00b0fae294400387d900161f5c0008099000e016c011800f0022037c066812d047600d2008c7d7000e002c04c8011071e1fc2008c00f0fae008c003800b00b60bc41c780190fae000404c80070fde1f9c03d89e1025a0dac06b80d30422129c08789290a4a00da007c7d70046001c0058099001e263c10a803d021a1fc2007c00b0fae003c09482f10132049c108814b12d2038c20a84c9017e007c00d818b00a1003e3eb8001000e08943eb80110016003c49480db001500460058011039a2672008c01900161f5c000800700220a6c44d8099052e096c00989290006145c0ce80c0802725e4020805502c604640264011838e0cd2007ca51024e003c008811903ba010c0c9805502960a940488913016e00fa008c127001e046407f8042801700ac3eb40078fae000400586c3004601bc000800b0d86001c07a80190975)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13979 : (runProg 6 (evenMask 217) (s13979,get4 s13979 0) p13979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h75 h83 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13979 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z7781,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z2141,Z3881,(R (R Z7343 u75 75) u98 98)⟩,⟨Z1042,(R u112 Z2430 112),(R (R Z6970 u70 70) u83 83),(R (R Z7489 u82 82) u83 83)⟩,⟨(R (R Z1412 u75 75) u83 83),(R (R Z2970 u50 50) u57 57),(R Z7098 u83 83),(R Z7584 u83 83)⟩,⟨Z1765,Z3501,(R Z7237 u74 74),Z7661⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7823 u54 54) u118 118),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z2226,Z6569,(R Z7362 u75 75)⟩,⟨Z1148,(R u113 Z2507 113),(R (R Z6992 u70 70) u98 98),(R Z7508 u82 82)⟩,⟨Z1500,Z3103,(R (R Z7147 u54 54) u118 118),(R Z7602 u83 83)⟩,⟨(R u68 Z1854 68),Z3589,(R Z7269 u74 74),(R Z7690 u98 98)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2315,(R (R Z6911 u70 70) u74 74),(R Z7379 u75 75)⟩,⟨(R u96 Z1245 96),(R u49 Z2694 49),(R Z7031 u70 70),(R Z7531 u82 82)⟩,⟨(R u96 Z1548 96),Z3222,(R (R Z7186 u74 74) u75 75),(R Z7622 u83 83)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z3701,(R (R Z7308 u75 75) u82 82),Z7715⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z2347,(R (R (R Z6946 u70 70) u82 82) u83 83),(R (R Z7413 u83 83) u98 98)⟩,⟨Z1337,(R Z2838 u115 115),(R (R (R Z7063 u54 54) u75 75) u118 118),(R Z7567 u83 83)⟩,⟨(R u96 Z1605 96),Z3412,(R (R Z7220 u74 74) u83 83),Z7642⟩,⟨(R u112 Z2058 112),Z3821,(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118),(R Z7750 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z7791,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z2151,(R (R Z6051 u70 70) u83 83),(R Z7347 u75 75)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2434 112),(R Z6975 u70 70),(R (R Z7494 u82 82) u83 83)⟩,⟨(R u96 Z1452 96),Z2997,(R Z7104 u83 83),(R (R Z7590 u83 83) u98 98)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3521,(R Z7244 u74 74),Z7666⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7843 u54 54) u118 118),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R Z2241 u75 75),(R (R Z6891 u70 70) u98 98),(R Z7366 u75 75)⟩,⟨Z1173,(R u113 Z2550 113),(R Z7001 u70 70),(R Z7514 u82 82)⟩,⟨Z1510,(R Z3131 u57 57),(R (R Z7163 u54 54) u118 118),(R Z7608 u83 83)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3632,(R Z7279 u74 74),(R Z7694 u98 98)⟩⟩,⟨⟨Z707,Z2328,(R (R Z6916 u70 70) u74 74),(R (R (R Z7388 u54 54) u75 75) u118 118)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u113 Z2718 113),(R Z7042 u74 74),(R Z7539 u82 82)⟩,⟨(R u96 Z1558 96),Z3261,(R (R Z7204 u74 74) u82 82),(R (R (R Z7626 u54 54) u83 83) u118 118)⟩,⟨Z2007,Z3735,(R (R Z7312 u75 75) u82 82),Z7729⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2376 112),(R (R (R (R Z6954 u54 54) u70 70) u82 82) u118 118),(R Z7420 u83 83)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z2892 u118 118),(R Z7068 u82 82),(R Z7571 u83 83)⟩,⟨(R u32 Z1642 32),Z3445,(R (R Z7224 u74 74) u83 83),(R Z7646 u98 98)⟩,⟨(R u112 Z2073 112),Z3848,(R (R Z7331 u75 75) u83 83),(R (R (R Z7759 u54 54) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z7802,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R (R Z2187 u74 74) u98 98),(R Z6413 u83 83),(R (R Z7353 u75 75) u98 98)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u48 Z2471 48),(R (R Z6982 u70 70) u98 98),(R (R Z7498 u82 82) u83 83)⟩,⟨Z1476,(R (R Z3025 u51 51) u57 57),(R (R Z7123 u54 54) u118 118),(R (R Z7594 u83 83) u98 98)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3531,(R (R Z7251 u74 74) u98 98),Z7671⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R u112 Z2274 112),(R (R (R Z6903 u70 70) u74 74) u82 82),(R Z7371 u75 75)⟩,⟨(R Z1199 u83 83),(R (R Z2649 u50 50) u51 51),(R Z7009 u70 70),(R Z7521 u82 82)⟩,⟨Z1517,Z3156,(R (R (R Z7175 u74 74) u75 75) u83 83),(R Z7612 u83 83)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3649,(R (R Z7294 u75 75) u83 83),Z7704⟩⟩,⟨⟨Z764,Z2333,(R (R (R Z6922 u70 70) u75 75) u98 98),(R Z7393 u75 75)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u113 Z2725 113),(R Z7050 u74 74),(R (R (R Z7547 u54 54) u82 82) u118 118)⟩,⟨(R u32 Z1574 32),(R u112 (R u96 Z3300 96) 112),(R (R (R (R Z7210 u54 54) u74 74) u82 82) u118 118),(R Z7630 u83 83)⟩,⟨Z2015,Z3765,(R (R Z7318 u75 75) u82 82),(R Z7737 u98 98)⟩⟩,⟨⟨(R u3 Z953 3),(R u112 Z2387 112),(R (R Z6960 u70 70) u83 83),(R Z7445 u98 98)⟩,⟨Z1374,(R u113 Z2928 113),(R Z7084 u82 82),(R Z7575 u83 83)⟩,⟨(R u96 Z1648 96),Z3460,(R (R Z7228 u74 74) u98 98),(R Z7651 u98 98)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z3856,(R Z7335 u75 75),(R Z7767 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z346,(R (R Z7811 u54 54) u118 118),Z346,Z346⟩,Z2205,(R Z6441 u83 83),(R (R (R (R Z7357 u54 54) u75 75) u98 98) u118 118)⟩,⟨(R Z1119 u54 54),(R u112 Z2477 112),(R (R (R Z6987 u54 54) u70 70) u118 118),(R (R Z7502 u82 82) u98 98)⟩,⟨Z1490,Z3054,(R Z7130 u98 98),(R Z7598 u83 83)⟩,⟨Z1832,Z3557,(R Z7261 u74 74),(R (R Z7678 u54 54) u118 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z2295,(R (R (R Z6907 u70 70) u74 74) u98 98),(R Z7375 u75 75)⟩,⟨(R u96 Z1232 96),(R Z2679 u115 115),(R Z7015 u70 70),(R (R (R (R Z7526 u54 54) u82 82) u98 98) u118 118)⟩,⟨(R u32 Z1534 32),(R Z3206 u118 118),(R (R Z7180 u74 74) u75 75),(R Z7617 u83 83)⟩,⟨Z1924,Z3666,(R Z7304 u75 75),Z7709⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z2341,(R (R Z6926 u70 70) u75 75),(R Z7397 u75 75)⟩,⟨Z1315,(R Z2813 u51 51),(R Z7057 u75 75),(R (R (R Z7557 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1601 96),Z3318,(R (R Z7215 u74 74) u83 83),Z7634⟩,⟨Z2021,Z3773,(R (R Z7323 u75 75) u83 83),(R (R (R Z7743 u54 54) u98 98) u118 118)⟩⟩,⟨⟨Z991,(R u48 Z2402 48),(R (R Z6965 u70 70) u83 83),(R (R Z7463 u54 54) u118 118)⟩,⟨Z1390,(R u113 Z2936 113),(R Z7094 u82 82),(R Z7579 u83 83)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3493,(R (R (R Z7233 u54 54) u74 74) u118 118),Z7657⟩,⟨(R (R Z2134 u73 73) u97 97),Z3869,(R Z7339 u75 75),Z7772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z7787 u54 54) u118 118),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z2144,Z5120,(R Z7344 u75 75)⟩,⟨Z1044,(R u112 Z2431 112),(R Z6971 u70 70),(R (R (R Z7491 u82 82) u83 83) u98 98)⟩,⟨(R u32 Z1424 32),(R (R Z2971 u50 50) u57 57),(R Z7100 u83 83),(R Z7587 u83 83)⟩,⟨(R u3 Z1772 3),Z3506,(R Z7241 u74 74),(R (R Z7662 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u68 Z385 68),Z7827,(R u68 Z385 68),(R u68 Z385 68)⟩,Z2229,Z6571,(R Z7363 u75 75)⟩,⟨Z1160,(R u113 Z2508 113),(R (R Z6993 u70 70) u98 98),(R Z7511 u82 82)⟩,⟨Z1503,Z3105,(R (R Z7153 u54 54) u118 118),(R Z7603 u83 83)⟩,⟨Z1871,Z3613,(R Z7270 u74 74),(R Z7691 u98 98)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2319,(R (R (R (R Z6912 u54 54) u70 70) u74 74) u118 118),(R (R (R Z7383 u54 54) u75 75) u118 118)⟩,⟨(R u96 Z1247 96),(R u49 Z2698 49),(R (R Z7037 u74 74) u75 75),(R (R (R Z7534 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1549 96),Z3248,(R (R Z7187 u74 74) u75 75),(R (R (R Z7623 u54 54) u83 83) u118 118)⟩,⟨Z1977,Z3703,(R (R Z7309 u75 75) u82 82),Z7717⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2350 48),(R (R Z6947 u70 70) u82 82),(R Z7414 u83 83)⟩,⟨Z1340,(R Z2839 u115 115),(R Z7064 u75 75),(R (R Z7568 u83 83) u98 98)⟩,⟨(R u96 Z1606 96),Z3417,(R (R Z7221 u74 74) u83 83),(R Z7643 u98 98)⟩,⟨(R u112 Z2061 112),Z3823,(R (R Z7328 u75 75) u83 83),(R Z7753 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z7797,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z2156,(R Z6263 u75 75),(R (R (R Z7348 u54 54) u75 75) u118 118)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2435 112),(R (R (R Z6977 u54 54) u70 70) u118 118),(R (R Z7495 u82 82) u83 83)⟩,⟨(R u96 Z1457 96),(R (R Z3020 u51 51) u57 57),(R Z7106 u83 83),(R (R Z7591 u83 83) u98 98)⟩,⟨Z1796,Z3522,(R Z7247 u74 74),Z7667⟩⟩,⟨⟨⟨(R u3 Z529 3),(R (R Z7845 u54 54) u118 118),(R u3 Z529 3),(R u3 Z529 3)⟩,(R u48 Z2247 48),(R (R (R Z6896 u54 54) u70 70) u118 118),(R Z7367 u75 75)⟩,⟨Z1177,(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z7004 u54 54) u70 70) u118 118),(R Z7515 u82 82)⟩,⟨Z1511,Z3152,(R (R Z7164 u54 54) u118 118),(R Z7609 u83 83)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3635,(R (R (R Z7286 u54 54) u74 74) u118 118),(R Z7696 u98 98)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z2329,(R (R (R Z6918 u70 70) u75 75) u82 82),(R (R (R Z7390 u54 54) u75 75) u118 118)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u113 Z2719 113),(R Z7045 u74 74),(R (R (R Z7541 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1559 96),Z3262,(R (R (R Z7205 u74 74) u82 82) u98 98),(R Z7627 u83 83)⟩,⟨Z2009,Z3756,(R (R Z7313 u75 75) u82 82),(R Z7733 u98 98)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2378 112),(R (R Z6956 u70 70) u82 82),(R Z7421 u83 83)⟩,⟨(R (R Z1359 u74 74) u82 82),(R u113 Z2921 113),(R Z7069 u83 83),(R Z7572 u83 83)⟩,⟨(R u96 Z1643 96),Z3446,(R (R Z7225 u74 74) u83 83),(R (R (R Z7647 u54 54) u98 98) u118 118)⟩,⟨(R u112 Z2074 112),Z3852,(R Z7332 u75 75),(R (R (R Z7762 u54 54) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7803 u54 54) u118 118),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z2188 u74 74) u98 98),(R Z6415 u83 83),(R (R Z7354 u75 75) u98 98)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u112 Z2472 112),(R Z6983 u70 70),(R (R Z7499 u82 82) u83 83)⟩,⟨Z1483,Z3044,Z7125,(R (R Z7595 u83 83) u98 98)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3536,(R (R Z7253 u74 74) u98 98),Z7672⟩⟩,⟨⟨Z618,(R u112 Z2275 112),(R (R (R Z6904 u70 70) u74 74) u83 83),(R (R (R Z7372 u54 54) u75 75) u118 118)⟩,⟨(R u32 Z1206 32),(R Z2675 u115 115),(R Z7010 u70 70),(R (R Z7522 u82 82) u98 98)⟩,⟨Z1518,Z3157,(R (R Z7176 u74 74) u75 75),(R (R (R Z7613 u54 54) u83 83) u118 118)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3661,(R Z7301 u75 75),Z7705⟩⟩,⟨⟨(R Z773 u75 75),Z2338,(R (R Z6923 u70 70) u75 75),(R Z7394 u75 75)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u113 Z2726 113),(R Z7052 u74 74),(R Z7548 u82 82)⟩,⟨(R u32 Z1579 32),(R u112 (R u96 Z3306 96) 112),(R (R Z7211 u74 74) u82 82),(R Z7631 u83 83)⟩,⟨Z2016,Z3767,(R (R Z7319 u75 75) u82 82),(R Z7738 u98 98)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R u112 Z2388 112),(R (R (R Z6961 u70 70) u83 83) u98 98),(R Z7446 u98 98)⟩,⟨Z1375,(R u113 Z2930 113),(R (R Z7085 u82 82) u98 98),(R Z7576 u83 83)⟩,⟨(R u96 Z1649 96),Z3488,(R Z7229 u74 74),Z7653⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z3861,(R Z7336 u75 75),(R Z7768 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7813,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z2217,(R Z6443 u83 83),(R (R Z7358 u75 75) u98 98)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u118 118),(R u112 Z2478 112),(R Z6988 u70 70),(R Z7503 u82 82)⟩,⟨Z1497,Z3080,(R (R (R Z7132 u54 54) u98 98) u118 118),(R Z7599 u83 83)⟩,⟨Z1850,Z3559,(R Z7266 u74 74),(R (R Z7681 u54 54) u118 118)⟩⟩,⟨⟨Z660,Z2312,(R (R Z6908 u70 70) u74 74),(R Z7376 u75 75)⟩,⟨(R u96 Z1235 96),Z2681,(R (R (R Z7017 u54 54) u70 70) u118 118),(R (R Z7527 u82 82) u98 98)⟩,⟨(R u32 Z1535 32),(R Z3208 u118 118),(R (R Z7182 u74 74) u75 75),(R (R (R Z7618 u54 54) u83 83) u118 118)⟩,⟨Z1925,Z3668,(R Z7305 u75 75),Z7711⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z2342,(R (R (R (R Z6927 u54 54) u70 70) u75 75) u118 118),(R Z7403 u82 82)⟩,⟨Z1316,Z2823,(R Z7059 u75 75),(R (R (R Z7559 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1602 96),Z3322,(R (R Z7216 u74 74) u83 83),Z7635⟩,⟨Z2022,Z3774,(R (R Z7324 u75 75) u83 83),(R Z7745 u98 98)⟩⟩,⟨⟨Z993,(R u48 Z2409 48),(R (R (R (R Z6966 u54 54) u70 70) u83 83) u118 118),(R (R Z7481 u54 54) u118 118)⟩,⟨Z1399,(R u113 Z2937 113),(R Z7095 u83 83),(R Z7580 u83 83)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3495,(R Z7234 u74 74),Z7658⟩,⟨(R (R Z2135 u73 73) u97 97),Z3874,(R Z7340 u75 75),Z7775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z7788 u54 54) u118 118),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z2145,Z5662,(R Z7345 u75 75)⟩,⟨(R (R Z1063 u5 5) u17 17),(R u112 Z2432 112),(R Z6973 u70 70),(R (R Z7492 u82 82) u83 83)⟩,⟨(R u96 Z1440 96),Z2991,(R (R (R Z7102 u54 54) u83 83) u118 118),(R (R Z7588 u83 83) u98 98)⟩,⟨(R u3 Z1774 3),Z3510,(R Z7242 u74 74),Z7663⟩⟩,⟨⟨⟨(R u68 Z386 68),Z7829,(R u68 Z386 68),(R u68 Z386 68)⟩,(R Z2238 u75 75),(R (R Z6885 u70 70) u75 75),(R Z7364 u75 75)⟩,⟨Z1161,(R u113 Z2515 113),(R (R Z6997 u70 70) u98 98),(R (R Z7512 u82 82) u98 98)⟩,⟨Z1505,Z3121,Z7155,(R Z7604 u83 83)⟩,⟨Z1873,Z3614,(R Z7271 u74 74),(R (R (R Z7692 u54 54) u98 98) u118 118)⟩⟩,⟨⟨Z671,Z2326,(R (R Z6913 u70 70) u74 74),(R Z7384 u75 75)⟩,⟨Z1254,(R u49 Z2699 49),(R (R Z7039 u74 74) u82 82),(R Z7535 u82 82)⟩,⟨(R u96 Z1556 96),Z3258,(R (R Z7189 u74 74) u83 83),(R (R (R Z7624 u54 54) u83 83) u118 118)⟩,⟨Z1991,Z3704,(R (R (R Z7310 u75 75) u82 82) u98 98),Z7722⟩⟩,⟨⟨Z894,(R u48 Z2364 48),(R (R Z6948 u70 70) u82 82),(R (R (R Z7418 u54 54) u83 83) u118 118)⟩,⟨(R (R Z1354 u74 74) u82 82),Z2840,(R Z7066 u75 75),(R Z7569 u83 83)⟩,⟨(R u96 Z1607 96),Z3418,(R (R (R (R Z7222 u54 54) u74 74) u83 83) u118 118),(R Z7644 u98 98)⟩,⟨(R u112 Z2064 112),Z3830,(R (R Z7329 u75 75) u83 83),(R (R (R Z7754 u54 54) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),(R (R Z7798 u54 54) u118 118),(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,Z2168,(R (R (R Z6274 u54 54) u75 75) u118 118),(R Z7349 u75 75)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2436 112),(R Z6978 u70 70),(R (R (R (R Z7496 u54 54) u82 82) u83 83) u118 118)⟩,⟨(R u96 Z1458 96),(R (R Z3021 u51 51) u57 57),(R (R Z7113 u54 54) u118 118),(R (R (R (R Z7592 u54 54) u83 83) u98 98) u118 118)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3524,(R (R Z7249 u74 74) u98 98),(R (R Z7668 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u3 Z530 3),(R (R Z7846 u54 54) u118 118),(R u3 Z530 3),(R u3 Z530 3)⟩,(R u112 Z2269 112),(R Z6900 u70 70),(R Z7369 u75 75)⟩,⟨Z1188,Z2628,(R Z7005 u70 70),(R (R (R Z7517 u54 54) u82 82) u118 118)⟩,⟨Z1512,Z3154,(R (R Z7166 u54 54) u118 118),(R Z7610 u83 83)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3639,(R Z7287 u74 74),Z7698⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z2330,(R (R Z6920 u70 70) u75 75),(R (R (R Z7391 u54 54) u75 75) u118 118)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2720 113),(R Z7046 u74 74),(R Z7542 u82 82)⟩,⟨(R u96 Z1560 96),(R u48 (R u32 Z3274 32) 48),(R (R Z7207 u74 74) u82 82),(R Z7628 u83 83)⟩,⟨Z2010,Z3758,(R (R (R (R Z7315 u54 54) u75 75) u82 82) u118 118),(R Z7734 u98 98)⟩⟩,⟨⟨(R u3 Z942 3),(R u112 Z2385 112),(R (R Z6958 u70 70) u82 82),(R Z7422 u83 83)⟩,⟨Z1360,(R u113 Z2924 113),Z7076,(R (R (R Z7573 u54 54) u83 83) u118 118)⟩,⟨(R u96 Z1644 96),Z3447,(R (R Z7226 u74 74) u83 83),(R Z7648 u98 98)⟩,⟨Z2083,Z3854,(R (R Z7333 u75 75) u98 98),(R Z7763 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z300,Z7807,Z300,Z300⟩,Z2189,(R (R (R Z6430 u54 54) u83 83) u118 118),(R (R Z7355 u75 75) u98 98)⟩,⟨Z1095,(R u112 Z2473 112),(R Z6984 u70 70),(R (R Z7500 u82 82) u83 83)⟩,⟨Z1484,(R Z3046 u115 115),Z7127,(R (R Z7596 u83 83) u98 98)⟩,⟨Z1818,Z3553,(R Z7257 u74 74),Z7676⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R u112 Z2279 112),(R (R Z6905 u70 70) u74 74),(R Z7373 u75 75)⟩,⟨(R u32 Z1212 32),(R Z2677 u115 115),(R Z7012 u70 70),(R (R Z7523 u82 82) u98 98)⟩,⟨(R u32 Z1520 32),(R Z3182 u54 54),(R (R Z7177 u74 74) u75 75),(R Z7615 u83 83)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3663,(R (R (R Z7302 u54 54) u75 75) u118 118),(R (R Z7707 u54 54) u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z2339,(R (R Z6924 u70 70) u75 75),(R Z7395 u75 75)⟩,⟨(R (R Z1306 u73 73) u81 81),Z2787,(R (R Z7054 u75 75) u82 82),(R Z7549 u82 82)⟩,⟨(R u96 Z1599 96),(R u112 (R u96 Z3309 96) 112),(R (R Z7212 u74 74) u82 82),(R Z7632 u83 83)⟩,⟨Z2019,Z3769,(R (R Z7321 u75 75) u83 83),(R Z7740 u98 98)⟩⟩,⟨⟨Z989,(R u112 Z2389 112),(R (R Z6962 u70 70) u83 83),(R Z7452 u98 98)⟩,⟨Z1376,(R u113 Z2933 113),(R Z7088 u82 82),(R Z7577 u83 83)⟩,⟨(R u96 Z1652 96),Z3489,(R Z7230 u74 74),Z7654⟩,⟨Z2110,Z3866,(R Z7337 u75 75),Z7769⟩⟩⟩,⟨⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7814,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z2218,Z6463,(R (R Z7360 u75 75) u98 98)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u118 118),(R u112 Z2487 112),(R Z6989 u70 70),(R Z7504 u82 82)⟩,⟨Z1498,Z3088,(R Z7136 u98 98),(R (R (R Z7600 u54 54) u83 83) u118 118)⟩,⟨(R u68 Z1851 68),Z3560,(R (R (R Z7267 u54 54) u74 74) u118 118),Z7682⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2313,(R (R Z6909 u70 70) u74 74),(R Z7377 u75 75)⟩,⟨(R u96 Z1236 96),(R u49 Z2692 49),(R Z7018 u70 70),(R (R Z7528 u82 82) u98 98)⟩,⟨(R u96 Z1546 96),(R Z3210 u118 118),(R (R (R (R Z7183 u54 54) u74 74) u75 75) u118 118),(R Z7619 u83 83)⟩,⟨Z1929,Z3670,(R Z7306 u75 75),(R (R Z7713 u54 54) u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z2344,(R (R Z6928 u70 70) u75 75),(R Z7404 u82 82)⟩,⟨Z1317,Z2833,(R Z7061 u75 75),(R (R (R Z7560 u54 54) u82 82) u118 118)⟩,⟨(R u96 Z1603 96),Z3328,(R (R (R Z7217 u74 74) u83 83) u98 98),Z7636⟩,⟨Z2027,Z3794,(R (R Z7325 u75 75) u83 83),(R Z7747 u98 98)⟩⟩,⟨⟨Z1002,(R u112 Z2428 112),(R (R Z6967 u70 70) u83 83),(R (R Z7482 u54 54) u118 118)⟩,⟨(R (R Z1410 u75 75) u83 83),(R u113 Z2939 113),(R Z7096 u83 83),(R Z7581 u83 83)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3496,(R Z7235 u74 74),Z7659⟩,⟨Z2136,Z3875,(R Z7341 u75 75),(R (R Z7777 u54 54) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R Z7790 u54 54) u118 118),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z2146,(R (R Z6049 u70 70) u83 83),(R Z7346 u75 75)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2433 112),(R Z6974 u70 70),(R (R Z7493 u82 82) u83 83)⟩,⟨(R u96 Z1446 96),Z2993,(R Z7103 u83 83),(R (R Z7589 u83 83) u98 98)⟩,⟨(R u3 Z1783 3),Z3517,(R (R (R Z7243 u54 54) u74 74) u118 118),Z7665⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R Z7833 u54 54) u118 118),(R Z403 u70 70),(R Z403 u70 70)⟩,(R Z2239 u75 75),(R Z6890 u70 70),(R (R (R Z7365 u54 54) u75 75) u118 118)⟩,⟨Z1164,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7000 u70 70) u98 98),(R Z7513 u82 82)⟩,⟨Z1509,(R Z3126 u57 57),Z7157,(R (R (R Z7607 u54 54) u83 83) u118 118)⟩,⟨Z1879,Z3616,(R Z7274 u74 74),(R Z7693 u98 98)⟩⟩,⟨⟨Z676,Z2327,(R (R Z6914 u70 70) u74 74),(R Z7386 u75 75)⟩,⟨Z1255,(R u49 Z2700 49),(R (R Z7040 u74 74) u83 83),(R Z7538 u82 82)⟩,⟨(R u96 Z1557 96),Z3260,(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R (R Z7625 u54 54) u83 83) u118 118)⟩,⟨Z2004,Z3706,(R (R Z7311 u75 75) u82 82),(R (R Z7723 u54 54) u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2375 112),(R (R Z6952 u70 70) u82 82),(R Z7419 u83 83)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z2890 u118 118),(R Z7067 u75 75),(R Z7570 u83 83)⟩,⟨(R u96 Z1608 96),Z3420,(R (R Z7223 u74 74) u83 83),(R Z7645 u98 98)⟩,⟨(R u112 Z2067 112),Z3842,(R (R Z7330 u75 75) u83 83),(R Z7758 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z7799,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,(R (R Z2186 u74 74) u98 98),(R (R (R Z6276 u54 54) u75 75) u118 118),(R Z7352 u75 75)⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2437 112),(R Z6981 u70 70),(R (R Z7497 u82 82) u83 83)⟩,⟨Z1466,(R (R Z3023 u51 51) u57 57),(R Z7118 u98 98),(R (R Z7593 u83 83) u98 98)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3525,(R (R Z7250 u74 74) u98 98),Z7669⟩⟩,⟨⟨⟨(R u3 Z532 3),Z7851,(R u3 Z532 3),(R u3 Z532 3)⟩,(R u112 Z2273 112),(R (R (R Z6901 u70 70) u74 74) u75 75),(R Z7370 u75 75)⟩,⟨Z1190,Z2648,(R Z7008 u70 70),(R Z7518 u82 82)⟩,⟨Z1515,Z3155,(R (R (R Z7174 u74 74) u75 75) u82 82),(R Z7611 u83 83)⟩,⟨(R Z1918 u97 97),Z3641,(R Z7289 u74 74),(R (R Z7700 u54 54) u118 118)⟩⟩,⟨⟨Z749,Z2332,(R (R Z6921 u70 70) u75 75),(R Z7392 u75 75)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u113 Z2724 113),(R (R (R Z7048 u54 54) u74 74) u118 118),(R Z7545 u82 82)⟩,⟨(R u96 Z1561 96),(R u48 (R u32 Z3280 32) 48),(R (R Z7208 u74 74) u82 82),(R Z7629 u83 83)⟩,⟨Z2014,Z3759,(R (R Z7316 u75 75) u82 82),(R (R (R Z7736 u54 54) u98 98) u118 118)⟩⟩,⟨⟨(R u3 Z944 3),(R u112 Z2386 112),(R (R Z6959 u70 70) u83 83),Z7432⟩,⟨Z1371,(R u113 Z2927 113),(R (R Z7082 u82 82) u83 83),(R Z7574 u83 83)⟩,⟨(R u96 Z1645 96),Z3449,(R Z7227 u74 74),(R Z7650 u98 98)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z3855,(R Z7334 u75 75),(R Z7765 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z318 3),(R (R Z7808 u54 54) u118 118),(R u3 Z318 3),(R u3 Z318 3)⟩,Z2203,(R (R (R Z6432 u54 54) u83 83) u118 118),(R (R Z7356 u75 75) u98 98)⟩,⟨Z1101,(R u112 Z2474 112),(R Z6985 u70 70),(R Z7501 u82 82)⟩,⟨Z1485,(R Z3049 u115 115),(R Z7129 u98 98),(R Z7597 u83 83)⟩,⟨Z1821,Z3555,(R (R (R Z7260 u54 54) u74 74) u118 118),Z7677⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R u112 Z2287 112),(R (R Z6906 u70 70) u74 74),(R Z7374 u75 75)⟩,⟨(R u96 Z1229 96),(R Z2678 u115 115),(R Z7013 u70 70),(R (R Z7524 u82 82) u98 98)⟩,⟨(R u32 Z1521 32),(R Z3184 u54 54),(R (R Z7179 u74 74) u75 75),(R Z7616 u83 83)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3665,(R Z7303 u75 75),Z7708⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z2340,(R (R Z6925 u70 70) u75 75),(R Z7396 u75 75)⟩,⟨Z1307,Z2807,(R (R Z7055 u75 75) u83 83),(R Z7551 u82 82)⟩,⟨(R u96 Z1600 96),(R u112 (R u96 Z3310 96) 112),(R (R Z7214 u74 74) u82 82),(R Z7633 u98 98)⟩,⟨Z2020,Z3771,(R (R (R Z7322 u75 75) u83 83) u98 98),(R Z7741 u98 98)⟩⟩,⟨⟨Z990,(R u112 Z2390 112),(R (R Z6964 u70 70) u83 83),Z7457⟩,⟨Z1380,(R u113 Z2934 113),(R (R (R Z7090 u54 54) u82 82) u118 118),(R (R Z7578 u83 83) u98 98)⟩,⟨(R u96 Z1658 96),Z3491,(R Z7232 u74 74),(R (R Z7655 u54 54) u118 118)⟩,⟨(R (R Z2133 u73 73) u97 97),Z3868,(R (R (R Z7338 u54 54) u75 75) u118 118),(R (R Z7771 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7822,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z2223,(R (R Z6473 u54 54) u118 118),(R (R Z7361 u75 75) u98 98)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6991 u70 70),(R (R (R Z7507 u54 54) u82 82) u118 118)⟩,⟨Z1499,Z3101,Z7145,(R Z7601 u83 83)⟩,⟨(R u68 Z1853 68),Z3561,(R Z7268 u74 74),Z7687⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2314,(R (R Z6910 u70 70) u74 74),(R (R (R Z7378 u54 54) u75 75) u118 118)⟩,⟨(R u96 Z1241 96),(R u49 Z2693 49),(R Z7021 u70 70),(R (R Z7529 u82 82) u98 98)⟩,⟨(R u96 Z1547 96),Z3211,(R (R Z7184 u74 74) u75 75),(R Z7621 u83 83)⟩,⟨Z1931,Z3697,(R (R (R Z7307 u75 75) u82 82) u83 83),Z7714⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z2346,(R (R Z6931 u70 70) u75 75),(R Z7410 u82 82)⟩,⟨Z1327,(R Z2834 u115 115),(R Z7062 u75 75),(R Z7563 u82 82)⟩,⟨(R u96 Z1604 96),Z3378,(R (R Z7218 u74 74) u83 83),Z7639⟩,⟨(R u48 Z2041 48),Z3820,(R (R Z7326 u75 75) u83 83),(R (R (R Z7749 u54 54) u98 98) u118 118)⟩⟩,⟨⟨(R Z1014 u4 4),(R u112 Z2429 112),(R (R Z6969 u70 70) u83 83),Z7484⟩,⟨(R (R Z1411 u75 75) u83 83),Z2962,(R (R Z7097 u83 83) u98 98),(R (R (R Z7583 u54 54) u83 83) u118 118)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3498,(R Z7236 u74 74),Z7660⟩,⟨Z2138,Z3877,(R Z7342 u75 75),Z7778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13979 ok13979)
