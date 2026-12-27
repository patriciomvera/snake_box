import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1071965573770756166) (lf 57349)) (node (lf 999887088878010510) (lf 7895918111459421437968) (lf 8781415873493153955862) (lf 999887088878010510)) (node (lf 2105505) (lf 7600869293167915466782) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 9372081008709192351820) (lf 6376087631) (lf 6376087631))) (node (node (lf 909820592747806859) (lf 3227975) (lf 5460866824533992112136) (lf 909820592747806859)) (node (lf 1053944578930204810) (lf 5829873772398985314328) (lf 129755929411658) (lf 1053944578930204810)) (node (lf 5436448781) (lf 9371765736944066543656) (lf 5436448781) (lf 5436448781)) (node (lf 16846250155) (lf 891789696731193356) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 3219847) (lf 134151425589260) (lf 97316510998665)) (node (lf 11879686289) (lf 7822320290746845429784) (lf 1126034060818202698) (lf 11879686289)) (node (lf 14027399313) (lf 8043699245025388494892) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 17248190484) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1144021519816441908) (lf 7748308132271480815636) (lf 13745439023113)) (node (lf 16711622837) (lf 7379508363183486566428) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 7822320306140008218676) (lf 8120901717) (lf 8120901717)) (node (lf 139104664527069) (lf 115459728089170) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 1071967772794011722) (lf 1543577607)) (node (lf 12080971941) (lf 6862963493724590800912) (lf 16375906330) (lf 12080971941)) (node (lf 1630279) (lf 9150422816960100646942) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 9372026969911710318676) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552835723) (lf 3490125) (lf 90169080496136) (lf 112711552835723)) (node (lf 130304007577765) (lf 6420178589958019465240) (lf 16376496292) (lf 130304007577765)) (node (lf 1695823) (lf 9371864816135868874792) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 725160913396727822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004497941) (lf 3473791) (lf 738671712278839310) (lf 29139004497941)) (node (lf 12416622757) (lf 9372026936926361485336) (lf 12416622757) (lf 12416622757)) (node (lf 5973385299) (lf 7822230230848925761582) (lf 5973385299) (lf 5973385299)) (node (lf 1144050661371723990) (lf 1157533965952270358) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7969822190145161560200) (lf 1080977173353726030) (lf 909817294615035924) (lf 7969822190145161560200)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 7896161326730020814902) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554334) (lf 891803990382395425) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 1108000967859552338) (lf 40133852274697)) (node (lf 126456052433063) (lf 7379508356586416799760) (lf 1998874) (lf 126456052433063)) (node (lf 1646665) (lf 8855419026968287068190) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 137449759055994) (lf 1827025) (lf 1827025))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 1098971776693911560) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 7379454317788934766616) (lf 1098989370893484070) (lf 91277957943850287122137102)) (node (lf 131405532717255) (lf 6862972516317008347180) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485231) (lf 909815644944941070) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 116560313417877) (lf 900827138058944536) (lf 1107963581577773070) (lf 116560313417877)) (node (lf 65424767508503) (lf 9297870667660967264284) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716052) (lf 7822320302841473335342) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2056315) (lf 141298384551962) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897410068490) (lf 6862873421732043227152) (lf 108861583835156) (lf 85232590957989897410068490)) (node (lf 16980091053) (lf 9298086840443081441308) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 9371873833230728282170) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 134151558971425) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006739467) (lf 3424565) (lf 130857722716270) (lf 1006739467)) (node (lf 32438747504683) (lf 7822320286348798918672) (lf 11409850410) (lf 32438747504683)) (node (lf 1486237360290619402) (lf 7379481348182792060968) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15705358530) (lf 1071945231127920648) (lf 15705358530) (lf 15705358530))) (node (node (lf 927837191354318991) (lf 3457393) (lf 738672811656265740) (lf 927837191354318991)) (node (lf 1450033) (lf 7822203197156533583896) (lf 16375955498) (lf 1450033)) (node (lf 5436465225) (lf 7527091331768779194412) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107217) (lf 1157562552718147598) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84022336846697872777953286) (lf 918841536971112478) (lf 8781397854696597929998) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 8855419035764380090414) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663447738) (lf 141303216979994) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 990895282853224588) (lf 7379400270195359711248) (lf 765702106673135638) (lf 990895282853224588)) (node (lf 499745) (lf 8043537107742221467678) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 7896161336625625464904) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1157555957527330858) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 1126008769299300422) (lf 155655)) (node (lf 1318945) (lf 6420223621556246741008) (lf 130851950936086) (lf 1318945)) (node (lf 1728707) (lf 7527091324072197799966) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 8855401038958056620110) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3424585) (lf 639585915622244360) (lf 42333143965709)) (node (lf 1351112876781576234) (lf 6715317487938654404632) (lf 14094205010) (lf 1351112876781576234)) (node (lf 114912724082829) (lf 7527172394363048755240) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1157540562351046668) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252850316) (lf 3342715) (lf 93467883945996) (lf 7674638256168252850316)) (node (lf 16174686353) (lf 9298059816646293913624) (lf 1999084) (lf 16174686353)) (node (lf 50033618231379) (lf 7896134299634698403884) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 134150350970900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 48929945329673) (lf 918844288233209928) (lf 90169885802516) (lf 48929945329673)) (node (lf 1531963) (lf 7822239228152575868956) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 9371864822732938641460) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 15839035425) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 1107996569813041226) (lf 2617368583)) (node (lf 10846928735012546469894) (lf 7822194185559232315408) (lf 945847186716147738) (lf 10846928735012546469894)) (node (lf 1468216364308684806) (lf 7896107270340352737310) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778321) (lf 9371927891819419615318) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3539279) (lf 765702105733611528) (lf 112711552966797)) (node (lf 130303739076749) (lf 7379409281792660979736) (lf 1108016361223667822) (lf 130303739076749)) (node (lf 43435743043599) (lf 9298086847040151207976) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 78067540377614) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 46732801187861) (lf 878287698908119056) (lf 1098959682468478990) (lf 46732801187861)) (node (lf 12685058197) (lf 6420178592157042720796) (lf 12685058197) (lf 12685058197)) (node (lf 5704933397) (lf 7527091332868290822190) (lf 5704933397) (lf 5704933397)) (node (lf 1144050110474928310) (lf 945844442500841494) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 50029859676187) (lf 1117009268907638868) (lf 134151425654804) (lf 50029859676187)) (node (lf 8389107765) (lf 7600959364060951412764) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 9372062982216054931510) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056893) (lf 1157536166049300518) (lf 1056893) (lf 1056893)))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 1157562557281550418) (lf 79791760605864921497911300)) (node (lf 1333096279248805896) (lf 8043591143241168617488) (lf 765703207124287526) (lf 1333096279248805896)) (node (lf 119310502125705) (lf 9372026940224896368670) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810641) (lf 725160912994074632) (lf 1810641) (lf 1810641))) (node (node (lf 87420906365067) (lf 3440993) (lf 111059801817096) (lf 87420906365067)) (node (lf 97318524477583) (lf 7895963151853741735960) (lf 1098993768940060710) (lf 97318524477583)) (node (lf 131405532717199) (lf 8043564137036567134252) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407143362735) (lf 10805690382) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 30238247673875) (lf 981891931351760920) (lf 891802895702867982) (lf 30238247673875)) (node (lf 11437512784544570728470) (lf 7379454319987958022172) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003799) (lf 7822338317239982850094) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 141300532297754) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069845) (lf 7822104113566684741648) (lf 8781596016378737475604) (lf 51129237069845)) (node (lf 4228341791) (lf 8043744272225569259548) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 9298122885732774887482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 1125991177113255974) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812062219) (lf 3506487) (lf 141303754883190) (lf 1812062219)) (node (lf 1342097980676988938) (lf 7600977371862391160848) (lf 1107978977828323370) (lf 1342097980676988938)) (node (lf 129206375243915) (lf 8043564134837543878696) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781959) (lf 675616912134291468) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 3252619) (lf 765688905285713932) (lf 26939175854093)) (node (lf 7583703087) (lf 7527082313574408159256) (lf 9076870034442821681194) (lf 7583703087)) (node (lf 5436448785) (lf 7600896322462261133356) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 90170759217172) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546408279848181766) (lf 900827139132686376) (lf 111060204470286) (lf 84023517546408279848181766)) (node (lf 3825639465) (lf 6715398554930970476572) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 9372080992216517935150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052309766652090) (lf 141303753916442) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 34636696870935) (lf 7895909104260166680592) (lf 11007082518) (lf 34636696870935)) (node (lf 401441) (lf 7527046288075924013086) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 9298122893429356281928) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 909835981346619425) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1589386) (lf 3522841) (lf 945866981079924810) (lf 1589386)) (node (lf 270353) (lf 7600815242275805528080) (lf 9224443976037650251798) (lf 270353)) (node (lf 696393) (lf 9297978755151535980574) (lf 696393) (lf 696393)) (node (lf 14967070935) (lf 9298140911126400680014) (lf 14967070935) (lf 14967070935))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 78074452492296) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 7600761203478323494936) (lf 1108000968060878930) (lf 97318390292621)) (node (lf 130306155323533) (lf 8043681228427855724584) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 129751767588876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1812111379) (lf 3441021) (lf 1062960572129689612) (lf 1812111379)) (node (lf 12483739828) (lf 8043699234030272217112) (lf 16510779510) (lf 12483739828)) (node (lf 1522266157712302098) (lf 9371900847131911159852) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204444672183) (lf 141297310711830) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84122774184073) (lf 981894683016511560) (lf 129752304402452) (lf 84122774184073)) (node (lf 67624193450011) (lf 9371765730346996776988) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 9372026952319524274228) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 130852890878062) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 1157562556744679498) (lf 4765048839)) (node (lf 1324087980348203014) (lf 6862972500923845558288) (lf 134151827439642) (lf 1324087980348203014)) (node (lf 127007486189767) (lf 7822347315643144585246) (lf 127007486189767) (lf 127007486189767)) (node (lf 761889) (lf 9372026973210245202010) (lf 761889) (lf 761889))) (node (node (lf 918828892453707914) (lf 3293523) (lf 11006967816) (lf 918828892453707914)) (node (lf 8707709976289488486540) (lf 7895918115857467949080) (lf 1126035157779693686) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 9298113868637915480104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 90170759168014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980840616371454885892) (lf 954870333050617872) (lf 7305586271203111387150) (lf 83418980840616371454885892)) (node (lf 16443154581) (lf 7379409283991684235292) (lf 16443154581) (lf 16443154581)) (node (lf 134705007206611) (lf 7600896323561772761134) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756377656) (lf 129753177833494) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 32437673615379) (lf 1144052856904466556) (lf 7748380189865518874644) (lf 32437673615379)) (node (lf 12685107381) (lf 9298059818845317169180) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 7822338323837052616762) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 11141390374) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261177481) (lf 3391789) (lf 15973228654) (lf 110512261177481)) (node (lf 97318121824393) (lf 7822239221555506102288) (lf 11141414950) (lf 97318121824393)) (node (lf 118760746303624) (lf 7379472340983537303592) (lf 118760746303624) (lf 118760746303624)) (node (lf 2105561) (lf 747686057956655112) (lf 2105561) (lf 2105561))) (node (node (lf 113810124972175) (lf 3539297) (lf 16375676936) (lf 113810124972175)) (node (lf 131403384971431) (lf 7379472332187444281368) (lf 16375922726) (lf 131403384971431)) (node (lf 131406606491791) (lf 7379508371979579588652) (lf 131406606491791) (lf 131406606491791)) (node (lf 8855513644349823500462) (lf 141303083024398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238247673863) (lf 918841536836894748) (lf 1071946880798015502) (lf 30238247673863)) (node (lf 16577405111) (lf 7895963154052764991516) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 7896134300734210031662) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 115459526115354) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127663781805736280076) (lf 9297843639466133225488) (lf 16375775252) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 9150566931048665137180) (lf 8523341879) (lf 8523341879)) (node (lf 1126020867820241098) (lf 9298140900131284402234) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3482023) (lf 909820594022334506) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3440961) (lf 134156391817326) (lf 5033385995)) (node (lf 96218878664843) (lf 8043708236831480463376) (lf 13288898630) (lf 96218878664843)) (node (lf 8043708269824413548682) (lf 7600869298665473605672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960235) (lf 88520081489932) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3375481) (lf 747687707492532236) (lf 44531361882121)) (node (lf 3288670225) (lf 7600878297068635340824) (lf 130855172161606) (lf 3288670225)) (node (lf 14027448525) (lf 9297996777246626889772) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 765700457271476244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 900827139401121836) (lf 16375726094) (lf 118209782161559)) (node (lf 8120639529) (lf 7600842270470639566876) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 9371765743541136310324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227422780) (lf 91270472278054) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431771) (lf 6346391609265000529936) (lf 1107975678353915926) (lf 52231030431771)) (node (lf 1548465) (lf 7379481342685233922078) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 9372081006510169096264) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 1157540566243360838) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1409392645) (lf 3277083) (lf 129755928674337) (lf 1409392645)) (node (lf 1319057) (lf 9297915697060171284496) (lf 115459727441946) (lf 1319057)) (node (lf 5704884229) (lf 7822257243650597011486) (lf 5704884229) (lf 5704884229)) (node (lf 14967038159) (lf 9372081009808703979598) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743115) (lf 3293515) (lf 81372987424776) (lf 95117487743115)) (node (lf 130303739125925) (lf 8855139800492854706200) (lf 1999012) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 7600977385056530694184) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080994218401956012) (lf 1157555955514064908) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5570256915) (lf 3359103) (lf 134156257427468) (lf 5570256915)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1126034063234121838) (lf 1482805)) (node (lf 117661972979906) (lf 9371927868729675431980) (lf 117661972979906) (lf 117661972979906)) (node (lf 140204310323415) (lf 1157516373765963798) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101715094446217) (lf 954875284275494988) (lf 1125981278890573844) (lf 101715094446217)) (node (lf 16845856939) (lf 7822257242551085383708) (lf 16845856939) (lf 16845856939)) (node (lf 16711885001) (lf 9371846809433940754486) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 137449960644730) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 40133852209159) (lf 3326247) (lf 141303083581522) (lf 40133852209159)) (node (lf 127005875364007) (lf 7822203192758487072784) (lf 13556596762) (lf 127005875364007)) (node (lf 963883583378350274) (lf 7896161313535881281566) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 663585) (lf 88520216551438) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3539285) (lf 1125990075923906568) (lf 25840603766799)) (node (lf 25841409253391) (lf 9297870665461944008728) (lf 93469628776486) (lf 25841409253391)) (node (lf 114912858300559) (lf 9371927866530652176424) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 891790796242821134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136348821) (lf 878288798956634136) (lf 8781325797102559870990) (lf 117110136348821)) (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 990910679573217428) (lf 9297996778346138517550) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315284664) (lf 1125988427595989014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738707987) (lf 6346364587667236257808) (lf 8781415872393642328084) (lf 50031738707987)) (node (lf 12685058221) (lf 9371864809538799108124) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 7822347331036307374138) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 141303083221030) (lf 3195139) (lf 3195139)))) (node (node (node (lf 109962438246537) (lf 3457327) (lf 17248993398) (lf 109962438246537)) (node (lf 828759099802173604) (lf 7896044212248988041232) (lf 1125991177314582566) (lf 828759099802173604)) (node (lf 50033081294923) (lf 8043555127638289121320) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 945844441561317384) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198697611) (lf 3285391) (lf 8781289767206029213708) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 6715398552731947221016) (lf 1098987172138631210) (lf 1071953480082866342)) (node (lf 8781650092566125297806) (lf 8043591158634331406380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 141303619895310) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327047) (lf 981891931620196380) (lf 6272640660667535507470) (lf 30238650327047)) (node (lf 16577388695) (lf 6862963500321660567580) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631495) (lf 9371873826633658515502) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578791611) (lf 2105370) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 121508719730829) (lf 6346382602065745772560) (lf 10066542614) (lf 121508719730829)) (node (lf 516153) (lf 9372080982320913285148) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 7822338331533634011208) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 17248370730) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 137455329034273) (lf 13624254603)) (node (lf 129205167022219) (lf 9371900831738748370960) (lf 1107994370991112262) (lf 129205167022219)) (node (lf 1679437) (lf 7379517376979811090472) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 141298251169804) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 3473785) (lf 945846091097194508) (lf 79724190736521)) (node (lf 11879702697) (lf 9371765728147973521432) (lf 15839346762) (lf 11879702697)) (node (lf 14027432137) (lf 7896107278036934131756) (lf 14027432137) (lf 14027432137)) (node (lf 138555110105268) (lf 909815645347594260) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 963870386419859607) (lf 963877534318641198) (lf 6124994653782087483412) (lf 963870386419859607)) (node (lf 12416639129) (lf 8855220867485170778140) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 8043618184630142189620) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245789) (lf 108862658322502) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550798358) (lf 7379409277394614468624) (lf 8781397859094644441110) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 8043564129339985739806) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 8043735291414593568844) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 129755660206113) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3293463) (lf 1157555959406379078) (lf 90117)) (node (lf 122056529404054) (lf 8043492064049366286352) (lf 7453376400973216923670) (lf 122056529404054)) (node (lf 1153024871049330848) (lf 8043591150937750011934) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 8523604059) (lf 8043735292514105196622) (lf 8523604059) (lf 8523604059))) (node (node (lf 1155085) (lf 3260743) (lf 738667313829609480) (lf 1155085)) (node (lf 1053944579064422538) (lf 6198808653873847435288) (lf 1071967772995338314) (lf 1053944579064422538)) (node (lf 6241755149) (lf 7527109343968265453608) (lf 6241755149) (lf 6241755149)) (node (lf 15772246187) (lf 891801246301208588) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3244411) (lf 1107975677682827276) (lf 114908697043081)) (node (lf 16174686381) (lf 7896107267041817853976) (lf 16376283218) (lf 16174686381)) (node (lf 16174948497) (lf 8855355984270085161004) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 129753177817108) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 48929945346069) (lf 954870335600754742) (lf 1062931985363812372) (lf 48929945346069)) (node (lf 12416524441) (lf 8043591149838238384156) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7896107282434980642868) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527037) (lf 1343521) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 1157555959674814538) (lf 2617319431)) (node (lf 12081004709) (lf 7379472327789397770256) (lf 135250937036826) (lf 12081004709)) (node (lf 47834058006599) (lf 9297996769550045495326) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 9372081013107238862932) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3440975) (lf 9127018504) (lf 95118293082253)) (node (lf 130304007577741) (lf 6641539518842936737816) (lf 135255769251958) (lf 130304007577741)) (node (lf 61028331806735) (lf 7822347321140702724136) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 1157506477624295438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 3506559) (lf 81373390077966) (lf 46731190542357)) (node (lf 12416622741) (lf 9372080980121890029592) (lf 12416622741) (lf 12416622741)) (node (lf 48933972369429) (lf 8043591159733843034158) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144050661371723958) (lf 909809593067249686) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 17044376608787) (lf 1144027568137027662) (lf 945846091634065428) (lf 17044376608787)) (node (lf 8389107771) (lf 9297996768450533867548) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 9371900852629469298742) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061708850118878) (lf 891803996489564198) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 40134926016521) (lf 3506473) (lf 1157560358258262098) (lf 40134926016521)) (node (lf 1384489) (lf 7527082309176361648144) (lf 16778215450) (lf 1384489)) (node (lf 4899528713) (lf 9150566932148176764958) (lf 4899528713) (lf 4899528713)) (node (lf 2105567) (lf 725156514947497992) (lf 2105567) (lf 2105567))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 108860778528776) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 7527028270378879615000) (lf 9224281855247157641254) (lf 97318524510375)) (node (lf 113813078204559) (lf 7379481350381815316524) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407411798191) (lf 1157536164438687758) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087519273109) (lf 918841536568459288) (lf 1125977980355690510) (lf 954862087519273109)) (node (lf 65424633159703) (lf 9371657643955939688476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8855337970971087274030) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 93469293232154) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 7379382255796850196496) (lf 9224263830953043476500) (lf 1286173)) (node (lf 16980091037) (lf 9371873816738053865500) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 7896161328929044070458) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 134151559979046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 3473717) (lf 141303218012270) (lf 1812045835)) (node (lf 32438747488267) (lf 7896107262643771342864) (lf 129753781927978) (lf 32438747488267)) (node (lf 120410416455883) (lf 7527055300772736909352) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 725157614727577612) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837191354310794) (lf 3482023) (lf 8781325796003048243212) (lf 927837191354310794)) (node (lf 3288719405) (lf 7895990173451506008088) (lf 1071986465095663658) (lf 3288719405)) (node (lf 7583965263) (lf 7600878308063751618604) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107185) (lf 725162013311025172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517438318590189256710) (lf 954870333990141982) (lf 93468018163726) (lf 84023517438318590189256710)) (node (lf 3825655849) (lf 8043555121041219354652) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 9298140893534214635566) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663316666) (lf 16375881754) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615890572) (lf 7526974222785304559632) (lf 891802896239738902) (lf 8117414157133615890572)) (node (lf 466993) (lf 6420241643651337650206) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 8855392028460266979400) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 134151828414506) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1157562556476244038) (lf 155659)) (node (lf 270367) (lf 6641584550441164013584) (lf 16375791638) (lf 270367)) (node (lf 5704884297) (lf 7600878300367170224158) (lf 5704884297) (lf 5704884297)) (node (lf 6376054815) (lf 9298122896727891165262) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3457353) (lf 738668413341253640) (lf 42334217707533)) (node (lf 11068316686594672508940) (lf 6862891440528599253016) (lf 129756466282578) (lf 11068316686594672508940)) (node (lf 130306960629963) (lf 7600959370658021179432) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 9395511308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 1098971776962347020) (lf 7674638256168252850312)) (node (lf 8855234388183685070992) (lf 9371846792941266337816) (lf 16510713974) (lf 8855234388183685070992)) (node (lf 1522266157846528083) (lf 8043708252224643252268) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 134151224328212) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210772) (lf 927851487487967304) (lf 747678904554307604) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 7896026204447548293148) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 8043708256622689763380) (lf 14564384981) (lf 14564384981)) (node (lf 9445872510601273245884) (lf 15839035553) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 1157560357721391178) (lf 4764852231)) (node (lf 1324087980348211239) (lf 7895981161854204739600) (lf 11140382746) (lf 1324087980348211239)) (node (lf 1468220762355195910) (lf 8043681222930297585694) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778273) (lf 9372026971011221946454) (lf 778273) (lf 778273))) (node (node (lf 774704907479523466) (lf 3195219) (lf 891802895300214792) (lf 774704907479523466)) (node (lf 130304812884109) (lf 7526983234382605828120) (lf 1126030759733182574) (lf 130304812884109)) (node (lf 61028197556239) (lf 9371873823335123632168) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 88520215707662) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 83417800140907063963435012) (lf 878288798419763216) (lf 738672811790483470) (lf 83417800140907063963435012)) (node (lf 16443220149) (lf 6641539521041959993372) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731860) (lf 7600878309163263246382) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 1157540563022135318) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 981902379597906006) (lf 1107975678219698196) (lf 32437539397651)) (node (lf 4094009373) (lf 7822320292945868685340) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 9372080996614564446262) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056889) (lf 945847192018108454) (lf 1056889) (lf 1056889)))) (node (node (node (lf 79791760605869319544422404) (lf 3260715) (lf 1933473) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 9371756716550672252944) (lf 891803996690890790) (lf 97318121824421)) (node (lf 118761216090310) (lf 9372080983420424912926) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105565) (lf 725162012505718792) (lf 2105565) (lf 2105565))) (node (node (lf 96216999387275) (lf 3473761) (lf 1098989368880218120) (lf 96216999387275)) (node (lf 131403519221927) (lf 9371702677753190219800) (lf 9224317884044176670758) (lf 131403519221927)) (node (lf 131406606491847) (lf 8855220876281263800364) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773255855) (lf 17248141326) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 17044108140551) (lf 878288799225069596) (lf 909817294212382734) (lf 17044108140551)) (node (lf 93696104730989123407757334) (lf 7527028272577902870556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 8043699246124900122670) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702428837122097210) (lf 111055640731674) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 33537051025421) (lf 7895891089861657165840) (lf 1098993767732101140) (lf 33537051025421)) (node (lf 8523341883) (lf 9298122869240100470812) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867210) (lf 9371909862027747311674) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 1157562554328760358) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885804043) (lf 3350935) (lf 137454792163361) (lf 2885804043)) (node (lf 1342104577746755594) (lf 8043699229632225706000) (lf 1125993376337838122) (lf 1342104577746755594)) (node (lf 120410416439435) (lf 9371729708147047514152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 725162012774154252) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3277175) (lf 945832893064888332) (lf 44531361898509)) (node (lf 3288703017) (lf 7822230218754297856024) (lf 9224443987032766529578) (lf 3288703017)) (node (lf 7583965257) (lf 7822257251347178405932) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 141298251235348) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84023517546408279781031942) (lf 918841537642201128) (lf 1098989369282871310) (lf 84023517546408279781031942)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 7379517383576880857140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 137449758998554) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 8043483056850111528976) (lf 129753379160086) (lf 52228882915351)) (node (lf 1056817) (lf 7600833264370896437278) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 9371909869724328706120) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 909835987185123398) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 872488965) (lf 3162395) (lf 1157540566511796298) (lf 872488965)) (node (lf 1319071) (lf 7822176171160722800656) (lf 91270471270426) (lf 1319071)) (node (lf 5704851461) (lf 7379535385880762466334) (lf 5704851461) (lf 5704851461)) (node (lf 14967070927) (lf 9371927887421373104206) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 1062927586511929352) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 7822122132363240767512) (lf 1126015366570393682) (lf 130304007577771)) (node (lf 130306960629901) (lf 8855337967672552390696) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 129753177751564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5570207763) (lf 3473789) (lf 1098989369148653580) (lf 5570207763)) (node (lf 1491124) (lf 9371864807339775852568) (lf 16779214970) (lf 1491124)) (node (lf 1522266157846519826) (lf 9298122878036193493036) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775440087) (lf 90170020077590) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 101715094462613) (lf 1080973874818842696) (lf 1071938082556821524) (lf 101715094462613)) (node (lf 67623924883483) (lf 7379535384781250838556) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 8043618185729653817398) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 16375906465) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3227943) (lf 14094180434) (lf 1122313)) (node (lf 100617059377319) (lf 7379481334988652527632) (lf 1107978974740693018) (lf 100617059377319)) (node (lf 127008023060679) (lf 8043708244528061857822) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 9372063014101892137072) (lf 729169) (lf 729169))) (node (node (lf 918828892453732493) (lf 3342675) (lf 1071946880395362312) (lf 918828892453732493)) (node (lf 8707709976289488437388) (lf 8043492068447412797464) (lf 7305676356389798494246) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 9371900844932887904296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 747686058359308302) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 963877532305375248) (lf 7453160223793056235534) (lf 99516339658901)) (node (lf 101716973625493) (lf 7526983236581629083676) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 7896044228741662457902) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554777) (lf 141303619960854) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50029859659795) (lf 5756068777307456864272) (lf 8781397857995132813332) (lf 50029859659795)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 8043699252721969889338) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 11141128230) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3440941) (lf 17248927854) (lf 110512261243017)) (node (lf 101716168335497) (lf 9371765723749927010320) (lf 129753513492518) (lf 101716168335497)) (node (lf 972891882211819656) (lf 7527046293573482151976) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777825) (lf 765700456466169864) (lf 1777825) (lf 1777825))) (node (node (lf 113811198713999) (lf 3211631) (lf 135249057988616) (lf 113811198713999)) (node (lf 131403384971407) (lf 7527046284777389129752) (lf 135251071254566) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 7527082324569524437036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762365821102) (lf 1071945231530573838) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830433718279) (lf 927848736091652124) (lf 134151425605646) (lf 47830433718279)) (node (lf 101717107859607) (lf 8043537106642709839900) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 8043708253324154880046) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140411) (lf 141301337702426) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736230924) (lf 9371630615761105649680) (lf 134156257493012) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9298140883638609985564) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967331868874) (lf 9371927876426256826426) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3514795) (lf 945849391041364010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033517067) (lf 3473729) (lf 1157560360137310318) (lf 5033517067)) (node (lf 102815948431499) (lf 9371873810140984098832) (lf 129755660976198) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 7822230227550390878248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 141296639623180) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 765702106002046988) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 7822239225953552613400) (lf 16376184902) (lf 7583703081)) (node (lf 14027448521) (lf 7527172396562072010796) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 1157518572655034388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782210711) (lf 900827139535339566) (lf 137448483930126) (lf 118209782210711)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 7379535397975390371892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 91270472015910) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52231030431759) (lf 6420178585559972954128) (lf 1125990076863430678) (lf 52231030431759)) (node (lf 1548449) (lf 7527055295275178770462) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 8043708269816829296716) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 13288128545) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 106501) (lf 3293467) (lf 129755929387082) (lf 106501)) (node (lf 99517413531813) (lf 9371702673355143708688) (lf 1343514) (lf 99517413531813)) (node (lf 630789) (lf 7896044219945569435678) (lf 630789) (lf 630789)) (node (lf 17114587351) (lf 9298122900026426048596) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787531) (lf 3342667) (lf 738672811387830280) (lf 112709673787531)) (node (lf 130304812884139) (lf 9371648634557661675544) (lf 16510124150) (lf 130304812884139)) (node (lf 8707854109071898132620) (lf 7822338313941447966760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 141303619878924) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220629) (lf 3383707) (lf 1099009160358248460) (lf 1220629)) (node (lf 1387141674337476628) (lf 9371900836136794882072) (lf 9224480053213180903534) (lf 1387141674337476628)) (node (lf 119860996235458) (lf 9372026947921477763116) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204310323383) (lf 765700457405693974) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6789122479188201341064) (lf 981896882039767116) (lf 747687708029403156) (lf 6789122479188201341064)) (node (lf 137451571470506) (lf 7896044218846057807900) (lf 137451571470506) (lf 137451571470506)) (node (lf 14564270233) (lf 7822338321638029361206) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824415) (lf 141304022728826) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134925950983) (lf 3375401) (lf 1157555960211685458) (lf 40134925950983)) (node (lf 100067236446375) (lf 8043564121643404345360) (lf 134153975185434) (lf 100067236446375)) (node (lf 1035941177416278210) (lf 8043735266125826129950) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 106390194915959185433296928) (lf 88520619204628) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3359063) (lf 91268592222216) (lf 43432789811215)) (node (lf 61026049810471) (lf 9371657641756916432920) (lf 108862791794726) (lf 61026049810471)) (node (lf 131405666967751) (lf 9298239969427482083368) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 891801246435426318) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966516727957) (lf 878296495538143256) (lf 9076473702282449567758) (lf 98966516727957)) (node (lf 134702322458773) (lf 8043492070646436053020) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9371783754641110941742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812229816) (lf 11006124058) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85231410240267290920763402) (lf 6420151563962208682000) (lf 1098971777499217940) (lf 85231410240267290920763402)) (node (lf 12685058205) (lf 7896134290838605381660) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 8043708259921224646714) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 1071947978161569825) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109962438312073) (lf 3506479) (lf 16778535034) (lf 109962438312073)) (node (lf 828759099802173576) (lf 8043618164838932889616) (lf 891806195714146346) (lf 828759099802173576)) (node (lf 12175256455500821782538) (lf 9371720700947792756776) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1925351) (lf 10805641224) (lf 1925351) (lf 1925351))) (node (node (lf 783713206245908618) (lf 3342703) (lf 738671712144621580) (lf 783713206245908618)) (node (lf 1071953480082866318) (lf 7379481339386699038744) (lf 111062083518506) (lf 1071953480082866318)) (node (lf 8781650092566125265038) (lf 9371756731943835041836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657395039200723024) (lf 1107974028549603342) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 47830836371463) (lf 878300893987373086) (lf 7305658328797149446158) (lf 47830836371463)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068499) (lf 7896161322331974303790) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578660539) (lf 15839010842) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 846764701413179532) (lf 6420169578360718196752) (lf 129752438620182) (lf 846764701413179532)) (node (lf 516145) (lf 6715371534432717832222) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 8855365006862502707272) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 129753781903402) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476787339) (lf 3178821) (lf 137455329353850) (lf 11476787339)) (node (lf 837765199746654346) (lf 9298122862643030704144) (lf 1126008769500627014) (lf 837765199746654346)) (node (lf 44535388921869) (lf 7527091329569755938856) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 747674506507853836) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 3506553) (lf 11007000588) (lf 97316511015053)) (node (lf 11879702673) (lf 8043618169236979400728) (lf 16376217674) (lf 11879702673)) (node (lf 16174948557) (lf 9371846803936382615596) (lf 16174948557) (lf 16174948557)) (node (lf 136355885252788) (lf 945844442366623764) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 117659959230615) (lf 900827139937992756) (lf 6272568606372032331796) (lf 117659959230615)) (node (lf 16711622839) (lf 9297942725255005323292) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 9371783757939645825076) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 111061680865313) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550765582) (lf 7526983229984559317008) (lf 7748398205363540017174) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 8855220868584682405918) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 9371900864724097204300) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 129755660951622) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 1107994370789785670) (lf 155653)) (node (lf 122056529404046) (lf 9297870661063897497616) (lf 108861718052886) (lf 122056529404046)) (node (lf 1630403) (lf 6863008537417445982238) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 9371900865823608832078) (lf 6376087583) (lf 6376087583))) (node (node (lf 15944059559941) (lf 3293511) (lf 76974940848136) (lf 15944059559941)) (node (lf 1417261) (lf 6346382606463792283672) (lf 1107996570014367818) (lf 1417261)) (node (lf 12249052440094493458444) (lf 7600896320263237877800) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9224444023324234301610) (lf 909815644810723340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 3277179) (lf 1125990076192342028) (lf 114910844559497)) (node (lf 11879653521) (lf 8043681219631762702360) (lf 1099009165055869010) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 9371864818334892130348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 141303083073556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31337759301641) (lf 963877534855512118) (lf 8781325800401094754324) (lf 31337759301641)) (node (lf 16711622825) (lf 6863008536317934354460) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9371846808334429126708) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131196) (lf 1343649) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 134153975898186) (lf 4764803079)) (node (lf 1368103) (lf 7527046280379342618640) (lf 137449960325146) (lf 1368103)) (node (lf 43435608825863) (lf 9371783745845017919518) (lf 43435608825863) (lf 43435608825863)) (node (lf 9371950412022486253726) (lf 8855419057754612645974) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112710479126669) (lf 3457359) (lf 134149545607176) (lf 112710479126669)) (node (lf 103915460010125) (lf 6715326495137909162008) (lf 137454792507514) (lf 103915460010125)) (node (lf 52232104534087) (lf 8043708250025619996712) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 675618011645919246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801155093) (lf 3539327) (lf 1062930885449515022) (lf 46732801155093)) (node (lf 16443187381) (lf 6198817663272125448220) (lf 16443187381) (lf 16443187381)) (node (lf 6241820755) (lf 9371756733043346669614) (lf 6241820755) (lf 6241820755)) (node (lf 1144050661371592886) (lf 909815645481811990) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044376608779) (lf 963886881576763476) (lf 11007066132) (lf 17044376608779)) (node (lf 4094074925) (lf 9371783744745506291740) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 9371909859828724056118) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 909818389160312865) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 1126015363751493665) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 7822230214356251344912) (lf 134156391399450) (lf 10920724719606218145800)) (node (lf 12101460473106039095304) (lf 9298140884738121613342) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826977) (lf 1157502079175065608) (lf 1826977) (lf 1826977))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 1062958372837965832) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 7600815246673852039192) (lf 115459861659686) (lf 97318524510351)) (node (lf 131406606491851) (lf 7527055302971760164908) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773452495) (lf 945844441963970574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 927848735823216664) (lf 747687707626749966) (lf 1237015)) (node (lf 11437260579666835849238) (lf 6346436651858344083484) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003847) (lf 9371846805035894243374) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 108856349040666) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15944730714125) (lf 7526956208386795044880) (lf 7748542319452104507412) (lf 15944730714125)) (node (lf 4228341815) (lf 7896161312436369653788) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 8043735281518988918842) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 141303620091942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885787659) (lf 3359031) (lf 17248977132) (lf 2885787659)) (node (lf 10994520702001000833034) (lf 8043681215233716191248) (lf 1071950180809293866) (lf 10994520702001000833034)) (node (lf 113813212455051) (lf 7600842277067709333544) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911047) (lf 725160913262510092) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3506545) (lf 9076473701182937939980) (lf 1187857)) (node (lf 3288719401) (lf 9371729699350954491928) (lf 134156257673258) (lf 3288719401)) (node (lf 5436465169) (lf 7822239236948668891180) (lf 5436465169) (lf 5436465169)) (node (lf 132507057660081) (lf 88520618360852) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546408279848181778) (lf 963877533244899358) (lf 8781415869095107444750) (lf 84023517546408279848181778)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068439) (lf 9371927869829187059758) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034554964132026) (lf 17248976922) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 7600761199080276983824) (lf 909817294749253654) (lf 1302559)) (node (lf 466977) (lf 6862963501421172195358) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 9298113886230101524552) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 1107978977626996778) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1161938600137375748) (lf 3473689) (lf 945866977925742625) (lf 1161938600137375748)) (node (lf 270365) (lf 7379454313390888255504) (lf 137449020801046) (lf 270365)) (node (lf 630857) (lf 7822239229252087496734) (lf 630857) (lf 630857)) (node (lf 8523604047) (lf 9371909873022863589454) (lf 8523604047) (lf 8523604047))) (node (node (lf 42333143932933) (lf 3490121) (lf 7305550239107557474312) (lf 42333143932933)) (node (lf 1351112876781576204) (lf 7379400274593406222360) (lf 1071972171041849426) (lf 1351112876781576204)) (node (lf 121509793849485) (lf 7822320299542938452008) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 10805673996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 9224137725765430362124) (lf 7674638256168252833928)) (node (lf 12550856885) (lf 7600977376260437671960) (lf 16779149434) (lf 12550856885)) (node (lf 12470404365078758055954) (lf 9371873825534146887724) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140204444672231) (lf 1125988427461771284) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210760) (lf 954873085252239432) (lf 765693303332225044) (lf 84628054252200188107210760)) (node (lf 67624059232283) (lf 8043600157037493141532) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 9371873829932193398836) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 17248911524) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1126010965704917025) (lf 2617434119)) (node (lf 1324083581899038726) (lf 9371720687753653223440) (lf 1125991174495322138) (lf 1324083581899038726)) (node (lf 1468220762757849094) (lf 7600977379558972555294) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761945) (lf 9372081014206750490710) (lf 761945) (lf 761945))) (node (node (lf 918820095555379338) (lf 3227987) (lf 909817293809729544) (lf 918820095555379338)) (node (lf 6936768500368374268044) (lf 7600770210677578252312) (lf 135256306122870) (lf 6936768500368374268044)) (node (lf 61028197523471) (lf 7896161319033439420456) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 141296773840910) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 83418980732527781374738436) (lf 900827137522073616) (lf 6124994650483552600078) (lf 83418980732527781374738436)) (node (lf 12148056213) (lf 6715326497336932417564) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771155) (lf 7822239238048180518958) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710259286072) (lf 10805755926) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50029725442067) (lf 1144034165206794330) (lf 1125990076729212948) (lf 50029725442067)) (node (lf 8389107757) (lf 7896107269240841109532) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 7822320309438543102010) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056881) (lf 1157540564095877158) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 2105580) (lf 92919001391241)) (node (lf 101716168335525) (lf 7379517363785671557136) (lf 909818395200405542) (lf 101716168335525)) (node (lf 972891882211819656) (lf 6420241649148895789096) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810593) (lf 88519813054472) (lf 1810593) (lf 1810593))) (node (node (lf 113809185431691) (lf 3490145) (lf 115457848393736) (lf 113809185431691)) (node (lf 131403519221903) (lf 6420241640352802766872) (lf 15839051814) (lf 131403519221903)) (node (lf 122609439662223) (lf 9371729710346070769708) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762366017742) (lf 129751901806606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 30238650343447) (lf 878304192388087836) (lf 945846091231412238) (lf 30238650343447)) (node (lf 12416639143) (lf 7600815248872875294748) (lf 12416639143) (lf 12416639143)) (node (lf 103367511432038939215151126) (lf 9371864819434403758126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936633724986) (lf 111061479538714) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51129237069837) (lf 8043465042451602014224) (lf 15838904340) (lf 51129237069837)) (node (lf 4228309039) (lf 9371909845535072895004) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051474) (lf 8855419042361449857082) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 891806195512819754) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033287691) (lf 3375425) (lf 137454792482938) (lf 5033287691)) (node (lf 1342104577880973322) (lf 9371864802941729341456) (lf 909835987386449990) (lf 1342104577880973322)) (node (lf 129207314768011) (lf 7379508369780556333096) (lf 129207314768011) (lf 129207314768011)) (node (lf 15503777959) (lf 1157507577001721868) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3309943) (lf 9395453964) (lf 26939175854089)) (node (lf 3288702993) (lf 7379517368183718068248) (lf 1098989373040967750) (lf 3288702993)) (node (lf 5436416017) (lf 7896044227642150830124) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011597390000) (lf 747686058761961492) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 100615985504407) (lf 954870334661230632) (lf 1098993767329447950) (lf 100615985504407)) (node (lf 8120639541) (lf 7379481341585722294300) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 7527091336166825705524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711438235534573660) (lf 141304022384666) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 34636696870927) (lf 9371648630159615164432) (lf 1071946881334886422) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 7822194193255813709854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9371927884122838220872) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 1157536168196784198) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1409359877) (lf 3195163) (lf 13557309514) (lf 1409359877)) (node (lf 1319069) (lf 7895963147455695224848) (lf 108862657576986) (lf 1319069)) (node (lf 598021) (lf 7527109338470707314718) (lf 598021) (lf 598021)) (node (lf 17114587355) (lf 9298239990318203011150) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000834017453136196747268) (lf 3244363) (lf 738671711876186120) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 7895909108658213191704) (lf 1933476) (lf 103915460059301)) (node (lf 1062970472298815690) (lf 9298059825442386935848) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135039063399416012) (lf 141303083008012) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1812127763) (lf 3506557) (lf 15838838796) (lf 1812127763)) (node (lf 1523892) (lf 7822347312344609701912) (lf 137455329968250) (lf 1523892)) (node (lf 120410953392339) (lf 9371909854331165917228) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775440055) (lf 90170759233558) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 101715094462601) (lf 1135017070347386952) (lf 134150350913556) (lf 101715094462601)) (node (lf 12685107371) (lf 7527109337371195686940) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 7822320307239519846454) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 135250937389174) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13745036271623) (lf 3260711) (lf 17248698450) (lf 13745036271623)) (node (lf 127005338443943) (lf 7527055287578597376016) (lf 1125993373518610458) (lf 127005338443943)) (node (lf 127008023109831) (lf 8855364983772758523934) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056857) (lf 9372081028500401651824) (lf 1056857) (lf 1056857))) (node (node (lf 1171471) (lf 3391829) (lf 134151425556488) (lf 1171471)) (node (lf 1433647) (lf 8855148807692109463576) (lf 7453250308979743342630) (lf 1433647)) (node (lf 114912858300615) (lf 8855401018067335692328) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058063) (lf 1157516373229092878) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525703317) (lf 981891930814890000) (lf 7748308128972945932302) (lf 117108525703317)) (node (lf 134702591025317) (lf 7600770212876601507868) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 8043618181331607306286) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 1107974029086474262) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50029859659787) (lf 5829855753602429288464) (lf 1098969578475929620) (lf 50029859659787)) (node (lf 12685107357) (lf 7896125283639350624284) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 9298077849736501100602) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 17248337958) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92369178460297) (lf 3457325) (lf 1999009) (lf 92369178460297)) (node (lf 97318121808009) (lf 7527109330774125920272) (lf 134151560003622) (lf 97318121808009)) (node (lf 118761216090248) (lf 7600833269868454576168) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105553) (lf 891801246032773128) (lf 2105553) (lf 2105553))) (node (node (lf 96217938911371) (lf 3244399) (lf 738668413609689100) (lf 96217938911371)) (node (lf 131403384938639) (lf 7822194189957278826520) (lf 137450094542886) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 7600869300864496861228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762097385646) (lf 1157555955648282638) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447000599) (lf 954870333855924252) (lf 1107975677817045006) (lf 47832447000599)) (node (lf 12282290327) (lf 9297915703657241051164) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748119) (lf 9150512897748741242926) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067032763) (lf 270362) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103914386137229) (lf 5829873768000938803216) (lf 90170020020246) (lf 103914386137229)) (node (lf 8523341871) (lf 9371927859933582409756) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 9298239979323086733370) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 11408850977) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3506497) (lf 1126030759531855982) (lf 9597722763)) (node (lf 102816082649227) (lf 7896161305839299887120) (lf 1071965573972082758) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 7896017203845363302440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 90169348988940) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 891802895568650252) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 7896026202248525037592) (lf 134156257902662) (lf 7583703057)) (node (lf 16174948559) (lf 7600959372857044434988) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 891794094777704468) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100066162573463) (lf 927848737299611694) (lf 1126034056791670798) (lf 100066162573463)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 7527109350565335220276) (lf 1777753) (lf 1777753)) (node (lf 1711438235534327868) (lf 93469495533610) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 86440483642843358226989070) (lf 6641539514444890226704) (lf 91269531746326) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 7600842271570151194654) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 8855365009061525962828) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 13288874054) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 172037) (lf 3326235) (lf 141303083515978) (lf 172037)) (node (lf 98967590600869) (lf 6420241635954756255760) (lf 15839035418) (lf 98967590600869)) (node (lf 696325) (lf 8043618172535514284062) (lf 696325) (lf 696325)) (node (lf 14967038111) (lf 9371909876321398472788) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3391821) (lf 82472499068936) (lf 95118293049483)) (node (lf 130303739125901) (lf 6198817661073102192664) (lf 16778559610) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 7896125290236420390952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399170220) (lf 1125988426924900364) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 15944596496403) (lf 3408255) (lf 1126034056657453068) (lf 15944596496403)) (node (lf 1387141674337476628) (lf 9298122867041077215256) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 119861130453186) (lf 7379508373079091216430) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204310192311) (lf 891795194289332246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161576596) (lf 954876383787122766) (lf 765702106538917908) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 8043618171436002656284) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 8043699250522946633782) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106334) (lf 765703206922960934) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13745036271621) (lf 3408169) (lf 134154512121889) (lf 13745036271621)) (node (lf 126455515512999) (lf 8855220860888101011472) (lf 134154512121882) (lf 126455515512999)) (node (lf 1035945575462789314) (lf 8043744273325080887326) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1827037) (lf 91270270689318) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3424599) (lf 8781397851398063046664) (lf 43433863553039)) (node (lf 61026049810447) (lf 6420223625954293252120) (lf 7748542329347709157414) (lf 61026049810447)) (node (lf 114912858267791) (lf 9372026945722454507560) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 1157533965415399438) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116558702772373) (lf 878297595049787416) (lf 90169483149326) (lf 116558702772373)) (node (lf 9002857885867424645268) (lf 8855148809891132719132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070630109332) (lf 7527172397661583638574) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153058410315055288) (lf 11007172634) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590831888008332066826) (lf 6641512492847125954576) (lf 9224137730163476873236) (lf 85232590831888008332066826)) (node (lf 16980091061) (lf 8043708243428550230044) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 8855364999165921312826) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 1071947981584711718) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652559497) (lf 3522863) (lf 17249026170) (lf 900812294652559497)) (node (lf 828759099802157192) (lf 7527172381168909221904) (lf 909820594223661098) (lf 828759099802157192)) (node (lf 1486230763086635018) (lf 6641611585233067819048) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1892547) (lf 17248092168) (lf 1892547) (lf 1892547))) (node (node (lf 927828394321764490) (lf 3408241) (lf 1098959682334261260) (lf 927828394321764490)) (node (lf 1071953480082833550) (lf 7527055291976643887128) (lf 1098993769208496170) (lf 1071953480082833550)) (node (lf 8781650092016033906830) (lf 6863008545114027376684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323012656) (lf 1157560353694859278) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447049751) (lf 878304192522305566) (lf 7748380186566983991310) (lf 47832447049751)) (node (lf 1107986675685179542) (lf 7527046286976412385308) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631447) (lf 9371900848231422787630) (lf 122609976631447) (lf 122609976631447)) (node (lf 138004481663163) (lf 17248911386) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 990879889489035404) (lf 6641530507245635469328) (lf 1071939182068449302) (lf 990879889489035404)) (node (lf 516129) (lf 7822176178857304195102) (lf 516129) (lf 516129)) (node (lf 6241820749) (lf 9298086864632337252424) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 141303083253802) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624270987) (lf 3342661) (lf 137455329091706) (lf 13624270987)) (node (lf 1053944579064430763) (lf 9372026932528314974224) (lf 945866983428735050) (lf 1053944579064430763)) (node (lf 5167996941) (lf 7822239234749645635624) (lf 5167996941) (lf 5167996941)) (node (lf 16040943787) (lf 747686058225090572) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 3539321) (lf 129753379078156) (lf 97316511015049)) (node (lf 16174686383) (lf 7527172385566955733016) (lf 135253487173706) (lf 16174686383)) (node (lf 14027432081) (lf 7600977387255553949740) (lf 14027432081) (lf 14027432081)) (node (lf 138554908508340) (lf 9932382228) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 117659959279767) (lf 918841538447507508) (lf 7305586274501646270484) (lf 117659959279767)) (node (lf 12416622761) (lf 9371729701549977747484) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 7527172400960118521908) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180253) (lf 111061681578058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218043535) (lf 7600770206279531741200) (lf 93468555034646) (lf 122606218043535)) (node (lf 1450145) (lf 9371729702649489375262) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 8855419052257054507084) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 141303083483206) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1157560357452955718) (lf 90119)) (node (lf 999887088878010510) (lf 6346436645261274316816) (lf 8781596017478249103382) (lf 999887088878010510)) (node (lf 1663171) (lf 7379517371482252951582) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 8043744299713359953998) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957921293) (lf 3342663) (lf 5460875831733246869512) (lf 24740957921293)) (node (lf 26941055131661) (lf 6420169582758764707864) (lf 1126010968523882570) (lf 26941055131661)) (node (lf 130306155323595) (lf 8043618178033072422952) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 945844441829752844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674566190327676371080) (lf 3309947) (lf 7453250294686092181516) (lf 7674566190327676371080)) (node (lf 16174686377) (lf 8855337958876459368472) (lf 15973843054) (lf 16174686377)) (node (lf 1728595) (lf 7822347323339725979692) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1071945231933227028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 9076473705580984451092) (lf 31337759285257)) (node (lf 16711622809) (lf 7527091322972686172188) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 8043699249423435006004) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 2105508) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 141303620386890) (lf 1543626759)) (node (lf 30239724216359) (lf 7600833256674315042832) (lf 909818389160312858) (lf 30239724216359)) (node (lf 47833655336967) (lf 7600959365160463040542) (lf 47833655336967) (lf 47833655336967)) (node (lf 778329) (lf 9298140915524447191126) (lf 778329) (lf 778329))) (node (node (lf 112711552868493) (lf 3490127) (lf 747687707224096776) (lf 112711552868493)) (node (lf 130304812884133) (lf 6862900447727854010392) (lf 134156391841902) (lf 130304812884133)) (node (lf 61028197556295) (lf 8855364989270316662824) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 725162012908371982) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46731190509573) (lf 878285499884830736) (lf 8781316789903305113614) (lf 46731190509573)) (node (lf 12685058213) (lf 6346391615862070296604) (lf 12685058213) (lf 12685058213)) (node (lf 51132995624981) (lf 7379517380278345973806) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117028512710705334) (lf 945838390623084566) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 32437673631771) (lf 981901280086278228) (lf 1071946881200668692) (lf 32437673631771)) (node (lf 4094074909) (lf 7527172387765978988572) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 9372026953419035902006) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 909818394999078950) (lf 1056895) (lf 1056895)))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 1126015366369067090) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 7896017190651223769104) (lf 1108016358136594458) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 9371927861033094037534) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 725157614459142152) (lf 1810649) (lf 1810649))) (node (node (lf 81605370723245044522893318) (lf 3408225) (lf 1098987169856929800) (lf 81605370723245044522893318)) (node (lf 131403519221931) (lf 7822176175558769311768) (lf 8781596026274342125606) (lf 131403519221931)) (node (lf 122609439694991) (lf 7600842279266732589100) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773452463) (lf 9529729038) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044108140563) (lf 954870333587488792) (lf 765702106136264718) (lf 17044108140563)) (node (lf 11437512784544570728486) (lf 6862945485923151052828) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 47834326425623) (lf 7600977388355065577518) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 108862456250394) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025429) (lf 7600743184681767469072) (lf 1098989369685524500) (lf 33537051025429)) (node (lf 4228341807) (lf 8043735265026314502172) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 8043744288718243676218) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 1107976778603741222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3424567) (lf 135255769227382) (lf 5033271307)) (node (lf 1342104577880981547) (lf 9371846788543219826704) (lf 134151828439082) (lf 1342104577880981547)) (node (lf 120410282221707) (lf 7822203205952626606120) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911015) (lf 1157506477490077708) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3211639) (lf 90169348931596) (lf 9346855575561)) (node (lf 3288719377) (lf 7379508360984463310872) (lf 1108015262114693162) (lf 3288719377)) (node (lf 5436448841) (lf 7527109346167288709164) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731837136) (lf 141297176494100) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84023517546404981246148614) (lf 981891931754414110) (lf 1098987170259582990) (lf 84023517546404981246148614)) (node (lf 8120639543) (lf 9371720694350722990108) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 9372026949020989390894) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135045110511911098) (lf 135250735710234) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 17044242358287) (lf 7822122127965194256400) (lf 945846091768283158) (lf 17044242358287)) (node (lf 1056825) (lf 7379472335485979164702) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 9371900862525073948744) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 1157560355573907498) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 945866983227408458) (lf 1597579)) (node (lf 270361) (lf 7527028265980833103888) (lf 134156257509398) (lf 270361)) (node (lf 5167980549) (lf 8043600158137004769310) (lf 5167980549) (lf 5167980549)) (node (lf 8523603999) (lf 8855419053356566134862) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3539273) (lf 7453124191697502322696) (lf 42334217805837)) (node (lf 97318390292645) (lf 7526974227183351070744) (lf 134154512793682) (lf 97318390292645)) (node (lf 130305886871693) (lf 7896107275837910876200) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 17248124940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 3416479) (lf 1098987170125365260) (lf 1543675923)) (node (lf 12483739828) (lf 7896125281440327368728) (lf 16376512622) (lf 12483739828)) (node (lf 1522263958689046546) (lf 7896161321232462676012) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204444672215) (lf 88520752578582) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 963880284506996808) (lf 9932324884) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 9297978754052024352796) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 9371927873127721943092) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 130852890460193) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 1126010968322555978) (lf 4764917767)) (node (lf 1324087979945549830) (lf 6641611572038928285712) (lf 11408850970) (lf 1324087979945549830)) (node (lf 118211393167559) (lf 8043699237328807100446) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 9298239996915272777818) (lf 761937) (lf 761937))) (node (node (lf 918828891648401546) (lf 3277139) (lf 945846090828759048) (lf 918828891648401546)) (node (lf 8707709976289488486564) (lf 7822131139562495524888) (lf 137455329378426) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 8043735271623384268840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 90169483206670) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 918841536031588368) (lf 6272568603073497448462) (lf 83418980840614172431630340)) (node (lf 16443154597) (lf 6862900449926877265948) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530389) (lf 9371765740242601426990) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710259286072) (lf 17248206870) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 1144046259834699888) (lf 6272640663966070390804) (lf 50031738724379)) (node (lf 8389107741) (lf 8855337961075482624028) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 8043681238323460374586) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 11140382753) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 15972810785) (lf 110511187435657)) (node (lf 92919941079177) (lf 7527091316375616405520) (lf 945847192219435046) (lf 92919941079177)) (node (lf 114362699792520) (lf 6862963506918730334248) (lf 114362699792520) (lf 114362699792520)) (node (lf 1777873) (lf 90170759118856) (lf 1777873) (lf 1777873))) (node (node (lf 96217938927759) (lf 3514795) (lf 130851011411976) (lf 96217938927759)) (node (lf 96218744414351) (lf 6641602569237720039448) (lf 130853024677926) (lf 96218744414351)) (node (lf 131405532684431) (lf 6862999537914772619308) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 129753177767950) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 11007016974) (lf 47830836387863)) (node (lf 12416639127) (lf 7822176177757792567324) (lf 12416639127) (lf 12416639127)) (node (lf 103367511432038939215052822) (lf 7822347324439237607470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140459) (lf 141300800765978) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736280084) (lf 8855121781696298680336) (lf 130851816718356) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051466) (lf 9150566947541339553850) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3449251) (lf 1157533967294447658) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2885902347) (lf 3408193) (lf 141304023318650) (lf 2885902347)) (node (lf 102816082665643) (lf 7822347307946563190800) (lf 945864784405479494) (lf 102816082665643)) (node (lf 8634058124478226456770) (lf 7527082322370501181480) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1108016365720617126) (lf 76968028749836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 44531361898505) (lf 3342711) (lf 134149814042636) (lf 44531361898505)) (node (lf 7583703085) (lf 7527091320773662916632) (lf 15839313990) (lf 7583703085)) (node (lf 7583965201) (lf 8043618180232095678508) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1157516373631746068) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 963877533915988008) (lf 15838855182) (lf 118208171548823)) (node (lf 3825541145) (lf 7527055294175667142684) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 7822239241346715402292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711438235534573628) (lf 91270471270433) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 52228882915343) (lf 6198817656675055681552) (lf 134151425671190) (lf 52228882915343)) (node (lf 1548473) (lf 8043555122140730982430) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 9372026963314640552008) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 945864784204152902) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 73733) (lf 3244315) (lf 17248632906) (lf 73733)) (node (lf 1319065) (lf 8043537100045640073232) (lf 111061680865306) (lf 1319065)) (node (lf 696397) (lf 7600896314765679738910) (lf 696397) (lf 696397)) (node (lf 14967070879) (lf 9372026966613175435342) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720907) (lf 3260747) (lf 7305577260705321746440) (lf 86321394720907)) (node (lf 95119232770189) (lf 8043483061248158040088) (lf 15973253230) (lf 95119232770189)) (node (lf 990906280989769868) (lf 9371846801737359360040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399415980) (lf 1071945231396356108) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570224147) (lf 3539325) (lf 16375709708) (lf 5570224147)) (node (lf 1523894) (lf 7896134288639582126104) (lf 1108019664724607086) (lf 1523894)) (node (lf 981902380739748034) (lf 9298140892434703007788) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775308983) (lf 747686058896179222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507017) (lf 1144024269602144328) (lf 1107966880112656404) (lf 119307280507017)) (node (lf 16845873339) (lf 7600896313666168111132) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 7896107283534492270646) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 137449960325153) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40133315338247) (lf 3309863) (lf 129756465610785) (lf 40133315338247)) (node (lf 127005875314855) (lf 7600842263873569800208) (lf 13288128538) (lf 127005875314855)) (node (lf 8486466157489772093634) (lf 9371873817837565493278) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729121) (lf 9372081032898448162936) (lf 729121) (lf 729121))) (node (node (lf 25839664226311) (lf 3424597) (lf 1107975677414391816) (lf 25839664226311)) (node (lf 26941189349391) (lf 9150296712871999160344) (lf 7748398214159633039398) (lf 26941189349391)) (node (lf 131405666967755) (lf 9298122875837170237480) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058031) (lf 765700456868823054) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 878287699444989976) (lf 82472901722126) (lf 117110136316053)) (node (lf 103915996881045) (lf 7822131141761518780444) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854716114) (lf 8855274920576303972398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153058410315284696) (lf 1157560354231730198) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50031738740763) (lf 6198790635077291409424) (lf 7748398204264028389396) (lf 50031738740763)) (node (lf 16980091067) (lf 8043699236229295472668) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 9371864826031473524794) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 129753513467942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109961364504713) (lf 3506477) (lf 2105588) (lf 109961364504713)) (node (lf 101716168319113) (lf 7600896307069098344464) (lf 1107976778805067814) (lf 101716168319113)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 909815644542287880) (lf 1712289) (lf 1712289))) (node (node (lf 113810124955787) (lf 3260783) (lf 6272532573176966791180) (lf 113810124955787)) (node (lf 792729753094504590) (lf 7895981166252251250712) (lf 9224443984833743274022) (lf 792729753094504590)) (node (lf 8781587041621250719886) (lf 7822230229749414133804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372022478413690945710) (lf 134151224279054) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 30238650327059) (lf 963877533110681628) (lf 1125990076326559758) (lf 30238650327059)) (node (lf 16577388711) (lf 6641602571436743295004) (lf 16577388711) (lf 16577388711)) (node (lf 119311441649815) (lf 9298086850338686091310) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578791643) (lf 1318938) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 121506572181645) (lf 6198808649475800924176) (lf 765694402843852822) (lf 121506572181645)) (node (lf 8523341855) (lf 9372026939125384740892) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 9372026955618059157562) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 11409825834) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 3522881) (lf 1157562559160598638) (lf 11476770955)) (node (lf 129205167055019) (lf 9298113855443775946768) (lf 134153707487302) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 9371756729744811786280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 90170759151628) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 909817294078165004) (lf 82209907429036952849055752)) (node (lf 11879702701) (lf 9297978751853001097240) (lf 1126034060549767238) (lf 11879702701)) (node (lf 14027448465) (lf 7822320301741961707564) (lf 14027448465) (lf 14027448465)) (node (lf 138555110105300) (lf 891801246838079508) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 117658348617879) (lf 954870335063883822) (lf 738672812193136660) (lf 117658348617879)) (node (lf 12416639145) (lf 8043564128240474112028) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 7600896326860307644468) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245805) (lf 108862657576993) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664234464075638292494) (lf 6862900443329807499280) (lf 1062940781591183382) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 7822203200455068467230) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9298086866831360507980) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 17248600134) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1006706695) (lf 3375389) (lf 1071967769371164705) (lf 1006706695)) (node (lf 11544101029) (lf 6641602564839673528336) (lf 130852890460186) (lf 11544101029)) (node (lf 1459212463857270788) (lf 8855274911780210950174) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 17114587343) (lf 9371927890719907987540) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479093899) (lf 3457357) (lf 9076473698983914684424) (lf 112710479093899)) (node (lf 97318390243469) (lf 6346391613663047041048) (lf 130857722740846) (lf 97318390243469)) (node (lf 1062970472298815628) (lf 8043699242826365239336) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1157562552583929868) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3441023) (lf 666610811921399822) (lf 15944596496389)) (node (lf 1387141674337476628) (lf 9371909843336049639448) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1744981) (lf 7527082325669036064814) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 891801246972297238) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7969822190145161576584) (lf 981897981551394894) (lf 891802896105521172) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 8855274910680699322396) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 9371864823832450269238) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061709118619870) (lf 1157518573862993958) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 141303620452434) (lf 22541666230281)) (node (lf 126456052383911) (lf 9371729694952907980816) (lf 1933338) (lf 126456052383911)) (node (lf 1035945575865442498) (lf 9298122870339612098590) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827033) (lf 111061479989322) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3391835) (lf 1098969577670623240) (lf 43433863667727)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 111061815083046) (lf 61026049777679)) (node (lf 122609439695047) (lf 9372080988917983051816) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485263) (lf 909805195020738574) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116560313385109) (lf 878304192119652376) (lf 134149948260366) (lf 116560313385109)) (node (lf 1499191) (lf 9150296715071022415900) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 7600959373956556062766) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410180837560) (lf 91270269943834) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85232590957988797898440714) (lf 6715299469142098378768) (lf 7748524305053594992660) (lf 85232590957988797898440714)) (node (lf 12684992669) (lf 8855364982673246896156) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 9298086856935755857978) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 1157555957258895398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 3391797) (lf 130857722298401) (lf 1138699)) (node (lf 1400875) (lf 7600959357463881646096) (lf 945849391242690602) (lf 1400875)) (node (lf 1486237360156401674) (lf 6715398561528040243240) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925315) (lf 129753177718792) (lf 1925315) (lf 1925315))) (node (node (lf 927837190414786698) (lf 3441009) (lf 9224038646573628030988) (lf 927837190414786698)) (node (lf 1071952929991475342) (lf 7600842268271616311320) (lf 130853293113386) (lf 1071952929991475342)) (node (lf 5436465229) (lf 7379517379178834346028) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200477232) (lf 1125988427059118094) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47832446984199) (lf 900827138461597726) (lf 91268994875406) (lf 47832446984199)) (node (lf 1515577) (lf 7822194192156302082076) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 8043744282121173909550) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663447770) (lf 130852689133594) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 990895282853224596) (lf 6862891436130552741904) (lf 747687708163620886) (lf 990895282853224596)) (node (lf 499761) (lf 7895963155152276619294) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 9371873840927309676616) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 1071950180607967274) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624500363) (lf 3211591) (lf 1157562559697469558) (lf 13624500363)) (node (lf 1053937981860438154) (lf 9372080975723843518480) (lf 13557334090) (lf 1053937981860438154)) (node (lf 51132458688525) (lf 7896026211044618059816) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 765700456734605324) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3187075) (lf 1071946880663797772) (lf 114908697059465)) (node (lf 11879686313) (lf 7600959361861928157208) (lf 134156257935434) (lf 11879686313)) (node (lf 16174948553) (lf 7896125292435443646508) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 10805739540) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1253401) (lf 954870335466537012) (lf 7453160227091591118868) (lf 1253401)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 7600959377255090946100) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180221) (lf 115459727441953) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87971601760398) (lf 7822131135164449013776) (lf 1062942980614471702) (lf 87971601760398)) (node (lf 2105521) (lf 6862999530218191224862) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 9371927886321861476428) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 1071965570347876385) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p34740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d482b54618f6a1ec4a2a86970f66415c37c821b1f0d517e43088f7122120463ea8810a8bb078c5c8545b84360962a2cc7b50f62195432583ff07ea0ab4a2bc4970d395156339867707ea513aa29c1af28a31d1c7b6544f87360c5aa26c5df0ee91b561cd83108da71b5432d86d2a89701ec008544980da1172a23d00b094e41daa22c7b50f6219c434a538b8a2622be00688af11b21f023ecc8ff0fb120e641c938b0855510e2d78510a8831ed43d886770d2950fe2f781e0a87b0bfc9fd4b65a87a0e8c1cf8b64a87b2d641d68ba2887f101421f5419a832074aa1dc643040950e62fa942ca86b18eca1a8790a86f18ec9db943592322312a19c2f90466096aa18d4110f2950be1da942d842a077aa15c215076a100aa14c0bd01762a82a13c87f08554e8615c93a0a80b1ed4a0254258c86191420154238be2125a376c7b50dd93bae7758ee90805508655680b915bd507e43783ec984f309c05e80bb17e1309e61380b91a7d5046a0883ec8403084c100541d8faa2342a0dc7cf11e9506631d8821121e231a62fcc8107aa317a428c90f10a1505e10a85f90152078245ac90f116923363e988cd0c751f0e2da87c2a82b49e42a392909143233c450541386c21c1c1f693b7282321b448cc91b1231503e23185ca8ffb24043fe540da52616c4943485f921e217aa05c31f07da217c487886ea813166439e5407838222b440bc8e9102d501627f86eca80719cc34d54018ce61a6273cce791cee100a9ffc2ff0772086c1564f9b9f323e6c20153fd842e067c3288402a7f7086c12e53f983a60c7c41193f791ee21829fac6810cc14fce3368660a7e30ee417f84028337085c0cd53ef8ce61982777ceed1dde100a9f6c6170b954fae7ce8f9f08054fa6199824d04414f9e09d93e70281212e40c88d910954f9e2cb819ea7cb11e405953e3865a04ea779cef11de6100a9aac45d26aa09aa9f0c6670cc1067e10b819e83ff084c0ff47e78fce24044495343a68620c29efc89511594f764618906a7b7031c9ecd3c911014f5e9978892a7ab199433053d38d0619829e8c67d0cc14f3e33e93c2a79b031c9e5c833279323a43f453c78cf6101c9e153c58cf24f0e33186608f7721fc3dd889308b94f063cb86630e514ef634093bca77f19ec33053bd87320a0a9ddc6790cc14ee63329296886f101421b47958f4e18343ca53b78f4e1e529dac7a90bce0fb40e9886f2767243c41053b18f5a1b749d7c3ed11c2238c43953ad8552088a3e1c0050006070440c87c3112e11829d5c8ad120723a448153a980ee0a5c05553a7a74e436c1989100a74f0cbc19690dc9177246c45d53a5a6aa4d729d1c84704d14e863e39361108d4e7e19d82229c3320d4400c8d9100138563da87b10f5e38643518e149fc316cc9be47bf844a1ed43d887af0c96190c1ff8fe10cf21d7c3b083990f7e1b3436782d709924e769ab85caa70b4e142144885918622129cdc46127334d5413647bf8f7e3d623e3c06b057209b23dfcfe10cf21ec43d7875f0f7e1d841cc83890b421f1a9bac111003240fe7e7800d1fcf4d3c40b4fcf82224dd23e3c7b50f62405c7ec80730f8e09ac1428f498d2e41323e3c7b50f6221343e3889908be11e434a904c8f7f3f3c7f086650cc63d2433c87b10f5e1d841cc83890ebe168432886430b8e15a481f81191fce41642a28513115622b43dd87bf1062205c118833f06863cbc7ec817d00de07940e047cb8f96213a7f3c7b50f5e0ad436984a109924df47f382b91db940fe7f086790f621ebc3af85c7207d3f3e7e78fe0a72f21349cac00d0f8b1f1c3e24f499fc200c47a48fcf8cca3fda7a4c031000e3f8433c87b10f5e1d841cc83890ebe168411287b507fe1b3436784a1056a0b5c26484cf1fda3d247e7939388c24d5499e5391a69210a29c7c7cb10714e3641c842d27171f2c4434815822a079c0e080c7102a4e2648087e6a70f15840be5385910a230c41b538390fe1eec4498460a703144c9bfd37b08594df62a2842d26524dee43f9343920222aa44ac8e911293f863d887af26863f843af503fa07e1ecc3d886510c964dea7f0c7b10c963f843d9865120ae4dee37b86f9066214e29b8c7b50f624dc29bcc81326ef23fc3fc5375838a06fa458c8c311614dce46c88aea6e30a6434b536f806208ba9b6c029057e08c27f0d3430f621ebc3b085c707323f829b5c111038a0064098536988fa3a523efc8ff0fbd4d9e3d987b10a6a1bda9b2c45f26bf003444a934f91d21ef27f0c3890b421ed43d8934f1fc23d849af869520c54d8e07c807501bd4d86997822ca6bf408c03787b50f6211e49ae88990f8e2134135828526b71a5c831534f8f6a1ec49ad869507123f642d08479269e21343e38899202e4d76039845ea6b73e3483293598f661ec419786f8a6af10243305355909a4d4e4618898a6a301c4230534f85764cac13680731e9d4d36253934b88c210b49a4d339112521ee47f887aa68f1ecc3d7855f0e414d161428268a68719cc826534180ea004299fd33104d94cf6037826ca67721341365339920221fa424c8e910914cde70986a31c1d4cd6995933384624cc6423932f920220c2996c4a708594cae03782bb04d94ca608c8512a64f3f6415d9052a64b00c41185323861a1be2990d03b05763eb298fc4eb05e61b7298ec42f0895) (ReplayFast.packedGroup 6 0x10041fa94870ada004403a81c317ae02740ef809f0d3a4d9c83241c38386048409d8ee703ce3a8a1a2c7af0f6a4c8c62488290f6638cc0f98b2106e6162404187b11c6a26bc328864b0c8610041fa880b290e3f149ac801100ea522c0ef8bd70bce0ebca3881231c420d140a2814f029a38ac317856d0a2a0c3471887631bae06a4a2843458f5e1ed41fa880b0c9610044d788290022077c5eb80792646312404183450c5e0d541868f11034e375a7e2c80b0f5e1ed44d780110f5e1ed49918c490c9610041fa807500f23b640ef8f6503ce2f5c7e28f32a90f1ecc3d7866b06ae1c8a405c7af0f661ed471981f316420dcc2c4820f01061ec471a89af02360cb4a43801100ea522c0c7880910161f343e788210fe251e45eb809d012e027c68d8a7d1b560bb427480f6a9171ed43d7865508020ffc1fd803304ba042c65e803f14f95226122880d1083238c4205471841e51c2a43c7b10f5e1ed471a85e70bbe2f5c09c8e20a90b23dc40553238f6a1ebc4d787f300213ad65eb85e7024251e46db818a923721c41f647f388021fca414c7b50f5e26bc00887b50f621ebc20083ff00ee01d448d82d72876359c62480b914fa026c04c869d1fba20a47dc491b8f621ebc3da8e350c96190c1fa807700ea01e475a87bf0736173c7708dd70e8e38c2414c7b50f5e0ffc05a82b905ae359a40fc20f031e03dc3ebc80b11ee1fc20f9c1f3028a020c3da87af135e1ecc3d88401002201dc03a8079290a50ec5eb8c491f8a0d1431781711c56182c3eb81a72646375a3ebc7b10f5e1ed471a83af0bce08343d283f503a2207c41387d70fa620a448a81f90ee20f243a0839b1bad0d163d887af0f6a38d41d785e7041a1e943258643079e0d140e8881f104e1f5c3e98829122a07e43b886050e82173c7184345879e1ebc3d987b51c660d9c3d88e35075e179c3d2864b0c8606a471885cf0e821efc3b883451216219648d88649f8b1ec43d787b51c6a0ebc2f38401287631240a287b31c661e9432586431eca3b640d481ed1c62173c3a087bf0ee23f1448583550fae18bc4328367068907ce1ff83fb07ea07cc9fe54858f621ed4325840107ea027c04e81df28cb1a74a31906483e71ed43d789af03e60042103cecb03ce3d620f9c40107f619440ce811b0f621ebc3da864300ea081c62481f317ae519404f809d0d3a41920f9c20b00ea01dc01980830f621ebc3da8e350f6638cc3d283ff0bce0ebca3c88210f9a20f443794851a3607cc65e837105d60fb41e98d6705ae089412241f38f5e1ecc3da8e3300a601346f78a7d05da07caa42c7b10f5e1ed471a85e70416020ca3c88210f9a1fbc03a807700660ffc1fa8099014229f46d584e901ee0b9c1788d67197a0b6c16b824f288a0aba0f9c7b50f5e1ec471a85e709da1e942c2820d118e18ec3058e2b10de1fbc1d7865107f603dc0798033008207cc59083ed033e0d9c0b8862ea907233c407548185d21b7a993d3271f6951fe03e8010a8fb1ed43d7866705aa1b3aa3dcff7202e129c8295479875e074aa3bc3ff07f64fea3f9c07528751f463e887f291831f544605475923620a2a39c5b30b5e3d3aa38c18f1b6e074a473c90111cd51be19886fea8db093c110545f8f661ebca36431da8be0c72a36c5670e4141a60c8817aa0733ff481c854520d151ae0868a7ca8cb1ecc3d8813502661bfa72ec7b10f5e195432884551be2010472e546386625152a30ce5d08863fda3fbc7d50fed51563d987b10df14fe610693f890bf0c7c42f8808a883195420083ff00a204326d5cdab2099404e2bd87309b571ed43d883ff07ea1a746d59057288238069ac82ac9b531ec43da8da90d3936de410890f101136ae3d887b50d3a0a7434a86730cea36ac82e48e18fa223826d5c7410f5e1ec4700864b0c860fd41cd85cf1b6e1d1c6ff4da987fe0fd4a2082ac9b4f070c142808701663a52445c8e3111535c615486969903222447b88de9723046c2a048458faa211246ec6a520c518be82687af0f6636a43d886510c9618bc46e85810b12368c57c85370a7204dc37c4a538b6a404a46ed46102361ebc3d98da90f6a369c3d88dab0f4a195420083ff1ae22e4410685e7075e51743ba83e306e20dcc486891519022be43e687d311ba209c36f81d309d613bc0418d9914a6014c0864d71a8c2046c3da87b128aa1a5434b87af0f6636a46d387a528c61cc447988f511f61f343e787d3121a237c4078d7115f2083c0c7803328ca294ca34c2f509de1b7a6b8c7b10f5e36ac3d281350266368c6b885df28cf0ea43ba546386e60db457c81331ae151863da87b128aa1a5434b87af0c9610041fa9461172202a40f154618f5e1ecc6d487b51b4e1ec46d587a50ca210041fd85e7075e1dd4a2e890d07c60dc41b987cd19022be446e81a10dbe014c2758d98a8bb0ebc2f387310eea23cc6d2c90f121918be3da87b128aa1a5434b87af0f6636a46d38dab0f4a192c20083f528c232041b882f328c6046c6d2873111e623d43e687cf121a237c36f862f09de1dd452983af014e51726d2d46302361ebc3d98da90caa194420083fb0af616142c48da51b322be40ce85610895519632a840107fe519aa31c7a50f621ebc6d587b31b52141ca308c8106e25194a315467814e0432a32c5810bbe1cc429588b511e5518e3d78da31e02)) (q (ReplayFast.packedGroup 6 0x1c12397c1af034e311a382c3ff07ea36a4159462f87ea0ffc70043458f5e0d145be45819f963d047cf839304d50db63da87af0cca1b321a2c7b10f5e35a46b294531a7507460d78f6c839f1ebc1ff83f51d2a0ac40e1c16f13da023c516416f8112022c5b340eb8f6a1ebc325840107ea070c07581e117ad03b6339876481d7070c3d787b50caa10041ff83fb07ea03ac0a280ed021a4ff453e8b2102de36ac0448e450302399ca318e9a82df19540e1836d068903b61b681c30caa192c07684971b5503b6076820d0f621ebc3da8e350bce0ebc01985811c4218bc38281d103860ffc1fa808f1a3605bc9ac82b282df070c23c80ed26b236a2076c7b10f5e1ed471a85e7075e00cc2c08e210c5e05bc59087b31c6616241b980ed039d1c1641087cd11e61ebc3da80330b0238840b78b210f6638cc2c483731015073e106870482df18bc07581450f621ebc3da8e35075e179c10687b31c66194420083fb033a04dc08d8d91039e208c3e7886102dd18be1b680eb028a070c3da87af0caa1944325864308020fec1018c49034e06a46eb8e310b9e172c3ae872f164206749b38e9b204e125c23e8daa8b030db407581450f621ebc3da8e35075e179c3d98e330f4a1944325864308020fec2c087ef040631240d48e310b9e172c3a085070ee224443e788b70a56046c091862e8fdf1ebc3d987b51c661ec471a80eb028a0ebc2f3820d0f4a194420083fb0fde2c840ce811b039e1f4e41387d3122a1dd23f7c581041a0dcc0918705831e36dc0e7462f833a2c821b6c0eb028a070c3da87b10f5e190c200820318920db471881a90c0a39cc3828b21029a18bc40481211b221fbc7b6867f061a1d923f7c7b10f5e1ed471a87470fdd20263d787b30f6a38cc1b985890f6238d41d785e7041a070c3d2865508020ffc0e788210f9a2024463818f0c7600cc078946a8e0b1ebc3da864301d605142008203189206a432883fb10510db607581450f5e1ed4328840107f61c141b68b2110530674a318f6486db1c143d787b50c8603ac0a28401040631243d8864b029e38ac1b688291c4214542e6867f0ec120a63d987b10a3e20a21b6c7af0f6a1ecc38287b106da1cbc710882982463d94a378ee68e0b1ebc3da864301d605142008203189226bc1fa81eb034e375c4158e2110522c8409187050e8207d41cd48298f6a1ebc4158e210c8603ac0a28401040631240d38dd703d619441fd83f5033a046c414870500fe1d041cd482b8f5e1ed432180eb028a10041018c49034e375c1b6865107f61cbc590819d0f5e1ed432180eb028a10041018c4903ce20a403e94631db120a63d787b5135e0042397c7af0f6a190c07581450802080c62489af0ca2053c0a68e2b0c5e14542b6871f0cc11c163d887af0f6a38d41d785e7041a070c3d98e330f4a195420083ff0b021dc448689150f9a1f4c40488c7104e18eca3c84811b56118c70b84e509c229f46f7810d2882013c0198cbd16420dc40c7457b87ea0ffc15687b50f621a747c6436d87ea1a0c33f839a86cf19541a2c64b092d07de0478e9483eb01fc008416f86da0c7a076c6510c962e42075c7b50f5e03ac3e6890d0f6238d41d785e70f4a1dd2075c7af0f6a08340e187b31c661954328840107fe20240758b210b120dcc0c68033021a29f402084551bdd03ae3d787b501da3644328840107f603ac0ce83311e6503ae47981c30f5e1ecc3da8e330f4a195420083ff02de38ac2bd80eb14fa04340c8804d197a0dc47478f010e5e07140fb40eb8f5e1ecc3da8e3302de38ac2bd80ed1b22231c41587b11c6a179c10681c30f4a0d1438283d906e20d9c65e862f03ea05b40c88c490c1618ec0fd80ef01d63912382c8f30f5e1ed40768d910f6638cc0b78e2b0af60d1443787b11c6a0ebc10687a507da1cb4382862f02da31241e487ef861a375a0fac40107f619440d080330f5e1ecc3da8e330af6231c3f787b11c6a179c10687a500a637bc276863b01ea182c05a943b189105be3d787b501da364443787b11c6a0ebc10681c30f6638cc3d2865508020ffc0b78171189218bc1b383cf07da07d40c8810d14fa0bc41768cbd28ee346a0fac7af0f6a03b46c8882b041a070c32a840107fe0d1453e8109016a3c0474781c503e90d160e187b50f5e26bc17882ed05ce32f468d8d6727fe07ce138801081db21bc41588090f621ebc3da8e35075e08340e187b31c661e9432a840107fe0db40f98b211052189c2bd85851c5637bc1a2816f02e2312431783cf07da07ec05a810914fa39b407643458ca210041fd8345033939b63da87af0ca20fec1ed82f101d232f40fd8053189205bc0cf40ed8f5e1ed43d98e33105216146f7857b1c56189c40481f316420db4437882b0f6238d41d7820d03861e94736816f02e2312431783cf07da07ec17880ed197a014c72248298f5e1ed43d98e3306da23cc405c7a50e6107de463882b0f621ebc3da8e350bce08340e187b31c661e9432a840107fe1c14317816d1892182c31d81f7016a03ac0848a7c868b518c79941f386da08342c481210315070e3d887af0f6a38d43d98e33010607cc590820f0b120dcc1a28d9103863ad4325840107ea077c3d787b5135e00443d887b5013a027ca3241c38f6a1ebc0f98b21264631240a78e2b028a1ec41a28d91105226bc328864b0c86) (ReplayFast.packedGroup 6 0x1a5c5398fd900be0ffc7ae906303ee0ad416c93930cda129c7fe41f78cb61ed43d8869720c6115c5398fd900be23742bd81f727261a8474a808f16f107de3da86a70d4607dc5df457b8cb61ed43d886970caa192c24d8a7308020ffc3fa857b021a3ee45d2c24f043d23763da826b109a230c44c846111ba1a843538cca91bb1ebc07588dd19992e466c8864b07ea100403a81e10cb61ed43d886970caa115c24d8a731fb2190c1cd85cf1b5236d46258b9103a2032c5d24b918cb61ed43d886970caa115c325849b1b562e4461a4db59b561ed46fe8db31be61a8461b4da988ae192c32185cf07ea10040f087b50f5e41bc7ae83930b6a36ec6e68b9d1ba633bc350808f1d31364603a865b0f6a1ec434b8a731fb21ebc33386d301962e94673c7bf1f712e9622b864b07ea10040f087f50caa126c3d886430736173c5d2906f19ce36443a187491b6936465db8da714d5339e67387491a012e9622b864b0c86173c1fa840103c2195424d906f174a3d741c985b51ad32e746d38a5a974b115c32586430b9e1ec468b84591749345e67787451a2d359e32d87b50f6232fc34b8ed0997f196c3da87b1197e01d40508d378d2a3b4268dd3a504d532fe22b8c258caa192c3da87b10cb60ffc53983f5184907460e88cbd8d4e1a9407541d18f6a0d143508d3716f21d240e84c4b9ec216d483b45818b020aec61bcf61072641da612c2b1092e1a52534ca3514d202fc4fd4a738f5e196c3d88a7316fb0e643b04a7380f601fc03b8a730f6a1ebc32a86430cca135436982710cb61ec434b8ed10c96126c2e7901d0c960fd420081e11d2a3d7483785b516fa342c5de808f1be52df62548ffc94e701fc32586430b9e100403d943b07ea01dc0f083ff0caa04243d784d916fa3d3c8188ec3204629cc13a82dd0e5e19ac3c7902a94e71ed43d78c2514e63ea415f8a3d146e1a8451f4a738f5e19b43358fed205612b43c78a72984b1ed43d78c25017602f45fd86a117f92df603f864b0c86173c200807b287601dc1ff865502122df461b84ab09523d8483b90030b6a19b416e8a3b9892280c05f8a3a989302ec05e8bf8986f1ebc1ff8ed51d5a3b8425385b51d7a19b433482dd1dba1e3c07586a51ac92df603f864300f6195426c864b0b9e1004a1d83f500ee07841ff81090f621ebc5be8f611d323b5483b85b51c222ef47098a7118661d1404380b91b76342c1378d5296fb01fc32586430b9e100403d943b07ea01dc0f083ff0caa04245be8ee11eda30d4138827317ae309452b81a713c930d632d87b50f621a5c8374c2597ae02e45b881a91aa52f5e3da87af186e30d43518bf496fb01dc03f8b7d174b16d473987b10caa192c24b847d1b562e463a18df696fb1ed43d887af1c1e384470986a30e8a354c13a8dba9647196c32a86431362199426a4b219a7e377c3518dda94ff309c52f4a7d822a079c01387e9818e00349a787e893631ed43d783ff0da61b3433382d6935f0834091836f031d243602082ed010e207a47fc301021123d630a87a288a3186c2b44267a662099a227c44f0c9e1142460c3c30f1121be27c85eb0cb11b763d686dc90c31404084482f8dea17cc3c341e3842a078a415c3af0ee5202e0b88379101520a633886d6904f19b433282dc83f3083430281a902ba07e42db88c1105d074e10683ab010e074a411c7a9289920860068fe70375203e20485350a3511c603c8470901716440ce480981fa095402c47f9a0a60aec7da47f58caa192c1ff83f50562126c0e747f3907208ba3f7c2cf050503b631780ec8fab01dc008437186e209223d2c669268d1dc603c80ac8b0b048c2f0947083bf077c82b42f3919e1fd2103c2f509de03ca0efd4630802192c1fa81df0f5e1ec4a3189b10802195432883ff07f6081c0d08455164637c472e946114fe05bc9a0810a840f1ec43d787b31c6e0bcc2c4837300662f6410689b10f4a1cc447d88cf101e06342c280110f621ebc3f98075040e312a2c2c7b10f5e2f64a31877085e700cc3d887af17b20834a3187b31c6e03ac3d284010caa19441fd8b23033a0bcc225804f00a605bc53f8cbf01060bd4277837101ee1f543fa8561119e38b447d901285e7518c3d787b10fde2f643d98e3701d61e946f884eb0b0a3c0400e86f70a3e1fe465f82f306e21cc447a88f711be1b7a3fccf010f5e1ec459189b1009a004453f805f1eb21dc408880790fe601d4097901718963b2c3fc81a9017623fc44884608fab1ec43d786510c9614e43ea8e228fdf0c64a2a47d59e0214a481a47d38bce1f4ca3c47cf8ac205da3e6c6610cfe19cc24d472f8e5e2f545d281b716851cbe3978c250352374a3b8ce8f1eb20714780416f82de0db6202801082df0ffc1fa816f00f638041b64765836e3db2076c7b10f5e03b2317c7b10f5e192c32185cf0ce61d82234c7d5105d0db60b7807d0c961ed43d8865528ae01f432a864b093636ac9b4901c82df192c1fa840103c21ed43d8865507fe0424317816f00fe073c232846906da1a5c1ff82db0caa100408487af1fba3a547689063057a28fc5be80871999073e3da87b11b561a740e7416f8caa0ffc20081090c960fd40f087af01021d9424d8dab28c61dc474a816f13d91dc67ae8e95038a3c123b2c7b50f6219dc34b4705a75e1b7a317c6550c9618bc03f9359092e))) (q (q (ReplayFast.packedGroup 6 0x19826e5c6550f5e03b43da867d0d9a190c36782d309aa372620386608fdb230c3f64dc18a9610b26dfc5b3265136f69ac90568f7b1ef40064883910623ae46c88ea920b23644824da9997a414a6b4cd6920e5237646e8dbd20ed345e7fb8d1720b1359e6d48d67200536f632586430b9a34da6dbc2b900d64d126dac42d1b574ce44234da9895612b47f64da7861a088a5bec7b10f5e2df26c8c25b044135a680185452075359e254902294a751cc5298f529acb192c32185ce81d71ed43d880eb1c5e1d146e64d61a6e23e1a6abc7b50f5e3d6481a85b31abe38a43518e249aa31ed43d78b209a6f1ec43d78e0b1c1a1d0c7034d3180624e1499247658f621ebc3b281df1b961d0c6e446ad8d5a10b246ac8e911a932fe3da87af20e640ac82184a70b5e32fa673cce7288e40c268bc545206933c69af846099cf3f2c83f90491eda40c401885b126f933363c7874c9997018c7e74cc980e216d42304cbfa66e354a3b2c7b10f5e1d946e347c5801a1f1441b47f580621fd2356c8810f1e23a446a86ac97f72fec664900697f732fc5fd48dd8f6a1ebc46e8d5099933fc42a48f20997f15142a58f2a98970d540be4c3780e64e4a61ac547184b00bc5bb4bfba086151c79b4be3910a10b25ebc74d2756144a5dfc115005e2e462a58b76921332f43da87af1b7a1a8c6e0484f909e1d34435890896f30cfc18b4b77885a21fe006887f12021ee2591c901284d03b6076865d002129ce03987b10f5e35646ab8a318e8a1d0c9cd49b18f1e1ab246ece0d0d463822469c90111a51fd69c682308ecb389c3a28e2883bf1d243a381de8b03074470987451c2107de65e87af1c2a1d1470941d18f621ebc6dd8dc10e8636fa0e7c07326a903b632d87b50f621ebc20086550c96190c1ff83f514e63f640fb80b513620b6c0e8875f040a03b403c846b08ce04240f086950562073c5bc87b50f62196c3d781d10ebe03b423386951362418a076c0ed202d0d163d781df1aca1d1c69d41d187fe07dc05a8a7313620b6c7ec865b0f6a1ec420086550c96190c1fa839b0eca1a5c46e8079021207840e884db08ca11ac33681cf20c6160415e8a3103ee29cc7ec89b10c86195405a87650cb61ed43d8869711ba074426d866d00f20ffc16d846508d60fd41cd84010212192c0f081cf0b023ee40149063057a128402f8317067e2ddc9b641d18c960fd4200807903c202d41ff865502120e6c16d87b50f622e442339063057a07441a28b23146e2dc469887f5010e3a7a5c8c64b07ea10040f080b507fe1954084943b05b61ed40e7906316f30af45918a3d146e369c5b84a3d8d4228f405d8bfa9647332c3508cc691bb196c3da87b10eca1a5c076901c8ecb07dc05a8a730cb61ed43d883ff07ea1d945c8807908ca2c8a3b2cbbf07ea29cc1cd840103ee02d4a1d83ff13620b6c7ec87b10c96237403c81e117c60d145bc81d117ae355c6a987651a612de63d89077186e2de20e8c3450f6a07443508d6097c729cc4d881f71fb20af482948dd87ea29cc1cd83ff03ee02d44d882db01da3f648118081013a23725dfca730cb61ed43d8864b0c860ffc1fa85cf08ce01e4591c695056126c60fb80b514e63f6432d87b50f621ebc20086550c960ffc1fa8667164626c4364807908ca11ac08481e10d2a1d7c158839b039e16047dc82b9177e28c65b58da714612efe0fb8a731fb2199c05a8b2300f21ed43d8865b1362119434a86c908d61ebc3af83ff07ea0ac41cd84010caa042432581e1039e16047dc80290572128402f8317067e08c45bbc83711861fb406280c716ee06dc3a48f6c96ef369c5bb4581880202d4a1d8581057233245f18cc1036e3d722c0c7b11f9616047a047f584c21d146ab40ed83ee02d45398457164603b47ec805f0cb61ed43d887af0fea1efc3b0875f071216845df84611132230c426826b04da0a1415e935a977f12ac2548fbf0cda400a3fac3ff016a0b6c22b864b0c860fd41cd85cf0fea2efc6988dbb057a312a5dfc4570c96190c2e78401016a50ec2558c4b183a02fc69a47f588ae192c32185cf080202d4a1d87b10f5e30dc15e84ab17ae35646ab8d530ecb1d143b241f78cb61ed43d881f701da1fd403e8bbf0fea01f403a8c248feb07dc076865b0f6a1ec476184651a6d16061c98d170e8633c2076c4a114e63f6432d87b50f6219543218457172201d40668c3509a619b43fa8a731fb2115c02f865b0f6a1ec41ff83f5050a0ac434a847908ba2264461884d04d609a41c480ed0b0130d65398fd90cb61ed43d88667186a1fd634b8ce708ae192c1fa840103c21fd432a849b0c860e6c2e78ccd197e35a47ae85b520dd333622b864b0c86173c3d88f5d20de16d468b4cbf9eba0e4c8374c3594e63f6422b805f0cb61ed43d883ff07ea0a1415682b10d2a11e422e889911862134135838901da4d647b2839320b92e4632a8643164613620fbc1f717223b2a5dfc69720392e4603e901691bb3d3c81883930c96190c2e787b111ba1e3c815866b1f520aec5bccd350e8634e246ec7af01d60d143528dc09063240418b88310af70cfc11841f794e63f6402f865b0f6a1ec43d786550c96115c65f86971ace01d424d8d9117221efc3b0875f071216840fb8dab26ba2264461884d04da418c35386a31be907de32583f50802078432d87b50f62) (ReplayFast.packedGroup 6 0x3c8619f83129d5b00947564f11822a1f22716c10f1c593c163b38f0191ea1d82773c7690ebe0edc3c54ee1909209aa76ec3890ed13b66087919a9dab14cc28d4e0b821e382a768c5a10a861472761c25900a93af62de85c30cb1372e6e585129d6b008400a82789d5b007c8a447bb894e1eec9964ea388c23a7e9ef85109c2f212470b4df58b6237d274dc7ed10993a66457850e9d2b0d0c01682309d1f1f2c1344e7381b613dc269482d905a0fb2736c4a12695399e15c802904613976018842a9c8b064402d4b7987122de271bc019272938d615c82689c67090c10f4e2f849e0872716c181002a00840b38e2b900209e2714c0150f91389e1cb83149c4b19e43b3877b0805388e2ce813e866f0cdc1114e218bf60f0c0f14e17871209aa70ac8f31c2736943b94e118cce0b2c707c24b0479382e00a93949c1300bc2154e07802e426a700c5450a92478a6fec543094210fa6fbc5b1087610f425085431beb11849ef8ce69be316c46738dcba7be4d726e0c021272936a616a823c9ad31de43b34d6786aa0c5a6afc2850445355e33c840527a934de466892296472c8c3dc4cbf805632fa673c5b1265132fe254842c97f71b7451ec8e1118d26be1e89412921f0834a0c490d89da2432480c6a7147907e62ed81f88fa708343e948f783e64c9a474c3a727f1238e3d4945c91b308349da48d1805e37022c2c5830b09233ea149420919707cc7ec48c98b0626ba415c7a91055230e3d59466914f1eb4a40487986fa4fc2398c7ab0e611e463d387908f271e9c3c9472d8f561cb23b7c7a90edd03de10880f681e7084407946db8f5a1b6a36fc7ad0dbd063e107818e8317083c0c5418d841e06323bac7a90ee91db63d4876c8ee71ea43b9485d90f22172446c8cf114d21ae467888c905b233c41647c990d61f2240ec86b1039201643588049037230c40d48039186200a452c8e31149227e471889e90b3238c42c485591c6215245ec8f7117922de47b88b6911323dc444486791ee219a45fc90f117d2276487889c9033236440c47fb91b21fea3f1c8e90fc51f6e48087da8c77234431d48c7919618ea462c8c90c7521d6463863a90e7231431d43ed90ea0fb23dbc87307d900363db800c8f931f2400647b98f72003207ac21101e907ee10581fa91eb1ebc47a482f8f6220ba5bec7b3281123063d888c091ff086447f486184322182238c40708e1208e1d48822840f08441034a7d8f5a51a2529c0ed28bd26b610a943e934713e4a11410d84320432083c219020d042e10c810a8213086408441dd842a07720edc21503b5078610a81e088e7101c23942038426080a375c7b50dd51ba63da86e88dcf1ed437345198812146228bc4090a2d26863d6931e887b101421e4439880a10e221dc4050875146e204851a8a3b102428e446f880e11ba23bc40708ed068610b81a0833b085c0ce4475880e11d23c5c7b10f151cfe3d9873e8f471ebc3d1473d8f661cf239dc7b30e751ce63d987388e6f1ecc39b4205842608123d0c7af0f411e7e3d7879e8f3b1ebc3ce47898f621e223c3c7b10f0d1e163d88784880301dc200480b842e202a484c3bf282d21c612383ed10e220fe47b883e90ef0fb431d941d10ed21b643683ec91bb0fb443c887680171994267843e801301d407c80ae800f15142d7800b000e002444cc4610fe74f7c289400b8a8a16bc3f9800b27011fce2a285af2695137615f82bd2565135e26e864109ad1fbe4ba89a30d4626823e0c06914f907de01887f283e73fdc0f981f7290e3ed213ac07b0fdd07de0fb905d0d022df20fbc2750d0607dc2048dd68f7f00ac9a547658e9a4f7444c427583e607dc3218fb508121d04328864b04ea0c5c1aa85710b9e1472200c677053a0a0213ac40901da194432586430b9e14742b88355048209d400842798f8200320fbc1f70d061d94200827883ef03b40fb82791b9210022c0c2cf0481100632886430ad2372c07684010caa134c2c08bfb06aa09040be82cf2875160632586430e8217243d78d37094e40ac529878f1c5109e60f98fb483ef372c82941d183a2077c0fb41f38c8603b40f986510f661ebc390872306b215ac20486610cee41320fbc7b10f5e16020f9c7bf03e6102407686510c96190c33086830b9e14742a1857104f20c5c19f817320ba372c33b8ffd0d0607dc15a947b0fe907de32587bf0c86173c32a8dcb09a626ac83188dd0f1e0d1448481df03ed26ae03d80e284f303b40f984090cc209e400848dd8c961efc32185cf0caa134c7b48edd2056359c15f85b51aa51d966e5867720c507ce0f986771ffa192c32181f30d061a042e486510ad2372c1128ce70eca07cc3418dcb044a1a046738a530caa190c269864b0b9219dc328856904ee40e446e8da91abd07ce6e586550ca207cc22582250f7e192c32184070b921ebc4d59003200e402c3c78a53135926ae3258643080e172432a84d30ca215a46738a531322267c21189aa83e73fdc5be8d571b9608941ff8cbf05ba07cc68bc07b050107ce1128d5716fa07cc65f47659a2e1d9265fc6430c96173432885691b961ebc200865507ea0a0c03d807f00ee136ca1d8ce703c232fc3b28d690a8a1e3c3978f529aaf1ed43d88f4904de190c3258b7d0b9a417468b86510c8615a46e58d5720a537be2d985109bb716cc2894dd781da)) (q (ReplayFast.packedGroup 6 0x85c3d85369849e01529b3c215042e4f8a9adc3990b994d6616780da9f5b19a47d6535580d61f229a7c215042e04f2558c2190426085c58b89cb01762ac29a5c6970d320ef42fb8786a68f13d435e82fd0dd54d16336843aa66f196c99ac69b0d2e13ec375532785a2199c12053238c3a0802402c16b085a201444353218b164c7e30c8658a0ff198c3cb8720a0ef1d6c18b50738b8e11d2837c617040541961978310a0c71f14117505d80fa19fc23a50598b1e1cf282bc3b907660c527f8c62d0c6a18dc3a283cb1fe1414e1c2873ea09b05b40ce42ef85de1b7281cc61b20714126070903b8c3a05cc10150398e3a1e7a80bc59d070e06827fbcff70112023c5114ff796b6022c4f04fd9861204327e5c59d03393eb62b3843e9f53167439f4f87877a198433c87889e83171c28d4f198bd617c428d4ecb8cf601e424684729d7b009c9c487fd018e37f40b540eb81d63f2a712c0eb1c493a6e0758ebc90df03ac437487981d621e2747c0eb285519660758658880703ac2014df7852609fa6f6c0eb04fe08f4120829306ee100a6efc02b085137762d084a108ed375e40a8c449a7706a45d14d399a7234ec3a18d349bab130c23b4dd38c1e0f5ca1a4dcb8c1e0f5c43b4dbd9672053454a4a89965a053c5444d6192321e4a5f7c0711ac12f965938bef035e2f926b2c0bb017232f2412c7d1104935862a48df49a8f238447c4c37872609b2529c5b5270523de1d18876919712ac6a3484f8a960d0c0fb40eb81d6413240acdd1034e2f4a3f7c5610a391ed62da8393186d1ec61aa81748f5f01dc0574655a8362312328c78f17ad190e034802710290ffe74d80c687eb306c6028155154d0d9e03f8280868b01fc14141f38082207a0e8c4a900564e44a24416f80e237da076c297043d03ae1a2901701d635847ec40eb82de19c40e880ed094203ac15a87b50f6251140f9869683bf01cc9cc8daa82df03ac0e880ed0caa0d1432184d901b20db2076c16f088203b421d41d183be0d9c529834528f603ac15a87b50f62232c0e886970d2a07ce142847919790746465807303be03ac0f98367056a0fd433983ff050a09a4426905d26a611842d0839b03a10ffe465807303be0d9c07582b50f6a1ec434e847908ba226c3e5826d071219cc1a2905d1aca07421b3c3450caa190c26984d50ce251f20efc1f301d60ad43da87b107fe0b643388a53288a1a5c2508479050a32f4465416f9ac2077c42780eb080a0ffc1b3905305b602d46eb86510ce605bca4390588ca30db40ef43678ce20d9c3f78f8683bf077c1a284a114a651ea0efcd611fb20d1480b807301d60ad43da87b103be1a5c34a828508f223da0efc6510caa112c6b08fd9068a405c07582b50f621ebc32186710ce6134c82e8ddf03be37726b0c6771ac135c6039939a9ac712843fa4cbd80e623da529c0ed0f6a1ebc81c4a318ce2198247bce8f08b9213e07580ed0f6a1ebc1ff82d905ae19c426786cc8fdf1ed43d88d7086cf0d143da87b106cd1ece0f380c68f4b213c13643458cea101c6eb40eb81d619d41a2464b857e00a411640eb8fde101407680eb0c5f19dc33045c98cee0a7403b827e868b1fbc2028dd681d703ac3f7840501da23da075c0eb2091077e0398a3081d70d143a087b50f620fd41cd862f01d6077c3a18dd50d4634e2075c7b101d61a8c6b18d34868b1d041fa839b06890fee6d28874868b0c5c1fd80ed0fde08f4202903b0caa190c18a85c90c5e0d1465e81d1268213622e4c7b50f621954325849727fe1a721fdc7a51fb21d04325864307f60d742e482bb0b9e0d122e4c7ef1fb21d0432586430b9215842e7851c8b933ea43a087af0c96190c2e48fad0b5e374c1c98f408f4b3f6481d87410fde03b43d987af0c96190c3d28a530e420d5c2e48543068a32f415d932103a23ea478c85af085e045c6e5840d1bd9358e3518d6282df415c82e8ecb0f1e01d40b74dab80e611726b1c7451ac5350e48c93b686cf0d9c34a4a739b5609a23fcc24f04791fbe7fb8dbd0caa40ec32184d32092405c07687b50f5e129c3f787f911ef4fbc82e47f98ca21954225903b0c8636f426990491a86232ca3081f3094e29cc3fc88f7057a093c765936328b1412681d9052a08719d403c848f08e523de076823d11ed36f633a81f30f6a1ec41ff83f50d2e1a542478dbd0559354645289209a871ed43d78d51197a350c3508d44a07703b43da87af0ce21b3a81cc6710d9940d61bd873c87c7084446388c50fa2521407a83e3031d40c60848107060a016a815c1dd03c20eec09f50278bea0ed40f050238bd2173a80ec2df05b60be411f501380a60e0c0d044378b26162c21b500b90fe10a2803c31506260e2419f9334a0071154320856c9ffb129c22e4ee19dc22202797c61f09a53cb67978f2d08053fc63b98fed9b4a507a7f3d39704d5382e0108e0a9c670a147194d5f9abe09aa7eec2ff05613f3e13c881903793f2e1dc82f708053f16332843a9d133a2474384029ea73d4c7a884029f7f4e5c1344fb989f61bb27dac3271c4d20d647588349f3f0cbc1104f8da8361cc271bc1111c6d3db622190a29ed30c841ae4f658612140c3764f61822638a27aec4f5087538a60118e289eb30f547a7d4110f253d261be825a9e6f0cbc1894f338882150c21e4e8f9d1e226a795c017214d) (q (ReplayFast.packedGroup 6 0x364c6e78d79105a3734277873d2a0e1c0438b8dc5276e371c2bb8d36905b195c1fe86ec830b19341f987410f12084c10a872f2a4654845ce8dd10bce0ebc60e860f07ae085c57d821914b61e9c32282090cae0ff434f86e91b9a1a8c17a84ef0d4234e46dd882d10e2134c26c80b51b5e231c43988770fa251d407a818503f536be2be85871b8e10bc6d7482d842e2bec10c8a5b0426307410483fd05b20b6c05a882d1b2608cc643803f06de419e07a87d10f6d21c632683f30e821e24a9195210cae0ff434f86e91b9a1a8410c8a5b05ea1a8c3c78213183a08545ce8dd1075e183c1eb821715f61e9c104906705ba08944388c870466364c0a6836510da21941a5487185ea00fc1b78870a0cf36ec34f94af0432296c32b83fd0dd2373417a8215173a0ebc10b8afb0426307410480b5298e0b3c4168d931ff6419c7db87f5029e0d64798482d829a0d9441681faaa47084c10a87490e8a375aa90c213042a1d0c69dcd3b184552be322865700f601fc26c431186ae0c4c1ab86790f2e0c44333872327820e04a57875f0c22198420384090b96090432682cb080552be333879706ae1c8c378866706ae1e5c39193fd27810c461cb94af077a0c42a8fc37506b9547608881192345546e36382dd0cd61e8a6b4c5eb1ad154662f7942ca94b52948bb55178a5246a2a8ac39506295176279945c9c6b01ac71a4b31841a084410589d5009e2cc2a89c6110ad55446106820b1f9d543e106821100ca0242a86c37f026e165c0d0550b859e08f2a84c11502c550fe02d810aa8271a0ca0940a9815250faa83c3810de61cfaa82c67d05a60a0aa81c06f0f91540601887c89beb01c46fa47e789560afc3f344f3887a13cc21f54ff800a00040f38160a80f0f0417b82ac87ff0ffc1364ddb9bb616cca0354fd88ea13c423b54fb8ce61ddc3b354f98d6a13d437554f7803e12ac67854f591361182a79c32f0df953c61628402a9df18fc3208455087153b633f8ee6a727088c9c9822094a701c42538a5326594c862788f190a3a4c8428d54eb8a521442a74c67b08ed539e32b864d092a530aa72c2d901b5538e22094b6a9c3152432854df843208540568e82a9bb537403080691ce1537673180631d55536e10c821527523de2a6cc54302ed535e2a285471e69535610c821301b94e669cc8f56a9a3194c32b82170896015a9ccd39929a1534e10c821700a953460318e8ca98f086410984c301b951862208056a733531ca309399043208549d48f8aa8c3531c02f946100de019473894cf29a20aa40378f5aa9a3086410a83f307fa533c157848f01595186a3094c6a99f086410a80aaa8c3017c7a180631cfe3f6e10c8f7528c23f6aa66d4cd00e601b475b54cd9fa201ac76054c38432085405654c1a9865302a65c0631e991f3e10982170f9d531ea628219042a531c0338071299339c49d48f3ca98f531410c82151e9a018c74293a91ef95316a628fd100de3d32a62c07100e63d0aa61c07300ca3a12a60ce7f00ce3f42a5fc5291d8952f6a42891a9dd70fcc1fc83fd1dd54e6610c848f273152ee32986450cd619b42b854b981723ac2a5bc219042e090c01f805d1c8552d61fc83f307fa39e2a59c219042e31e4576803f149952c63ac87a0a95f0e5c3b054ad86f208fa069c4f701a552ae1be8375047d52a61968220a823196c12b8403052a504414054a780aa016c28088fea94b44840f39188a9473e9c1a18f24a9430c4ca4fc3b1062d527601584a916ed526e1ba8220a9330bd427786dca92f101420386b909ea134aa4ac3730b1206342b9c7d701e915be2b9863f0add524e32b86530895524605c83d303f5523e27485dd1189523620286410c7e112aa19c3772865522e1b9872ca90f07fc102855d0c2e14726f7c1191bdd5206120823f06260be41be832b080551f62c9858b087951ee33685d10b9e184c2ac843ea8f318f432484d8854b0a9c1508402853f0a7c1528402a8ef186c38e87a2905f0ef4417547380fa130c2395039887e1b44369867920713d76a108f5d0dd55016a028f5d0dd951be3369345087e163422a546b85fa4d1ca1093449b53199c6d454698cd61982a33c67b099211caa32c5470a1d518e180821ea8c3123c15480aea8bf4d1421f858d0ad9517622a843ca8b3188c10254578bda1e22a14c29704fe50a414040d385f6034c0845455852e0a6424f54538c2a1d6c3cf46cd8d9a1b5ca28c2fd0dd94e6e308939aa8830a6434d5429852e03b4a14944104453a8e2d78ea2a89b0fec3b9544187625102a23c67d04fd5116341827f28830be4201543f8bf2078aa1dc5f503c550d612b821ea857095c1105429852e03b41be8222a84f147428d858b0ae1508e30e8204a84313fc375541d849e505aa0cc66705aa0902a0bc21f0772088299ac677052a0fc411183bd2669504e03f8472a8230ec4111449d89e2136224cc49d0c921262a04c7230e524ff62c7873ea7f3187c3d053f184a608ea9f1c66d048122662d78898a7bb15146fa53b58b8e14729d7c283076609fa9d5c67d0cce1b5a9d2c71d11e94e6e2c6886e91d712ac23048d791d6235a9ccc29d0f5d4e4e1bb9370a70b0a0c9b8827e82e705cc991538389561f9e23087e7018d4df631086230dad0d9e3418366a6e30bfc1d984029e2b3c5472593698432085c9b447b18426) (ReplayFast.packedGroup 6 0x17842c1944c8c4f0bc44c38213183a061410a865707fa1eb43d387a91c82373439788150e9e1ba41ecc6b30cc10d26178862d0c520d2410b8afb042a2e7410c8a5b042630740c2865307f208241f6941f290636943138c87007e23246e283d90e7d189e178862d0c520d2410c8a5b030a20b431384ef1b9918b61098c1d042a0f5c1e7872f2a5e364a314c21505e22e741098c1d07e619341d383af1af254d440a4627842e2bec10a8b9d04263074329820907da507ca418da520a60f646e285e10b06048c43b81eb03150f6637788150bce1dca1a4c21914b60bd44168dcc85e3061410c8213041208546d78349034e0e8450182f10c4e18d431685830afa162461d8c3d18860dc41e2872f07b218a45e888dc8c53194c109836f06d62f8460186f320a50f6632983f90426249448b87910e021cec3778c44878b194c1fc870f0e790dc61098215078a0f2c607952f0e5d0bc61098349034e086450183a11b5e0614104821507b22f8401f82f106de18a439786b918821eb42778923078a303ca978c4306e203dc7c687f086e30dbc178803f038a063c406884106e1248e1b782f1007e0fb45c682f31b8d1ae610c82131406082432b83fd0dd21ae4a5e8c3301c22fe42728c49078e38e483346299b5e0dbc10c8213034e280c178803f0742082432b83fd0f4e0f2c5c688dd07da071449282f301ee18a4277879318821a7c37443d984260d240d38219140636bc0c28209042a0fcc3268c2b17920f641b2837306d6303c6218c03105a3104277952f0e5e54cc3808717187a18243c88923119a36eca9ac6f10f1554ce32983f90e7954be32983f90e221cf25e4c349034e084c4b38185042a2f241e383c507962fe4607872f046621c4a9486c12a5e54c632287670f3d54be3cb906caa5319141fe952890e319141f9864d0f121d3c43887a32a5b1c6c33055298f420b643408766a97b195c1fe86bb0dd12f261a481a70432084c5018bc917a30bd45e84bc98692069c615821307420614329820911ba245c5e48c03297a310c82986f11b7631163b98c44a97b0d240d3820918560e841fa4bc984120d240d38c2b0742246ca428daf02422f240c74e3b831e371e0e280f69857084c3d68bd1905a31025e4c3490426069c6d782191406010461580330ca6195c22a454d8106127a1a4cdaf0432084c104821507e6193410b8b3b13d60f241a48bd30f16153437886ef1706050c5e3839d06d6049471d882d179e0bd4a054b8d807e0bc4a5e818e8a9b19341f9821506922f4c3c4878b04262cec1e4821913d625646d7865707fa2f441b985890dda2f3c17a84ef0a9a1d3c5c6839f073a2d8c5c1866117922d4c01f873111f20cbc3e882b3010603da5e4c3f907e60ff410d82af0566096403b823505052e3610a821913d60bd42c4837311fb1eac10483f4917b0514112835c90e31b1c330454d842a08644f583fd0cae0d245e98daf17a20dcc2c486ed179e0bd43d5864d07e61e241098b3b079208243b486811fae0e2c1fac8dd11fa1cc21a4c213042a2cec1e48daf07460d245e8876b06e616241fa87630f52085410c89eb0c8a082432b83fd0dda2f3c17a84ef11ba23f439693b10e021a7c3d143f5830a41b21a4c76b030a0d241c8c76320d90d263b5864506921e8c3cf86790ecd0d261d187a90426085459d83c9043227ac6d781850412195c1fe82170e021c443878b8d02f205341b28f390f2e1ba45e782f510da21941a441858c8a084c10a82170e8206143cf87a10cc60e44388870f02f20fd42a683931b5e22f40d3895917922e340ae8870917b084c10b817912ce303c61e815510e34f4478d454d8426085c32683f30e821e2410c8209042a195c1fe8c1d14b637445ce8afb1b8e364c3d485e7075e15f43058365079e1bb46e682f509de21da1fac7410c8a1e7c38087a10c9a0fcc3c482130412085c2d385b30b5a21c4a928d3b0f5254b40d4952907ea306c2be88c5117a1532a96c213042e05e410a8b2f170a54ae0a68f3090e3084c10a952a8723061432683f30e821e241098215072221c4a95c1b7035e1d1c5a048718e8219143cf87010f42086410a8ba110e254a40d489df09de13945cf86b9172d21c6a92858906e619341f987410f1234ec3d485ad0b4e08244384c218432084c4fb82f5183d2e861098215184206a45d04d3b8426085469d55298432084c4fb84ef09ca307c35c8c16aa4b084c10a8217151606a455343918e8219140c2879f0e0219341f987890432084c104865707fa085c37695290722307452d8dd115f6373c6e687a9075e0dcc2c482f52a4a1fdc40888dd03da07a4a93c207038a062a1c8c219042608241c683911b5e069c6218c451406549c62055298432082410a8217173a2f4c5e889eb152e2f3c1c683912a4f1ea41b9858905ea2374a92c8fd0e5952be5e881a7188536ee0d385e7188936be1098215042e2acc0d38a969a6f1eac1b9858910e3195439641858c9a0fcc3a087890432084c10a865707fa1cbca91952114b6061443882f51a7121c610a8b9d0c9a0fcc3a087891ba2179c1d78213183a183c1eb87a70412195c1fe887111ba24949db87011a6e34e63768dcc9a6f082410b8afb0432296c32983f909de21dc2c4873d1b9d21c61098c1d0c1e0f5c10b8afb0432296c3d3865307f208241b2837306d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed2314c6450f421e7c3868a308b4b3d5c2d28dce8c4f3d5c10982151bad180614c83fd050209f403d82dc8b570a6413e45a584260854a5743db8cce1e8a1e9c219042630cc53880b91aa50f163318a308753157c28e4391899253a21c5c6870cc10d2617a84ef17f50bc63c7870a840f19d40f7c079091e11d20f4c6570c9a101c24a41cd904a03da0e5c36f1719071e3f9845e836b12a40c2c2b9197900f625582bd197900d67ad8213042a0fcc3268185038e00d40db81af036a073434f81cb0e5e00f41e587890f262d0448e85d90746384a0e5c1cd0d3e06d410a81c7006a06dc10c8213035e27544168b3d09de1eb44a5820907e619340f481ef2932239446685d91682072c3c441ef842a086410989d50d8e1b1459480e1166a02f476441cd842608540e38035036e06bc10b8a810c8a07340f787a30e321c6c0bc8b39165a055479841ef839a196c0c2876920d907360c283f30c9a07343c58391042a071c01a81b7042606bc32683f30f162d041d185d9036a08644ea882d167a13bc3d68185041251340f4c2150426085c540857d0b122ce41e28b3e839b06d410a81c7006a06dc10c8213035e27544168b3d09de0bd43d682171502061410481cd168217641d18773122a23342c1857d0b122cdc59c8b3f0de60f14595872f06d63fc20e6c1b5042a071c01a81b70432084c0d789d5105a2cf427782f50f5a252c10b8a8104120fcc3268789039a1bc437a8b3f166e19849fa83730b1217543a788cd0e5e0f2c1f6838b1fad073632683f30f1206d410a81c7006a06dc10c8213035e27544168b3d05ea1eb410b8a81030a082432b83fd16560e741b581cd0e5e1da41e5867f0d020fb446e82f3124a1e4c3518b2905b602d4103808309360ac4599808b17c9073610a82130c9a0fcc3c4894b03971d3c33041b5838e00d40db8215042606bc4a586450bfe180c2d585a90c022ce43978b3503d208540e38035035e06dc1098601166a180c397894b0c9a1b140da83a3073a2d047c38b2a836b00d40e381b7035e084c10a86030e5e180459a86cb16520f1c34f8217150217fc59c83c5167e0dcc10c89d5105a2cf427782f504124ec201ac2190426195c1fe803513ee07340e39525036a2e842c482090426085401a8b2f0bb6072c0f7872f0c06233447d83730e6107be0e39525036a2e841098215006a2cbc2ed8645041207bc17887a30e0234da178c65707fa1bb410980350d3e072c0e39525036a2e842c48215165e176c10481ef119a239460f8c210db907c640887f71c7507be0e38213006a25742ff85ab0b52180460d8c1703de1afc362866083df084c4ae864503d31e8c3d0871903d207b633f866083d3191432b84d30abe403a0dac1cb042600d40e3821503d207b40da85ff0c06306c1e2872e8397084c01a865707fa1eb40e541ed842600d410a8b2f038e549432983f90b0615f460c8c1b078a1cbc4168c2103da1cf439f95070e2e1bbc5ff8c051a760ea4090836b07a223620f6c213043227dc10a8b2f0cae19340418089093e30520f4c213043227dc32b83fd039b13bc0e541b5838e084c10a8035165e176c10488cd122a06d20e5c6ed183d06d60e38213042a00d459785db2a4a06141098215165e0fcc32682171056308c3c586ef0de230640a181231e0500d60e395250432084c104821507e6193410b81a90c0a277c01a872f0f4e20b45cf84ef036a1e243c587690cfe072c5d086ef0de22e645bf81430baa160c09288751df222d42d8852a839708540e381a9105a2e7c3028213006a1cbc3d3821913be13bc32683f3036a1e243b4867f2a4a0dcc2c48209202a1cc42d28654836b00d40c28390807b19e43b44035842a071c0d4865707fa00d43768b9e806b08540e381a92a4a061432983f90426085c01a81b5007a2e84a9783c5170a05e40a68f390f2e1cf201ec69f043208540d489df16d602e427782f50f5a1814a9282090b122fec10a821904260fcc32685d917461e243a7803d0d8a038476441b5838e06a410a803516d608644ef86052a4a19143d187a103961c045d08589039a17645d1874f007a522c38c871b11e22e6c5c2947502ba524201ac035038e18140d495250c8a08541fe81b50f461e8438081cb174216240e685d917461d3c01e948b0e32546c38d88f1173602d45c2947502ba07ea0e6c1c72a4a086410a81a913be13bc30282091a6d072e10a81a92a4a084c10b952f078a2e140bc952a836b06a436086c7007b08544a68660806b086410a81c70352277c4a681b3036a54940c2821307b60f5c0f681e907a60f3c3978b6b170a52f4a978b9f174213bca4a8035007e00f49ca8b47106e21c411982292a523f2436087972a61071e178865707fa071c69c41c99c2a1cc20e3c21705e22bec1a48dcf0b120dcc3138215173a086452d8213183a0fe410483fd05ea13bc0e4818b074e0eac0e381cb1af233bc40f8033007e4fec64341c9842e2bec10c8a5b042630740f681e907a60f3ca4a8d351b2600cc01f9433190d062e0f784ef05ea21dc1f681c9039a0bcca41820703ce062a0f7c2f503e207bc0f583ed05e6520ca9343498c4e0bc410b8afb042a086452d8213183a0614329862906920dbc1b2836b190e364c6bc882d2a5e373439784ef0c1e414c10b8afb042a2e741098c1d04121bcc3788dc5102a) (ReplayFast.packedGroup 6 0x2016017880491b3082c6e942f586c60bd2460c211291d22e603893dc916b199481c489d8232376a438c07f288921960878eb48fa700d471243cf8b0e24320fcc3cf03f10dce1d787d285d30ba41b9482d86ee526a415c0731a35209603c8fda902b044ca7545ab8cee16aa2bec6f10af920361bc904c8fef19fc83947f380f64d623f8c2d127551dd6018822c8edf179c41546278d06189a054c3bf01511d3e2ca95068e5f01eca82471980fa531a383c66d087d1c1630f94968dd319b421e46dd870e3ea2365c5031fb11b1e1c38fca868b1a0c1a246c18b36404a35cc5fb1181195620393d28c6b0cbc83283891abd18b614c82228c5313dc084462780fe11d2302c3c10c0317cc3c445e3880a4fca2ecc4ad057e1fd22e9c39529e117462e9863d0ba116961ac83128afb0ef41c083f58f0e191c39f43c98bda1e1a1d1c2f705ad0e36154821e86e71a9436e437185f208cc16b42f587aa15f40aa8707044e06341a58865100d07c63ad86150f4107be31d87f701e9062e02084ed03e218ea078c5e70ee900d601a905503de0e3417a80f107560e9c1d78cef1af2374437a86931b8a105c6d940f183de084c17a8c1d042a3d5c01a905529f6261c1b8872f07ae03c42d2821715f60dcc2c4821914b61eac104818b19de0bb41fa418b83de0bd41048f570426307410c8a5b071a085c57d80f10b4a1eac1b98215006a4154a7d898706e21cbc1eb858903163734307868f0d22189c6d985e70eea13a41fd42f5871a03c40f785a50f5600d482a94fb1eae08641098209042a195c1fe8daf034e0e841b98a0312ce0dc439783cb05ea18b41d186272a4636ec415890b122e1bac48c88dd0d3e0b9c3c98bf90c1a4d1c61943a39eae07bc104803501e216941c683a11b5e0dcc10c8213034e280c10a905529f6259c1b8872f07960bd431687ab0d1a1a3c6178be5016602241768e9d0f6e0e4c42a828a85eb1eac17a84ef0e090e3607881ef0b4a1eac01a905529f63d5c10c82130412085410b8959173a27ac54b8b3b0b120dcc1b8872f0c1e0e341cf83a3073a2d8c5e98b830d261bd45db8bc71f1a523a1c6c38d042608540f78b3b1eae00d482a94fb12b20dc4397860f173a0f2407885a5042e2a5c1b98589043227ac3d5820911fa0bb417a85d916c618b431386910ede2edc6d284e90bc621d21c6c213042a3d5c01a905529f607bc4ac83710e5e2e7459d83c901e2169410b8a9706e616243d58209071a548c1fa85d9842a08644f58b9d1eae00d417682f516c61a3c31643718c8a17620f7c03520aa53ec7ab8645042608540f781af036e252c1b887490e5e17663d083c50f3d0dc601a905529f6416a0f7c0f1006a3d5c10c82152a4a2e842c4837303de277c1b88601172a1cc447988f91b4a238453e8b9f0d1a34ec2ec876c8c03084c10a8b2f0c0a08644ef952506e616243d5820909d2175c3004371842608540f78b2f0c0a08644ef8f572a4a03c45d083730b121eac10485a706e22e542748601919a23ec39843719eae169c109821503de2cbc302821913be54940788ba10b121eac01a820906e223cc47d8da5119a13bc5cf868d0d2234ec5b2877486e33d5ca9280f117420dcc2c4873083df3d5ca9280f117420dcc2c487ab006a086410982090352176c4fb81ef1a760dc42da85ad0c0230543468c1f09de28f453e460189d2022443a889d09090dc6109821913ee00d482a94fb1eae085439888f911c229f460f868d0d1e02cc60a8be501163a720f7cf572a4a03c45d083730b12238a078c03520aa53ec7ab83f9042608541f983fd042e0dc4300952503de06a42ed895d0c521cbc0788d3b2a420ebc3b6891127ee18d460c81231e1a050c19d8f9a8c6b084c3798bff02420dac18f40f1842608547ab803529f618040f781a912ba18a439786030f4e08644fb85db2a4a082410b86ef0de2050c60c8bff0b06048c1b580f083df3d5c3009525006a53ec10c82130412085410b894d13be2cbc31486050e5e1e9c31a86ef0de2050c5cc8b7f0baa160c1b5812501e33c342da85b31df214ac33a81ef117222d4732881110ea03c40c746358426085459783d70c0a194c1fc8d3b2a42176431a876c8c0300d4a7d8f570ca60fe41098215035e06dc4a586290e5e1d2430183cb0c022d041d1876f0c6b242c48c87910e021cf2300c213042e085454086ef0de2050c59b8b2b024a3c321b8c65307f21cf47ab86010c6a18b43d68daf006a4154a7d82190426082410a8655034e0e84501896706e20bd4314872f0d72548c37786f11876300c091836b28151ae610982151eae00d4a7d81a712ce18a4397837107421c046d782090d72189c6dd87751216245c48c88dd0f220d943048c0f0e2e30f235cc213042a085c37786f1028630ec0918f0c8cab41547ab86010c6a18b43d6803529f6086410a89eb05ea416c10982151eae00d4a7d89590c521cbc59d83c91b5e08241c695230dde1bc45e38b8306d60494a0546358c0200d47ab82152a6619540d389590c69195610989670c6918b61098215179e069c6204601806a261c3008dcd0c6a54ca300c65307f21cf47c28213042a3d5c01a905529f6261c314872f078a261c7ab803507fa41443518d350c5a1984335860105b118b633a86770c5918d632b83fd078a1baa316d05b20a240547eb86a30d42)) (q (ReplayFast.packedGroup 6 0x221c4598512a8230954a0848e58c12239274fc1191d3d1efe03687be9b5f19946d743498f5a0d223f3c06d0fcd23663d388d8a6ff01dc9bf495d8cfe25721b9c7a906e534de3358d369abf10249fa4c3380ee30ca271c6811abd0ba627182e891fb01dc47e418b8422062aaacc217042a04f477646a98f5a1e9c354555785e603caaaac40703e92cb67e58b2caaa710149a05551803643eaaa7c0172161553616894058cce08f20f6c40703d94d961638402974319b49b28da917420c1ca02554b8ce6178a1e0c2ff07820ac29d5c2b5275555263bb875ea85301dca1442758cee09d24a6c07d09862532aa3c40728fd500e261843e9b871ddca014c399b862f140d38c38a6ff1a049bf55458eee1a5a19ac3352855550e25388b8aa6f2dac01785472a6e3a62aa0c3431ccd54fe0f382bf1c7541960179064aa7b0c649b5553b90be063a096c20d041e04b2133c2210446090c1428267045954e61108223049a0a7a640c20b041e058236dc4eb088a320436d4bff8b5e129c5ff4b6b883a10545b5553788223eca832c071115e4192a9ac67b278554ce2a286509f97006c7e555318eee1a52a8dc6772a354d462d89350a1db0194876552f865e088aa95c1e71139042e182810aa1e7186c3ce4ba1899e002ca0c82d521e610ec2c68ba108a954a62d98393057a5492780c7771e0253eaa93c5b3072654963c787a4aa470cbc9d65521802e42daa8dc29d091e1a6237fc7830dfd541e15e8c36aa0b00a403494f78f8a4db2a7ac777272153b6997936ca9d71ddc37e4ebd83ce3af20b3c0210302059aa63c5cb006952f614c821ea95f19342e64dc1802e3702a4ec1e703813a7e2d88e9f16fd48ee15e826c917748ec036913e8a9f22ec2a7400985520022a4dc07308c1525e3e58dd6a92b01b4a7b52c38b624b0aa47d0350df530de0378c36a9170e4c3e354658c361e82a26c069004e079ca268278a7f30cfc0bc494d8876253421f45bf80d616fa837c069004e079c83782789c834fe4390481190222492292c01b1c811486292852110ed5136400816a8ed71dac37e54458cfe11da3fcd3690ff14566039806d22b150969db81fb08d311a449253d385764e5441b884d27a5253638c84c3129a51ca9fdc38906894fce14b939ea7bb0aec9e9c2691c6608b29d8c29704454eae3408282a73716d422f46058df6181437c47f9a83a1fe41278ba504420bdca558402a72f52ac07553918f461d7a9bfd429052e533a9b2c4cf05aa22d4a0c535987024162244c67f09114c86255916ca63f01bc995802d272d16fe01485bea3530afc0634c238922308a8b6c2bd0f8144a632c8e9b0a62145a25ec4cd097a19626ebc5b11166226c6738543087e12849a84c0f8b624d449ef88148b7f4e546eb4489981e17142df84889f7f009c15e8fbe9b8f009c6e34daf8016133c16a94191b5243cc6d79048a1e7002c26782d5283236a48248051087541be40c81c0981f11dc6078474935741bc4d550df804e4d525bfc07116fd436e03884a91b9a53d2839c37b0e7d1efe25487bea0cf150c65f50658a8e339a82dc4a90f81413645b852a9f6700bc43f8c4888bb4e4422e463b9f5e091c7d988450c7540e600d90f69fb3006c7ec50138c42080a803c44100b53fc6030913c9fb717e40ee4fd9803a436a7e5c0630f912dae624937b16d53ea600d90f29f0f076c1da83bf05013ce600d801d21bd3cc602a886100b53c4629491ba9d6b14a48e84e4180c64e5271dc02b27b610a2712c4ad057e1f0270ac02f23bd384e00e919a9c1300748d44deda71203026eec02f095a0af40f383fe9bb714b428b4dd7909a38d26e9c02b00d24e526e8c24106ee08f26d7c3051b5d373e07c80549b9b00ac6e340ab81f202aa6e5d37f0a1d371e03487c8965b221c4598b2c9b7715142154db3848601526d7c23d04820ddc12e4d93804a110c2144d5f87320a026a9c5b100e2144269dc63d0c92134a622cc4500a934e617d84029a6f0d5c2c04c87805a321a68dc547005e10b2643c2bb1f7d14362d8898711661432624c5471c1131160cd819d0b360162621c58b0a71310605580af0bf250b2619c291050130ae20194250ca615aa611c4930cb130863099022983f150c3834c1d832241a4a118174891301e42448659096a11ca607c4bf091130162c585409807045c5ffc547005e4e025fdc3b907620d9a478c20b11e1123601f8a40891312242464bf9897e1564a77490d921a45b25f2c44700ad2f863aa83b70f0d2f4e23b94fd263d2f4631e863f0a812f3e324864f0a812f263cb875e97470de40ce4b9b8a322e6c28e41d78a66075c0a04ba189761b8445a4b9f842e085409d4b9b8bd215025ccc4d50c26186428e42ab85560a8c2014b8da75e100a5c2c38908012dfe2d8845e96d7045ca324b6586ae0c4a5a3c35506252cb69948ddd08592bee1c9932a94fb0e2418a4a3d8bd217c423a49af8b2a1cda4c3c0711e21012e0bf804a8a2710b46ee851292cf0e6418a495d8b8e1fdc990847692b3168428e453f8b6201c49b2453d8a7e191c29e448d891a19624a6d39b08ed081e03c85c70fee081c24694ec924710dc29b490d8a5244a247ec291058e09fa288c8af0a2123ee33b8dec91e70aec80348f18f4e372a472c7a7135d0d261088348839708440e548e380da52721ffc06b07fd) (q (ReplayFast.packedGroup 6 0x82c54081c9076a08444da8fd5093617ec35c878b0eaa2acc0f0942d014a4fcc40786271e763dec2d88f7e8937083c076820d04162a040e483b50e62126cabd8aaa893703b40e4820b041e083454083b5042226d4104849b153e0c04ac28e8f2b3650aa24dc47901da0724105820f0e62126c10889b51faa0a1413f80d3282618ec80c4731841e08341058a81076a08444da82090202028c747959b06ee08747c4449b81da082c107820d15020ed410889b51faa082432d86830cfa09dc550849b1556406482f863b01f204047668e8f2b360afc1bd83770df208f47e0463b88fa3a4224dc4fd014a17e424d41c99faa03b4105820f041a2a04553863b03921cc435c8ab90e8a19f43d0861510262aca3a2c0ed0416083c0e4820d15023f5410889b504121eba398c1c91faa03b4108820b041e26d41068a8104121a043d741c9842203b4105820f136a08247ea820d150218dc31883e507c219dc200828106360dec1ba8ab70e621d0443181c915711cc6105820f15462adc1068a810c6e18c41f287311572230c7c689108e630efcabe463b842203b4105820f136a08247ea820d15022a9c31c863707d20f9455d863b0cee1004140831b06f62adc59587450d1e2ad436f8d470e611d16105820f06f60dd455c87450df241e2595c20f041a082c54083bf10c626b43b14863841e08341058a81077e55fa31dc20f041603b455d82091faa08345408211136a2a9c31d87af85020c6c1df812d2b0918ee105820f041a2a0434086b915721d148354271850609ec33b8301077e5614201812d86ea50aa076c2091faa03b4096820d0422082c31d827113aa04cc3d782730629204e3a3906a8f5f03b41088209025a082c106827113aa04cc03d807700be0de43d795a704391ebe07681910f5d203608a80271c551ebe19f8f131e763abc73a8115004e006c715427184e203b418a832d1f0509c603b807b009a01fc10480ed025a064408d83e907ca0f84106820b006609cc3d7830d164a09c459547af80be04cc09a83b5043a26b428d8f131e763abc7bf8e751ef6009c00d95108c7708247ea80ed025a0de410682110416004432f894b12560c6c747842786020bec13f431b85060a0417d83bf080509c618d82491082218a096c19103fe06441bc807b04e204b480994f10ba60ca418a42718cbe512a076c0ed101a05b431f8202825b01ec06780fd171903b64058379041a082c01980ed0a3e55543d7804d009e30cc4a58b3916622c94a25801100be01dc1388ff32b5e0e24213812c8a07140cab944278c7218dc31883e907ca18ac106820b00661ba47458efd1d8e18ec7aa80190052204a096c20b041a04b42138e8b1dfa3d5400c881382222082096c20d04163bd47a28e81022206ec00c881326ee04b27f9c20d04162ce432d867d087a135c59a86db88463fca138c077041a082c59c863704e20c0447f8b290c52140c59a8b3d08461a9436d55af841a082c59c863704fa0bec069810908722cd42818423167a3ae47f484ab0db530ce2fa81dd00ee040405180111d1e197c14047af841a0844105892b13aa00442fa807703b903b6106820b0f5e56bc59b896301da004403d8fdb186503b610595af042227fc02680ed1f0556be3d78f092b5b202c28c4fdb901607742f78516986708341058c330c9207747848b36986730cc784d03d0a523c22619c20d0422082c4ff8b3702120fc40ed47af9fb656b43d783bb07861bf23d7cfdb0f5e076cad647af841a082c03b87af129600423d7c3791fb61ebc7478c328f5f0a4408087ae98670c541048fdb06f20c34ad681db00ee0044201865f186556b6106820b16622cdc2058b32851f0a3cad5c255043d56a61dd95749fb70834108820b1fb601dc008894b014a24aa7edd555041a082c24c86771fb613f424b85f90bee252ca2588ff2ae61a5a7edc20d0422082c7ed89d4ab470efc20182ff2b45569e12a8403077e088aad2c301060a0872ad1c30100a956862a4850e9c5738ac640559f8cda1fe2acec5310a35544608c85b12a21566e1ba8402ab3304649ca54818cba5202116c2bb0459527633886e32695383e1648e0ea81b0dd427180eb27790d461a8832306254b2e0c894a6a5870d6c11f413b827604fc2fa81e0a57b04dc0ce522980d20454a4e5217a452489490c85af242d48a6a0685b50b6649f2913cc050a352f4e5e992cb245216d495e4bd397a616cc2d7922697a74b0c9164a3d947a2f4a9bccccb26f24daaa20c6772881118e2f584630b9d565e03f868304fd565619083510625564e197821cab23159c33483590e51563e2b1835902f956361a695870625562e1ab866b0e51547e18b951f0629562644992c991a626c28dad1b50a524b22ac3c34f06fe05d2ac2c30101460acaac1c6ed0da555c61259570aaf3036c809d01301bd0e761ce9578ab03140c375557f8bf60782abec6b90bf610040f0557b8bf20782abcc36910d955de1aa823aaaeb04cca16485d90ba2492ab9c30902111e7e1cc879eaae30a3c10f556f865e0c4c9c98314aadb0bf4201556b8dfa1bdc2cc83810e7955a60d0817497a7162c5e94bc98cf22f22ab3c6110cb1559627f8694aac70dd41bd86f8aac316741c3873c99cf339c9ef8b7ea58f0ae415e92c6aabf16cc837555d80f2439aa9bc1172a6d556e3ea90fe8a27) (ReplayFast.packedGroup 6 0x9845f8429b813a07641bc80fd1d1e04cc18a4271983209845fb41e397e6098460a41d9813a01d4108820b03c60f0c1dd8a0504e227ec2fc81d903b909c61058211013a03b4069807503c60ed44fb826113e603644fe83c3140a0eec03e81d91016077450085f50bde27fc7ed8a030a12116480641d9841608444fa83e507c2046c09a81d913fd078e1f283e10422082c0ed81e1023604cc09a85fb13ea27fc50281d9863a208a076c09d00ea034c1078211041603b44da89f1077e0a6a076c09d00ea034c12f820901fa03b41df82ad105a100a076c09d019a03fc07e807d00ea083c1058a9f06f201340278e8f01da05962fc849681db082c1078a9f013a01f403a805f01a60cfc5f481d901da05940c881db07760c52076c20b17d608340768115000232043ff8817037a116410f8f7a83b339bc23e8f4a82cb39a423e8f2281db0454715802f005a03b4a878e81268a39ea076c115041e083410587e10fca1ff440c8165037a150c22c84391fd10276069820b067e09c404e81e3009a013c0ec8191026604d410e82ef00be025c2cd8be717da03b42058be881db13f407683f10211166e106821104163cec7578f13004e04542cd8c8085df027413881e3009a0764099821d026a064402780d304160cfc008896312be3cec7578f1300de104c40641d983c60bbc08082710c760eec0f182ef04e204040ec863b86f2082420141d984e2078c17780970786076431d85970022102429c463b84161bf4ad68f090c63258c00842ef83b607741f886490211078e04e827106f2034c12f8211041627c40f182ef1016076c0ee8a0107e20ed41e185f50bde27dc50289ff1fb6280c13085090e8e27cc822903d0fa60b6a177c1e30422082c04e89f104e2034c12f833f032204cc09a863106e227cc13089f7076a078417785f913f518c6105821113e2083c106821d1e763abc789806f004e203408a94ff0b371ffc9e48817018209840dd41e38422082c0f189fb013e10020f1c2110416027413881e313ee0c342cd880b285e28042fa85ef13fe145c50182ef0a1208747bf459b841608440f189f7061a09c404e8479015e017c19f8191026a27fc2cd82ef8422082c4ff805305dd166e10e863083c7027423c80af00be084410589f104e2034c12f833f04c227cc1b880590b36078c0c88133026a08744ff86319e763abc78984191019078e105821104be27c413089f306f2202c0ce81e307e218a61aa82d683c7082c1088a0108f20824ab6942d0bea17bc2fd89ff0a2e280c34e8509206d027613880d3077e078c14d809d09370844105840192560042177c40b13f10a6e12f863107ca0f84108820b03b626b40f0811b0266280c2fd89f5140a0bbc4fb839b0e820a6a177c63107ca0f843a3829b863a1dca138c20f0422082c4da827103c70efc05181e30c920782138c2110416083c4da80d304be18e41f483e507ba18ac1048033153e09c4553826115420dc417d82db05ae2a7434f8225069a100c1dd8245107e38bc79d891f11be0e4c3c982ef15761aec55a42718416083c10889b512720ed418681c9012e00420f1c0a311fd072636d81da81db0294abd40d3841e08441058fd501da072403f807700f6078c13889b5053613dc31480d311fe0fc40ed81e1027651e433e830d04f90a6e105820f042226d42818aad053640c432484fd03c20efc1e1869d1d9a406425584a920be3f147fc429b8416083c10889b50a06014443094a707e226b40f08ab30bf217ec555869d063509c60f18fd5039201ec03b807f01da083c1089459040a18f432086170c4240ac0f0902707e20f0c08489d10ec6015c4e689c713821d1c4d1902d08b227120f1cfd5039201ec03b807f01da083c106821104162a044d99459040a140c54d863d0c82185c3108a9902122a5c54886a105f61b4c80f8459092e2a3a0e4c20d041e03b4398829b039203b47ea820903c609c41da81db03c204ec31e959b01fa08120f1c1c90536078c076820f01f2029410280110c2e188420389431292251418dc459203109c613882fb019e2184008805b0cbe0ddc18d429b81da083c108826e851701541bb95a283c703b40e48fd50516100433b828305020a6c17b820908060ddc24d8055019e23fc324864103c64b2c100449b85ee083c10682111366033c430849a85173f5433b80ed04120a2c14d829d0526566c31d8f870db7409c09f463b81da083c1068730893708341078a8d02e618a454a8a9108721b6a145cfd50cee0724076820f041a09fc145849b0c761cc649b80108c77033c747820506ee1904a1f948d0021126e07683e907ca0f84107820d042200cc4d989b91d1e0ddc4db828910a6109e41f82488517083c10882fb04df249c00841c981da3f541078211041626d40e4849b0cee109c145820f01da08341058a81076a3f541048e8f2b360dec1bb8aa3156e2a7431d8a9f04de2a84107820b156e2a8c31c863107d20f940198249107a20fc6d288df1186229c55c868f156918ee107820d04162a041da863107d20f8414488551226230cabf8ab88517083c076820d04162a041da8211136a3f5431c863107d20f941f08209067e00cc04180f90202029405185c91d1e566c5558a9f056a0ddc9d6828b153a215c42988a1107e3abc2428245005201b411893cb0181126e10780ed041a)))) (q (q (ReplayFast.packedGroup 6 0x216c42c888d124212cc9db85450a963c9a067c65d12520134067823c8197026404b820d0422082c4ea894b01fe032c00840ff841a025c105809b042227540268b25013203fc07e8b31129618e431b83e907ca00cc0848b3d02d21c0409681db02c205ca0edcda90dd504b6222812d111d076621184b282d3082c1068097013208444ea894b02d205ce0ee8b3482d30764451891f012e08341058b29013608444ea804d164a026407f80fd166202d406986390c6e0fa41f283dd0c5600cc0b481db11f21cb459f8173111e211412382bb276e12cc5a1871102c105ce222817308461c5c59c41db9082222c123844502e60aec21193b716721c745a141d98416083404b803301360264598821113aa03fc02680fd0c7218dc1f2941b1112078459a816903b605cc5a187010e2207620f0c20d0416252c10889d503bb033400841db9112506c04b820d04162ca404d821113aa013404c80ff01fa2cc405a86390c6e0f941ee862b006605a435381730e024edc49088a50966108c59c871703b31cb459f4173888a05861bc8423167205c41ae4109841a082c59486390c6e0fa41f28249108620fc43588df088a0ba44d08421166a1a7c3518b430c3e1e8479787a30e3607b204cc09b012e18e41f4820d0422082c0198099021227540268503164a2cf40b0883f11be1b7a0b0c3e907ca0922096c8450491027617d86d28133026c04c809d02da1884100409d841a025c105809b04222754026810116620264069825f0066027411282d716520ae4763409d841a082c592894b0c7218dc1f483e5048e210c41f886b11be1114210809d09ae027e03c8010813b08341058b250d3e268459e86bd0d6a08f47d740998136025c069825f041a0844105809d02c2027c0278b3101323f149a282df209e3ebc15d8b2881330274096820d0416025c04d821102c2027c59a8b390b2205c4405804d164a0404081837901a6097c1f483e507ba18ac1048033084a02641128169048e0b6c69c869f107620fc48c88df13422cf435d8b430f264edc38085710c220ca459d83150e860edc5a04169841a082c594823d0cce1bac59e86a5209d0266105820d12962ce4108816104be083c19f82d7165205cc7548ea500de04540b487ff102e06ec1308b27013200420b9c209095212b415c8fbb1f4a01e4765956729d104b610680970136082c1088161013e040402680d304be04b20b0c9d502e627a204ec543013a026c04b80d304be0834108820b021227545988b35009a0404211812d9d7204b459482d702c2009c1aa8f1c82c3034c04d8211012e082c10689d5009a04b4035833f01821fac4008355041e082c78e8161022a3d12096c2b505720af47d094051ffd042604d809f82da07fa04ec09b06f2025c21c843f0e0e11043348b3102da0d7204dc097041e08341058a81013a07fc04b809d041a083c1058a81042226cc49b801101362a14180809904dd026e107820d012e082c54080d3013a08444d9809f0a02026c281810915320bec5438261151608143118621061a2a6c3698a912b4a1a847c7409b841a083c10880971366027c028893704162a04069809d0022097c080809b00f251641028a8f1536185c3108a971522116475f812d0c522a1a096c2b50d4e0ae480f94051f49027e107820d012e24dc1058a81013a05cc54a8011042226cc546805b060a081432086170c42042454b8a910872026c03c8423151e11647f4409d812e0834107820b150208444d980c90e61025e04b809d041204b41ba83bb0806027c07e82050c7a078204fc09f0776083c10880d3061a08241ba840303c6568c0ee412d813e0274069820f042204b40ed83b505160a6c14581db076a0762145c1db076a0fc4096809f012e0274069825f041e0844177837105150bbe04f80971e610a6e49381dd01aa00420ecc12d013e02740ec80d285170774137c1090c8208120edc09f012e076a0f1c2f900a9076e09d81da83b3033c064820f03b107764dd89b904c22702096c09f012e034c12f8209077e04b4ad141c98cb61a52096c3f7025a0ab2052c4070cbe1a5c34d85f909f6125a04fc09d02da025c101863d03ba04cc0f083b50629025e04e809702da027c07c81fe813f027404b816d0406027404b816d06f20824108863f0c2e188430e8ba3026604d40ea81ff0a2e100c9a09363126224cc49a82f7044614247bf4097841e084404b80f900ea09ba04bc09d0412027c0518097020202940e484030786081430b862108e20044107865f128625244a2869b0635072604e809f0202072404b80a30202034c12f820f03fe0d4c16b81d983b2004449d82611279076649f801083933a3c1a781fe813f0274069825f041e08241088927051601544dc837706e226ec13089c11d1e51641028011060e185c310809f00f2273c36989cd138e27143528459203d059627e849681db0c04156409d81da02740b280f909350596076809d0392078c0ee8135093603fc0ec816504e3101c00841e38bf217d40e480ed0422082c20081d98416013c0ec86310816258400841d992be00420e4c0ed0416083c49c801081db0274069820f04120844105807501da07644da80fd01962a841308aa7076a566c0e441d981da027403e807501a6082c1bc81d901fa03fc065804f1d1e05940f1829b03ba17d4138840b1826) (ReplayFast.packedGroup 6 0x12b415f897500210c6e1fe83f30dbd00f618d8ebb007a4002114c21904260fcc1fe86a1056208a403a863129c908a62fc84711f0a0a1435182430436355c1898fdf1f7a3b4c19f80291c6a0ae4423932f04511a8e7c293670bf211c41428219042e01546ab8fdf1ebe3c1c7698e61022200542df8fbc8d4317e4238840527de199482846318432084c26780dc845b08b47534471880a19141f9864d07fa0db43188075056211c4330867307361af2238c6a31f0a0a149b3836d0c62086410983fd0d3e0b6407083f300ea0ac4350840507f2196c334843529f211c41ae851d0a320e241cd87550626168428f8695063211e436d882b20291b6e7788f4326f239fa351cf85050a4d9c1b686310432084c1fe869f05b203841f9807505621a84250805f080a191432682170b9600d41cd86730cc219a421880570d463f447f28f1b1fa62fbc7a146a38c8a19342e5803507120f74135884d26a61aec36d8fa70d46118236dc371190d1aee1fc83f307fa3cb2350c4050c8a084c1f9864d042e1f3c0bb85cb086a00d49f7839a8c630db402f82850c623e149b3869f0c8a084c32b821709b23adc7598ea1057608b41348ea7108e21343e78fad02ee05d447388b11d8a3b6c2a1833f0226143c384851f0e5609bc76b422d857609a4423932f109a086410b802d1c1608b431dcdb31c8d18c61fe869f05b23e1414286450cae02d426c863b1f5a4d9c36d831d0d4200d41e983890d760cfc31846dfa9ce0ac2318c6a31f0a4d9c1428219042e0c4c10d80550c620dc42df46db8cd2157c21f468ba7de0ac231dc6570d3e0ff434586eb0c751af62e780348d17191432b869f016a13641fe82d9050a084c10b87cf02ea0cfc345831507121a841e986bb8c6e02d4a6686a3005208c4419884904ca3f447e985b11e851a8e7d38fab0b623cfa350c6450c9a172a345c33f0c6e02d4a668f85050a086410b821b00aa18c41348847109a4cbc9a9830d26da00d47d385a111d518ee322869f0f4618dc32b80b509b20ff416c8f850ca60fe4109821706ba18ec56f8bf51ab234ac0a68f350e06355479b873a8c6f0fe41f983fd0c6d10061098217080118c632286570d3e02d426c83fd05b20fe41f98fd11ca64fac25582bf0c6118ee1fc835d0432084c25589012052528c69746398ca6195c2294637857a0afc9f546318432085c56f8a37007e3192315c6530cae178c22943d38432084c51d83d28c53129c2558eba8bf3191432685cf076917d625094d48b3719143268273298d140e01480271e2d0f761ee8ee3022a3b92259c3f907fa0964a6943db87b6195c32694551f0912c614e8f8a893704548374465822e557a1edc6570c9a028424b840707b611940084455808a27221f0c01f005239421edc3e10c9a195c0508497080e0ff41f982b10d261a2c32986450022119c03e8035073607b43af845507b612641df8fc50cd21e8a1edc64528d20f6a24cc3a31d920abe10c8213055d11c6a8f84458cd21982212d395106e3f8c7e1822d20e10f8682a80a107e60ff415883e1055a1a4c345864d0cae194c1fc8219042e015c02a821b0896109429c94f2884b4d5c3348b7d0df11006219817687d3132416c43e59f8600a476b43e187fa0fcc9b382ac87bb043c0888f0e876b00d41f9839a863b0ed418e8ee2830b0ff432b86ed03090efe72d84431fe90ed618e81131e510dc600b801d1c910c7608b810f1df5028605082a920950abe61382af146602fc4fc42af8432084c53f41858cae191426d8653089a3b3c72f8ffb20c2110c2568b20814302841f983fd055e123c7be40a1850a11e432286570c9a115c24a849705520a743458691014206141b68f751ef20d4c18e8eb109aa12a465e82b50cce1b421a9c6450432084c32b80db01ba0b5426941b58b420e2401a41858c9a195c22b849701421254348868b053a0aa4142847906a60dc41d181b509423dc47ba81851d6106d636886651ee23dd475881b51ef10dc6326865708ae125c05082190426037423c86570c9a115c24a849705520a74050828509420dc415a8cbd1ee90dc610c821301b50d4e10c821307fa0b6406d8285063b3dd47c8803d1d610c6e18d8ed31d660aec2538cbc863712a401e8cbd05723ef2177c2ff04b50ba6126832104410a6e30c856c851716547114237846e0c4a137c32f0df509261ab949f16c9091e30a851c8417147428d858b0c3215c20f0c7850f1616f42f9851a83bb07745b2874f065e4ff428c41dd8e7a41642ca851883b708fc17c824082e719cc782416d84a20b2411e4169859608f418388b482c30edc096c78528ae56743c441098f4623d430d851c81ff0dfc18940d58b22165c28c40d3888e0162068c5972579033e37583c50dd9032e2c585f30cb1026e03c85ce813305ec101409789e2125c24c85f70d2d0136065809b06f205b404c80cf0422025c10680d3009a24a49a0835d0e0202d431c83dd0c56004406a80d700fa03fc4ed89e504060aec31e86410c2e188c4f589ed276e248445284b108b2125c4f1404d841a0824026804f01fa0344064840300221014204894f12a6505c7bb842312ae18742c8856a819f084410680970136026406580cf044a05b400880ff816a18e41f483dd0c56083410880d501ae03244ed903b040627a44f286170c4614744f686a70582)) (q (ReplayFast.packedGroup 6 0xae44268ea7272a01d400c8e6a8a07151c79085028d433e7478b8ee1189118a632986450426085c0bb85a50ad111c605b8f8526ce00f402f8229050a19141fc83f30c9a0ff42388f9d1f463eac7778e51022600943144471816e3e149b3803d00be08a414286450c9a11c47e68fef1dee395408980230c5300549ca884d04d60e24a6344719f0a08a401e80b726ce017c14286530c8a0fe410982170062061431486630ad205dc1ae8fd7063a0c5c1c484708c5300f400793bb0bf113761fc83fd04b512661ac8174816f3e149b3803d00be08a426e80b71fd63e9c7608ef91e9a00c403a8e851c6e20dc24c8f9f20491266121821b1e424dba05bc0b71f0a4d9c0c28663007a08a4314833f09323ec2314c0b71f0a4d9c0c286630452194c3228213042e05d41898571065e2e6a24cc3f900be084c10b835d02ee12647fa45f58ca60fe410c82150cae0ff410b825b08a639544f08a8d007e2d2224cc5430ca6086432b82170a06088402a830d08a600d42d083bf1cba22044438895271e118499284a1056a412424c450387f208641fe82170486096ca3081f689bb00f402f8229050a084c10b80b509ba05d40bb833f0a863f5c281850d1f461efc65f85a11102385c01a45038a1a3e9a26ec2290c8a195c26a83a3016e3e149b381850cc600f432983fd0ae2547c28e945301020aa4ac14185807a08a4142818484d30ae47ef418580be0614109821704d205dc2fa85431f4e3e747de8fa3197e18dc53942698432084c322865709a60ff416c80e100be061431485030d42137413482b9057a3ef2134c05f0432084c10b826915be28dc5fa88472672377c21684410082053c02b8e4a89bb0ff416c8215042e400426e8ef71e3e2dc456f810f023e3efa314c6a31fd618a480046a3895212b481046a187fa0b64322865709a6084c10a82171fa23f7c7e68f1b1de212a431b810f16e22b7c5fa811f029e2dda2fac213042e05d40bb833f0a8614347ef85d91f99143671a822da662399a0c2c2190426191432b84d307fa0b640708ebb1da63adc7608eb30c520aec11681d1274502de7c293670ca6193405b818506260c5c19782b70a82146a15bc75d0bf1061610c82130c8a195c114803d016e099426983fd05b203840c285190a3a02041fc803d042e084c0bb835d0c8a193404d875d0eae1c843a78314845b3b4c75b822d1d410996007864507e619341fe8a310cf20ac404d83b4830b086401e83fd05b2191432b822909a641242a1833f001e3e1414285f927de061418682b704ca3f447f58fa720420ae425687f4830b08648248217006a0c549d2821b00aa061215bc33f061a088412182651f6e00a41178837106622144248cbf1c6a3f32132cebb1da63adc7598eab006223ca05bc03d001e198201ec2290ca6191410c8213042e00f405b826501b6535436186c902ea05dc1ac93570ad109962fc82651e2e0fcc1fe83f91f0a4d9c777810f04523e8c01782b71f3a02dca62803d050a19e479f85f50cc210242868faa8beb3c5c01786631f8e152ca8f838904d6211c99c85f50859099611480b7298a3e141428219042609947e68f1f005a3d1c08a93671dee1a8442682f304d11a8600e93948c630064741447184d621341b8939484cb00c411480b7056e531401e8f85050a0fe410c821307e60ff406d80dd056a1b2425086c308e200d41c485f926ce19842048c2b0c6209941338847061a4ce49e0842d29ae40ca318c3dd1e363d0c7788fd30a1b00742a385290a1911c6322864d273910a615a8d62856f02dc10c8213056e0bce15a80da856f02dc1148feb1f4e0adc7928fd11f0a0bcc423884d265e1dd412193671df2531410c82171c16015472b42f3850a4e6413442b79fa20a1410c821301b6535415a84a103a2211ca62826883a300c4109821726724cbc21693250a864fe205bd0151fae08a4322865709aa0e8ca668f85016e074423c94c308fa398a0e8cf85045253341d186450cae13547eb80b70c9a07440e785ca83a353341428035071209ac42693531d562dfc76281cf8812004205bc2850432084c10a80b709523e8c71a82b9109a4d4c0e789f313b607449ae81a91e8d074623c94c308fa3a0a0e7ce35109a4d4c15c84a90426085410b88cf01762ca40e7845f08f20224a6f41cf839e16fc08f93671ded073e0d68f46816f0a140e8831b0852073c65e8dab1aca0e841e382b9056e02dc44988951f464ce417980850f7a06ac79f42f38426085c4678ddf1c7a08641098209042e110402084ed1ca203dc02e82f304360fb41b58c0088530c6c10b8213119e0a1423c94c3011239f474180311c6a0ae44239339265e10a4a7187748637084c10a8b7101722cd20e8c2850432084c10a8a3713fa279415c81d108f2530c23e8e7c83a3073c0d38f3e807b08a47c2864507f2086410a83f30cae0ff410b84d305b2535418d82a9007a3f447ef93eb1f9a3adc73f8629057e2dc451b80e70112394ca3081d0807b3e1418d82a90c8a195c11484d329aa53341fe82d9050a086410a8471007a18c48008fbd1da63a5c25482b90d4118c601e83fd05b2086410a86290c623acc73182bb0d432dc40448a368c630ff416c8219042a085c31b826916e22b7c51b884701124ce49978e7d1d061dd4a5b84411bbd11c6322865709a63fac7d390211d82) (q (ReplayFast.packedGroup 6 0x4ac10b8213006a05d4186825b04423e12115c63704d104ae10c821307fa1ec4095822b00fa036c1f480dc845708ac7644467822240fa115c22b042e084c0bb85150db61b0c3d8812b0f9e171c1f9839b062e0cfc35e83fd05ae101c9cc86df00224d3c03c846708d61c0c15c8e671066212431d8db7016d1c0e7298f431cfe3bc40098111006208641098217272a2c8c5bb8837264a4dbc73380bf017a394c02289b48dbf1b6c361822b0f6204ac3e785c707e60e6c18b833f03ee1af236dc6c304561ec409587cf0b8e0fcc1cd8317067e1af418a83fd05ae101c9cc85a11d663e7479f8fc907261b6c28a86df1ca2004410c821700f2119c23580551cfa4ffc05b46df872600ac20380112ab201e400a8111207e39f236dc219042634cc60d80b914b11b0e109821729b11af67e68f471d7640241c9862a8c77171c7388c371d3908ae109821729b2084c10b822b07c30cfc0ba422b830a04ac1158079014108ae1fe87b105ae04ac9cc85a107e608ac15682b126ce19d41f08ec51d66398c750811300324e2c01180311c8e3aec6e4840106350f8609583f307fa0ac433a82ad26ce1ec4329864507f2086410982150c9a085c0bb85690b9a37246ab840106360f841b8863b1fa63a2472c8f51258e3bec07381c513b518ee9cc85a1271611b608981191dc908ae1fe87b105ae04ac203822b1d6639f4236846b002111b620380b708b7119c008422b88b6085c329864504260ff43d882d70256101c2d08177002215a4233846d08d61af47628eb71d564ca4455932f11ce1c2c3c6822b05763b4c33286d68457086410b82310456008c31d46bd816e3a1c73f8e711cce4d0c99440b78432084c10a80b714d21a84662808716dd1a8605c80bd1859116e3d890411fca3f1c76d8e67106e22c42d093291ecd04ae322864d0b9640543e7803d0f624e642d082130cae0ff410b812b1f9a1a845cc82d71d6e1af4a6c845a8d7b086410a8479016e02cc73f46a187f20fcc3d883fd27d61f3c7e680312732084c10b817702ea150c28a833f085201d49a781f71e8639fc7788e53022200642218b22825704ac35046a38ca6195c225831a8d431f3c7fa412b894a084c10b812b02ea0cfc0bb85430f9e4e642d08219006207dc3508e6d01c11a8615a9325106e22141df8e5c8853086410980db08520372252c7b11f6104ae3e78213007a1ec42d0865707fa085c5cc82d7025612947d194d90f7d12963e785a10432085415c84a50d264d7423c80b701663a0a349c89311364cbc345c7cb0c63399c5bc87c6894b4e642d084a908c20744449412b8f9e00f43d893990b4205141048ebb1d6638e47558031094a398c095847e894b086410a80b308f24d7444d81fb08ff3a8423dd3671d6107ee088801d0f9104ae08885a1038a0064a8187bd04f2226c40b87fb26ba118466581bd08fe11ec2528389071e07ec18a9475063221cc9b58583025518ae7d1822d845a1f1a050c219042a533c05080ac8c531acc375453b96ae2a140928b5e8a0701e4a614499843208547fb8ba714ba021c67944718c8a1934aaa85ce88bb00f4059445b895232fc9a4845a8637086410b805684cf129c22e421b8432085407381c513b907de10c821700aa015c121844103ed07e66ab85f8830b084c10b8498816f086410980b7030a07e404789f1017e28720fcc219042608544ed80bf13a906161098215011602ec0448b26816f02dc044831a816f086410a8a27011e279201ec03d016e19ac7c28357047e086c18940b78bf207e401e80b71f0a194c32293670f6206142b8851d04ce2e6a1a9c213042e0c745768aa902ba2c0a18ec2351b2e053c603423582aa053461441f98c8a19342e5803d016e17e40c280b70bf2531401e87b11f0a4d9c18e874126d2194c322821904260fcc32b864d07fa0d4c0078075056209949f7867309a61e8c315875f29ea0384349853b047208d41df81f91e4a395c77c8feb201e00547d941f9877e1914329856d1cb608641098215042e52cc23885030c5200fc5808aa9151a2c14581850903f118a652f845914c9140e6458459192111c610c821719122bf401f8a5c830b0fcc1fe84050cda4d0434540b7807a061433684051f0a4da43228657002202dc26c946e856f12ac15e89b0830b00f43d88f8526ce533415b831d030a3c547538f251dc63c7c794802509520054a6b8b76830b3e149b3803d0f620adc18e86530c8a15c432b84d526d20854238802f0a06061472b8e471cb239242548ab11776048c6e541858a0600bc9b394cd0c523be475084a9030918a628194cd0302382c4268ab11c5a3adc19f86351dad140e2a3854b208111c672a8ebb200a3bdc7f781810a922ac215bcf8526ce194c326803d0f6219142b885190a3a1504133c409007a3e147cf832f062a08dc15b866084cb199c51842299d4e391c7168ea0830b005c5bb40b7801e099201ec0b71f0a4d9c114803d042e08642388055043618a418e83150712017c14281851e3e3f347d18ef7005a099c13582b9109a3aec9ca80750c610616114803d016e3e1410b821908e2015410d862900ae11041219367001e06142818f291f56213c820866304cb0994330450388e23e1401e82170432015405b93670452086c314831d062a0e2402b844100be0a1435080310a063c6c771826704d6) (ReplayFast.packedGroup 6 0x84c32b80dd03a2036a01cc6450c9a005620384090b95004e00984410636005472d403780c638da00ac0130432085c0198015007200ec01b8187136d005600b84a51eae00cc0098213042e00543e78175067e02440c3804903120614020812b1539062610c8215042e275c0208a82830f1ec426e4185802a1f3c0488213042e05d419f80330f620fe410c83fd030a096c4f74185834604ae0d290628123004c09586450432084c10a864d042e010c02289b3136a06a40d389cd26b6270200ac0130256086410a8217002a010c02289b301223de49d493670c7502462218012802b00cc3d883f907fa096c00a8f850256086410a89d700264ea49b384430c7500560098049025608641098215042e01045418a9d034a02449d493670c76069413880150172398c0e28ea081233de41388015297101261098215042e01240208a8303462a72024c219042608544eb81a313dd005610982170dbd004e0958219042a004c03b80ad299e0a740f487d4802700549b381f71ef200549b38e7700920f840098091016a537400f801526ce085c10981770a861f3c0958f8102324e2c2d085b3006a0e647cc40918c560052024c01526ce07dc04880491ef1024623d801587c21ec40958213042e12cc2b487cf02ee150c00a809129ba398c7628eab1d663a847b0801308da008c459938b1b7e168476f8093873200d2048c5690093101421540158426085c2b48175067e05dc2a181850f9e12cc1f087b1016a007ca6e80151e7e3d447b38ee5099e11b47b0938b116623bc2d0850f0e1200d428f872b061a1bec7b14015896604ac05a94dd07c2007c10b82130ad205dc2a187cf002a399477d801308da4e2c2d085b3006a0e647864015896604ac05a94dd07c2007c10982170ad205d419f81770a861f3c01987b107f20fcc1fe8015022201247448e7d0d7a5664742938b106e08c403f85b3056a4ef474e404982220f8400a801f0426085c0ba8177030a1f3c09586450432085432680e7038a27544d989e1001a061c0c4842f0fb21f7c4f280490122024c26f82eb08f2504c2e5803513d61e7c18685d713da086c1d288f08ad312cc0fb8e831e8e3bdc0e287b107c200cc0fb85f4896707dc25994db025512ce095807706d90f860fb83e10d4639521f0c1f707c2085c10981750f9e101409586450c9a555400885cb0b3600d41868569044612ca2b4c12b080a004403d805f2aaa085c10981770a861f3c3d88e4d1cb2394472b8e47023216c438143e187c2393c259c7b109650f8609586450432084c10a864d042e4ea49b383e1080a1f3c0ba95550022172c2cd8da700690f8674180191ded0abe9b383311f2507de109821707c21ec415781f71dda4d9c7b841f78f620abc0fb80251eae084c10b8015022215a4759806929b22c8a2b4c6db0f620abc7d584090857512c09542af8426085ca6c82ae8853147c28c42af83ee00cc7ab84210ca6195c72e8887271e4c941578429089a08641098a63017230a2214c42908f63a849cc842a855f07dc72e888708523d5c0958219042a0abc758847b27523a84a6e842a855f194c2108645030a15a472e8887271e4c9415a81f7085200cc0958657089a0abcaaa8b988857044471441f7830a10843618409085610840c286c30f62084c10b81f71c8e394436fd4d9085107de2048217042605dc2a187b10256512c0fb8eb28d87194c3228213042e1b0a215c213042e5364095842b002201dc36f801b1c851b7e3d881f7003639f2215c02b0856221c7ab8dcd022210843518e4926ce393a214c12b0426085c03d83e108511b6e0c284210ca6191410982170a0e1b0e2b481768c574d9c79e44cf8256086410a8013299110069928031107109c601887c50ee909a6255935083a30b4c269412b84e209a47be87b104e23dc41388f7504e21b0c09580350426085c0ba84cf00ea07447588001067e0e2436d41d184320854134803d099e02cc23c86c300ea04ac1098035042e05d41868b9f067e05dc2a1805f0f6209c41c486df0f9e18ac20081d11d6110067a18ef108023ada36fc6df1e863bc47e98eb70b620444381c02927151b7e1168eab1be23b1236dc2b926661f1a267c3f307fa0fe426782711cf11b0e0c286530c8a084c10b836d02ee004420485688d7b39c47438e43023216c4011938a899f1ec4267821704e20fe410c83fd1d85133e1388e4f04e23dc435e84cf056a09c4109821704d205d404194c1025600d41c48023061a2e7c79e8ee91c6e4cea35ec2711ee9133e109821704d21af40ba81770a86020ca608271025600d41868b9f1eea086410980e109423dc47278f3d1dd2008c009811111e62ddc7c884cf1ef11af6041827104d2195c32683fd092e1ec416b86bd1d623df423e82191ee2393c7ba82b901ce28d235ec2711d62085c109826902ee0ff43d882d70c9a195c0418497007a191405b84d5085e0c6a315cfcd0c563aea31dcef7038a3a0a200c11111c5074625482b90f8e0744423427184d200f4111812b006a084c10b830d02e909a63d8812b006a084c10b8175061a09a41388f8487d331845048041157909c61fc83fd1b2109a6095803507e60e6c33f826908de084c10b81770ca6195c98e831a84d304ac01a83f304e20e6c03c84070ca6195c134831b0896195c32684010f9909a61fc87b107fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367ab80490bf2086c074821904261fcc09586450c9a173c00d81e9022a0524006815104ee051c29f9046828f16d40a342778c8a19342e781e9042e00b47d58bd319ce054c58841518432084c3f981e900260fe428e8277005a0c6c0a88fc90abe16d41ae8d9c84ef006c1fc83f307fa051c2da8f9b20f641b40c5c2992a5d003610d80490bf2191432685cf01d204ac10c82130fe605240f4801b205e3e9c016818b201e003480d418b83d2045410982170b664e2c617814f162105260f481150036086410b847d205e406c7d3802d0f7a205c006900f0b664e2c0df81c10112053c4e6400d83d204547d3802d001a4ddc00983f90a3a146c28f81491df24dac18c862f0626052e38f835c81d3191432685cf003607a4074847d1e9a3b0408a802703ce052c41081c51df20526407902481d3191432685cf003607a41fc83f307fa03a40c381491e9a3dac7558f530b5e009c0a34149842e052c7608edf029216d4588414b83d2052c807847f208d052e0f4849b08ca16c4817414983d23b047628ce702a614fa074c6450c9a173c00d81e90432084c10b851d0a36150c28f81491c7e40bc7a68ec1022a079c24d8dc7004e51344108aab13f616b42d3887d06ca03a420f858703150526322864d0b9e14742a18409006a17e400d81e90426085c13b867d07a6052475585b5185e2c440a581468293006c04181e900260fcc10b847f09320f740a4830d0275126647193d51e8d051e0f48213042e117c6178b111136051c3e4447f8b6a126a1e9c01b03d23b7c7b5811511c641b480486650c5d09de322864d0b9e17e40f482130cae1e8426c82771dbe41d47b584ab03ce30b213bc03500260ff41e9827705ba52ec33043d387a63aac76985b51bfe37cc3538d4a87a7086410983d314d216d435088cb1ebd11c62a3938a876b01f4a334049aa8e01220e8c07d29a9012602383b51e8601fc1b683b50c8a011c7a18f470cae504c26d84a103d23aac01386830106537400d862b080e07445bb93c300910ed600d8047043607a41f983b507363adc01a846d8b42126a1dac1e90106537400d821b0c4e168424d846d1d7600bc1da446d83d2006c24d86830bc63acc01683b485e7086410987c90a06226c15a84610942038205bc5492715026e10c8213042a2fa4593808913e1011e12f85f90436026c1798047003611c4032801b03d2009c2364047856a0bcc04d801b0436011c05b847184be07a41f9839b006a1684755847102b300b401081591d6511c603283b588ce11fa05bc065010607a4013842b016d011e15a809b003607a42508047098211c415c84a5076a086c04d808300ca006c0f484c108e2009c215840721be221c24c82651ff5126633384a103d2234424c8f9506ae090224cc6530cae4da422683bf093112960f4867b080e3e8c25290df110e23449e18fc6894b07a408a8f3e88e30bcc764442b84be0fcc1fe8285055a09ac9b3884d03a24e52023c4a1056a0bcc04d80650436004c32986450cae136c02382bd05763acc33693e3067e3ac49b393690452150ca2e4047856a006c76982b91f7a19b411e8243008e39849b48f90808f07a401380e70856011c0c08f0726ce3e42215c1e9004e019410c8215042e1f743ed93c910921ee4061826b0856051c04789b285e7026c10d8219042601f41798719003601940f4826d109a11c425293951b82137618d8e5526d23de2252c71903d204547a3447180ca006c0f4802f08db140c1dac1150c56074204dc25f043607a426e84a50136398c1da8e83005e11b423884e30a0601bc7384503a72a4cea271c07d0432084c17943b584be1c642fc409b8c8a097c1da864d0136069226ec64504320854326801d099e0ed404d80ac899f39949b38e768967140c23844a5843611b4281847b80d607a40138471272a213413682bd1d2e19ec3e38e7d0cce3722238c1e9022a39c2236c25f0bf110ae0f482190426085c4fd814713890f8633893d4853b11f49ae421b8712086c01a829d08e21914326809b062e0cfc9cc85a103d20fe41f983fd0b9e01f41f08f431cfe3adc08a801b289a09c42a181c50a323bcc29a8fe287c30e2410d8317067e0c5401a93990b4207a41f0811507263a7476f801b289a09c42a181c50a323c3429a907a87c33cf41978f62863707a4016802f1f450a761c481cf043509c601381e71f9d086e01a8645295d056672393691f0905460f48213042e05420a4c1e90426085c0a48c09028e2bba0a4c1e90426085c0ab8149155505460a88159155502860508f8a83ef01e40d241e980261aea0e8c01307b906960d294c2834f003ca67412b80f6101409541a587b6533a050c219042a4ea4050403b80f600ea0c4c1211601061601d83fd277a209c0c24187822e04547a840db87f208641fe821700ae096a01dc219042e036ca6a803b030e10c402b41878432534406d403b830a07b401d4185880a4fd206dc0db0e32086410987f30026194c322864d0732547c01a86690b96157ca2e40db80260fe41f983fd01b63cb2095c4070075036e1df868101b618e410c82130fe60fe41f9864d07fa096c09583530732138c01a80391f0a0a647cf878b2a5a1d82095c0130ca619142b5840901221c7c9fa40db8432084c3f983f900260d74048c399062d01260098f0f0a963d9a01dc6450432) (ReplayFast.packedGroup 6 0x548c7be40498cae0ff43144047855e2e7a01ec15103d100ee32b8653043219340068497042e069402b8077092a17e42258055048601d402f8013007a0f7401d952326d2355c02383e50849011e00e8f0a807719cc1fc83fd007500f632b8653043219340068497042e069402b8077092a17e4339844b00aa0fe41fe93670077178c12c40398a6a0cc437e403583d2009c13c881902910036006801b006a3a3410c8215016602b403b803c806b003400d8219042a1dc40a3400d807200ec02480b507fa0fcc049808303d200d40f38047055a0ac40a98061004e04543de88170a4a20dc074800d0cfe0fe49b381ed018611bc2d0922904e20e240e283171de20cfc7df8e671e0e199c77740c3810607b403081e9004e04543dc938903ce02d433f84070026194c32283f90432195c10b84a10f82030c073815901b6136c2258667278a0d741a983bf00ba4ffc18940db8432085c26085e30862036c115863700ba42f20acc01307f20fcc1fe84351855054e006867f080e004c32286570b8e14740f6846f086a082c1e284da806b07a402480270126018401d8083001a00e47a181530b8e00d41c4815882a7003401c81e90092009c049806101060fe410a83f307fa085c0c38f530f9222cc0a98185027a3b94294850e82b310ac7b18dc31eb5054e0f4867f080e15242a38f67088a3d1a024c03b0126003401c81e907f20fcc1fe80491d563d0c03e871903a201943fb8f470942061c61a8f52809300ec0498083001a00e40f482190426082410a83fd042e012403e8e3902a605640c2813d02be3a8416b81c513ce2a4c59b8bb316e6060c0c081eb0902120c17381ee830b194c1f9864d042e14e429b83310275057e0f480130ca619141098215042e04f475081c515262cdc0a6814f17122f141ab856c82b3085410b851f297e04f475041539d6e018c33f80130c8a0fe410c82150cae0ff410b85c7276a00d423785430712054ca5d815905b6136c120842f067e0c3402b93e7045105662e384c10622082a0a9c4a100c607a408a8eb3005a4c7c76984c116ee3aea024c00d00721fdc8198039001a19fc239809300c607a401d80490e32130475b8ed30296178c759414b822a00b498f82bb0f720e24418409b8af60c5a024c03903d2003433f84750fee024c03181150076004c32986450ad601242a48547200a3f3475d83b52002026c3dc932f02563e8c64382bb01d20574118412bab160d5c83b409b83d2084c10b831b02be054c0ad83571549012601c800d0cfe11d42d084730942024c03181e9022a30949c5802109b900ee006803903d2191432b862700fe504c01d85a12732171c25080491d8a0e640c293bd062e136c75d82b505a20cfc2a387f51d6501260f4818700fe0fe41f983fd004e01243e48f53110e026c68d8f46813701fc0c24093801a00e40f480931ce2026c313807f282600ec2d084a10092398a04dce71096607a41fc83f307fa39fc037809b1cc601f438c81d10fee3a0c2508c351d11026e73f8e71096607a41fc83f307fa371c459809b0b42171c7448815099d026e01a838908f5024e0fb80388093126c3e083892755011e074809a80733d5c00681e900260fe41098215042e0454023803900c61ef440b80490076024c0ac847d025606d475081c512a22ccc547814f029a4fd45da8b872976052a0dac47d03d2084c10a81e701d22ccc04d81c505323c0a0acc06303d2045477c8ec1038a05260f381bb036a09c2095ceb103d2084c10a81e716660714775409380720124006809320a903a610c8213042a03a4599808713f503a610c8213042a023c04589d48127020c32983f907e60ff4074936705661ddc04985351abe146437b87130e79024e322864d0b96024a074cdc301d10126006803d20aa370c02440e9a73e3e2a024c03d2a5e3e2a01cc04707f2086410a83f307fa00e4074803d298a01240598e851cf207a408a87bd1092086410a80b3001a194c326812b1cc60bcc2d085b11d0e146c74993671b861502095c1e92642126c3e38e970b6239f433c866726ae3a1a074c219042a05649d48e8c8073011c0068219042a0e240958049007600e40a480e91cc5052610c821503f20524a5a81f983d2079c01a85a1043208549d48e851cfa1f9c74b81f9056a416c6ab8e8283f3086410a93a90b563a4a01cc04900761a040f48115071200d401c85a1043208540fc93a926d23a147318e43292a4f8474b41f98092056610c8215296a052625880b282570e2401a800d0c8a19342e5803907f2086410a83f307fa097c01e80b3062a3a4c0958e790026194c9b3832f27de52ec5cd412b87120c5c18a80130ca6547c73b9367065e4fbc38f8b9a808f0034023803b007a07a4016865707fa04ac18d8fb70ce61a640fc86ea82570034023803b007a07a4010802f0cae0ff409593691caa2e8437594011cbd04ae0f480211c9e0034023803b0432085c02b949317423e2c32b83fd0dd600f4a00800c808f07a40138158801b086410a821b008e00347ab812b009203a40a441518042009c723414983d208641098e9d1d0a16d40a3849b1cc61fcc03d8e7d005a261c44d8cc9094203720a3c01d099d04ae095800d1d1904ae023800d0256086410a80e88257209473f40e981664ea425840498432085422e8e7e801b012400680672995)) (q (ReplayFast.packedGroup 6 0xb065108ce919ba313c66080bd07a2089c16042618c060f2c3a493b7123a247c45f88670b72116466a8c55198e338c1b48227068d022630187a701120f2c3a481af276e247445f85b90b6e116468485091a0d02266768a21199e2d64675857709d2100c0448129121d06be3018749035e2d5c5a289d904221fca0e1c0b3070e1b5438b851904c20e6c0e1426199422ee440a8d888387070c13083d319b509861309111101611645ea8e1f0fee32e2130cd7b1b1e34946c682610fe920565368d051bf6204e1b48129101b021c47443d3945a2d9c68c8d151a22343410884e90252142422c901107a5202e5e18e0519561fde094836911d11fd622c91068f231fd439e86470cc21a1c37686e707e219e43c847f587ee0e2c37647f38f4e0f2c6b0839c8baf1fcc2eb85dd195d1fce64f85d519351e4651887888d1317dc34487888a771d54a2b43d787ae1e42173c2e70a751fae1aa87d28fcb19fc23747e18b2a1d3c3efd03506251c9618b87270e4a198c0f847dd8ce655223ecc11717fd1f4e18987cd8f9a0c5a3e7c72728ca1c8a3e6c1db295611d23e1c3291c4d0bb603e81e8839b0bb40e647b180c64dd2212c755084914ee37d90170a75114e330866908a50a6e21e829b0875132e0c8817487f3132c1fc47af8be203a23d2c3310b49143e2a2850e8f3f0cc4189477586621dce18a831307121dc619f822c8ebb0cb43a3c315030a0c4a3a2c5a10f7d1d0e0f387c28e5b1cb4aa7473b8836107474f47318c22173a396c017001a4342395c01d002e426238fc01d0036005c840471d86ba092c06d471b85f2087a38cc4ad22d909c603082708e13043c5c8470380da23aa233c0630062119a36fc07d1ba91b6e33486c38abe1afe28e84f38a3210fc27986130bd251f407446bd8cd210fc394861f0d7e52c235dc55f17350fb617583a507d91a8e3278647092d196633b8df683d701e40f546578c2613c40744653822e1ee2326c07903d11916164823a8ad7198c2b5463b80d648ea31cc39906cf0c541b383168b931724a8d9347208518de28d85190b76154c074462b80d2079c2a3889c8b37166c0a0436786ea0d1407583668c530c347824239847208a2313c66d047d17fe102817c8bf73db491b45f980fe07a22fac05b00aa140422545db8586036a10bc51d042e146a2e9c117186916b6a43958e8b4f0d549f1459b876e55fa2bdc30706ee036a0e6c1d3010e07322b9c307019d15ae3cb86790d9d0d2e1b18227069503d627680f48ad313840ec44eb89da13ac51283091a05144630780bf0d4e5092160d3b710ba0b02271c61309b1137634a94070d310fae276858700820dac090881e87cf0224090908087c70f8c1f383eb0ae6063a267c01b00ce1442266cdab00e64d7a1d7c5350a3103c61d780f087f708342f383fb0edd13061839420813b0c2404e44bda0ba134a226c44d099a53ba25dc61704090b9e1738acf0246335a173c12902422b5207ac0b905ce03d21c3c38709762ecc2ea8bb68977175c2ee8bc6870f17842f285db1bf1067e1c3859d033d12ce3118202896317c427c80e8894b12942588ac902ba2afa258c14d029e31fa252cbdf153a05545ed41d98c0e07621edc36b07b507ce09281f28933053c0c641f389da0dac0f94489a83e120e428828c88f7457496392b688eb0ec406d445d8cda08f41108229043d111625382bb1ae110c608c938a885f018c7f8442b802e006c84144258a2a1bf2201c3a107560e9c66743fd995a177464e43f9897603a21f9d517251d0f9623e8e9e87bb0bfc34b43db824a063a07bc04301ed0f4e2ff85090aee413446243bf822a371a1c8c61329dd0dc6336870709e6184c074436580523a540f393cc84e3044400c81c504e100f60bb817d0b2e00f21a9c6170c3a147218dc02d046238640b542f38d0219f43d042d78956562423042b38f1e0e4c15d87a4856306440bb42af87261e92129c25104a6036a155c5fb078650b2152c5191842147214fd38d0ee909de4c48660801b0034ab7422b801a5202114c00d272d086e0068d38843300349b240cb801a032a10bc00d14790856006940c84270034a9c4209801a308a0fcc00d285107de006912883df003425e41eb801a12220f4c00d12b9074600682aa838f00342e941b5801a0a7a0d3c00d2821069600682a4830f0034a784185801a4e4a0c1c00d2709057e006887082b300349b84153801a23ea075c00d01d505460068e9a829300344374147801a21e2074c00d0cb1036e0068402818716bc0e340ad86b20c5a050c07d0721024e3d383d11235012603684a9008f00ac43f8dde807b0de40d0403b9b7a2e2a01ac4a71991004e2d7845e801b07a47ab81150026003401e848f00761c649cc8e8d1d92006c01a81c5008e3bfa01ec013001a195c326803c8077004c00686570c9a00ec01ec49f00f2028201dcff51eae4e64009800d091e00ec00e801b099d00ee0f4802f0026003424781151d1a00ec59181e9022a09e43fd803c807707a408a802f04f21fec2a18547206600ec01ec00d07b610447c293671dfe54f4111403b8f9221f400684790852107a009c00d07b6193432b8497002601dca674013808e004c1ee803b06e253143268657001a125c0d28075007a1ef444a84950bf219cc1ed81a708f241543bb86610d2e01243af85a108be) (ReplayFast.packedGroup 6 0x4fc84b43638f4e3d3a171c38b158e319c6398c57195a0dac1d282e319361a3437387890d3e1acc35a874119660e1c3d38f5885c7284c02084ed18e60dac62b808b103e0fac08d82ab169d0b060479561069608d41b080f507160d1c37686eb29f21a34347869f0d661adc16086470c7e163c1b1839d193632cc5638c6718e6328c62b8cad09ce1e9c1ea860905c60dac21183a511ba024c49288a90bae1e4c257874108ae173a1ced56106960d8c1c58347081631bc6318ac31932314c6508c9d06d60b8c27083a5012623942f08c7b16960dec1e180da870f181c3048caa86c7083c563840b15850b06ab0834b068e1cf439b903506be1e040748363070e0b04107840b158d0e1e3d3840b19650b06273838b081617f41608cb318ce31cc62b83a505c60e1c43b438b8afe161c56343878bba175c63e861111ca0ff21b1c5fd0582326c6378c63158632646298c7b194215fc10784e105c60e9447287a710ee327430885d686c3023c2cc8b7d07ee1bac332844a846b023c1a383070dda1bac3478667046903d604783472ac22b04636820f06d603d4644868d1f72514437382e107e20c0c630869f0d661ad46288c9719160e943d383d510da24642fb87890c1a05363a0879281eb023cab08ac1069632342c1820f068e177407a86ed0dd653e434786b30d6e05321a5c6ef135d0d1e1c086f10e7108d61c2822304b105366288c8b192e31846368ac10c1a137c3d383d505c60dac0a640f585c20fdc18182fd06120c1c82c873d16fa31846288c8f0c7e15d42ce8c6d141a2b041b583a5042213a40498c9701e71acc3d140938f4e0f543048876811f1c0438687130cc619ac33487150dd61b9c170830305fa0c24183868d01ea15f404787330dde1e0422580e90bfa024c07982c1068e31446368c8d192e31e46478a0d06c20e942ee87a70aee084411a4347858203cc2fe84e70816315c6568c7d1966319c5098c730af21e9c1088361074a21dc47285d70d4e184c65142c198be0f441e68c6a81e717f46448c9b141e31bc6318ca118f63274629857f042213b41b083a5079a1e9c43b88e50bae1a9c3098c98812717f410e82e105820e2c1b1809301e61e9c1e8834b19e6289467f84eb198a15fc1088227068e175468086170c2603843508cfd0846456a1a3c8cd10d20d1a1a5c3d10f4e17f42ee840b144633e4661821109d215dca1b88cd0d4e21a467a834b0c4205745f340f399f6102c68240938bfa024c07983871a9903ce20585dd06c6299c6c28deb1a8a084427483a50aee0f341138f7310ed024e1b185fd0f4e0f4404980f30bba102c5198a4114c6089c1d285771ede21dca0f8481090503ce1c38a3481270f443d383630bfa03cc1ce8093070e347a049c04304220d8c1d2842701250e761c38d3c81e708442ee808b081603cc2bb8d83074a1222079c08b09d2084446388cd0fa2227c1f680f3090a347405a80bd08ae135c6bf438b871635b42058d6a87170e2c670840b19bd0e2e1b483a5073a0e2c694840b1a4d0e766cc840b1b3d0e2e1c58a4d0816293a1c5c3d50f4e0844436941f123221449db828905764942160c2c11b4633946cd8d2d14a235bc3d383a501160f54108836909110b0610e82c11a420e1e113925085830b041c38a29008601648584387874a49441138d5d14720f443d383630422010c049941f107e2144122828d044e022c6a442c186c633dc6f38dd914c236041d287a707a2022c1088488846b13a443b41af808642c20a6c3a510ed03d633186e70dd60c1c18482fd07ee1c5433587130e1a1c043bb86dd0e7e15d42ca8599035e03d431f809881eb01743a08179029a03d45ee84a51966284c30783d708d2524207ac1d3217e089c5798da11b2a2944606836f09321f5c07a41d383a6115453041d3808600fc580414d80ba35046338ae11a5a2fdc51c8043029a42720e1ca7913fe272452883d5029a14420d7c6630dce1a3437583f70eee1cfc2ca85990c7e1b743be830905fa1c54334866b0e26074c5f08517013206bc25e80e0835f1bac04c839907120c24183805d05fa196c36c84db08de4c3c11a81c3035e52a493341c382f20aec0e182c10f8e211c46986ab095612b490142c1921a52a489541c38576070c20985fb04c3045498f4235a36a52a492a41d38e2a0c5a0e1cadb046a349a0d7cf1125b902260d783f107ee022439f864707161e2a044c0890f221ddc9e286e6835f02243c893c50dd5023e1f883f707e90226044838b0dda0fc43c240898afa1e4438086ef019e15cc33082e107e20c0c17e83090d0e1a2410e86e70d72515c34f86af279e54d435881c30f4e02240478cc519a62d746298cfd07aa08341d383692861023e1c381af0736074c04741af870e2edc6c38c9f1bf2204c535408f9aea320c6d88b9510262952044c0b3070e0874380839b011206bc047845903a6295c6bb8db9172e098464241d38e924a92047d111011e022c4ef8749250d06be16081af07960f5469a41af8f4e1e5448e81af27662e746bc8dc514b604a40e942c194e22ef46c58ca51c06098604587f6835f24843e8891909be0b040d78b53142e098463442c189be2e0c5248d2304c3023c05e80f2835f3e241ce40898f4e1c040448b6319de336462c8d0b041a0f2c3068d4307390226380860301121c5c16081af04c1))) (q (q (ReplayFast.packedGroup 6 0x9de192832b01b508d630b8098827f0cc429a813e83e70afc1b241d98cfe171c23740b7822e02da0e9c0691d79072e3348654835f12fc25a80e90b2a18da0cfc63b057a4b2442340d186fe03420c4c0250886129c805414d80ea03e4abc414385f208cc16c41298cda08f2086c19100ad03d610180dc81e710241e240af8a8a4e02049caf902ba2aea045c14f02aa3032026c42324090106108820d13cd005607a83b7002a0e1418380da802b0054020804d051616642ce84070116050c007805b01260c2408682ab0161024e026859d0b32010400a8595080e022c0a18092809b0104203808b002a050c202844b029a013402c84090396062404985a5033d024e00780af00b2088c09f8e2101e6024c094840b2162010c4974189801e02bc02c84090396088c2029561027e38840908093827e0164111897b12d224b40c4803f1281013600a87df061206bc31e80f5076e024c3c387350099024e0d780410812072c0a68405089603d4203808b002a050c111865f0cba1d04092875503a61ddca2886ed0dce1b349be82e107ee0c2430c873d00b21c040ec8093011e2632049c0590cba197c0f9808f12e209dc4b48973125a265c4c783a506d208442748577012507ce2ee85d5133507664bd897f12fa26044ad857f09ce177446c41d3802a1cfc1bd8312835f03a40d787790efa1cfc1fb86ec835f03a42f68041081200540a18223080e022c202844b0396485c0d7899083971bbc2f98536811717dc04541af9336102c4d3414d870a0c1c026905282870c0c34786ec825325b4205896a824b1e643cd873d07ee1baa07ac015062903ce02d8955131a251c4cc897f12da24c402283e6802b01041c0857d0de20d1c39f86470c7e03cc32f865d28120c3400a876881e71c443a98316811f1014090408b8d1a1252044c30704b1013609286ec808302240478347046a0d8402080f30dda1baca7c868d0d1e1a7c35986b70cca199c10e808b01ea0132092c78301b503d602280f521610136ab0804d05d60b94566404d869655840268ae108162b72026c04d024342c42219270809b0d2cab0804d05c62b4a026c34b068e55840268aeb08162ba2026d56106d20e949288227024a102c58d8af3162a1e9c1ea837b009a2374a0f9059115221440908b18824b089c1d283692ac22c4c5868aef0f4e0f541bd804d035e507c82c888d10a22c3c090c56905720a22045c235011e0d1c07986ed0d1e08741b0834b0d1a1bac35b86b329f20104ab0808b01eb558402d408b8116360420b8d7c8117022c07a812505d60482092ccf7144633ec6618cf519e6160c092803f017a137c30685dd07c50486858820f028503d6365808302420bac07a412199ee105c67940f586d20e94146885710a621549fb80f51bce049418f40f5841e1e9c3db83d51a8234f469f85830bba137c30688cc81170da456d8ad116162bfc57e82e507aa0e943d3808b13861b2c041828d10a23e0ca0f408b89be0b941b48211017a022caab83ec81e701041b08235011e0d2c1a3956105c20fc41fb830305fa0c2482c873d0e72087402e86470c7e15d47c180f301ea04840948369029a2b6c5688b0b074a07cc9fb82c1063d05360a681438286074a0a6c1d90396053451141d986d2379c6a08cf71bc21e9c1ea82f5074a0fb46ca81f3290620fc0c688bd048905361ed8807290a24640e58cf919f6330c30487a707aa23040a68cf283970da41d281d8825303cc6c08ae71a3a360c5208d8519a20f5430487a7058200fc1b7865b031e072ca42839f118235cc6be868d0dce125424f853b0d6a01e423b41218242074c094848d15cd04a61b4814315a2270c54681290bc220320a1c369007e04945338a3314461e9c1ea83a5281504860a189c314820484511414382860b9c0c48d8115ce2e041b783ab010e16120c4d09503122eac0928a8c831304a40c442e782862b446688cfb19860b9c5ad87a707aa0e9c0e542e388162b520d7c36916262b4c56e83d507d903d6020808f2ac20d1c1a5836107ee416411a8303043a0c2402e873d0c8e18fc2ba81af01e90b0608d82aa81eb03cc18183091f060bf41f880f506de01141608121149629145178a470c120f54171811b02460aac4ee42e3831e102c4038a4312320532160ca29143e28745158a2d07b618241ea88071232102c512814d8d1a1b9c3c4869f029907ce3d383d5123504861b783a503b254ec08d81210556279a0ecc12510be0f6a07ac30905fa0c0c1f882e1139626f44e489b913760da41d280f50d3e1acc37189d30f1218241ea874106c503d637387a30d1a274c4e287a70c120f5427385dd10ed01061b08235011e0d2c1a3956101ea0b041fb830920b21cf4323863f0082084410789b680830c2417e830307e20b84171840b05c20fc418182fd06120b8c1c580411592327463a8a150d1a15340f9404186120bf418183f105c20e2c020868d0dc631bc6318ac318a6283c3d1836b024a0e9427681f319420f3c0498083169626b42eb40418dce1e2434f86b30d6a19943a08387008231746388c7703b2282a020c74107960e1c1c5839d18b6313450383d500821e4c40883da87970e1c5628acb157a26dc0ecc4e1017a0f540ec8d510f250e761d2805d06d604941ce8cab1436108c02090c4873b0e1c3a0805d06c60f541f48c650846) (ReplayFast.packedGroup 6 0x136a75804107721ddc37b83810ce6101c0078405081202fc067808b0a86037418182a305420bdc17f83010d2a0164186833102aa405c3ee817b096655e4351873d1792135c05c808723ce013404740dd8702036a067c6730ece1d8430a85cb0c8e19242f5873d0d2a1e5c18186ea817f02fc27c956481171ddca7586f70702010407b8409080a101c1dc8673011606940a381d101b603b4181830d0662016434a9017019e188c04c858f01b9022e3bb94eb0dee0e0402083b90ce60c7c0458695014b0c0c06d408b870203dc0e893ff0812101c32e83b912120554075823d034a0c340768059202e05d405280ef011505562f585cb0c82125a092c8751b4a1db207bc3b90526036a047c98f131a262c4b9892d1326181c2bb85df0d4a0d22043c08f132901063bb86731b8601042038409010e033c31180f70ece35a42e540f7810e370c02084070812033c31186730eee1a5c38286f7001e53ac1c083b101b60bf418480df0409033e3ee85eb27d9021e3bb86f71b8619cc34b84fb0082101420480cf29d603dc043830d0ece1d8430a87110f461b8c13b40f78ce61ddc0be81770b3a03dc186876081ef1c4481a40cf8b1e033c3ee80dd8e1e1142067c5eb0c2203a2043d4eb0eee1bdc1c08dc30ce61a5c02080cf014a021a067c4090ce61ddc06e80f70ec20e1c00780ce81ef101c2f584090c2a172a06ec00f0fba53ec38280cf8762038c10d80dc814b1024202856f0b1e544c38787dc810f010420284071b8619cc3bb869709f6021c26a80a4817f166422540a580821024202800f080e370c33987770d2e13eca7586f706560cc4a79822b0d8e09dc18382fd0612310402a80a5092e113c2f5808b0172479c05f80ef009b0134067899e81df25e44c2822712dd033e202804d0a12267205fc98f131a14244c840b9880a0154227808f063a2502045c40500aa113c8fa803b0116250449c8949035217ea045c405089e048418e4087808219746e186730eee1a5c27d86f729d60e0431f81250e521cf2020cdc3046a1f742f585a129d61ddc339876107620e2407b869709f61bdc1c0874127de0bd439e865701d21c04a3493c5019e15cc33487150e2617f430b85c505c20bf418480e1066253cc1cc942f06f605f404380410116024c05c820f0a46149c09183470f521db44858911122a2464a4288cd017e27541eb89ec817f03bc272818d06de2d3205cc0bf017a30c405c8d4e817b02ec05e8bf6817f29bc0e18a388127233c4e389b5017e26ea045d133227244b48988445225d010602085230a4e00ec0918093163e2c7458b89cb0f4e022a049c0930f4e05540ae88d9137e13945784155936a2ae4556808b89ca0fea01dc03b151205740aa8a80810f03843a0834b0082021c01d8547233d021e27d87410bc20d8431985770afe160c0e68ad71396021c1b940418082022c557815d15e50d86225849706ca020c1b994a5187d0d2e8c2917b22f245f4222917e868f2f045ec8b4116f62e3c1e8851085eb18fc6e182350fba17ac07b850705d7116c2e542359b8619cc3bb869709f61bdca7582350bd61854074873305d6198211acdc30ce61ddc34b84fb070253ec1d880db0dc604941a394f481ef19cc07b8660824b18fc09240f78ce61ddc37b80f70ece1d8438682ea81ef53ac19894eb07620e243bb86f70ce61a5c07b85431b8613ec1c08741069617ac3ad942f0a320c34a79839901b61b8c18382fd06120dec11a8179070e038417a91e70a8612941c5815d02aa1cf4550946906c10bd62a182350a3216843bb86f729d60e04339874106d62a241c580e90e7a17f42e294690cd20bd41ce809315e626fc5788af70f4e13942bb83fa873b048c045438b8aea16641b243878bd6184ca07437b8b3a1b1c0be861701d10dae28c823501c205e489a9181240e47ec15e8ad91a5a048c5b4436586ca05740aa8aad15522a041b18ab886cb2a241b2860b029e024c5768af115ee1e9c1b4c4e107f50d966058c0718220d8e30384e10f520fea07bcdc30ce61ddc34b84fb0dee53ac1c0831f069616842f580f70cae054407486150c2e18442e28761285e4fbc39e870128d24f1406785730cd21c5417082fd061203841c48741073205f40ce804105ea0d8c0918bcd16ea2eec5c58b3907aa36f4288436395c62bd45648361844e11ea17ad1b1236e47248df8445238903de6e186730eee1a5c27d94eb01ee0fc41d886eb07b21d8207bd4eb0eee1bdc3398697063e0d2c33087770dee1ccc2c785990b3a15d46e185eb0ce61a5ca7583810e820bac3b0942f01b60b8418382fd0612010417a80f71bd2344c58e8cb714f62f2c1b78045010e0eac091947081ef1ea43b689111226245c45b87d10a5603dc54a8b6116a22dd410783ad06de23741ea8bcc81ef048c5818ad713962b2404384ed01ed010670d80411c3a343c6568d5b16322f143d483ad06de0f547f6876e86970e0433987dd29f60ec406d86e30cc21c3439e863f29e90d1e3868660839b0e046f48d13163a2df42299575009e00cc5e581cd14f50c7e19894ea85eb17842ef8bca85d719cc3bb869728a61acc78042e786b2158c16042e396ca0d5c33587cc85830c4c28e85190e9e1c92155c6110ae2191c2e74215812208544b3428d880a0d6405686690d7a1982145c4431cb90a2608c85b12929)) (q (ReplayFast.packedGroup 6 0x41a430e80c8800f129c003445b8f1e116a26fc51f0ed61d2a247c31914f910f6247843c89b714742a187ba82f705d4a11817a809705ec121804a898f0ba40d2959282cf059c17843e38942307a179c277062903be07782f2851b159c146410d838e0f8a045c4ad057e022a049c10d1c8a0c140494121865e3cdc18a82eb02421d543c1862d073504ae1ab812b062d13161278ba501d608ea179c7230eb20bcc1cd44bd805253da247c48f087512e62b084f30fdd12de5e8902285470cbc79b82eb06aa0a8c1db8314896b0c4c1ae837706f2016a259c0e907f2111c7e244b18cc21d5c23a44af9bfa4e2a252c5970b26015a24fc4f10f5d126628a8c42892b04041288054891f15440f7448d8c3e1e72245c20502ed122614c8d16890b4f7ca21426d80e609b2241c44701d1120618b839906261204197832d237512068ce879f24cd11ee92f91e10fde496a23ac72120e61ca21e1c3c32afd11be33d846f068b12dc1a24469876e18021a5c4b90695119e1f886770d3601143c344658b26163428c41af835e51ca054c0a909c61fba225c6df035f196ca01415f8cd206bc720415989f2112a07ac15906cd023e03e80f5011e10ea0acc3a7072a05640af416791da200c0b344638f463b9a22dc2bb07f51156201845486370d0c18d4459872630dc425922881ff2e8c07f819c88ab157c021445381d205442ae851c88a3064409f44138726046420942e18cda1464170851c889b19ac1d4855f05c21462213d38f0d15108e00d9108882716cc5eb440b87261192201c67b0cca372217ac5c105e90ff6245848701d10fee1a18e95106a1c2a1d1c343041d08a611483a287eb01ac037913c87db005c85743eb8496093406d43e986620c521f3c77b0df1069e1bb943305f2050c12c82dd00f6069a1eac07d076a028426485eb01c607f42e6431b83ce0ae418d42c5858a03ac23a8d1684070d4c10142c3858609261ca80da83e313c424b412b84921454ac5812b07360f540f84139827250ea1f1c39500f6196406d410580ae016c0828258842f01fc10b43db80da4e52064c10d019208121ecc27706d50f5e1f8839706d21d8c33c810883c307841de8e2687ab0d5c99343d384a219121e8c11711310f3e01584ad1b6a18ea1e5c5430e890f1e2a58804875b168415043ab86fe03aa1d3c37706fa0c4a1d2c4fd020d0e7624783b48717094c11e438780d60ae49b087b882ab0554189437b89560af46b843738efe1a5a1b8c4ad11a10dae7138313069a036a1b4c3170ece0c541de837501b50d963e180db06460d8e1a7831286c3009401890a68697131c07443498cea19821a3c393033d06060f38069030221944009508868b1314074433b860a55e218fc069004e1eca100d3230402188421f431d870652b2184c4ab1be9006600c827885ff525c61b429f804e079c14f42fb909218ea17ac5bb01d10bae37c86fd0b2a40d216bc2f705f63102085c2d702150b862f4947d06e10b5e320844c856701ac7df41f380d207ca157c02f0e110a8e1bb871c85430064233429f80da4e0a11ac06f055d08ae03682d6844f01bc1594211822e5382107c1152899077608b8fb2839b046429f41c38232354a0d4c2ff28b50616038939a82f30ba40ee41698cce05a20aec0290fcd05561be943c824b101c04f412386760612090c3b70a75042e2c984b081ef17b45f040f18cfa23f2077c7270c361c8a06ec07319e1014628080510215033ea358128817f0c4c09b817481730bec16e40a98cca10f2052c61308c5026630c861b0dad024e1bb8258811f163428080e8811700c414f408786125602020c6070081017615c82bd259d01362d0934c808b054428e40418af2108c270854f10e500ee3bb94eb0dee0e0402083b9014a00ea021c61b0f4500fe3b386150ec100ee05f94eb0eee1bdc1c08041017203ac043873d0aea18fcab593592ac219cc34a83b90e820cc4a7980a9009a0c341cc81d1028e1e8c04c80ed0d3e017404591a5007600fc54689e1175e2ea45d68bb11756083c2778607011d00ee0bc8043008a024c01d909c8127011484281c52145010e07080cf0126010c848404d8eee19cc34a804129d60cc4054804d0cc253cc37b808726b202fc1c080b901d61cf42ba863f0c8e55acab083b90e821d9c092848f068a0ab49ff80ed05c2017447a869f0cca022c8d28121007e2a344f08baf17522eb45d88bab16da2e4c107836f0f5a13bc30385df078e23da01fc0dd0f5203c401f80ef1385037658481231bc900fe4888913290a2384a4c8b071bc600fc464408b811603dc5068c95191e324c64585e701b903de0aa80f709da1ea407883fb12262384a4c8cb50c0e329a0aaca1514220d8c50c408b969a2d244eb8b4f16a22d5430384e10422022a092c5190b9503de6588cb7195232ec2f080dc81df048c53a8a6f14ee2984303836881bb181c1a440cf939626cc4e389c306c6274205fc0b90eee1bdca758381010e1cf431f804d0f461b1451840b9a9d61ddc37b83810ce61a5404393590e7a191c31f87dd009a146417540878eee19cc34a94eb00820ee437b83810e6602e404380da8173121c24580e90b8a1e643ee408f8aee022a043c7770dee19cc34a808f0e26021a047c04d27dd022e3d485df0249021e02082a3009a1ddc37b86730a3219840aa870d0fb9) (q (ReplayFast.packedGroup 6 0x54c4929461fa90e05dc06a85190b422e6c09b8967062a0e248af92cf06f64ae20b9c6210cb6187423f861f25a21ddc01d81730fc214b437c832f0c520c5c1c4810904ee1f742d081510dca07243038479050a20ac924461f88fe187430f86318732547a311d4770ed1188625c847f080a4fbc6af861d0c3f47dc8af92cf24564c8495c461d8cca11fc30dc405277511d628c83af0a5e1e8423a46198a6a0ebc2a8879f0662523a23fc47f0ac2521c0bb85190fde115c81185ad072206445e88121056d11fe30c915f25aa47d4915847f2571186615b92cd03164b420cfd15f25aa4b4c95c819f259d185e416835c8c1f0a6431694bd1e9219dc183934a84571fbc25d9386833f067c15e854312b208aa306c2e10fa6150c19f820e83ef100c0fb4167821e059a054c5610151057e201815e8093104402445ed880a198219dc2f906750b5e1f882d688e3045c23842338c7a17b20d3c233034d060600f81808217164c08543918c220e42291c0710a45122633b8488893317a424c460b88120992304c4092775085e34182168c0f19ccaa241a986fa06a209cc3bb0271180e2f7942e8c0319ac96141d3822a074a0c4c017031117f62da8cf0856f0adc92845fb8cca4f4215bc66d0fa60cfc17087eb0a8617ec90d419f89560adc5bc819e8bf747a4107914e8bf348341079172876f0c541db82ea85ef074478c85ed0d39074682b81d1055a0bdc1c545ed8bda032c28d42b785e2235c15b45f7a412433c71691ce8be31a142f1459da13e007c89d447f872611fa2c5c07102321672252c31f243506b625e936d035a162a066c4a5019a10e22b5c0db059a1b8c2b540af894e02ba2f5c1152435179e9f787770dc207222f0c07b06d9177e08b90648bbb16c490d45d98be214e204dc7c50135175e0388031094e155c4429353265a3b4423045d580de018c883404380861d7a07ec0fd00a9173603d82148b8b151c47145b980861f722dbc4a726a116763e4889b26a11666255944889f7129c27d403d8fde158428c84bb0079109640783af07d20cc421241978fde15842e1819717350f2e40783cb075d165e01e85188117192c04588370a864d4c28e85a10e0506ae2af83a90d76146432784e3086d068e0d18b350356305a2c7c5430561031e0348029018d096612c8f308b1b4db42c5d3d70e05160e2b991fc840b1fbc0db85c3040906de2b082b0818f0ae406385830a0606dc6784587895607ca0dcc4a70372155a2a6c31f27b2346a26ac54d0ae506e69a99350802b4f0483f833f264a0ad42b586d709ea005426a86131791031e15c81b92712031c0d881b31ae106e6423889303721f1a0d1c1b103462e5a22ac1190b62436a0dcc1b929350f8620283e0858f0cfc9b64293880a1e7c19893ef0eee19a4175427d8a52471a0d6c5a1037206cc0d687690ece51641e18b2e83d719cc1cc8293058e09f2049c1eb0c9a07ac17680928893006caae40938126486a200c0290b0d024eaa88455089215d40f585c703d216348a782b9290e163c08891a5012602fe08a91e88127147428d858b0a8610841128093017e42c419f84430801163e01884808b1b14742a1914f252e00c42568be30aad15e601b857288ab07ac2e38455005200b48a487ef22551156224927103d6171c3f784030a3a0ea42a185790b8e14742ac83a90a36100c33f81ed272223cc21a80cb0dea076424384548af315e48f6831b255111260f585f924c107ae224928882b307b403c840308de05640f544498892486a2c3c4ad17c615ca2c1c06b00520ae43f44481a72a15ca224c5070901052622481488aff006c86a457d8036440a2bcd149080645422bbd25b080649922bac06300d243521f9c51f00760fca240d5470901026e15d809b0a05120609284808a4b150c0f282b089034a242408639229e43ec01881190a4a4982240c639251215d42408029229d1206201857708c6554408d914f02324e5442688370af20cfc31884808af3399ca8292648aef118c08c8fd9272a213441b84030aee118c08c8fd904f21fec8a390d522424544294953d11e515de31892608aeb04648a48029229243d492d85258a4a15ce41b884d0c6115a605380b88acf0ae42ab84ad0fda0c7a0a5c06f0295155e426883705764cac25fcb79264911de2a28430817302e413f446f8cd207b20cbc557032e122a231c06300de01a486b438780464232103c029070d07de9da84550ab215441fe41eb83d6081c31f87a282b3171c0ac867f08ee53f421a84bf03ed05662a88dda81273b54049815908dd11567a093b50b8e19fc1d4855908c617cc22a875e8637045418d456380f60b4ca23454f857e08aa2a6d353293514fe07582828a7715142ec452b8072203c1f4852b076e515a29bc2bf136114ae01c880f075e1e04398404d901e01341d74173873205ca293c519009a146a291c06700e643a205bc31d04b901362a1804c8043008405b4517803e01b4288ccf107c64e2a284c11721bd13f601380b689f72ddc279ced119e113c61ab809082a719dc167807b275e054a277c10317c913b63c1839a83ab0ca40ea81d709664f9a275c5bd1da913a60a3827c83c31a040f089670c520242273c765293511c6017847089cb3b4465f40c980e622bca21409b8712026a024c41d0091024e04980c889c3045cad040c98996) (ReplayFast.packedGroup 6 0x2f4411993910ce61d1c373832101b606d412a810106150396a4386db007a486c70981ad02ae1dcc0cc83db0ac212e40cb93870a32196c33286f501c9066636d826b0b0e0c6c0f985430cca1afa044c4570112193c2a8846509c610e2044c0ff011102f636d866d05c21f4c3f58551069a2e8c24a836b01b60ef41eb808989de0542022c75d08ae01142959487036e486c04480bd0cca1afc2a8855909663b5429985ef0b4204f40bf91e9007a454c33286bf0a861b6c00081e72a121ffc40b922902070e24a8f40bd81120114a4381b70db610143ea80bd0332146c28e8ed50a5e04d42ac843301d2040c02b419988ae486c29585a123d2454c0f3819f02ba192c9544135833203441ae8312817b0224a4381b70db61afc2a88559017a146c76a81a901d102f635f85590a8610143ea808905be011422b803d243614aca4381b70b42408c2e785ef28f204f421d817f009e454c8f480030002079ca8487ff112a117c2308419017a27fa044d487036e10143ea84570cda0b843e985510ab20d3404481d50355022633687d3069a0b842ac855108ae011420287d50112146c76a80e9088e040c9a2847f00ae127c0e881350165022633687d305c2156422b947b20463c642f781d728f204f41949345009e0e2c11c80b2808b521c0db86db0f8613ac06980450aa215640748447096a0cb4a4381b70db61f0c27580d3008a15642a880e9088e12d4081805701a2022428d40458db6146429780450353111c08184b5026e015a044c1a90b861f0c27580d3084a521c0db86db0aa210d42198151096a040c19180590112141410492a08353170c3e184eb01a61824a4381b70db6115c35f855102a2111c08184b50876015c02c95a9093a06a405940d38cda0b843e985510ab20d341c5825301d2086c06943ef802e42ca1edc01d22ed09ae00e91aa83e700748d341ad803a44820abc01d2339031600b908a8153006c88a403d835a115c3ae803d001a02a201ec0c5226e06b400684570db600f403888ba807b031401e81ad02ae05ce112875d005a05148b88f37065e0c541c4835d074e564c142829902e64e54087912282e721341359162825b3cdc1ae83ef025a558a0b0c837109a4f720abd16f018b115c0d68161018a031e0068172818b16340b081ad007a089406281f302ae08ac3ae848b09560f6c30e80c723b10f6e01483db0b05122e014848b23b907ce0b080c50b1a06b401e82250b3218c42c9875d00da00a42df81f28c3b45ec08891d68b33521c2b087ef02ee14643ae85bd0242150606a85408b2700a4112863123ba1d74245d201230a15cc08883da83e7026c8ff40c58b1a058403681ad007a08940a2875d045603140f984ab057e1f048cb8633246507ce01492e9248e15cc08a83da818b00f411281ad02c205140f9822b0b1a19cc20293ef0686122c03680c50979122e3ae848b00520f6c2b992de8457259c7b4809083e705142c68161007a06b411286310eba07cc036822a83e700f40d68161028a08942c686310eba07ca115d2e7045618cc0a5919683e701b411584ab0c4207cc8c8422b8456122e08a810f232508ae01483db0ae64b8a0abc5610fde170c24580d502ae2e6c339877701ca08aa0abc7ef0b8615842458519040a164a072c62905d50316036802909560afc0ab936d0b4220dc419851d0a36010c3f6935311aa156421a8433019603142cc86ab01ca11e436c85048b2704dc0c982ef84420bbc111458d8c12058636d81ad001a00f40d6875d02c2115c2c680a98ac214645cd8bcf0b2602a421c458da4161d7498883430b1a043c8e8458d80da12f4987416182c2199436141618cca10140d68a310b1a3cdc19782eb02c20c522c6c1ad0b1a00f22dfd1830222476a2c6c58d0cca12e42028a310eba483c08791d28b1b00a41ed85730cca101451885fb25c911ee2df8e33040d0cce1998220835b453c322861d0caa187430f9487007a486c28384210956031c0d691e108f64e1c2d0833f0b19195e9eb936c835b01b434080910732085419f8077035919568f693b90971187636d803d2436079c014806d022a1ef49e486550c8a1874954465580da00a425591a88c8b187c304c6650c11187e36d861f229d18ce01686328c3f00f4036861f0c3218dc94d864b0b421fbc322464ba52e153c94e4645a34a47a431092968c8318bc94a4637880a199451892948c430d0c3104633821e026a310c10f0979187e30f92ac8c3b01b430e45fb880a17ea30fc06d007a115c95083e1290e486c22e91e90c3b0d0c08a84bd252d11fe342866088bb15843f781770a3203548118b9b036e0e420abc70302ba224c0ab94ec856f44947169092807b00f415b847f1f6a0fac22e447f807a19b422b840508fe0adc317861b0102073a30dc38d275a0c9c1f544b1a3a24344716920a88ff11fc01e866d0fa60d3422b82b70be20fe6ab880db076f0c9ca8a4169880a19b4518844d0fa60b842a89035069a05a419583b682d304b406d86f702d214c41fc447f807a19b43e9834d056e384406d832720ae088a165c10f022a463a0eac36d03aa02020d5c0db05960e2a01ec6db007905ce0b9855f0a320ea43348405035614bc25841738cd2186a01ec61d08fe115c310865b290e05cc2b087ef02ee170c2de80d501d2187c2128121007a111c21c849d09ea))))) (q (q (q (ReplayFast.packedGroup 6 0x521c0a4805d00ae00f4201808d01764912046c03d2aaa015c05d913f0172015c04691d881770034054408d804e02a404681490eba015c01e8403026a521c0928105017602f48c7810f2456053c04d9232817b03940a7801d232d02ee91a922d1e7218cc8cc40b980ae0524046803d015219b4aaa82e10fa604942a1833f0eba567c8ec80b92282450c88f8167211102e6082918f1c5a428a02bc149007a521c054805700bb15843f781770a321d7409085bb0a81015e0a4803d080602a405d814b0eba015c89c912722c200b402e91650d060d9c03f82170712180c2d080b90f62436202ec03d029202ec20180570152052c3ae9127003a458489c806f02e645ba02bc03d2aaa02a40a4814b0eba02ec01e8403024a015c8fc90e324024614014857880af00f4201808d029202ec0a580a90eba04940ac800d00d2009c05e92df00ba015a05ec0cb072602f41168343262d0566034931b24224b5c79c92eb004e04543e295408297052405d803d080602a4336955505c21f4c0928543067e1d74acf84630bed0526046803d080602a4334855f0752146400685bb0b82057c23a84370d7502ee05480bb028300348b840bb807a555405d40b9852e02e49d440bb817602a4046814123fa4834a838847265e47d4014936d11e60cfc193944e8177079c01e840302820b7c046813501521d74a438125001a02ec0a482bd17fa1e3c9884149801a052495c83432621052608a92b90846541205dc115004e01a479c87bd102e212405d8389062e0cfc25e92d48177079c08a80690c7606ec88681c52379023601e863903da11bc04680ba828300f4054866d2aaa0b843e9812508c6150c19f875d2b3e050489b85e30cea0ada0a0c0a9007a19b4aaa82e1089a0494acf80450eba1c7c3e9833f0a86183438f85f923fa541c423884d11ce0bc487291870b3a00da09dc4390b820522082c06100d643a205dc5c7276a07dc21a87e4811b00f42e381590cfe100c05493b51e8216e402186f504420f04111403d811a00f405480bb25f6062c97c40bb807a02ec05492fb065e1dcc96d40bb817600f495f803d089a4bf205dc0bb007a4afc01e860b25f102ee01e80bb257e00f438080a90cda4bec069c2e907f24d5c34280c78546131a05dc0bb007a4afa05dc03d080a19b49f792f88153453c0698141033202ec06380a9290e052c09d810524d1052e2d691e8827747c409d9222815300a42018421033e052c90f857700d202a20cfc3670396085c1c4846d2445052e202814b0cd20d2494a414ba446052c93440c78176066406981410126100c95592b10b5a072c8f9926b0296489205dc0c7033205040699487080610840cf86550842034c201948702820664063819f01261c0409a8225080a0afc3c791e90ac21fbc082817705be004406a8bfd08d60bd46ac84390176140451f419f81261c0409a8029029e487c03483a3022a079c2a1939504f2147441b88190b423a54aa081c1056a4fec2bb40c781a60504049840325560664a439225018e47cc2b087ef020a05dc28c81cf24d60354235877305ea10e4223950c818f01a4063419981a6006c0b4c12521f5053e1a18145044a0afc3c7936d07f620cc2a189030a3a14642d0874d07120c541b380d105be2b940a78bfc82834944069808181024a5209ec01b220904ee9c383930ee104d687982470f390416aaa80d3807a49fa063c115068612f2054c2b900ad023601e9168810319d42f140598726098202bc1150726140a022c67f0bc500f60228457007a01640e7403d88ae015c046803d001a01143ae81970aa215640e78081018e03a41198f19288202a2063c649179e173c28d408d88ae015c063803d001a01142cc875d0e3e073c04081e104560a645d24057808a115c1b6805700b317ec040405781a600f4022842b0db63f641b68457290e020429581b700ae016428e8519054a10e42f4852f026a111c4d1951f072a09cc09d832304b2119c9504059808a00f42bf8457243610ac0698fd90a56521c0db805723d2079c00280030002150c2a8855900b203a476a85330bde168409e817f02c61ffc40b81c107120c5c19f80050006079ca7f87ff102e22540de870308be023488d40598db6192422385cf096a146c19180d10209015e022836d08ae020433682e10fa615442ac834d00ae136407493451daa14cc2f7813d0282014c19485db0479015e324844728f64d1428d84f700ae016409b951504a5034e01e804508561b6c7ec836d08ae1f0c27580d3010208144b3809106460d720aed4a1073502260f385b502b9011601e80450e561d7422b8051007a011400b90b480a310942954045807a521c20287d50006115c022808900a215843f7845d270e05dc6258519054a1684006833f1c2617a421c8157035a013c349850d0ee6117c14295a927c90146022803d00a200340b441978a3a12dc28c4169803a4742072c01d2315032e00e91b8817b00748d94051808a00f420287d52436055c1ed80511c2606640d64051807a0114044866d05c21f4c2a8834d1746125406d905709de01440b48e0880a30b842ac855101d23c643368089080a1f5422b82db02523d74028851b01961a742f8405188ae51ec78c85ef28f202cc02893448113355c36d84050faa011405e80e50b323ed400682df0112146c28e8c05179e) (ReplayFast.packedGroup 6 0x486c03984a70312364c08c88850aae493a0eec0730e5a42c425380250312162c11c951c83ab129c09dc0732016103426640478276011c93e90ad0172479400b8246808f05dc02390af07da479c90c844300de0454591854b25220b8c927809300b24a4a023d547008e005c70380c503aa4282023c3f504b2046402381dd03aa110c8454259a1424754123c44303b908b60379536827704ec93e90ad243602e401280170886046459187b90a8615143ed92850096026c926413baa8e072c1fa822d215e45341f69219088612b415e8ddf1c7604ec44081b105f508b60e590b1045a0464089913d231208cc9098775244108b6221801707ea08b480584ad0136451211cc3550f3e4a3a119c3550f3e4882116c2e3045a151494d422d88860094591806f2435012e1ad804b0c01011e703909b2256110c0234199867e0662115c2e300c1086e3dc932f097e140a102c389079d07f6253949b11264cbc2228b79030907de76c91de83eb129c45c81b924ad07be003915683c30e4c27341d78802455a0eac4ad057a15320e8c02b005e44aa0e6c02b006245120e5c02b004a422a0ddce9f243506de03290f6835f22e490d41a9a1ee001c881407d80fa0d2ca22419f915e37ba0ccc54505e1062e03290e6830b0aec9924047895a01ac0234177804a00bc84d4173895a0d1a096c02b095a0d1c92c812d235905b621388db02cf12b429b415d8062385207fd257235649a49119103255200c407f4159a446541c8aa412182ba0c5a06bd37b0a1d035603181208033018c00c4061a4e2035c93f925101aa19ec20393c700c20564a3f914e82b34a6c2a2929500624a643ba926100fe172490d90fb02322cb2030d3c72536151494a80310cf601848a791a500fa0e74089851321f63f2c90d4061a78e4a6c2a29295006246940898529003a372c74c84a100c2410c87d41218b6611da081d2b10726488a06ad28924a200c490d8159229e02842d085bb0b824a5494c93c7073a048487d80d50a5a04fc28c91a50aaa040c3d8415f999643ea0acd21b080e4a640ac81f524c105662b98775234a044400e8dd282974ab42d691ee81af49fc06b92510126486c9389297253a0464018955524c20aec0378afb0726140c42688b1029310746f7413b895a01a4805412d8aae00dc88240d7a4fe49c494480d724a103fe01b855681af551c94b8093080e486c94e914f095a03fc8f485ad0cde035c94d40ff857e12b407f41218cea01f41a583fd08e503fe07f856724c1042e256953e81ff0d9c10b83890b42190a06cd153035a1e7c19883af0a6a1c5c37d40d7868e190493040cda2ae1e3c8aa40cb80da007c2578cf0817b16bc3c7865107c6139a047c5af0a2101768d290fb0a520f92029c4170399013e944803d807a01742b08519009e130c0d780cd021610e2027c04f00ba158428c851d011e032a027c05d0972196c2b0851d0a320b84029808f007a002caa980bd054a408c21c81fd134611740bb800d009e038416c82fd09ba4be2066c05d0ac200f4261844b027606ba029c05d0972196c2b085190a3a115c0298225011e00f400582a5204602f421c81fd072211740bb9553001a013c4d180e105b20bf426e929480a7014c054c10524a1014e0548405002201742b086e90e0e00f406b80d902ee014c09440cb8722408a054c05d0ac219b4a2e947d0a31023e202803d289602a404792fb011e00f402e85610a3a168420280ff2682033429181210196445c8689241053a008c3ae889b03f64742090c08f25c103fe047929881fb006c87840cd807a01742b08519080a00443ae80cc819701742b082e125a1023e02e85610a3a023c36d8120811f00f402e85610a3a16f428c852d03de114c21c84f90972196c27f95312529017636d805d011e4c4202ec00d00b9023e05e808f00ba003407e80cb25f6003401e84052682148c07f40fd80ba003405492fb00ba0034905803d080a01749a0852301fa1d74395808f001a00b409685430a3a2e6c2d08465087212841658cf0825b0d0c291872b25c247446ab86330bed03f60478225007a017407e800d039e551c02f92fb01ff00f420293410eba482c01682cb222e006c23e87bd112a4904069c1852625023e05e805d0292052c07f808f025a032c960408f807a10149a082e1011e150c91c85d501a503fe02e803d080a4d040a5875d0292115c29180ff0a86034c09692d081a7017401e875d0cda2e843e9833f01a612c20a5c03d00ba052c082412d865e04b479b8315029f13b417540ff8a3a04840cb40fd807a073c006875d01fa03fc28c80cd9736119406640ff8e8e0c847da803d0866202406d40fd807a1d747da86bf0aa203fc30b83130642036c12a80fc82973ed417480db0cda383a0a4c05d2b3e041600692d081cb16d41c98cca80bb017405ec5e10079017605e805c8197551c01e405da4a2498402e92990cda1f4c19f82e10a86023c30c80b9216247a471691a4811f00f45fc84c30cda0b84a378649011d017602e80bda52a498401e955321f6006c03291e907c24a6494b86190c66469202ed29524a200f433682e10fa636bc0b68f5d00ba15641a6864905ed02ee879848d087d02e6039806f247102a601e807d0986171ca22405d80ba1afa046c675129901762ac8551007a120c21e4057aa964a5201ec0a9007a)) (q (ReplayFast.packedGroup 6 0x3640178547027e2dac90b814b015e54cc0d48b85000d03460b680430842051409680d105c602b41c4921b242e08ac253935100e2225c40c81c103ca038c0e6823281c702b42d2835900f6561c0be81c70aca39cc07140d1828a04b408680d1028605a40158177243504360a2812d02e2486c90b810d02ea05dc018924d1172495a0bbcfe104664a120bac0af00624962086c145025a04340034171828a04b42539287250a151490d92171b7e1944455838911ce066418b416daaaa010a0b4d28703864ac2024c0491d45057e2ba842f21cd001e95292a3000e4a02096c6392436024419f85cd025a057c1ac91e52256477c32b85b682bf050c0af88b90b6e495c32b915482bf452c926853b250904b631c921b073213c46b3812c82a7046490d414ba436485c0318430821b09d41678153021a55dc1be8236815f4ac40579286816f076c05b817a8287129c256914a827f4ac43ec9284825b47c4aa191e481bb062c5bb84a722950346068915481b3479c8f891f3000e4792068c1ef2295027e2d8934c80b7109c26a888709c9011e3cf83af02e204fa021d29724c2011c04f804302be036406e82bd094e115c90d948703a201cc293842109ae47a49908ddd03ce1cb41c48e3b17ea0c5c18a84410286034402d40dda4360744895811501ba06b4212915281ff4e2420781b881b3010c0af81d1013e01cc0238527025a036407f92550a6a384c0fb81d481ff07f4768840081b3052c0e880730a4e44ac8a2915301fe14d406c8633224104b6039816905c60af4253812d057a129c8f992b106e222049e484a482d30744293912b026a2d941ab866b0f9e1bcc8a941358a4e108422b84d7094e04d406691550a9638343dd851522a6106c40782af2241057e210809f08ae010c26b84a7008e486ca4385d703ea0b7c0e69145057a2fd40af80dd1e56384c228929882bf06cc0d8837a829749640bf8ed103f903fe0e6915501fe4512096c7b52435010e04f8047008604b4204934102963f6400d84252201052e90d80bf00e6057c27d412d88124d04039812d02ba052c0b480dc829717ac0ae807323be43840fe847d0b42136a096c4092682129c17191e9005e052c09e812d0af9052e0a580dd80e6129c5bb8ed101b905a67ec801b009a44020afc02f23d1052e2f591e8825b042490d4121a69a152c8f44043813e129c023812d0086486c2eb9250808710249a082e706aa0c5ca5083d30712048412983652aee0ad40ef8d7108fa168402190fc825b011c04f807308ae052c90d85d7025a0d8479584fb03ae014492a412d85ce10246b383892682115c0968051253104b6096921a82970b9c25381212436175c92c810924ad04b6253929500861684a4d8897234a20640af40438ce6147428d85b9008617cc60241098f1e16d40f040ff894e0aec0fe8ed10d59027e93f80ff008e042400080030036551c04f864d276a07a4224857f21c2150c0f384ad057a4f6c216409f8842551c00d8001081204b415e814b013e05a42a1854b0a3a14642d0845902d905a61e7839302d1027e04f813c8297102404f90e0825b102404f857e8213011caa381090cfe171c9da8543025a453a084d547008e03fc0e884210212453c256814b22da05a42a1854b0a3a14640b6d223025601820b4c2bd095a1004356921305c6488a0a5c109084247540b9822b23e104b61e783890c460c5a084d22522ae1c648f940ff808e102421080ff0002005c00e8109215a40e48d09341229605dc1c48d6700c1042600d8017008e1024a3f82e7290e04b40088125021255742bf910302e64412096c42b018a428485b864d02e642e207fd27f02ea051402381252a8e07741739487021204d40b481f505be073409682bb043603fc0b68451029507d6a4381f5229d0426173867f0b8e3d049da810900860d545a3958d0dea5284265833c82d3521c8ab81f502d2163c0bf41f586aa312c18b85430409075e9098111233505a692c803102d105d693f80470842075c0ba806082db0aeca43878f02da2ff489e81b3044d04b6909914502e6495a084c0930cfe171c9da91450a86042476e83ce81ff03fc096816d227a0444890412da42604b48a2417586aa2d1ca4381752a1a3d0409041d7881251fa0b4d259244a46b415d806f0222086a090c3550241011e94b9289008e49840b48073025d05fe0eb925882d305fca9b806502d249fa0bfc17f23c906e64498ffc831345149a090f082ff049487d8065025f54dc8f44047a51249840c4804700e608e490d81190b6e16c40fa8891112e16941ac80ad26ee206418c8389037207040f284cb02ea466c709817f0a5204ba11cc4a705c6486c45c929a84671cec2c541c3894e15140039157005601246e54189a4fe4984210822b0842062408c811300c208cc8c44189824a554409281892a8e070a116c27706250776035806521a9070e94d914f0056012a0c5c02b095a2dda0c4c06f031505de25682bd07fe14941e7404b8f92221c2a28dbb08223a62023c047251a0fbc02590b3004a487c029c0530385012e023928d24ca012c8f6822d243d012e02390b308860fbc94692650842487c037811900c200943dc8b230fb6150c2a2804b2551011e9308047094e01cc0ee817724361cb42c590af23ce04540c441dd808e486c0ee921b047242bc0dc90a68473) (q (ReplayFast.packedGroup 6 0x128438588831a3500be0178117234201cc5b5804a818715bc01a811b07e614f48f48547134a4eea05ac67907b21ddc37183dc800f001c92d409f80064aaa033d28901ba04246d79547242e486c2e8866d2aa603f417180bb253a027c930866d1bae207408c839301ea0ad42d381c1016a440c8f8806702b63f2a05ac119016a47b406190fe813f04246d79547013d03d661b82350f96375c07a4109aa8e0b8c06e810b05aa199ca0c835524360484086925b24da49e48f180b91c020422086c12724ba04348f04127817204ba090d28724f647cc086cb6b0bbd042e0039270813f027c941410987a2104c250878d105249ca07ec0710ba903d6942878f2505030e2a4806788fa019c06140e3800e49ba06ec07b059e0374071865b04fe4ebcabc830101b60d349f881550475038e06e807b059e542c6e8833b01b60e5418a83b904f5037603d82cf06aa55dc2c082370cb60df40c140b58b6a0e4c3c781092a4a128435282b5268a38c426081288103129c084405d8b660e4c0379524809b069434c4047a872146a021c37d04ba051c19e83070c0d000e021803d0d3e000c9384043a5121a7c026804300ba486c02385cd080a020405a927e808f1a7c026805d0086486c2e680d1228a466c02384ab181d034634085e2808f02d4021869f008e013205ac0430c720172040d14f016a1f547ec405d8d3e010c02684050102486c3ea805c819b19b41aa823f0d8205ea021d2890086498205ac4ab0052162a021c0d1016a010c93f80cd229d034634f804d080a02d493f9341234a43ec294847d0375010e928869f009a015c02140cd8956177426a40bf851242da05ec073036d02d634f80430126494434f804d008a010a040c0432aaa49fa02cc5e10099011e202924d0cda18bc9404043a5124984040804307ea01640269251008e4694089801d0052120202cd1ad22ae49640898029003a026a023d12102260aec1fa913d0b662bec1c98235109a1e34066881b116256440df8def2256049c02c40438102013405e926108ae485c90d80b5080a011c06e8393008619a46eb881d0f962bec8cd8ccb0311011e06880bf00870e4c07a92570086011a068d1ad0a523a7c23e9553220902fe334828d1bae477c3e58afa817b0204930804d017a02fc33480dd24a203448d0921b003a0162068c08d01a2016490e40dda35a4894037801d01b902fe928929d017e488c1358058817b01340718669051a02f48f240e3a4a24a74071921b01eb089c94d40e38b42485c2d986df0cea487206ed1ad0c66496205fc54908b502f604691ea81030134040845701ba485c930866d017a0b8c90d8dd70f9602fc0ac92b0817f02fc2a4830922ad0376040804d2436554c02e40bf8726084205ed21b02320b8c05f91f323e20e4c05e40bf8cda1faa040c04d017e02048a5928724ba486c90b8069057a0e4c11a84592a4a1e348f29591250903460928fd88103020402640cf87ea47cc89591d52a5247c2062c66d06aa40742d340bf809a027e1719547250e4974942921b242e0e4c3c7823504220ad42d391e4808f011c6f7408b8cda033c1838f5c811300f4938404d806a49c2023c8ad12063332021c529233500d694b8003800e010c21080470002000c086809f094e149c01a8091042a259c19f80771fb210ac2bf87c30a5e04dc02680fd01160afc12190071a61013612985f4806b027c0868047000600040038043017e031490d80d1006a294c4498543265e0374026808905820cfc928936d22a5022600380470006027c000810d008602fc062921b01a2294c07191e9011204d2071d1df0a96495a06ece13035a02241ed40d1894e000c8ab925901a247ca062c043000e011c086809f017e000420482e7015e521c90d85b514a6150c06e82b1018a3cac2a7952081bb384c0d6854f04d502fe00180010a4e102405f80af243616d452985430a3a04ac3ea81210af902fe20480af290e042c90d409f808e001c04f8042815f1f5409e409f881202ba023c0070086108402385cd042a0e6431c8967290e486c26b805f00ee050c04f81d101c618e42e6914b01ba493471291e4813f001c02180470b9a18e40a1821500ee017c21084d701220cfc90d948712ce0e6434082e706aa18a40e683c30346027c3dc914b29da4932023c00701ea043402381d1243601c405f809e808f03d408684a7000e010c1739487243601c402380351126226c99c932f11a6364c08581cd14a6027c0fd8543025a0ac40be81d7058e4482096d08b214e059c85b410b86aa563462583172942150c08580db14a609440e5404780e2455c015809f0222011a086c04300f6073c0034047808e46b207ac42101ea018207fc5950e41011e02392ae81eb03fc07a921b00d2453a07ac0ff24fe001c021821701ea0d9c2d084bb0712042c0e882e3243604340968ccd120e02fc9ca412da2aa126c8f8410da2ae126c8f9410baaee563416140ffaa8e49fa071c4fb0a4e04e40d140dd8b9a18e40a1821500be0e642788d67250a2efc8f240d98812512a068c2bf021603fc18f40af8faa555481c409f894e115c27980dc800f4a5c944815302da010c06880070b9a0854096814303a2017c03b921b0a8e174c04f9038800f03440b68043000e486c90b80af1806479411982e302b902be0218421094e050c69b8060800f) (ReplayFast.packedGroup 6 0x20dc45881492435021694b921b02325412036c4050036556a034d36d27ae09a202dc405015d015e31b929900ae000c04f91a724ca044c0f982b900d600a42818393243d015e3ba9260809304640714015807e4a24022929900ae012400a805b02a612a40d79269026e1dd4135405b80b60e6490d83e904d6115202dc4a9035d005602b8049006a4a643cb80150b421f7494a40158f2e198c33c806d0952115c21084610f7e224c2a1932f002901260a9929d00da12a402440578842005c030403f807a49c402b803f24c24a5401a9299073207ac1794057802e00f4030806d08ae00ac90d8139113607ec94c83cb2349011600b9250807f005c01e9271007a018492880218952016a00bd14f05c6005c01f805724de01140104057807e0222022c4050cca28c4945403f807e00d433387eb23d100fe01a82e3007e011402b811b0132497202bc045028a00d433384570952026490d812700ae22043968157112a05540844045808a00d433384a9243604540f380570e5a1f4c19f83c704d6055495881030e85015e25483bf110e234494d4045806a046c09f403f802e4a2200fd1e7007a478a00bc2e3229e141c0108667002e00fc2109223003e47c42b7941503ce01140ff89652775011603492b10c5616cc1c4839308e249a42be867d05a201dc141403f8cce49e42028403250a486c00f91f1277616c420292b1011e15f46eb87d5103a49a40819228803f199c1aa81db045a4ab200bc5070176008400b803f008a051c00f4045a43601a4283921716d611c201fc667243615143f5810b23c9007e08b802b16d6012c0908134802f141c01f80bb0042199c90d801700ae007c3968085008a1cec8f240458cce486c1aa80b6803f141c05d803f0042199c90d8119002e485c05f8045003e4974065925a808b01148f1401f8cce486c034811906aa09040ed80f5056a05ec116819301b60ca418783890a06007c85a40bf8a0e02ec01f80170042199c90d8085016e0d548f440b784820ad4938929d05fe49fa042d21b24ba496c8f0816f017e033202bc14b23d1005e05d921b023201a401f85d1242e00843338145004e15240f384fd265222ac45693890ffa205c0b58163245206f419f834107424c9c02b820127c630f415a831f01821284042801728be161431e8c3b12461e7c621403f8042199c3f586790176486c0ff80b702aa1f4c1a681ab07e20e5c71383d906d20ef41dd853d2a2e00fc2e586470ada30e42a491e8816f486c08c86670fd602dc8f291e32136381c2d88516816f486c33c86670bda152405b40bb8236008205bc72d2156083c0c09277067e1e7c8cf4057a42a496c0ac927a808b479428b909a8043453c01a927125124a5c010866d000602fc10080b7008a486c02b928524d247c42d882bd053d015e90d866d23d2079c02b80bb242e1744623878f2539011605b8021000602fc1b6805f0cda049402292690afa05b48f84045824a02dc1b6805f008a0314096813d057a549c00d812a818b02dc0108003017e0db402f866d24c205b406740b78042000c05f836d00be19b420280d100fe1f5405d92170ba2486c08c91e9016e009c942857d0a2102fe1aa8c1c816f08048f481e709fa311c3c7813c804300d4010926f24f249d403390ab0e5a4854756806905125664936884d016e496c15e933d07120fa493b40b78c72056c0ae91e2804319b4062921b00424a34857927d0e5a007c05b87eb23cd02de255806902d24c8494980d124bd0086336802106aa02dc3134021818a486c03480bf216647b4954928307de16c401040bfa43619b405f80e7067e1f4a05fd2852a4202fa073c72d02864794144909a818b039c0b380c481cf039c90f90b323da4aa494683ef0a92083c0c092a7067e1e7c06140e7824a057c215955524c20af40b8921923ce43e4857811503ce009c0738ded0f7105c6092842b02be19b40b681ed019d05b615e8003024a009c28481170ca6236c28182b307120fa40f6810309fa1aa488082872442142445984e1022e0acc1cf82bd22da102c0e9838f0b52128c7cb83410a4102660a386670fd600f4168867d01320aac28c82a5204618543f84099807a147404c942682d304542fe415b8d060d541b38b4702b605a41be823a82d30d5403f815b030608ea0b3c3550b4e19b418b817b063a0b0a0aec549022e009c034820f08623a6419f85b30a52057497b879f23850576107833f0cda1f4a0acc39302b10016002800101af035c6dd415b86aa0b0c1bf817a82b31524a9541558f861f4c1a681aa82970d54993408f80da009c08b808e828f19e416883992a9a13a44b341438a92083a084d26b0212497209fc60b250104e693f8109253904de254802b027504d6035925c825b04947d4412b824a439a093d1e111a249a2090c1170b89046e2038667277d04362568d92821712a46fa41098952332207ac17b063a068431f85910bfd032e06590a881c701a40cf40dd88fa43f2061c003234d019e0019274805f019c94a86730bc600ba05ac003252d01ee07d8c40805f019c01782cf00f64ef2017c0dd018600bc0338da9016a4a3a06ec02f01c5030e945802fa4e2019c01a8da9005e498c05a9266805f00d433380672a8e50643f582d5062236a494a80b5018647a49568547067e00d433c802f0f8615ec36786d10f1a)))) (q (q (ReplayFast.packedGroup 6 0x2600480b300920cbc147809104460a5406d404981660cbc004862d044a0122059c009261202ec05940298052008c84440bb85320244111832700c502ce9848009044a183a058c02321a101a6327819c80130034004404980d23e7a004d2e100120494006804880bf00c401190c28093017c02480092a8e044c3ae917101ea11ea057c0290046421a04dc4070691025604d930e80cb04648c74049801a01da020c06f00ca43aa004c00d25c200343ae80770012010404a827d2aa6471c980916b003a00a40249238812b0104004807700be554c2948113003a025423d9174812b0324014917080834bec03b875d00824742023c41f1e66142a020d31301c6445a004c07700824bec02f85290226007402392f7010a032423c802900464bd48b38009218d011e00e81130a5201cc112803101924e5498a8161071a4eb4154931906425274023825a808301dc3ae8041238e1d7403b804104fa044c9769301222602bc45980cc80831d748e885290226007404a92f7223a41e483e8031015e11f4267887d083e168c039804b02763a64a9b8040812b0074089852901c60324018910e81230c84a15407780224c0a034c2230c0a0e141774047864e0c8407f40379fba0882010c0e906a613443cd806901b500660658018802300840089241065e18b491f4021807a0274008840900423ed41cc809112ce0cbc190803726110086008804708121d74a25800d23a200c4088911700423f2c0cb888725f6419c8b8405f8eba474201bc62f297a16ac10c81a680430d9c10b838907590046060800d248202c4008800d0eba00dc8e8875d008e003407a803100de044402f810304f2110444387fb222e07140598543085a1284010807725f500860068031008e445c3de87e31f6a008423e9171012a2024142943501b501de2e381d91e32042a01bc75d008e003407a91d1008e00340189117020600dc44d884d00ee4c4c97d948b2a8e45c203bc47d01a5018e06d81a52b550046008922f002200f4031800d25b1018e00880470eba00c438f80bb0886033c031800d2375018e0318111003201dc59140cf801a442a05dc00d218101de3fd854301650046008800d2481004600880470eba1c7c01e8077019e4704011806f007a1024088809b01760cbc97792f100761ddc1e280e58fc21be2067c03d218501de00880470eba1c7c072844300be01dc8e7867908121d748e88f37065e4f0c1758777239901de221803100de011c3ae855711e601dc44293a70516033c2a193b5238d017e018806f008e044413c8b2300be1fec2a180b3222d03963ae909900de044402f90d08167071408885190a3a147c2d08131091e1ec203bc2bb1e6e0cbc19f8315030a0e2499f405f80624e5442688370c6a0cbc19f831526de0e241218fe7050a0872008c0470eba00f40068747063201dc96c923100621024008871f218246ec8858443022200640e28b230ff6150c21481308023017c008407780ee02c601e809d801a4bca03bc00d24821d7400680770222474203bc06f00621d1c1908327001a011c3ae871f272a20dc03b80b504864dbc19f944e80ef1c7c018806f0f7a205c03b954722324c548e980e525fd01e6037806521dd01de01e806d272a15cc8b74069859a027407040478eba08940238079026a4ec414b959717f60c840c3821905ae0b72023c4090faa011c0968068808f04249bf81091f6a0034204875d00d20e3415483a7008e4d04a4380db060e50042498491021605442aa8596808f01a41c683a70486042433982a9007a011c093875d0e563ed420480fd001a015c0e7805f00ee1ee4997822f067e0c5c07b80db060e1a5a03bc61d021e04548c64069824e00349724047824e0034023937f25c1011eaca8127001a1d740cb85530ab601a418a8327036a036c02381cf00ee4b941c68209060a02ca034d595001a1d740cb85530e7e089409a93b1072a0a5c03b830d01b601ec0238c41016201a40788568826b00349708127824a049c08b812d871a4eb412a8257064e036a095c117275a0c9c07f41278212102401e80fd001a1d741128117071a4eb4154867304863d2418394010d2e11e4249810b0b4203dc18b833f045e20dc9a9935d25f5011ea8c804680af146c5e880568217489c28e407b80ea01ea084c00d0eba08943a38327022e0e341548f49060a042c28d85190c22042208bc00d261104262e795190211042e0cb9439180a042678c80b280f7036c0da807a82070444a8140ff81b606d4ad540fda68201b207ac01b003a4372073c5291d3d031606280e681df0e4c2da82a081cf198c5e487970bd2126407f853881c7044c23e80858a52121404240d18d461762067c47d04cd03366f7923881971fec9b540c588124f0a060c00d25c102fe018803e817700f497940b7836a087a05ac1a5043d02be032801b2a01026605c807124b9024e0148023211d01b6014806c811f03f42919238810b16bc9ae406d80620e1a034c65b01dd016e01e829a80af00f4a1340538ce654c2022c03d041500660888018805f00bc00b403f8e76014a00ad14f007e4a24022801524e218dc05a80570c6e4a6402d839907d1016e049802905261e7c198833f24364a7c479806924b9015e94c863700ae00a402d8003013e469c90f81f30a52012202dc79f067e021402d806d26da) (ReplayFast.packedGroup 6 0x2da04ac2c901b5024e335809a811f0d4c2ae8596810b0034042860b25290216928808380fe0004930407f809a002406c801480c30024044404d809a003402680a900c24c22026c04d015101c6006925080bf044c0424055801240e2010c3e90f3e048c017840900424d0400b4051805e492a027c03d2575010601e92368067002493f402d86720f9a013c7150df1008e41783c90a3500760d2800f87d6087a003d5690ae10016017925080074d0404180330cba101c32f8405081200b4001800903f200141af825700a20ccca1a83352856373c02a82850146029c29e91b506ea0e04114915f12aa25dc4c18947133225b44d4805f041a17941e682e50f561624122807f1086210408e811f29061edc0c683a1004e3f9c95b92b3256a46bc00e8120800b04ac001c409005a10140078041000200140278023002a03e4abc835d00e2000c00340718cbe0b140e383148047001400a831729420c4c00780930676373c0a683ab0045013e027808f0029013e1fb8313062a025400a4005800a013c1a7808f06250016007865f00e20c54002853f0501001603880ad00820004203921b080a025c08c925b013249a40188004812f0104000840924bd01c602080010812025c92f80970082000490d8409080a046404f807124b6001c0188003000a49a204fc09700820004203925c812f003c32f839501b604041488c4104fe06440f1402381f2008c0998c408127024c1898095812a0de41bb8dce812b3a3c06d83b30045024e1d880db011f0dfc1be8dce80831024928802d8cba0102013c027005a457a03fc36f28e2063c1ef948880fb0ba4a3180da80f70ba41aa84c5168d016ea2e900300b501e682c8b7d0dd101de126867307d606941b94047a7d20694023821e80e7005c1978179062a1be437d839b0f0611a2025c74705d2012c5d2824f01d655da025c2e9049e51b45d2832d009501be0a0801680d7002400a404985d2012405a406185d20184ab8824880d3088411182a707d50186ab88061266a036a030c2d10b55017e0359159256901461bf83830441013e1a7819502f5013601780d9002d012e62294a700d223fa024c24b034a0fac3bf9336808f0fac0d2833680831fe4017403f8012486a002c04b082a1074002403985a61cbc01c84c901420f544d5402b80564d5201cc07f076a132405082d30ac61d6c36980df0d223d92001c009044a018400c80028037000400540198012004e90d803f006249c2005c00924c1000e00080092512102407993cf24c5000600c8009002a1014a3f8009002a006401c800b2aa6002493f80410012000c1f4838900020aec136884d26a643ec23e8b7f24350006020800900060cc400083e9071202f487f801b08fa16bc0098891112e4ee443d9373120a137c0234003880a000c06190ff2506038c04f929f27724fba00dc00925560a4c94f40018012000400d90ff11e6486a005c0390012005400c955300121994202800b14624a02005c009002a002c2a18665080a28c406e8df1243500e6004804f00330064014c00924e100660048029003100861f48331007214d42cd401980120894026804100c2002401a801500321e7c19880210eee017c175402180120064028879f07d20cc412f814f00e61e940979288803301cc00480350ce200c4024803b0eee147c0628019004201dc9444021803a09ac20a80052345006601a867100761ddc062851f002a10242968531234a1f8490d86f906320c941958019004243ec24885e6809301240374077a34a4a6c089804a80df0024032806d817e486a032c0092511012600491a5253a019402490fa80cb002400a806388124d0202fc7c306a215aa026c00925290126077921a8083002494c402988ae0894030402380ea02aa008c67326ad00261128009022e00340088399076e0a6424485ab062e087c1bb82f904320b72008c023024a002408b804925c200443ae8097016200a403790ec80531d7438f802901290046014801125ba1d7438f8011008202c4047801127a64c12014c009022e0124970802900461d7403b807900ca002408b8673017606947da80db0dc61a5c02684870eba1c7c201805f062e0cfc059939520c620dc1218231056a0c2c08380a109921d44369405f8012045c33986e30d2e1d7438f809b0eaa017c05086c9074a0c2c121820722e1017e3a9871b0da5013606d86e3009900a601184030022045c9e3856f0012113c3ae853d044a3ed402f80630051017e18a8f69062d00a633987390336036c0d2859f0dc61a5ca00877d0eaa1d4c1fe834500fa07fc31240238046045c024800880474b8405c8077022e008c9d68321064e0aa41c6805f00121d741128f49060e01eca0084790e5601b4014809301ce02ba04bc11302324652047d1cb022248f2011d2e100ee00247da8063011e008c05990cb022e002433980db034a087c183869728021df423c8097092e13e421c854319ce4292059c03125e5023e03b808f0eba1c7c02f806d80ca025202fd2e100be045c1c68243275a0c8419383e10eba01dc05c807b00da1cac059806d07124e848b840bb86420d8a02fc11707c2017c3ae8009022e01dc047871f0ce63ed403180db034a1b8c10f8697009a090c17c80970da61d4c059c317067e418c032c11300c9018e190882d062501260488fb500c5)) (q (ReplayFast.packedGroup 5 0xec00d4021800e4c0a00fcf37000b001c8e881132605000e002832f000a0ba400c800d05c60c341aa8327012a0fac094844f000e000c00784430a7a007400a80071b5a350413193032a6e482a00ec0071d6a4c0a002c22305d2069400e83b3000a4c2200ec009002600da00dc02501ad006602380212611005e1748069064e0072008c0110001001619783148003001c0028001002b005c004c04d0012005402c8007009a002400a80390066001c02680092512013400480150bc2006200bc0c124c1003e014809d001d004e1748213064e025a007c00700a1000e007800d0006041400180070009003e0038003001e00bc853400f800642ec00795472186004c8678da905464342009d0d32192550c851400f800e000c8668007258a0036003802f0122093c007807b283a01f462240038006001c0324003aa8e002400680030026005c8554013801242b2006d547003e006c0048013001249b402a8009006243dc006928701aa00fa00fd547001249e40049285002f0024036401180120412007c007005e0cb4a36400d8b9a01aa005c007001a00ba003c00b000e045a005d295000f001c007800b05c6182c06380348017003c006800b00024942007c00f05c6002c00092d0801f002c00092d1001e002c00380112622046caa3931324824c3c0b9806e801f4bec0058001000e004420492d126220994989924101024c3a005c00b00fe4ae4305800b001e4b440058070801f001c01a82e300fe031c970400b80fe002a003c061009e001c30d804f002e018c003c00701120c54008807f07360ecc1114007807a001c1939270800f013c171803d000e031c010808500cd001e171801100fe008c00393ff001e005c07682ad003e0b2418195770406072407080a50089003e17481a4800f001c22b800f0082199c0134041802e004401187eb0fa652ac00f80950af6036c101869d060a038478c81f0804f0044011865b266e4d2c34d86e51e32125a00fc017047a52ac04a40078082001c01e82e324da031c9764007807a551c00a948705d21d74049804b003e0d540478c4b0aaa001a00fc03d002a1d74008807f00e601bc02b85a1003e4744138910e803f141c00f80c7241500463398409002219840138265009100ee868844325e5009e339840900221984004803b25a21ddc19780271e6d00ee008800925a200ec3bb832f01c9004604192510ce61024a3480170022199c04c83f100ea014c11b825300860cc494c407585da021c18080fb28023c640b24053802e026416495770406004433382ed007a55e403a80e1008a34ec30984d309ea07c4029929881330f6494c409787d6) (q (ReplayFast.packedGroup 3 0xd5403c805b28fa09bc98440038022000400180091e6e4c22004cf37000e01bc00c800d0e5614f4004800f089e001400a801d007626341324015802a00ac868930f110e0432004c3e1001219b480e93e280270064006801a80070044000801f0006004c0108f37222d008600182e905c601e401193e3012a0ad4a0c808b0c4e19b40098019004a008479b91d0804300542948027011a008423e805f1d3e490a013c01526164c1c986805d247d009603b802d2611008600392fb25f20ce40d280208047001c98180031e6d00863c186ff01a21a7200fc0110002000c00c800d05c6007c79b801b801e008475a90d12622) (ReplayFast.packedGroup 1 0x400880030016001c00c8004800f0b8c0094003800200440018017000e19b400682e905c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34740 : (runProg 6 (evenMask 217) (s34740,get4 s34740 0) p34740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h73 h77 h89 h95 h98 h116 h121
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,Z6586,(R u1 Z3 1)⟩,⟨(R Z772 u77 77),Z4778,Z7339,(R Z772 u77 77)⟩,⟨(R u96 Z1657 96),Z5239,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z5816,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z244 u77 77),Z3645,Z6714,(R Z244 u77 77)⟩,⟨(R Z1093 u81 81),Z4904,(R (R Z7541 u18 18) u54 54),(R Z1093 u81 81)⟩,⟨(R u34 Z1937 34),Z5362,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2725 113),Z6065,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z391,Z3868,(R (R Z6956 u18 18) u58 58),Z391⟩,⟨(R u96 Z1241 96),Z5014,(R Z7816 u58 58),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z5476,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R (R Z6212 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4468,Z7181,Z567⟩,⟨(R u96 Z1452 96),Z5117,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z5610,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3201,(R Z6374 u18 18),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,Z6614,(R u1 Z90 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4802,(R (R (R Z7408 u18 18) u58 58) u77 77),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z5265,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z5849,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z283,Z3677,(R (R Z6779 u18 18) u77 77),Z283⟩,⟨Z1134,Z4923,(R (R (R Z7558 u18 18) u54 54) u58 58),Z1134⟩,⟨Z1977,Z5389,Z1977,Z1977⟩,⟨Z2795,Z6102,Z2795,Z2795⟩⟩,⟨⟨Z471,Z3884,(R Z7039 u18 18),Z471⟩,⟨(R u89 Z1335 89),Z5053,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u34 Z2138 34),Z5514,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z3046 u121 121),Z6260,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z617,Z4636,(R Z7207 u18 18),Z617⟩,⟨(R u32 Z1522 32),Z5145,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z5687,Z2295,Z2295⟩,⟨(R Z3261 u95 95),Z6413,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨Z159,Z3512,Z6646,Z159⟩,⟨(R (R Z988 u67 67) u81 81),Z4828,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z5951,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z321,Z3741,(R Z6826 u58 58),Z321⟩,⟨Z1173,Z4942,(R Z7609 u58 58),Z1173⟩,⟨Z2015,Z5420,Z2015,Z2015⟩,⟨Z2828,Z6138,Z2828,Z2828⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4084,(R Z7080 u77 77),(R (R Z510 u66 66) u73 73)⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨(R Z2188 u98 98),Z5544,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3105,(R Z6300 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z644,Z4740,(R (R Z7259 u52 52) u116 116),Z644⟩,⟨(R u96 Z1560 96),Z5170,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z5731,Z2332,Z2332⟩,⟨Z3323,(R Z6437 u58 58),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3566,(R Z6674 u54 54),(R u1 Z195 1)⟩,⟨Z1044,Z4861,(R (R (R Z7506 u18 18) u52 52) u116 116),Z1044⟩,⟨(R (R Z1897 u33 33) u53 53),Z5330,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6014,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨(R Z351 u67 67),Z3829,(R Z6918 u18 18),(R Z351 u67 67)⟩,⟨Z1201,Z4972,(R (R (R Z7675 u52 52) u58 58) u116 116),Z1201⟩,⟨(R u48 Z2035 48),Z5445,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2869,Z6168,Z2869,Z2869⟩⟩,⟨⟨Z533,Z4220,Z7103,Z533⟩,⟨(R u32 Z1414 32),Z5096,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨(R Z3153 u121 121),(R Z6336 u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4758,(R Z7308 u18 18),(R Z721 u77 77)⟩,⟨(R u32 Z1634 32),Z5203,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z5768,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3373,Z6480,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z6598,(R u1 Z9 1)⟩,⟨Z777,Z4785,(R (R Z7384 u52 52) u116 116),Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5249,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z5824,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z262,Z3654,(R Z6733 u77 77),Z262⟩,⟨(R (R Z1117 u18 18) u54 54),Z4909,(R (R (R Z7546 u18 18) u52 52) u116 116),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1954,Z5373,Z1954,Z1954⟩,⟨Z2768,Z6076,Z2768,Z2768⟩⟩,⟨⟨Z403,Z3872,(R (R Z6976 u52 52) u116 116),Z403⟩,⟨(R u96 Z1247 96),Z5019,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R u96 Z1247 96)⟩,⟨Z2084,Z5482,Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6221 u58 58),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z580,Z4556,(R (R Z7188 u18 18) u77 77),Z580⟩,⟨Z1466,Z5131,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z5624,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3208,(R (R Z6381 u18 18) u54 54),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z6622,(R u1 Z100 1)⟩,⟨(R Z957 u17 17),Z4806,(R Z7416 u77 77),(R Z957 u17 17)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5271,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z5856,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3688,(R Z6794 u18 18),Z293⟩,⟨Z1140,Z4927,(R Z7562 u18 18),Z1140⟩,⟨Z1990,Z5395,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6109 u77 77),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z3980,(R Z7050 u58 58),Z478⟩,⟨(R u89 Z1339 89),Z5059,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u34 Z2145 34),Z5523,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3051 u121 121),Z6266,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z622,Z4664,(R (R Z7212 u18 18) u58 58),Z622⟩,⟨(R u32 Z1532 32),Z5149,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z5706,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6420,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z164,Z3521,Z6652,Z164⟩,⟨(R (R Z1015 u18 18) u52 52),Z4833,(R Z7489 u18 18),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨(R u112 Z2478 112),Z5962,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z328,Z3760,(R (R Z6857 u52 52) u116 116),Z328⟩,⟨Z1180,Z4946,(R Z7615 u58 58),Z1180⟩,⟨Z2019,Z5426,Z2019,Z2019⟩,⟨Z2832,(R (R Z6146 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z515,Z4104,(R Z7086 u18 18),Z515⟩,⟨(R Z1383 u25 25),Z5078,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2205,Z5552,Z2205,Z2205⟩,⟨Z3121,(R Z6316 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z678,Z4744,Z7274,Z678⟩,⟨(R u32 Z1575 32),Z5178,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,Z5741,Z2342,Z2342⟩,⟨Z3327,Z6446,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3578,(R Z6684 u54 54),(R u1 Z205 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4868,(R Z7510 u18 18),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1907,Z5335,Z1907,Z1907⟩,⟨(R u113 Z2615 113),Z6037,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z3854,(R Z6934 u77 77),Z356⟩,⟨(R u32 Z1210 32),Z4982,Z7683,(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z5456,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,(R Z6178 u18 18),Z2890,Z2890⟩⟩,⟨⟨Z537,Z4276,(R (R Z7146 u52 52) u116 116),Z537⟩,⟨(R u32 Z1424 32),Z5103,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,Z5586,Z2236,Z2236⟩,⟨(R Z3157 u121 121),(R Z6344 u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z736,Z4762,(R (R (R Z7314 u18 18) u52 52) u116 116),Z736⟩,⟨(R u32 Z1639 32),Z5213,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z5777,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,Z6569,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3439,Z6603,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4791,Z7394,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5256,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2428 112),Z5830,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z268,Z3661,(R (R Z6742 u52 52) u116 116),Z268⟩,⟨Z1124,Z4913,(R Z7550 u18 18),Z1124⟩,⟨Z1966,Z5377,Z1966,Z1966⟩,⟨Z2776,(R Z6081 u54 54),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z411 1),Z3876,(R Z7011 u54 54),(R u1 Z411 1)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5024,(R (R (R Z7840 u52 52) u58 58) u116 116),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5493,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3032,(R Z6236 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z593,Z4572,(R (R Z7197 u54 54) u77 77),Z593⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z5649,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R Z6386 u18 18),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z6628,(R u1 Z104 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4815,(R (R Z7431 u58 58) u77 77),(R (R Z962 u17 17) u51 51)⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨(R u48 Z2464 48),Z5865,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3704,(R (R (R Z6800 u18 18) u52 52) u116 116),(R Z298 u66 66)⟩,⟨Z1145,Z4931,(R Z7566 u18 18),Z1145⟩,⟨Z2001,Z5401,Z2001,Z2001⟩,⟨Z2816,(R Z6114 u18 18),Z2816,Z2816⟩⟩,⟨⟨Z484,Z4024,Z7059,Z484⟩,⟨(R u89 Z1343 89),Z5063,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2168,Z5534,Z2168,Z2168⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z6274 u54 54),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z630,Z4732,Z7220,Z630⟩,⟨(R u96 Z1546 96),Z5155,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,Z5718,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6426 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3528,(R (R Z6658 u52 52) u116 116),Z186⟩,⟨Z1021,Z4842,(R (R (R Z7495 u18 18) u52 52) u116 116),Z1021⟩,⟨(R (R Z1868 u98 98) u116 116),Z5317,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),Z5978,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z335,Z3764,(R (R (R Z6871 u52 52) u58 58) u116 116),Z335⟩,⟨Z1187,Z4956,(R (R (R Z7620 u52 52) u58 58) u116 116),Z1187⟩,⟨Z2023,Z5433,Z2023,Z2023⟩,⟨Z2836,(R Z6152 u54 54),Z2836,Z2836⟩⟩,⟨⟨Z520,Z4156,(R Z7091 u18 18),Z520⟩,⟨(R u89 Z1390 89),Z5082,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2217,Z5560,Z2217,Z2217⟩,⟨Z3134,(R Z6322 u77 77),Z3134,Z3134⟩⟩,⟨⟨Z695,Z4749,(R (R (R Z7280 u52 52) u58 58) u116 116),Z695⟩,⟨(R u32 Z1579 32),Z5184,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2346 u77 77),Z5745,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3335,Z6462,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3616,(R Z6690 u58 58),(R u1 Z212 1)⟩,⟨Z1071,Z4878,(R (R (R Z7533 u18 18) u52 52) u116 116),Z1071⟩,⟨Z1919,Z5344,Z1919,Z1919⟩,⟨(R u113 Z2708 113),(R Z6042 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3858,(R Z6946 u18 18),Z366⟩,⟨(R u32 Z1218 32),Z4994,(R (R Z7783 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z5462,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z6186,Z2985,Z2985⟩⟩,⟨⟨Z548,Z4332,(R (R (R Z7160 u52 52) u58 58) u116 116),Z548⟩,⟨(R u32 Z1431 32),Z5107,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,Z5597,Z2240,Z2240⟩,⟨(R Z3181 u58 58),(R Z6350 u18 18),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z740,Z4769,(R Z7318 u18 18),Z740⟩,⟨(R u96 Z1649 96),Z5225,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z5788,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,Z6576,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3446,(R Z6609 u54 54),(R u1 Z40 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4797,(R (R Z7404 u18 18) u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 Z1730 34),Z5261,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2432 112),Z5837,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z276,Z3668,(R (R Z6758 u52 52) u116 116),Z276⟩,⟨Z1128,Z4917,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z1128⟩,⟨(R Z1973 u98 98),Z5382,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2783 u114 114),Z6088,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R (R Z7028 u54 54) u58 58),(R u1 Z424 1)⟩,⟨Z1307,Z5036,(R Z7850 u58 58),Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),Z5502,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3042,Z6244,Z3042,Z3042⟩⟩,⟨⟨Z605,Z4596,(R Z7201 u77 77),Z605⟩,⟨(R u89 Z1510 89),Z5141,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2285 112),Z5671,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R Z6398 u18 18),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z150,Z3506,(R Z6636 u54 54),Z150⟩,⟨Z980,Z4819,(R (R (R Z7462 u52 52) u77 77) u116 116),Z980⟩,⟨(R Z1813 u67 67),Z5292,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2469 48),Z5883,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3715,(R Z6805 u18 18),Z308⟩,⟨Z1160,Z4935,(R (R Z7572 u52 52) u116 116),Z1160⟩,⟨Z2007,Z5411,Z2007,Z2007⟩,⟨Z2821,Z6133,Z2821,Z2821⟩⟩,⟨⟨Z504,Z4056,Z7064,Z504⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨(R Z2184 u98 98),Z5540,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3100 u116 116),Z6290,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z637,Z4736,Z7234,Z637⟩,⟨(R u96 Z1556 96),Z5164,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,Z5725,Z2319,Z2319⟩,⟨Z3319,(R Z6432 u54 54),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3540,(R (R Z6668 u52 52) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1037 u116 116),Z4853,(R Z7500 u18 18),(R Z1037 u116 116)⟩,⟨Z1873,Z5322,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z6002,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z342,Z3823,Z6897,Z342⟩,⟨(R Z1196 u95 95),Z4967,(R Z7657 u58 58),(R Z1196 u95 95)⟩,⟨Z2027,Z5438,Z2027,Z2027⟩,⟨Z2840,(R Z6160 u58 58),Z2840,Z2840⟩⟩,⟨⟨Z529,Z4172,Z7095,Z529⟩,⟨(R u89 Z1402 89),Z5091,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2226,Z5565,Z2226,Z2226⟩,⟨Z3146,(R (R (R Z6328 u52 52) u77 77) u116 116),Z3146,Z3146⟩⟩,⟨⟨Z717,Z4753,(R (R (R Z7301 u52 52) u77 77) u116 116),Z717⟩,⟨(R u32 Z1628 32),Z5192,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z5754,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R (R Z6472 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R Z6705 u58 58),(R u65 Z227 65)⟩,⟨Z1088,Z4888,(R Z7537 u18 18),Z1088⟩,⟨Z1924,Z5353,Z1924,Z1924⟩,⟨(R u113 Z2718 113),(R Z6048 u18 18),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z3862,(R Z6952 u18 18),Z380⟩,⟨(R u96 Z1232 96),Z5001,(R (R (R Z7803 u52 52) u54 54) u116 116),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z5467,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6202,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z561 u73 73),Z4400,Z7175,(R Z561 u73 73)⟩,⟨(R u96 Z1445 96),Z5111,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z5603,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3190,(R Z6366 u18 18),Z3190,Z3190⟩⟩,⟨⟨Z747,Z4774,Z7328,Z747⟩,⟨(R u96 Z1653 96),Z5230,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z5797,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R Z6581 u54 54),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,Z6588,(R u1 Z4 1)⟩,⟨(R (R Z773 u77 77) u95 95),Z4779,Z7362,(R (R Z773 u77 77) u95 95)⟩,⟨(R u96 (R Z1658 u95 95) 96),Z5242,(R u96 (R Z1658 u95 95) 96),(R u96 (R Z1658 u95 95) 96)⟩,⟨(R u48 Z2404 48),Z5818,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z247,Z3647,(R Z6717 u18 18),Z247⟩,⟨(R Z1094 u81 81),Z4905,(R Z7542 u18 18),(R Z1094 u81 81)⟩,⟨(R u34 Z1942 34),Z5364,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2726 113),Z6066,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z3869,(R Z6957 u18 18),Z392⟩,⟨(R u96 Z1242 96),Z5015,(R (R (R Z7820 u52 52) u58 58) u116 116),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z5477,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R Z6214 u54 54),Z3006,Z3006⟩⟩,⟨⟨Z569,Z4488,(R Z7183 u54 54),Z569⟩,⟨(R u96 Z1456 96),Z5122,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z5611,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3202,(R (R (R Z6377 u18 18) u52 52) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z6616,(R u1 Z91 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4803,(R (R Z7409 u18 18) u77 77),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1770,Z5266,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z5852,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z287,Z3683,(R (R (R Z6787 u52 52) u77 77) u116 116),Z287⟩,⟨Z1137,Z4924,(R (R Z7559 u18 18) u54 54),Z1137⟩,⟨Z1987,Z5390,Z1987,Z1987⟩,⟨Z2796,Z6104,Z2796,Z2796⟩⟩,⟨⟨Z472,Z3885,(R (R Z7047 u52 52) u116 116),Z472⟩,⟨(R u89 Z1336 89),Z5056,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2140,Z5516,Z2140,Z2140⟩,⟨(R Z3047 u121 121),Z6261,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z619,Z4648,(R Z7208 u18 18),Z619⟩,⟨(R u32 Z1523 32),Z5146,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z5692,Z2300,Z2300⟩,⟨(R Z3262 u95 95),Z6414,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨Z160,Z3514,Z6648,Z160⟩,⟨Z989,Z4829,(R (R (R Z7478 u52 52) u77 77) u116 116),Z989⟩,⟨(R u34 Z1822 34),Z5304,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2475 112),Z5954,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z322,Z3756,(R (R Z6850 u52 52) u116 116),Z322⟩,⟨Z1175,Z4943,Z7611,Z1175⟩,⟨Z2016,Z5421,Z2016,Z2016⟩,⟨Z2829,Z6140,Z2829,Z2829⟩⟩,⟨⟨(R Z511 u66 66),Z4088,(R Z7081 u77 77),(R Z511 u66 66)⟩,⟨Z1380,Z5072,Z1380,Z1380⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨Z3108,(R Z6302 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4741,Z7264,Z671⟩,⟨(R u96 Z1561 96),Z5171,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z5732,Z2333,Z2333⟩,⟨Z3324,(R Z6438 u58 58),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3568,(R Z6676 u54 54),(R u1 Z199 1)⟩,⟨Z1056,Z4862,(R (R Z7507 u18 18) u54 54),Z1056⟩,⟨Z1899,Z5331,Z1899,Z1899⟩,⟨(R u113 Z2612 113),Z6030,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3830,Z6928,(R Z352 u67 67)⟩,⟨(R u32 Z1203 32),Z4973,(R Z7678 u54 54),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z5446,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2870,Z6170,Z2870,Z2870⟩⟩,⟨⟨Z534,Z4228,(R (R Z7112 u52 52) u116 116),Z534⟩,⟨(R u32 Z1418 32),Z5097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,Z5579,Z2231,Z2231⟩,⟨(R Z3154 u121 121),(R (R Z6338 u58 58) u77 77),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z723,Z4759,(R Z7311 u18 18),Z723⟩,⟨(R u32 Z1636 32),Z5208,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z5770,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z6482 u58 58),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z6600,(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4786,(R (R (R Z7385 u52 52) u58 58) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1723 34),Z5250,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2408 48),Z5826,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z263,Z3656,(R Z6734 u18 18),Z263⟩,⟨(R Z1119 u54 54),Z4910,(R (R Z7547 u18 18) u54 54),(R Z1119 u54 54)⟩,⟨Z1958,Z5374,Z1958,Z1958⟩,⟨Z2770,(R (R Z6077 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z404,Z3873,(R Z6979 u58 58),Z404⟩,⟨Z1250,Z5020,(R (R (R Z7835 u52 52) u54 54) u116 116),Z1250⟩,⟨(R (R Z2104 u33 33) u57 57),Z5483,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6222 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4560,(R Z7189 u77 77),Z588⟩,⟨Z1474,Z5132,Z1474,Z1474⟩,⟨(R u112 Z2269 112),Z5627,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3210,(R (R Z6382 u18 18) u54 54),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z6624,(R u1 Z101 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4807,(R (R (R Z7417 u52 52) u77 77) u116 116),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5272,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z5859,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3699,(R Z6797 u18 18),(R Z294 u66 66)⟩,⟨Z1141,Z4928,(R Z7563 u18 18),Z1141⟩,⟨Z1993,Z5396,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6110 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z480,Z3984,(R Z7054 u18 18),Z480⟩,⟨(R u89 Z1340 89),Z5060,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2159 u58 58),Z5524,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3052,Z6268,Z3052,Z3052⟩⟩,⟨⟨Z624,Z4676,(R Z7213 u18 18),Z624⟩,⟨(R u32 Z1533 32),Z5150,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,Z5707,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6422,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z165,Z3522,(R (R (R Z6654 u52 52) u54 54) u116 116),Z165⟩,⟨Z1016,Z4837,(R Z7492 u18 18),Z1016⟩,⟨(R (R Z1865 u98 98) u116 116),Z5312,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2479 112),Z5966,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z329,Z3761,(R Z6860 u58 58),Z329⟩,⟨Z1181,Z4951,Z7617,Z1181⟩,⟨Z2020,Z5427,Z2020,Z2020⟩,⟨Z2833,(R (R Z6148 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z517,Z4124,(R Z7087 u18 18),Z517⟩,⟨Z1385,Z5079,Z1385,Z1385⟩,⟨Z2209,Z5554,Z2209,Z2209⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6317 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z679,Z4745,(R Z7275 u58 58),Z679⟩,⟨(R u32 Z1576 32),Z5181,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2343 u77 77),Z5742,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3328,Z6448,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3613,(R Z6685 u54 54),(R u1 Z206 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4871,(R Z7511 u18 18),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1912,Z5339,Z1912,Z1912⟩,⟨(R u113 Z2616 113),Z6038,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3855,(R Z6939 u77 77),Z357⟩,⟨(R u32 Z1212 32),Z4984,Z7684,(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z5457,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2891 u116 116),(R Z6180 u18 18),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z538,Z4280,(R Z7149 u58 58),Z538⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,Z5588,Z2237,Z2237⟩,⟨Z3158,(R Z6346 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4763,(R (R Z7315 u18 18) u54 54),Z737⟩,⟨(R u32 Z1640 32),Z5214,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z5778,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3386,Z6570,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3441,Z6604,(R u1 Z36 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4792,(R (R Z7398 u18 18) u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1727 34),Z5258,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2429 112),Z5831,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z269,Z3663,(R Z6743 u54 54),Z269⟩,⟨Z1125,Z4914,(R Z7551 u18 18),Z1125⟩,⟨Z1970,Z5378,Z1970,Z1970⟩,⟨Z2780,(R Z6082 u54 54),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z415 1),Z3877,(R Z7013 u58 58),(R u1 Z415 1)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5028,(R (R (R Z7841 u52 52) u58 58) u116 116),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5497,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3033,(R Z6237 u18 18),Z3033,Z3033⟩⟩,⟨⟨Z594,Z4576,(R Z7198 u77 77),Z594⟩,⟨Z1486,Z5138,Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z5658,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R (R Z6390 u18 18) u58 58),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R (R Z6630 u52 52) u116 116),Z141⟩,⟨Z967,Z4816,(R Z7432 u77 77),Z967⟩,⟨Z1799,Z5287,Z1799,Z1799⟩,⟨(R u48 Z2465 48),Z5870,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3706,(R Z6802 u18 18),(R Z299 u66 66)⟩,⟨Z1147,Z4932,Z7569,Z1147⟩,⟨Z2002,Z5402,Z2002,Z2002⟩,⟨Z2818,Z6118,Z2818,Z2818⟩⟩,⟨⟨Z497,Z4028,Z7060,Z497⟩,⟨Z1347,Z5064,Z1347,Z1347⟩,⟨Z2169,Z5536,Z2169,Z2169⟩,⟨Z3081,(R Z6284 u58 58),Z3081,Z3081⟩⟩,⟨⟨Z631,Z4733,Z7223,Z631⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z5720,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6427 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3530,(R (R Z6660 u52 52) u116 116),Z187⟩,⟨Z1023,Z4848,(R (R Z7496 u18 18) u54 54),Z1023⟩,⟨(R Z1869 u116 116),Z5318,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2483 112),Z5982,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z336,Z3820,(R (R Z6872 u52 52) u116 116),Z336⟩,⟨Z1190,Z4957,(R (R Z7621 u52 52) u116 116),Z1190⟩,⟨Z2024,Z5434,Z2024,Z2024⟩,⟨Z2837,Z6154,Z2837,Z2837⟩⟩,⟨⟨Z521,Z4160,(R (R Z7092 u18 18) u58 58),Z521⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨Z2218,Z5561,Z2218,Z2218⟩,⟨Z3135,(R Z6324 u77 77),Z3135,Z3135⟩⟩,⟨⟨Z697,Z4750,(R (R Z7284 u54 54) u58 58),Z697⟩,⟨(R u32 Z1580 32),Z5185,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2347 u77 77),Z5746,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3337,Z6466,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3617,Z6696,(R u1 Z213 1)⟩,⟨Z1076,Z4882,(R (R Z7534 u18 18) u54 54),Z1076⟩,⟨Z1920,Z5345,Z1920,Z1920⟩,⟨(R u113 Z2712 113),(R Z6044 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z377,Z3859,(R Z6947 u18 18),Z377⟩,⟨(R u32 Z1219 32),Z4995,(R (R (R Z7784 u52 52) u58 58) u116 116),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z5464,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6188,Z2988,Z2988⟩⟩,⟨⟨Z557,Z4384,(R (R Z7162 u52 52) u116 116),Z557⟩,⟨(R u32 Z1432 32),Z5108,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,Z5598,Z2241,Z2241⟩,⟨(R Z3182 u54 54),(R Z6351 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z744,Z4770,(R Z7319 u18 18),Z744⟩,⟨(R u96 Z1650 96),Z5226,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z5791,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,(R (R Z6577 u52 52) u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3447,(R Z6610 u54 54),(R u34 (R u1 Z42 1) 34)⟩,⟨Z920,Z4798,(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116),Z920⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5262,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2433 112),Z5841,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z277,Z3670,(R Z6765 u18 18),Z277⟩,⟨Z1130,Z4920,(R (R (R Z7555 u18 18) u52 52) u116 116),Z1130⟩,⟨Z1974,Z5383,Z1974,Z1974⟩,⟨(R Z2785 u114 114),(R Z6092 u58 58),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z459,Z3881,(R Z7031 u58 58),Z459⟩,⟨(R (R Z1328 u18 18) u25 25),Z5041,Z7851,(R (R Z1328 u18 18) u25 25)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5505,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3043,Z6246,Z3043,Z3043⟩⟩,⟨⟨Z612,Z4604,(R Z7202 u18 18),Z612⟩,⟨(R (R Z1516 u77 77) u95 95),Z5142,(R (R Z1516 u77 77) u95 95),(R (R Z1516 u77 77) u95 95)⟩,⟨(R u112 Z2286 112),Z5673,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3251,(R Z6400 u18 18),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z151,Z3508,Z6640,Z151⟩,⟨(R (R Z983 u67 67) u81 81),Z4821,(R (R Z7465 u58 58) u77 77),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z5293,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2471 48),Z5887,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3716,(R (R Z6812 u52 52) u116 116),Z309⟩,⟨Z1161,Z4936,(R (R Z7599 u52 52) u116 116),Z1161⟩,⟨Z2009,Z5413,Z2009,Z2009⟩,⟨Z2822,Z6134,Z2822,Z2822⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4064,Z7066,(R (R Z506 u66 66) u73 73)⟩,⟨Z1353,Z5068,Z1353,Z1353⟩,⟨Z2185,Z5541,Z2185,Z2185⟩,⟨Z3101,(R (R Z6293 u18 18) u77 77),Z3101,Z3101⟩⟩,⟨⟨Z639,Z4737,(R Z7235 u58 58),Z639⟩,⟨(R u96 Z1557 96),Z5166,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,Z5727,Z2326,Z2326⟩,⟨Z3320,Z6433,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3542,(R (R Z6670 u52 52) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1040 u116 116),Z4854,(R Z7503 u18 18),(R Z1040 u116 116)⟩,⟨(R Z1893 u33 33),Z5326,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2511 113),(R (R Z6006 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3825,(R Z6903 u18 18),(R Z347 u67 67)⟩,⟨(R Z1198 u95 95),Z4969,(R (R Z7661 u52 52) u116 116),(R Z1198 u95 95)⟩,⟨Z2028,Z5442,Z2028,Z2028⟩,⟨(R (R Z2861 u52 52) u54 54),Z6162,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z530,Z4204,Z7098,Z530⟩,⟨Z1406,Z5092,Z1406,Z1406⟩,⟨Z2227,Z5566,Z2227,Z2227⟩,⟨Z3147,(R (R Z6330 u54 54) u77 77),Z3147,Z3147⟩⟩,⟨⟨(R Z718 u77 77),Z4754,(R (R Z7302 u54 54) u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1629 32),Z5196,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z5764,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z6474 u54 54),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3632,(R Z6706 u58 58),(R u65 Z232 65)⟩,⟨(R Z1089 u81 81),Z4892,(R Z7538 u18 18),(R Z1089 u81 81)⟩,⟨Z1928,Z5354,Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z6049,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z3863,(R (R (R Z6953 u18 18) u52 52) u116 116),Z382⟩,⟨(R u96 Z1235 96),Z5007,(R (R (R Z7805 u52 52) u58 58) u116 116),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z5472,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6206,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4432,Z7176,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5113,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z5607,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,(R Z6369 u18 18),Z3191,Z3191⟩⟩,⟨⟨Z749,Z4775,Z7336,Z749⟩,⟨(R u96 Z1654 96),Z5231,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z5801,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,(R Z6582 u54 54),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,Z6594,(R u1 Z5 1)⟩,⟨(R (R Z774 u77 77) u95 95),Z4782,(R (R Z7364 u52 52) u116 116),(R (R Z774 u77 77) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z5822,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z258,Z3649,(R (R Z6725 u52 52) u116 116),Z258⟩,⟨Z1095,Z4906,(R Z7544 u18 18),Z1095⟩,⟨(R Z1948 u54 54),Z5365,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2731,Z6070,Z2731,Z2731⟩⟩,⟨⟨Z398,Z3870,(R Z6958 u18 18),Z398⟩,⟨(R u96 Z1244 96),Z5016,(R Z7827 u58 58),(R u96 Z1244 96)⟩,⟨Z2079,Z5480,Z2079,Z2079⟩,⟨Z3009,(R Z6216 u54 54),Z3009,Z3009⟩⟩,⟨⟨Z573,Z4492,Z7184,Z573⟩,⟨(R u96 Z1457 96),Z5127,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z5616,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3206,(R (R (R Z6378 u18 18) u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R Z6618 u58 58),(R u1 Z92 1)⟩,⟨Z936,Z4804,(R (R Z7410 u18 18) u77 77),Z936⟩,⟨Z1772,Z5267,Z1772,Z1772⟩,⟨Z2453,Z5853,Z2453,Z2453⟩⟩,⟨⟨Z288,Z3684,(R (R Z6790 u58 58) u77 77),Z288⟩,⟨Z1138,Z4925,(R (R Z7560 u18 18) u54 54),Z1138⟩,⟨Z1988,Z5392,Z1988,Z1988⟩,⟨Z2797,Z6105,Z2797,Z2797⟩⟩,⟨⟨Z475,Z3886,(R Z7048 u54 54),Z475⟩,⟨(R u89 Z1337 89),Z5057,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u34 Z2141 34),Z5520,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3048 u121 121),Z6262,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z620,Z4652,(R (R (R Z7209 u18 18) u52 52) u116 116),Z620⟩,⟨(R u32 Z1530 32),Z5147,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,Z5697,Z2304,Z2304⟩,⟨Z3264,Z6417,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3515,Z6649,Z161⟩,⟨(R Z1010 u18 18),Z4831,(R (R Z7483 u58 58) u77 77),(R Z1010 u18 18)⟩,⟨(R Z1843 u52 52),Z5305,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2476 112),Z5956,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z323,Z3758,(R Z6851 u54 54),Z323⟩,⟨Z1177,Z4944,(R (R Z7612 u52 52) u116 116),Z1177⟩,⟨Z2017,Z5422,Z2017,Z2017⟩,⟨Z2830,Z6142,Z2830,Z2830⟩⟩,⟨⟨Z512,Z4092,(R Z7082 u18 18),Z512⟩,⟨(R Z1381 u25 25),Z5073,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2203,Z5550,Z2203,Z2203⟩,⟨Z3109,(R Z6313 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z676,Z4742,Z7265,Z676⟩,⟨(R u32 Z1573 32),Z5172,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z5733,Z2335,Z2335⟩,⟨Z3325,(R Z6440 u58 58),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3572,(R (R Z6680 u54 54) u58 58),(R u1 Z200 1)⟩,⟨(R Z1063 u17 17),Z4863,(R Z7508 u18 18),(R Z1063 u17 17)⟩,⟨Z1901,Z5332,Z1901,Z1901⟩,⟨(R u113 Z2613 113),Z6034,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3831,Z6930,Z353⟩,⟨(R u32 Z1206 32),Z4978,(R (R Z7679 u54 54) u58 58),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z5447,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2882,(R Z6174 u77 77),Z2882,Z2882⟩⟩,⟨⟨Z535,Z4232,Z7114,Z535⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2234,Z5580,Z2234,Z2234⟩,⟨Z3155,(R (R Z6340 u58 58) u77 77),Z3155,Z3155⟩⟩,⟨⟨Z724,Z4760,(R Z7312 u18 18),Z724⟩,⟨(R u32 Z1637 32),Z5211,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z5772,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3376,Z6486,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3436,Z6601,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4789,(R (R Z7387 u52 52) u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5251,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2409 48),Z5827,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z265,Z3658,Z6739,Z265⟩,⟨(R (R Z1121 u18 18) u54 54),Z4911,(R Z7548 u18 18),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1959,Z5375,Z1959,Z1959⟩,⟨Z2774,(R (R Z6078 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z405,Z3874,Z6981,Z405⟩,⟨(R u89 Z1281 89),Z5021,(R (R (R Z7836 u52 52) u54 54) u116 116),(R u89 Z1281 89)⟩,⟨(R Z2105 u33 33),Z5487,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3030,Z6230,Z3030,Z3030⟩⟩,⟨⟨Z590,Z4564,(R Z7190 u77 77),Z590⟩,⟨Z1476,Z5133,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z5631,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R (R Z6384 u18 18) u54 54),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,Z6625,(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4812,(R Z7422 u77 77),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5277,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z5862,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3701,(R Z6798 u18 18),(R Z295 u66 66)⟩,⟨Z1142,Z4929,(R (R Z7564 u18 18) u58 58),Z1142⟩,⟨Z1996,Z5397,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6112 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z481,Z4012,Z7055,Z481⟩,⟨(R u89 Z1341 89),Z5061,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2165,Z5525,Z2165,Z2165⟩,⟨(R Z3075 u58 58),(R (R Z6270 u52 52) u116 116),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z625,Z4708,(R Z7214 u18 18),Z625⟩,⟨(R u32 Z1534 32),Z5151,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,Z5710,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6424,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3524,(R (R (R Z6656 u52 52) u54 54) u116 116),Z184⟩,⟨Z1017,Z4839,(R Z7493 u18 18),Z1017⟩,⟨(R Z1866 u98 98),Z5313,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2480 112),(R Z5970 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z330,Z3762,(R (R Z6863 u52 52) u116 116),Z330⟩,⟨Z1184,Z4952,(R (R (R Z7618 u52 52) u54 54) u116 116),Z1184⟩,⟨Z2021,Z5430,Z2021,Z2021⟩,⟨Z2834,(R Z6149 u54 54),Z2834,Z2834⟩⟩,⟨⟨Z518,Z4148,(R Z7088 u18 18),Z518⟩,⟨(R u89 Z1388 89),Z5080,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2212,Z5558,Z2212,Z2212⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6318 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4746,(R (R (R Z7278 u52 52) u54 54) u116 116),Z680⟩,⟨(R u32 Z1577 32),Z5182,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2344 u77 77),Z5743,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3331,Z6458,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3614,(R Z6686 u54 54),(R u1 Z207 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4875,(R Z7531 u18 18),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1917,Z5342,Z1917,Z1917⟩,⟨(R u113 Z2617 113),Z6040,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3856,(R (R (R Z6940 u52 52) u77 77) u116 116),Z359⟩,⟨(R u32 Z1215 32),Z4992,(R Z7773 u58 58),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z5458,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2892 u116 116),Z6182,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z544,Z4288,(R Z7155 u58 58),Z544⟩,⟨(R u32 Z1426 32),Z5105,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,Z5589,Z2238,Z2238⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6348 u77 77),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z738,Z4767,(R Z7316 u18 18),Z738⟩,⟨(R u32 Z1642 32),Z5215,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z5782,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,Z6572,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3443,(R (R Z6606 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4793,(R (R Z7402 u18 18) u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5259,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2430 112),Z5833,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z272,Z3665,(R Z6750 u18 18),Z272⟩,⟨Z1126,Z4915,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z1126⟩,⟨(R Z1971 u98 98),Z5380,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2781 u114 114),(R Z6084 u54 54),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u1 Z417 1),Z3878,(R (R (R Z7022 u52 52) u54 54) u116 116),(R u1 Z417 1)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5029,(R (R Z7847 u54 54) u58 58),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z5498,Z2110,Z2110⟩,⟨Z3034,(R Z6238 u18 18),Z3034,Z3034⟩⟩,⟨⟨Z599,Z4584,(R (R Z7199 u58 58) u77 77),Z599⟩,⟨(R u89 Z1497 89),Z5139,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z5665,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R Z6394 u18 18),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z146,Z3503,(R (R Z6632 u52 52) u116 116),Z146⟩,⟨Z969,Z4817,(R Z7433 u77 77),Z969⟩,⟨Z1808,Z5288,Z1808,Z1808⟩,⟨(R u48 Z2466 48),Z5871,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z300,Z3708,(R (R Z6803 u18 18) u58 58),Z300⟩,⟨Z1148,Z4933,Z7570,Z1148⟩,⟨Z2004,Z5404,Z2004,Z2004⟩,⟨Z2819,Z6120,Z2819,Z2819⟩⟩,⟨⟨Z498,Z4032,Z7061,Z498⟩,⟨Z1348,Z5065,Z1348,Z1348⟩,⟨Z2172,Z5537,Z2172,Z2172⟩,⟨Z3082,Z6286,Z3082,Z3082⟩⟩,⟨⟨Z633,Z4734,(R Z7224 u58 58),Z633⟩,⟨(R u96 Z1548 96),Z5159,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,Z5723,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6428 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3531,(R (R (R Z6662 u52 52) u58 58) u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨Z1027,Z4850,(R (R Z7498 u18 18) u58 58),Z1027⟩,⟨(R (R Z1870 u98 98) u116 116),Z5319,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2484 112),Z5994,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z340,Z3821,(R Z6887 u18 18),Z340⟩,⟨Z1193,Z4959,(R (R Z7622 u52 52) u116 116),Z1193⟩,⟨Z2025,Z5435,Z2025,Z2025⟩,⟨Z2838,Z6156,Z2838,Z2838⟩⟩,⟨⟨Z522,Z4164,(R Z7093 u18 18),Z522⟩,⟨(R u89 Z1400 89),Z5086,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2219,Z5563,Z2219,Z2219⟩,⟨Z3141,(R (R (R Z6325 u52 52) u77 77) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z714,Z4751,(R (R Z7293 u18 18) u77 77),Z714⟩,⟨(R u32 Z1581 32),Z5186,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z5748,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R (R Z6469 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3618,Z6698,(R u65 Z221 65)⟩,⟨Z1082,Z4883,(R Z7535 u18 18),Z1082⟩,⟨Z1922,Z5346,Z1922,Z1922⟩,⟨(R u113 Z2713 113),(R Z6045 u18 18),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z378,Z3860,(R Z6950 u18 18),Z378⟩,⟨(R u32 Z1221 32),Z4996,(R (R Z7788 u54 54) u58 58),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z5465,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,Z6197,Z2991,Z2991⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4392,(R Z7171 u58 58),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5109,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z5599,Z2242,Z2242⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6354 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z745,Z4771,(R (R Z7326 u52 52) u116 116),Z745⟩,⟨(R u96 Z1651 96),Z5227,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z5792,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R (R Z6578 u52 52) u116 116),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3449,(R Z6612 u54 54),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z931 u81 81) u114 114),Z4799,(R (R (R Z7406 u18 18) u54 54) u77 77),(R (R Z931 u81 81) u114 114)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5263,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2434 112),Z5842,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z281,Z3672,(R (R Z6773 u52 52) u116 116),Z281⟩,⟨Z1131,Z4921,(R (R (R Z7556 u18 18) u52 52) u116 116),Z1131⟩,⟨(R Z1975 u98 98),Z5384,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2786 u114 114),Z6098,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z460,Z3882,(R Z7035 u58 58),Z460⟩,⟨(R (R Z1330 u25 25) u58 58),Z5045,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5511,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3044,Z6257,Z3044,Z3044⟩⟩,⟨⟨Z614,Z4624,(R Z7203 u18 18),Z614⟩,⟨(R u32 Z1520 32),Z5143,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z5675,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3258,Z6402,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z152,Z3509,(R Z6641 u58 58),Z152⟩,⟨(R (R Z985 u67 67) u81 81),Z4822,(R (R Z7471 u58 58) u77 77),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1815 u67 67),Z5298,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2472 112),Z5903,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3719,Z6814,Z310⟩,⟨Z1164,Z4938,Z7605,Z1164⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨Z2823,Z6136,Z2823,Z2823⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4068,(R (R Z7068 u18 18) u77 77),(R (R Z507 u66 66) u73 73)⟩,⟨Z1359,Z5069,Z1359,Z1359⟩,⟨(R Z2186 u98 98),Z5542,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3103 u116 116),(R (R Z6294 u18 18) u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z640,Z4738,Z7237,Z640⟩,⟨(R u96 Z1558 96),Z5167,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,Z5728,Z2327,Z2327⟩,⟨Z3321,Z6434,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3543,(R (R Z6672 u52 52) u116 116),(R Z193 u66 66)⟩,⟨(R Z1041 u116 116),Z4859,(R Z7504 u18 18),(R Z1041 u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5327,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2513 113),(R (R Z6008 u52 52) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3827,(R Z6914 u58 58),(R Z348 u67 67)⟩,⟨(R Z1199 u95 95),Z4970,(R Z7670 u58 58),(R Z1199 u95 95)⟩,⟨Z2029,Z5443,Z2029,Z2029⟩,⟨(R Z2865 u52 52),Z6164,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z531,Z4212,Z7100,Z531⟩,⟨(R Z1411 u95 95),Z5093,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨Z3151,(R (R Z6332 u54 54) u77 77),Z3151,Z3151⟩⟩,⟨⟨(R Z719 u77 77),Z4755,(R Z7303 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1630 32),Z5201,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2359 48),Z5766,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3353,(R Z6476 u54 54),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3641,(R Z6707 u58 58),(R u65 Z233 65)⟩,⟨(R Z1090 u81 81),Z4900,(R Z7539 u18 18),(R Z1090 u81 81)⟩,⟨(R u34 Z1931 34),Z5356,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2720 113),Z6050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,Z3864,(R (R Z6954 u18 18) u54 54),Z385⟩,⟨(R u96 Z1236 96),Z5012,(R (R Z7806 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z5473,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6209 u52 52) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4436,Z7179,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5114,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z5608,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3192,(R Z6370 u18 18),Z3192,Z3192⟩⟩,⟨⟨Z768,Z4776,(R (R Z7337 u52 52) u116 116),Z768⟩,⟨(R u96 Z1655 96),Z5234,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z5807,Z2401,Z2401⟩,⟨Z3424,(R Z6584 u54 54),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z6596,(R u1 Z8 1)⟩,⟨(R Z775 u95 95),Z4784,Z7379,(R Z775 u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5248,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z5823,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z261,Z3651,Z6731,Z261⟩,⟨Z1098,Z4907,(R Z7545 u18 18),Z1098⟩,⟨Z1953,Z5368,Z1953,Z1953⟩,⟨Z2762,Z6074,Z2762,Z2762⟩⟩,⟨⟨Z401,Z3871,Z6974,Z401⟩,⟨(R u96 Z1245 96),Z5017,(R (R (R Z7833 u52 52) u54 54) u116 116),(R u96 Z1245 96)⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨Z3018,Z6218,Z3018,Z3018⟩⟩,⟨⟨Z579,Z4536,Z7186,Z579⟩,⟨(R u96 Z1458 96),Z5129,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z5620,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R (R (R Z6380 u18 18) u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R Z6620 u58 58),(R u1 Z99 1)⟩,⟨Z941,Z4805,(R Z7415 u77 77),Z941⟩,⟨Z1774,Z5269,Z1774,Z1774⟩,⟨(R u48 Z2457 48),Z5855,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z289,Z3686,(R Z6793 u18 18),Z289⟩,⟨Z1139,Z4926,(R (R Z7561 u18 18) u58 58),Z1139⟩,⟨Z1989,Z5393,Z1989,Z1989⟩,⟨Z2807,Z6106,Z2807,Z2807⟩⟩,⟨⟨Z477,Z3976,Z7049,Z477⟩,⟨(R u89 Z1338 89),Z5058,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2143,Z5522,Z2143,Z2143⟩,⟨(R Z3049 u121 121),Z6265,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z621,Z4656,(R Z7211 u18 18),Z621⟩,⟨(R u32 Z1531 32),Z5148,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z5704,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6418,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z162,Z3519,Z6650,Z162⟩,⟨(R Z1014 u52 52),Z4832,(R Z7484 u77 77),(R Z1014 u52 52)⟩,⟨Z1851,Z5306,Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z5958,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z326,Z3759,(R Z6853 u58 58),Z326⟩,⟨Z1178,Z4945,Z7614,Z1178⟩,⟨Z2018,Z5423,Z2018,Z2018⟩,⟨Z2831,(R (R Z6145 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z513,Z4096,(R Z7083 u18 18),Z513⟩,⟨(R Z1382 u25 25),Z5077,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2204,Z5551,Z2204,Z2204⟩,⟨Z3115,(R Z6314 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z677,Z4743,(R Z7269 u58 58),Z677⟩,⟨(R u32 Z1574 32),Z5173,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,Z5738,Z2338,Z2338⟩,⟨Z3326,Z6442,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3575,(R Z6682 u54 54),(R u1 Z201 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4867,(R (R Z7509 u18 18) u58 58),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1906,Z5333,Z1906,Z1906⟩,⟨(R u113 Z2614 113),Z6036,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z3852,(R (R Z6932 u18 18) u77 77),Z354⟩,⟨(R u32 Z1209 32),Z4981,(R Z7680 u54 54),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z5455,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2887 u116 116),(R Z6176 u77 77),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z536,Z4236,(R Z7142 u58 58),Z536⟩,⟨(R u32 Z1420 32),Z5101,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨(R Z3156 u121 121),(R Z6342 u77 77),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z735,Z4761,(R Z7313 u18 18),Z735⟩,⟨(R u32 Z1638 32),Z5212,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z5773,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,Z6488,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,Z6602,(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4790,(R (R Z7389 u54 54) u58 58),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1725 34),Z5253,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2411 48),Z5828,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z267,Z3660,Z6740,Z267⟩,⟨Z1122,Z4912,(R (R Z7549 u18 18) u58 58),Z1122⟩,⟨Z1960,Z5376,Z1960,Z1960⟩,⟨Z2775,(R (R Z6080 u52 52) u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z7006 u58 58),(R u1 Z408 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5023,(R (R (R Z7837 u52 52) u58 58) u116 116),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5488,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3031,(R Z6234 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z591,Z4568,(R (R (R Z7196 u52 52) u77 77) u116 116),Z591⟩,⟨Z1480,Z5136,Z1480,Z1480⟩,⟨(R u112 Z2274 112),Z5646,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z6385 u18 18),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,Z6626,(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4813,(R (R (R Z7428 u52 52) u77 77) u116 116),(R (R Z960 u17 17) u51 51)⟩,⟨Z1796,Z5280,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z5864,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3703,(R Z6799 u18 18),(R Z296 u66 66)⟩,⟨Z1143,Z4930,(R (R Z7565 u18 18) u58 58),Z1143⟩,⟨Z1998,Z5398,Z1998,Z1998⟩,⟨Z2815,(R Z6113 u18 18),Z2815,Z2815⟩⟩,⟨⟨Z483,Z4016,Z7056,Z483⟩,⟨(R u89 Z1342 89),Z5062,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2166,Z5531,Z2166,Z2166⟩,⟨(R Z3077 u52 52),(R (R Z6272 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z628,Z4720,Z7215,Z628⟩,⟨(R u32 Z1535 32),Z5153,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z5712,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6425 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3525,(R (R Z6657 u52 52) u116 116),Z185⟩,⟨Z1018,Z4840,(R Z7494 u18 18),Z1018⟩,⟨(R (R Z1867 u98 98) u116 116),Z5316,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2481 112),(R Z5974 u18 18),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z334,Z3763,(R (R Z6870 u52 52) u116 116),Z334⟩,⟨Z1186,Z4953,(R (R Z7619 u52 52) u116 116),Z1186⟩,⟨Z2022,Z5432,Z2022,Z2022⟩,⟨Z2835,(R Z6150 u54 54),Z2835,Z2835⟩⟩,⟨⟨Z519,Z4152,(R (R (R Z7089 u18 18) u52 52) u116 116),Z519⟩,⟨(R u89 Z1389 89),Z5081,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2214,Z5559,Z2214,Z2214⟩,⟨Z3133,(R Z6320 u77 77),Z3133,Z3133⟩⟩,⟨⟨Z694,Z4747,(R (R Z7279 u52 52) u116 116),Z694⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u77 77),Z5744,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3333,Z6460,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3615,(R Z6688 u54 54),(R u1 Z211 1)⟩,⟨Z1070,Z4876,(R Z7532 u18 18),Z1070⟩,⟨Z1918,Z5343,Z1918,Z1918⟩,⟨(R Z2626 u116 116),(R Z6041 u77 77),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z360,Z3857,(R (R Z6943 u58 58) u77 77),Z360⟩,⟨(R u32 Z1216 32),Z4993,(R (R (R Z7782 u52 52) u54 54) u116 116),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z5459,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z6184,Z2984,Z2984⟩⟩,⟨⟨Z545,Z4292,(R (R (R Z7158 u52 52) u54 54) u116 116),Z545⟩,⟨(R u32 Z1430 32),Z5106,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,Z5591,Z2239,Z2239⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6349 u18 18),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z739,Z4768,(R (R Z7317 u18 18) u58 58),Z739⟩,⟨(R u96 Z1648 96),Z5217,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z5785,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,Z6574,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3445,(R (R Z6608 u52 52) u116 116),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4794,(R (R Z7403 u18 18) u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5260,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2431 112),Z5834,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z275,Z3666,Z6755,Z275⟩,⟨Z1127,Z4916,(R (R (R Z7553 u18 18) u52 52) u116 116),Z1127⟩,⟨(R Z1972 u98 98),Z5381,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2782 u114 114),Z6086,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R (R (R Z7024 u52 52) u58 58) u116 116),(R u1 Z421 1)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5030,(R Z7849 u58 58),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z5501,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3035,Z6242,Z3035,Z3035⟩⟩,⟨⟨Z600,Z4588,(R Z7200 u77 77),Z600⟩,⟨(R u89 Z1499 89),Z5140,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2281 112),Z5666,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R Z6397 u18 18),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z148,Z3505,(R Z6633 u54 54),Z148⟩,⟨Z971,Z4818,(R (R (R Z7455 u52 52) u77 77) u116 116),Z971⟩,⟨Z1812,Z5291,Z1812,Z1812⟩,⟨(R u48 Z2467 48),Z5872,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z306,Z3710,(R Z6804 u18 18),Z306⟩,⟨Z1151,Z4934,Z7571,Z1151⟩,⟨Z2006,Z5406,Z2006,Z2006⟩,⟨Z2820,Z6122,Z2820,Z2820⟩⟩,⟨⟨Z501,Z4052,(R (R Z7062 u52 52) u116 116),Z501⟩,⟨Z1350,Z5066,Z1350,Z1350⟩,⟨(R Z2183 u98 98),Z5538,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3099 u116 116),Z6288,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z634,Z4735,Z7231,Z634⟩,⟨(R u96 Z1549 96),Z5160,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,Z5724,Z2318,Z2318⟩,⟨Z3317,(R Z6430 u54 54),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3533,(R (R (R Z6664 u52 52) u58 58) u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1029,Z4851,(R Z7499 u18 18),Z1029⟩,⟨Z1871,Z5320,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z5998,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z341,Z3822,Z6889,Z341⟩,⟨(R Z1195 u95 95),Z4960,Z7629,(R Z1195 u95 95)⟩,⟨Z2026,Z5436,Z2026,Z2026⟩,⟨Z2839,(R Z6158 u58 58),Z2839,Z2839⟩⟩,⟨⟨Z524,Z4168,(R Z7094 u18 18),Z524⟩,⟨(R u89 Z1401 89),Z5089,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2224,Z5564,Z2224,Z2224⟩,⟨Z3145,(R (R (R Z6326 u52 52) u77 77) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z715,Z4752,(R Z7295 u77 77),Z715⟩,⟨(R u32 Z1582 32),Z5189,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z5749,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R Z6470 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3619,Z6700,(R u65 Z226 65)⟩,⟨Z1083,Z4887,(R (R Z7536 u18 18) u58 58),Z1083⟩,⟨Z1923,Z5351,Z1923,Z1923⟩,⟨(R u113 Z2714 113),(R Z6046 u18 18),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z379,Z3861,(R Z6951 u18 18),Z379⟩,⟨(R u96 Z1229 96),Z5000,(R Z7795 u58 58),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z5466,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6198,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4396,(R Z7174 u18 18),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z5600,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3189,(R Z6365 u18 18),Z3189,Z3189⟩⟩,⟨⟨Z746,Z4773,(R Z7327 u54 54),Z746⟩,⟨(R u96 Z1652 96),Z5228,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z5794,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R (R Z6580 u52 52) u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3451,Z6613,(R u1 Z89 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4800,(R (R Z7407 u18 18) u77 77),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5264,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2435 112),Z5846,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z282,Z3675,Z6777,Z282⟩,⟨Z1133,Z4922,(R (R Z7557 u18 18) u54 54),Z1133⟩,⟨(R Z1976 u98 98),Z5385,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2787,Z6100,Z2787,Z2787⟩⟩,⟨⟨Z470,Z3883,(R Z7038 u77 77),Z470⟩,⟨(R (R Z1333 u18 18) u58 58),Z5046,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2136,Z5512,Z2136,Z2136⟩,⟨Z3045,Z6258,Z3045,Z3045⟩⟩,⟨⟨Z616,Z4632,(R Z7206 u18 18),Z616⟩,⟨(R u32 Z1521 32),Z5144,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z5679,Z2292,Z2292⟩,⟨(R Z3260 u95 95),Z6404,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨Z158,Z3510,(R Z6644 u58 58),Z158⟩,⟨(R (R Z986 u67 67) u81 81),Z4825,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1817 u67 67),Z5301,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2473 112),Z5923,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3735,(R Z6815 u58 58),Z320⟩,⟨Z1167,Z4940,(R (R Z7606 u52 52) u116 116),Z1167⟩,⟨Z2014,Z5417,Z2014,Z2014⟩,⟨Z2827,Z6137,Z2827,Z2827⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4080,(R (R Z7079 u58 58) u77 77),(R (R Z509 u66 66) u73 73)⟩,⟨Z1360,Z5070,Z1360,Z1360⟩,⟨(R Z2187 u98 98),Z5543,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3104 u116 116),(R Z6298 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z643,Z4739,Z7258,Z643⟩,⟨(R u96 Z1559 96),Z5168,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z5730,Z2329,Z2329⟩,⟨Z3322,Z6436,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z194,Z3564,(R Z6673 u54 54),Z194⟩,⟨Z1042,Z4860,(R Z7505 u18 18),Z1042⟩,⟨(R (R Z1896 u33 33) u53 53),Z5328,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z6010 u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3828,Z6916,(R Z349 u67 67)⟩,⟨(R Z1200 u95 95),Z4971,(R (R Z7674 u52 52) u116 116),(R Z1200 u95 95)⟩,⟨(R u48 Z2032 48),Z5444,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6166,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z532,Z4216,(R (R Z7101 u52 52) u116 116),Z532⟩,⟨Z1413,Z5095,Z1413,Z1413⟩,⟨Z2229,Z5572,Z2229,Z2229⟩,⟨(R Z3152 u121 121),(R Z6334 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z720 u77 77),Z4757,(R Z7307 u18 18),(R Z720 u77 77)⟩,⟨(R u32 Z1633 32),Z5202,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z5767,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z6478,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3644,Z6712,(R u65 Z239 65)⟩,⟨(R Z1091 u81 81),Z4903,(R (R (R Z7540 u18 18) u52 52) u116 116),(R Z1091 u81 81)⟩,⟨Z1933,Z5357,Z1933,Z1933⟩,⟨(R u113 Z2724 113),Z6054,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z3866,(R Z6955 u18 18),Z386⟩,⟨(R u96 Z1238 96),Z5013,(R (R Z7809 u54 54) u58 58),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z5475,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R (R Z6210 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z565,Z4444,Z7180,Z565⟩,⟨(R u96 Z1451 96),Z5116,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z5609,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3193,(R Z6373 u18 18),Z3193,Z3193⟩⟩,⟨⟨(R (R Z771 u77 77) u95 95),Z4777,(R Z7338 u54 54),(R (R Z771 u77 77) u95 95)⟩,⟨(R u96 Z1656 96),Z5236,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z5810,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3425,Z6585,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34740 ok34740)
