import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35490 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 7453250307880231714852) (lf 1138821)) (node (lf 97318524510351) (lf 8043618172535514284062) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1157536164841340948) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 6272631652368769122316) (lf 1958123) (lf 1958123))) (node (node (lf 10035389090458612408332) (lf 3219847) (lf 9224254835848416624682) (lf 10035389090458612408332)) (node (lf 103915996881045) (lf 9371765740242601426990) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 1157552658992398378) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16174948529) (lf 91269801033754) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073885339) (lf 7822230214356251344912) (lf 9224416983027188301898) (lf 120409073885339)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 135249326424076) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243630683) (lf 1098993767329726546) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 100617059377319) (lf 6862963500321660567580) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 14094180434) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 135251339690026) (lf 778329) (lf 778329)) (node (lf 3350935) (lf 8781695095570539806740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3293523) (lf 1126008769500626980) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 9372026940224896368670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 1157552657918656538) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175112397) (lf 1125991175703969804) (lf 16175112397) (lf 16175112397))) (node (node (lf 1220629) (lf 963877532842246168) (lf 9076743933653255077930) (lf 1220629)) (node (lf 8120639513) (lf 9371765743541136310324) (lf 8120639513) (lf 8120639513)) (node (lf 8117540287063797563540) (lf 1157560357318737988) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 945846091231412260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51129237069837) (lf 7379400274593406222360) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 9298140911126400680014) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 11141283860) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663447770) (lf 7231817312605183361044) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1044931881915957412) (lf 8043600157037493141532) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 141298385387532) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 16778838138) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 108862792482842) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1207006484530167821) (lf 3195235) (lf 1125993376472055850) (lf 1207006484530167821)) (node (lf 11879686313) (lf 9371864816135868874792) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 1157559255659610148) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574827) (lf 1071965572361469964) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6641530511650192507012) (lf 981902379597906006) (lf 9076707919149887209540) (lf 6641530511650192507012)) (node (lf 67624193450011) (lf 9371909859828724056118) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101266) (lf 1107996569813041226) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672183) (lf 882798994982993962) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 4228112411) (lf 7379535382582227583000) (lf 4228112411) (lf 4228112411)) (node (lf 96718788214909369626001440) (lf 9372081014206750490710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 115459056353306) (lf 8389369933) (lf 8389369933)) (node (lf 16980599005) (lf 1044926382948024340) (lf 16980599005) (lf 16980599005))) (node (node (lf 837765199746654346) (lf 9371864809538799108124) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1486246157188972619) (lf 88520619311124) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876165) (lf 137454926381166) (lf 1876165) (lf 1876165)) (node (lf 3522845) (lf 7748515301152875118618) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7527046286980775231620) (lf 3506545) (lf 1098989370893828170) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9371765739143089799212) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 115459862044754) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144046262788374734) (lf 9224443970540092112908) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028833030774804) (lf 7526974222785304559632) (lf 1126010970805583946) (lf 10330573028833030774804)) (node (lf 16845856923) (lf 8043735281518988918842) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 1157560360539963508) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 1126007668512604228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 17248124940) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 13154697284) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099734106302) (lf 9076680871163843870740) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11611234469) (lf 9371720695450234617886) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 115458251046945) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 1125977981564436492) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 8781695098869074690074) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3260747) (lf 891820489365291044) (lf 1597579)) (node (lf 105015105904807) (lf 9371783745845017919518) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 1098966829697499156) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846282987) (lf 7748371178268217606156) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 3342715) (lf 1071965574374735914) (lf 114908697059469)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1157559256062263338) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 909811796654243866) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073868947) (lf 7600977371862391160848) (lf 9224471026222716846154) (lf 120409073868947)) (node (lf 16980091053) (lf 9150566955237920948296) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 1360014) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306041455445885018) (lf 1099005861957632104) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12215238823) (lf 7895981168451274506268) (lf 12215238823) (lf 12215238823)) (node (lf 8412670170696942895236) (lf 15973228654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 115461874925636) (lf 729169) (lf 729169)) (node (lf 3514795) (lf 747687708432039962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3473749) (lf 9002920925262728740900) (lf 13624270987)) (node (lf 3288719405) (lf 9150368779262130241576) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1125984577425514522) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16174915757) (lf 9076563773175485513740) (lf 16174915757) (lf 16174915757))) (node (node (lf 46732801187861) (lf 981891931620196380) (lf 9224480015829785559082) (lf 46732801187861)) (node (lf 16711622839) (lf 8855392017465150701620) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 141302815047784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135043461982748852) (lf 1107975677817045028) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86322065875085) (lf 6346391613663047041048) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 9372026966613175435342) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 111060607123476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1135045110511911098) (lf 9224065672569438814228) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1400875) (lf 7600896313666168111132) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 108862456823820) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 134153975529546) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 1098969578879221786) (lf 3408153) (lf 3408153)))) (node (node (node (lf 86321394720901) (lf 3342691) (lf 1044942876830400580) (lf 86321394720901)) (node (lf 16174686377) (lf 9371927866530652176424) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 93469629751338) (lf 14027448465) (lf 14027448465)) (node (lf 69826438324271) (lf 7748542315054057996300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 1144046259834699888) (lf 9076743947946906239044) (lf 7822230220957683957892)) (node (lf 12685107355) (lf 9372062982216054931510) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 1157552661676752978) (lf 8120901719) (lf 8120901719)) (node (lf 139654621749430) (lf 1044928581568626730) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 999903581619609754) (lf 8043681219631762702360) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564833) (lf 9372063002007264231514) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 135250265948186) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 7231889370199221420052) (lf 2089087) (lf 2089087))) (node (node (lf 1053944579064422538) (lf 8855419025868775440412) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129206375243915) (lf 90170759168036) (lf 129206375243915) (lf 129206375243915)) (node (lf 15369543845) (lf 693632417336082444) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 9076680874462378754074) (lf 3309861) (lf 3309861)))) (node (node (node (lf 113810124972175) (lf 3309941) (lf 1098993768940339282) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 7600977387255553949740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981901281160872082) (lf 141303620092020) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144045712696787118) (lf 91269398380564) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878685320454292) (lf 9150287701274697891856) (lf 1126015368852095058) (lf 972878685320454292)) (node (lf 4094124077) (lf 9298122885732774887482) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9530605580) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 130855172423790) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 7822131141761518780444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 17248190484) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 15570616424) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 1044943975134068756) (lf 2105473) (lf 2105473))) (node (node (lf 97318390243469) (lf 7379508364282998194206) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 130852689395822) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 7748299120674179547148) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408193) (lf 9224443978236673507354) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 11074117765) (lf 3457357) (lf 8781532974780047196196) (lf 11074117765)) (node (lf 131404458746027) (lf 9298059819944828796958) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858267791) (lf 1157515274522755098) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 9224110704167666089996) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845490254913678) (lf 3441021) (lf 7748542331546732412970) (lf 936845490254913678)) (node (lf 16577388711) (lf 9371927869829187059758) (lf 16577388711) (lf 16577388711)) (node (lf 117112149942421) (lf 1157562554597195818) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407239156768820) (lf 1098962981004148762) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8043618172539944263826) (lf 9371900831738748370960) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 9298276015816687157320) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 13557153866) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140443) (lf 1108016359747272814) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 97318121824421) (lf 6862972507520915324956) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263121064130) (lf 16510099574) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 135253084520516) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 7453223280784909303834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7453250302387237781643) (lf 3375457) (lf 9002956954059747770404) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 7379535391378320605224) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 1157518573728776228) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 7748515293456293724172) (lf 16980222125) (lf 16980222125))) (node (node (lf 99516339626131) (lf 954870334929666092) (lf 1071965576119566404) (lf 99516339626131)) (node (lf 12416524441) (lf 8043618185729653817398) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 141304023007354) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 13288915086) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730843) (lf 8043492068447412797464) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 9371927890719907987540) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 135249863294996) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 7453223277486374420500) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1342130966965354539) (lf 9150422815860589019164) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1044953874296258756) (lf 1157540562351046668) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925349) (lf 134154512400466) (lf 1925349) (lf 1925349)) (node (lf 3244315) (lf 7748398207562563272730) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552868493) (lf 3211631) (lf 1126007670123216964) (lf 112711552868493)) (node (lf 12282405011) (lf 9372062974519473537064) (lf 12282405011) (lf 12282405011)) (node (lf 16174948553) (lf 107763280650308) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090831) (lf 9224281840953506480140) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5838725145) (lf 6346364587667236257808) (lf 9076897070334237114436) (lf 5838725145)) (node (lf 138001394393243) (lf 9150485882748046737466) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 1157562557281550418) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 1125993374861443114) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270367) (lf 9371927857734559154200) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 9372081028500401651824) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 13288898596) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 8781415872393642328084) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 24741897609229) (lf 9372026939125384740892) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 93469294051370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 882783601685987340) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 1071965573300994074) (lf 3244331) (lf 3244331)))) (node (node (node (lf 113811198828687) (lf 3277175) (lf 1126030759867400302) (lf 113811198828687)) (node (lf 12685058213) (lf 9371873825534146887724) (lf 12685058213) (lf 12685058213)) (node (lf 51132995624981) (lf 882798996258062378) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323012656) (lf 909808498119360532) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738724379) (lf 7379409277394614468624) (lf 1108019662040252532) (lf 50031738724379)) (node (lf 8389107765) (lf 9298140900131284402234) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854496202495295672) (lf 945866981952340042) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125906229469349) (lf 9150296715071022415900) (lf 125906229469349) (lf 125906229469349)) (node (lf 178125984563269) (lf 11409825834) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070879) (lf 16778575994) (lf 14967070879) (lf 14967070879)) (node (lf 1056881) (lf 1126008768426885140) (lf 1056881) (lf 1056881))) (node (node (lf 12684992677) (lf 7379517371482252951582) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 135250735906934) (lf 14832738507) (lf 14832738507)) (node (lf 1117024664621220008) (lf 6272586616372495335436) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522881) (lf 108862792564772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13221798021) (lf 3162451) (lf 909835987386449956) (lf 13221798021)) (node (lf 131403384938639) (lf 8855419026968287068190) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 108862456938522) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980467917) (lf 945847190608822284) (lf 16980467917) (lf 16980467917))) (node (node (lf 14161191059) (lf 3359103) (lf 9224281857446180896810) (lf 14161191059)) (node (lf 3825639449) (lf 9298276001523035996206) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 1157540566109143108) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 765702106136264740) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 9372080975723843518480) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9371927886321861476428) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 16375726196) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067032763) (lf 1126035156303298678) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160359) (lf 7822230220953321111580) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098593321028) (lf 88520216641548) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1826977) (lf 15570878568) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 9002749782979330211866) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 9224443983734231646244) (lf 42334217707533)) (node (lf 11879702701) (lf 9297996775047603634216) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1157536165915082788) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063197843628) (lf 9224254819355742208012) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 117110136316053) (lf 981891933633462330) (lf 7748542345840383574084) (lf 117110136316053)) (node (lf 67624059232299) (lf 8043699250522946633782) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116164807) (lf 1157552661139882058) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923153974) (lf 130853024940142) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6936696433977169445004) (lf 7379508360984463310872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 499769) (lf 9372081013107238862932) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 93468823470106) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227422780) (lf 882796796362391572) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 102815948431499) (lf 7822338307344378200092) (lf 102815948431499) (lf 102815948431499)) (node (lf 12175328519692063703115) (lf 1157559254048997388) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443580645) (lf 134155988795496) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9076563780872066908186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 6346382602072256233604) (lf 3408241) (lf 134153707503732) (lf 6346382602072256233604)) (node (lf 12483739828) (lf 9371729710346070769708) (lf 12483739828) (lf 12483739828)) (node (lf 1522266157846528083) (lf 111061815795786) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507191861423) (lf 9224317869750525509644) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 450591) (lf 5829873768000938803216) (lf 1044946177512767562) (lf 450591)) (node (lf 138001528610987) (lf 9371864826031473524794) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384981) (lf 1157562558757945448) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 1044942875219787844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319071) (lf 6346391615862070296604) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 141302814277665) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 134151425392676) (lf 16980353181) (lf 16980353181)) (node (lf 140204578824415) (lf 891820488291549204) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318390292645) (lf 8043537107742221467678) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 13288874126) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843598065704) (lf 1044913188271620108) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391789) (lf 7748542322750639390746) (lf 3391789) (lf 3391789)))) (node (node (node (lf 927837191354318991) (lf 3449251) (lf 7748515309948968140842) (lf 927837191354318991)) (node (lf 16443154597) (lf 9372026947921477763116) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 909820594022334506) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194321) (lf 1098959682469265428) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 7379472327789397770256) (lf 8781596046065551425610) (lf 102815008792731)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 115458116829196) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 1107996568537972810) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1026919682631073957) (lf 6862945485923151052828) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907840344261) (lf 1622177) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 115460130095146) (lf 17114587343) (lf 17114587343)) (node (lf 2105585) (lf 9002920916466635718676) (lf 2105585) (lf 2105585))) (node (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1157509776561881108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 8559982881516640485388) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 1107976778805067812) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 7748398213060121411620) (lf 1204357)) (node (lf 131403519221931) (lf 8855274911780210950174) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028331806795) (lf 1157540562887917588) (lf 61028331806795) (lf 61028331806795)) (node (lf 2056427) (lf 7231862344203410636812) (lf 2056427) (lf 2056427))) (node (node (lf 1225023082331373585) (lf 3244411) (lf 909835987789103146) (lf 1225023082331373585)) (node (lf 134702859460773) (lf 8043618181331607306286) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 1071950180607967274) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464106941382832) (lf 765696608578125850) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008776339) (lf 9371756716550672252944) (lf 9003083075740035301450) (lf 102815008776339)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 104575551798932480008470554) (lf 137448349712396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827243630651) (lf 1108000966584483922) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 100067236446375) (lf 7379472334386467536924) (lf 100067236446375) (lf 100067236446375)) (node (lf 8412670172896167502018) (lf 17248698450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778321) (lf 137450362978346) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 9224416953340374351892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 3342675) (lf 7748542328248197529636) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 9372080983420424912926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 1157555956453589018) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175112365) (lf 891806194103304204) (lf 16175112365) (lf 16175112365))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 9224317886243199926314) (lf 29139004497941)) (node (lf 12416639157) (lf 7822257255745224917044) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 1157562556342026308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 1044925283033743396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 7526974227183351070744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 9371927887421373104206) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 93468420816916) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052860663447738) (lf 891797398547021844) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1044936279962468516) (lf 9371765730346996776988) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 765700456734605324) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 115462277578826) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 909818394529316890) (lf 3277077) (lf 3277077)))) (node (node (node (lf 86321394720907) (lf 3228003) (lf 108864805847108) (lf 86321394720907)) (node (lf 11879686289) (lf 8855392010868080934952) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 1157560355171254308) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 1098987170125742092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7822122132367603810436) (lf 1117010368419266646) (lf 9224281871739832057924) (lf 7822122132367603810436)) (node (lf 67623924883483) (lf 9298140897932261146678) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108004270019068102) (lf 1157560357721391178) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775308983) (lf 108863060820010) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6375596059) (lf 8043618169236979400728) (lf 6375596059) (lf 6375596059)) (node (lf 1564861) (lf 9298239996915272777818) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 127553684439066) (lf 6241755165) (lf 6241755165)) (node (lf 16980598973) (lf 1071947980712296468) (lf 16980598973) (lf 16980598973))) (node (node (lf 1053944579064430763) (lf 8043708243428550230044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 141297177444372) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876133) (lf 137455329034356) (lf 1876133) (lf 1876133)) (node (lf 3178789) (lf 8560172040397571784730) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7527046286980976582788) (lf 3539313) (lf 1107996570148585546) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 7527109346167288709164) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211795902611) (lf 141301338390610) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144046262788374702) (lf 9224470992137856385036) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101165808427156) (lf 7822122127965194256400) (lf 1071972173323550802) (lf 101165808427156)) (node (lf 138001260044443) (lf 9150539925943575281722) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885013) (lf 1157562559563251828) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 111063963123786) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 160531650773029) (lf 7379409283991684235292) (lf 160531650773029) (lf 160531650773029)) (node (lf 1614019) (lf 1319054) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 1622182) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 9224254823753788719124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103915460059277) (lf 6862972508620426952734) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249052440094493409292) (lf 115459526606930) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 5682263784414951669772) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 9224416956638909235226) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 7453367401470543560740) (lf 1597587)) (node (lf 96218744414351) (lf 7822320294045380313118) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967755) (lf 1157559254585868308) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 8560027917512914272268) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 3375485) (lf 1098987172139008042) (lf 114910844559503)) (node (lf 12416639143) (lf 9150512897748741242926) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 1107978977626996778) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 945840593673273370) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073868939) (lf 7822338300747308433424) (lf 9224480033421971603530) (lf 120409073868939)) (node (lf 16980091037) (lf 9371927884122838220872) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 11409670186) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946306041455445884986) (lf 1108013061212389480) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1384489) (lf 8043555121041219354652) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 17248927854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 127556503011396) (lf 1056857) (lf 1056857)) (node (lf 3547567) (lf 6272631660065350516762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3539285) (lf 9076707901557701165092) (lf 11476885643)) (node (lf 3288719377) (lf 9371729708147047514152) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 1125984577896005658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980418765) (lf 9224137725765430362124) (lf 16980418765) (lf 16980418765))) (node (node (lf 1243039678521868309) (lf 878304192522305566) (lf 909835989533933636) (lf 1243039678521868309)) (node (lf 12416622761) (lf 9150539922645040398388) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 141303217700974) (lf 1761367) (lf 1761367)) (node (lf 1135043461982617780) (lf 1125990076326559780) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 103914386186389) (lf 6862900447727854010392) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325175) (lf 9372062995410194464846) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 115458653700116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052309766652090) (lf 747687708029386772) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 32438747504683) (lf 7822257242551085383708) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 909815644810723340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 135253487173706) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 1125991176643493914) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95117487743109) (lf 3178857) (lf 1071964474594672708) (lf 95117487743109)) (node (lf 16174686353) (lf 9298239969427482083368) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 141298654036010) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 8781559983183671934988) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230220957885309060) (lf 1144052856904466556) (lf 9224317900536851087428) (lf 7822230220957885309060)) (node (lf 16845873339) (lf 9372080996614564446262) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 1157555960211685458) (lf 5973401625) (lf 5973401625)) (node (lf 136356019486902) (lf 1071950179332898858) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 8191210140627843104910) (lf 8043699234030272217112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9372081016405773746266) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 137449289236506) (lf 16980353243) (lf 16980353243)) (node (lf 69827243729007) (lf 891806194640175124) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 141298251186212) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 738668413609869324) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 9224254827052323602458) (lf 3326245) (lf 3326245)))) (node (node (node (lf 113811198713999) (lf 3162487) (lf 1126015366704611410) (lf 113811198713999)) (node (lf 12416622757) (lf 7822338316140471222316) (lf 12416622757) (lf 12416622757)) (node (lf 981902380672499858) (lf 141303754309750) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 765693310043242516) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 9371648630159615164432) (lf 1099009164250611822) (lf 1269787)) (node (lf 4094124061) (lf 9371909862027747311674) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 81373255860236) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 134153707307124) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552453) (lf 7895918118056491204636) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 10805788698) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 15973269614) (lf 14967070935) (lf 14967070935)) (node (lf 1056895) (lf 1071965572898340884) (lf 1056895) (lf 1056895))) (node (node (lf 11879686309) (lf 7822230222052832739358) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849541) (lf 141303217242222) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449384) (lf 9224038646573628030988) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440961) (lf 9224470999834437779482) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13221601413) (lf 3490125) (lf 9002893903664964468772) (lf 13221601413)) (node (lf 131403384971407) (lf 8043699237328807100446) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439695047) (lf 91270270894106) (lf 122609439695047) (lf 122609439695047)) (node (lf 15772246187) (lf 882796795825520652) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845490254913676) (lf 3473789) (lf 8781559999676346351658) (lf 936845490254913676)) (node (lf 135802505322663) (lf 9150666020136072118318) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 108864805806148) (lf 134704470319253) (lf 134704470319253)) (node (lf 1675405039931916340) (lf 1107970180258906138) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8043618172539944263818) (lf 9371909838938003128336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 9372062992111659581512) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 14094024786) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140411) (lf 1126030758256787566) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 101716168335525) (lf 7527055294175667142684) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575234) (lf 17248993398) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 137452107808836) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 7748371185964799000602) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3408225) (lf 9076743930354720194596) (lf 1155085)) (node (lf 3288670225) (lf 8043618178033072422952) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 882795697723179044) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063198040268) (lf 8781532961585907662860) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 1098987173883838532) (lf 117110136283283)) (node (lf 16711622825) (lf 9297996782744185028662) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 945866983227408458) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511255) (lf 111061815640138) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 103914386137229) (lf 6641584554839210524696) (lf 103914386137229) (lf 103914386137229)) (node (lf 516157) (lf 9150666041026793046100) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 137448886583316) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619420) (lf 7748371182666264117268) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1342130966965370923) (lf 9297996768450533867548) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1044953874766045382) (lf 1157552656979132428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1876163) (lf 135254024044626) (lf 1876163) (lf 1876163)) (node (lf 3277083) (lf 8560054946807259938842) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95118293049477) (lf 3244399) (lf 111063963320394) (lf 95118293049477)) (node (lf 12550840467) (lf 9372080988917983051816) (lf 12550840467) (lf 12550840467)) (node (lf 14027399313) (lf 141300398866500) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090799) (lf 8560235083095773691916) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 450585) (lf 7379382255796850196496) (lf 9224471022924181962820) (lf 450585)) (node (lf 12819325099) (lf 9298059835337991585850) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 1157555961688080488) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 108864805650500) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270365) (lf 9372026936926361485336) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 9372081032898448162936) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 111061680865316) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 9002776801278559600660) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11068316686594672508964) (lf 9372062967922403770396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8634058123378647646346) (lf 141298653839402) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500509225) (lf 108861181755404) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260715) (lf 1098987171065266202) (lf 3260715) (lf 3260715)))) (node (node (node (lf 783713206245908618) (lf 3309943) (lf 1108019659892768884) (lf 783713206245908618)) (node (lf 12685058197) (lf 9150539918246993887276) (lf 12685058197) (lf 12685058197)) (node (lf 64327135158341) (lf 1157532867782803498) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991730552880) (lf 945837295138390036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 7526983229984559317008) (lf 1126034060549767284) (lf 50031738740763)) (node (lf 4094009373) (lf 9371927876426256826426) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 107761535320076) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056315) (lf 1044946173754671178) (lf 2056315) (lf 2056315))) (node (node (lf 99517413499013) (lf 9297870667660967264284) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521434181) (lf 17248370730) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038159) (lf 107763548586026) (lf 14967038159) (lf 14967038159)) (node (lf 2105599) (lf 7748542319452104507412) (lf 2105599) (lf 2105599))) (node (node (lf 11611185293) (lf 7822239229252087496734) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 141303754113142) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925227) (lf 891797398010150924) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 909818395200405540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 882795696851353733) (lf 3195219) (lf 945864784405479460) (lf 882795696851353733)) (node (lf 7010555477762724118670) (lf 9150566932148176764958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532717199) (lf 1157536165243994138) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980467885) (lf 1044926382411153420) (lf 16980467885) (lf 16980467885))) (node (node (lf 1269907) (lf 3383707) (lf 8560235099588448108586) (lf 1269907)) (node (lf 8120639541) (lf 9372062977818008420398) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 1157552660737228868) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 882795696448110628) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944730714125) (lf 5829873772398985314328) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 9372026965513663807564) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 16509943926) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578791611) (lf 6051225691885624573972) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 128104984289445) (lf 8043591149838238384156) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321028) (lf 725164211797442572) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 15973531758) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 9076536759274302636058) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 882798996593606698) (lf 42334217805837)) (node (lf 11879702697) (lf 9371783751342576058408) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 1157540563961659428) (lf 5436448785) (lf 5436448785)) (node (lf 1135035764260307116) (lf 909835985775837196) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 8560199085085080240196) (lf 99516339626117)) (node (lf 67624059232283) (lf 9371864823832450269238) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068487) (lf 1071967772794011722) (lf 135804653068487) (lf 135804653068487)) (node (lf 1684412239320891446) (lf 134151559823476) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8117414157133615939732) (lf 7822230218754297856024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 499761) (lf 9298140915524447191126) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 107762474844186) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025498824769596) (lf 108862792433684) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 129205167038635) (lf 7896125283639350624284) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290627659) (lf 1157560353560641548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638241477) (lf 135255500439656) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 9224137733462011756570) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7526974222789667537028) (lf 3441009) (lf 135253219131510) (lf 7526974222789667537028)) (node (lf 12215287954) (lf 7822230229749414133804) (lf 12215287954) (lf 12215287954)) (node (lf 185823237144659) (lf 141300801519690) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773485263) (lf 8781695091172493295628) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 712735) (lf 6420169578360718196752) (lf 1071967775277039690) (lf 712735)) (node (lf 138001528610971) (lf 8043708259921224646714) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 1157559260625666158) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 1071964472984059972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319069) (lf 6420178592157042720796) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 141303753916449) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 135250937036836) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824383) (lf 7453367392674450538516) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318390292621) (lf 6862963501421172195358) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688581) (lf 17248600206) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789388489) (lf 1071934786035892236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 8781559990880253329434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 927837191354310794) (lf 3473785) (lf 8781532978078582079530) (lf 927837191354310794)) (node (lf 16443154581) (lf 9298276000423524368428) (lf 16443154581) (lf 16443154581)) (node (lf 64327135043605) (lf 1157536166317735978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194289) (lf 1107966881724022804) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194837147) (lf 7822194185559232315408) (lf 9002956974950468698186) (lf 120407194837147)) (node (lf 12685107373) (lf 9298276008120105762874) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 127552744914956) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732002907) (lf 1126010967047487562) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1026915284316102788) (lf 7379454319987958022172) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713432342661) (lf 2105542) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 127554758180906) (lf 14966972575) (lf 14966972575)) (node (lf 3187075) (lf 9076707892761608142868) (lf 3187075) (lf 3187075))) (node (node (lf 61026184060971) (lf 7600896314765679738910) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758931085) (lf 765700457271476244) (lf 13758931085) (lf 13758931085)) (node (lf 8255266891) (lf 9076491715581447454732) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 1125991177314582564) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 8781415881189735350308) (lf 1597573)) (node (lf 97318524477583) (lf 9150422816960100646942) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330891) (lf 1044923634168954900) (lf 61029271330891) (lf 61029271330891)) (node (lf 1925323) (lf 891802895568371724) (lf 1925323) (lf 1925323))) (node (node (lf 10035389090458612408332) (lf 3277179) (lf 945864784808132650) (lf 10035389090458612408332)) (node (lf 134702322458773) (lf 9371783754641110941742) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 1157555957527330858) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 882790198889971738) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820755) (lf 8043618164838932889616) (lf 9076870052035007725642) (lf 120407194820755)) (node (lf 16980091061) (lf 8855392028460266979400) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 9933275156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 1126015365093998674) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11678318759) (lf 7527046286976412385308) (lf 11678318759) (lf 11678318759)) (node (lf 7822338331541218279556) (lf 15570575464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 13289160772) (lf 761945) (lf 761945)) (node (lf 3449251) (lf 9003083046053221351444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403045515) (lf 3391829) (lf 8560199067492894195748) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 7379481348182792060968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 1157559254988521498) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517069) (lf 7453250294686092181516) (lf 16980517069) (lf 16980517069))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 9003083058147849257002) (lf 46731190542357)) (node (lf 12416639145) (lf 8043618184630142189620) (lf 12416639145) (lf 12416639145)) (node (lf 9002984002601856041108) (lf 141300801781834) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 1071946880798015524) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 9150666037728258162766) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 107762072190996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052860663316666) (lf 7453178241490100633620) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1044936280432255142) (lf 7379535384781250838556) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107668906183) (lf 1157518572118163468) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 127556905664586) (lf 2105561) (lf 2105561)) (node (lf 3293461) (lf 945847191548346394) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95118293049483) (lf 3260771) (lf 909834888009039940) (lf 95118293049483)) (node (lf 16174686381) (lf 9150539916047970631720) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 1125990077601628196) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 1107994369380499468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309074) (lf 1135024766928781398) (lf 8560235113882099269700) (lf 7822230220957885309074)) (node (lf 11585104751533025091610) (lf 9371927874227233570870) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1108007568621101254) (lf 1126010968322555978) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204310192311) (lf 909820592747266090) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122606218076303) (lf 7822320290746845429784) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 9372026973210245202010) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 130852219371546) (lf 8389369885) (lf 8389369885)) (node (lf 16980549821) (lf 1098969578476568596) (lf 16980549821) (lf 16980549821))) (node (node (lf 1053937981860438154) (lf 8043735265026314502172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314784459) (lf 88521021964314) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443547845) (lf 137455463252086) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 8781532969282489057306) (lf 3227941) (lf 3227941)))) (node (node (node (lf 113809185431691) (lf 3178869) (lf 1126010968658100298) (lf 113809185431691)) (node (lf 11363716799950966136868) (lf 8043618180232095678508) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 981902380739748034) (lf 141302814785640) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1080995317913600174) (lf 693635716005183508) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972878685320454292) (lf 8043483056850111528976) (lf 1098993771087822930) (lf 972878685320454292)) (node (lf 9224227824150619963546) (lf 9298113878533520130106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 1126035157578367094) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238713) (lf 115462009634898) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 160532187643941) (lf 7526983236581629083676) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630403) (lf 2105486) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 13557350474) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 909835986312708116) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684992683) (lf 8043564129339985739806) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 115458251432018) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 747678911399362572) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506491) (lf 9003083049351756234778) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 106662426919044) (lf 3342667) (lf 7748515306650433257508) (lf 106662426919044)) (node (lf 131403384971431) (lf 7896107270340352737310) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 1157560354097512468) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 8781388846397831544844) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 3391869) (lf 1107994371393765418) (lf 114910844559501)) (node (lf 12819292327) (lf 9150539919346505515054) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785941) (lf 1157560355573907498) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329169461) (lf 1044919785475604506) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6862900449933387776138) (lf 7896125277042280857616) (lf 9224444009022999085138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 9298239987019668127816) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 13154500676) (lf 138003542139083) (lf 138003542139083)) (node (lf 13946297033705294348346) (lf 1126027459721904232) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57728185999397) (lf 9297933718055750565916) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211393167559) (lf 16375881844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 130855037943876) (lf 1056849) (lf 1056849)) (node (lf 3383707) (lf 7231862351899992031258) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 3359067) (lf 9224281854147646013476) (lf 13624369291)) (node (lf 7583703087) (lf 7822230227550390878248) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 1157562553523453978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980418733) (lf 891820487754678284) (lf 16980418733) (lf 16980418733))) (node (node (lf 1243039680132481045) (lf 963877533244899358) (lf 945864786552963140) (lf 1243039680132481045)) (node (lf 12416622745) (lf 9372026952319524274228) (lf 12416622745) (lf 12416622745)) (node (lf 7986667603) (lf 141303620354164) (lf 7986667603) (lf 7986667603)) (node (lf 1117027413064843444) (lf 93469629595690) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 103914386186381) (lf 7379409281792660979736) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 9372081009808703979598) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 130851816718356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 7231862348601457147924) (lf 2072701) (lf 2072701))) (node (node (lf 58827026571307) (lf 8043618171436002656284) (lf 58827026571307) (lf 58827026571307)) (node (lf 972891882211819716) (lf 1157536164304470028) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9445732885817342951584) (lf 137452510462026) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490073) (lf 7231889373497756303386) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112709673787525) (lf 3211625) (lf 1098986072358944836) (lf 112709673787525)) (node (lf 8855234388183685070992) (lf 9372026945722454507560) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 107763280150561) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541573166) (lf 9002920912068589207564) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 253977) (lf 5756068777307456864272) (lf 8781695121958818873412) (lf 253977)) (node (lf 103916399583387) (lf 8043681238323460374586) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 1157559258746617938) (lf 5973385289) (lf 5973385289)) (node (lf 139654554370230) (lf 1098971777097170986) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 999903581619609742) (lf 9371864807339775852568) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548473) (lf 9298276037806919712880) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 11141414948) (lf 14832853149) (lf 14832853149)) (node (lf 69826975227999) (lf 7453250299084138692628) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26941055131685) (lf 9298140883638609985564) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456770) (lf 11141390478) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642313) (lf 91268995710988) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 909835986715361306) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113810124955787) (lf 3211639) (lf 1108013062823002216) (lf 113810124955787)) (node (lf 12416622741) (lf 9371864818334892130348) (lf 12416622741) (lf 12416622741)) (node (lf 1744981) (lf 137450094862458) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 882786900355088404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673631771) (lf 6346391609265000529936) (lf 1108016363505369198) (lf 32437673631771)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 90169349013516) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812229816) (lf 135253218934902) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125905692598437) (lf 8043492070646436053020) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 11007172644) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 16375922804) (lf 14967070927) (lf 14967070927)) (node (lf 1056893) (lf 1098987170662613012) (lf 1056893) (lf 1056893))) (node (node (lf 11879686285) (lf 8043591150937750011934) (lf 11879686285) (lf 11879686285)) (node (lf 13758980293) (lf 134151224279156) (lf 13758980293) (lf 13758980293)) (node (lf 1080992018976014504) (lf 6051225687487578062860) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473729) (lf 765703207124287524) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11074183301) (lf 3539277) (lf 9076680879959936892964) (lf 11074183301)) (node (lf 105015105872015) (lf 8043735266125826129950) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 765700457674129434) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175161549) (lf 108862792368140) (lf 16175161549) (lf 16175161549))) (node (node (lf 10403094675) (lf 3506557) (lf 9002920928561263624234) (lf 10403094675)) (node (lf 1107989974287311014) (lf 9298239972726016966702) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771141) (lf 909834887673495620) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407238955171892) (lf 1125984578768420890) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8043618171440365453450) (lf 9372026932528314974224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 9372081006510169096264) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 15570419816) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067163867) (lf 1108019658282156148) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 128104447402149) (lf 9371729701549977747484) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661570228418) (lf 16778535034) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 13557612618) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 8560027925209495666714) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 9224317882944665042980) (lf 24740957921293)) (node (lf 7583703081) (lf 8855274917277769089064) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1157532867380150308) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063198040236) (lf 9002893890470824935436) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 99516071190661) (lf 1144021519950659638) (lf 1107994373138595908) (lf 99516071190661)) (node (lf 16711622809) (lf 9371783759039157452854) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 1157540566511796298) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511223) (lf 115459862151250) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 121506572181645) (lf 6862963498122637312024) (lf 121506572181645) (lf 121506572181645)) (node (lf 516153) (lf 9372026969911710318676) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 90170288537626) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227619388) (lf 9002749779680795328532) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 102816082665643) (lf 9371783744745506291740) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045380) (lf 1157555955514064908) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15705342146) (lf 137453047332946) (lf 15705342146) (lf 15705342146)) (node (lf 3293467) (lf 8781415875692177211418) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112710479093893) (lf 3285391) (lf 115462009831506) (lf 112710479093893)) (node (lf 12550856851) (lf 7600842279266732589100) (lf 12550856851) (lf 12550856851)) (node (lf 16174948497) (lf 13288915105) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 8781596011980690964492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 712729) (lf 7526956208386795044880) (lf 9224480030123436720196) (lf 712729)) (node (lf 12819325083) (lf 9371846811632964010042) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 1157559260223012968) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 909834886398427204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270361) (lf 9372080980121890029592) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 1319041) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 115459727441956) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889967) (lf 9076563777573532024852) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11068316686594672508940) (lf 9372080982320913285148) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8634058124478159274122) (lf 107762945212484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361844068098120) (lf 909805199450259468) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309867) (lf 1107994370320023578) (lf 3309867) (lf 3309867)))) (node (node (node (lf 927828394321764490) (lf 3408249) (lf 891820489767944234) (lf 927828394321764490)) (node (lf 16443220149) (lf 9298113870836938735660) (lf 16443220149) (lf 16443220149)) (node (lf 46734814781461) (lf 108863060975658) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161131920359472) (lf 1044916486940721172) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1270064576834273307) (lf 8043492064049366286352) (lf 1126035160061395062) (lf 1270064576834273307)) (node (lf 8389107757) (lf 9150666026733141884986) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195851) (lf 13288701964) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827377979499) (lf 1071967771518943306) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125906229502117) (lf 9371657643955939688476) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521466949) (lf 13154656324) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587351) (lf 13288947754) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 8560199058696801173524) (lf 2105597) (lf 2105597))) (node (node (lf 12684992653) (lf 8043600158137004769310) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 137449759162490) (lf 13758980237) (lf 13758980237)) (node (lf 8255299691) (lf 7453178237092054122508) (lf 8255299691) (lf 8255299691)) (node (lf 3178821) (lf 945847192219435044) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 9597722763) (lf 3227987) (lf 1071965573972082724) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9298140884738121613342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491847) (lf 945844442769276954) (lf 131406606491847) (lf 131406606491847)) (node (lf 15772262573) (lf 1098969577939697676) (lf 15772262573) (lf 15772262573))) (node (node (lf 14161240211) (lf 3473791) (lf 8781596028473365381162) (lf 14161240211)) (node (lf 3825541145) (lf 9372080992216517935150) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 1157555959272161348) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 108862658166820) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025429) (lf 6346382606463792283672) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 9372062994310682837068) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 16778379386) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578660539) (lf 747682210471165972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 828759099802173604) (lf 6863008536317934354460) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614661) (lf 1157509776025010188) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 16376184948) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 9224110711864247484442) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1206988891270283277) (lf 3539297) (lf 108863061016618) (lf 1206988891270283277)) (node (lf 11879702673) (lf 7822320299542938452008) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1157552658589745188) (lf 7583965257) (lf 7583965257)) (node (lf 1135039062795190444) (lf 945864782794866700) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 117110136348821) (lf 963882483530252364) (lf 8781560013969997512772) (lf 117110136348821)) (node (lf 34638576050203) (lf 9371873831031705026614) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 1157555959674814538) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537855774774) (lf 135251071451254) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 466993) (lf 9371927891819419615318) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 13288816666) (lf 8389369941) (lf 8389369941)) (node (lf 16980599029) (lf 909818394126663700) (lf 16980599029) (lf 16980599029))) (node (node (lf 102816082649227) (lf 8043699236229295472668) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486246156383649867) (lf 1125988426924900364) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638241445) (lf 137454523727976) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 891820488694202394) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7527046280383705464964) (lf 3457393) (lf 945866983562952778) (lf 7527046280383705464964)) (node (lf 12483723410) (lf 9150395803058917769260) (lf 12483723410) (lf 12483723410)) (node (lf 185823505580115) (lf 115459861659681) (lf 185823505580115) (lf 185823505580115)) (node (lf 140203773485231) (lf 9003083041655174840332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 712759) (lf 6862891436130552741904) (lf 1098989373041311818) (lf 712759)) (node (lf 12550758555) (lf 9298086856935755857978) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 1157560360137310318) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 1098986070748332100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319065) (lf 6641539521041959993372) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 137449759055994) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 137449960325156) (lf 6376087631) (lf 6376087631)) (node (lf 140204578693311) (lf 7748515297854340235284) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879686315) (lf 7527046288075924013086) (lf 11879686315) (lf 11879686315)) (node (lf 42336231399437) (lf 111061480095818) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 1098956383800164364) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506477) (lf 9224281848650087874586) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1187857) (lf 3539321) (lf 9002893906963499352106) (lf 1187857)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 945849391041364010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145169) (lf 1125981280233537556) (lf 16175145169) (lf 16175145169))) (node (node (lf 102814874558611) (lf 9371720687753653223440) (lf 9076743951245441122378) (lf 102814874558611)) (node (lf 12685107357) (lf 9372062984415078187066) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 130851279847436) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732002875) (lf 1044950571801182290) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1026919682362613892) (lf 8043537106642709839900) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 13557309514) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 130853293113386) (lf 17114587295) (lf 17114587295)) (node (lf 3252619) (lf 9224281845351552991252) (lf 3252619) (lf 3252619))) (node (node (lf 61027123585067) (lf 7822257243650597011486) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738445) (lf 1157518572655034388) (lf 14832738445) (lf 14832738445)) (node (lf 8255266859) (lf 9224065668171392303116) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 7231889378995314442276) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1204363) (lf 3244363) (lf 9224137738959569895460) (lf 1204363)) (node (lf 131403519221927) (lf 9297996769550045495326) (lf 131403519221927) (lf 131403519221927)) (node (lf 1504262754990161999) (lf 1157552657516003348) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 1925291) (lf 7453223273088327909388) (lf 1925291) (lf 1925291))) (node (node (lf 97316511015053) (lf 3309947) (lf 1044943976610463786) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 8855337970971087274030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 1098971778372239402) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867093) (lf 108861987078170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073901723) (lf 9371846788543219826704) (lf 9224444004624952574026) (lf 120409073901723)) (node (lf 12684992669) (lf 9150539933640156676168) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 11007016996) (lf 121510733439179) (lf 121510733439179)) (node (lf 67627146502203) (lf 1071984264193359976) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12215189671) (lf 7822194192156302082076) (lf 12215189671) (lf 12215189671)) (node (lf 8412634141899923931268) (lf 17248878696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 111063828348996) (lf 761937) (lf 761937)) (node (lf 3482023) (lf 9224470996535902896148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476787339) (lf 3424597) (lf 8781559996377811468324) (lf 11476787339)) (node (lf 1450033) (lf 8855220874082240544808) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1157560354500165658) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517037) (lf 7748398199865981878284) (lf 16980517037) (lf 16980517037))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 9224443987032766529578) (lf 46732801155093)) (node (lf 12416639129) (lf 9371864822732938641460) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 115462009790546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982748884) (lf 1098968478562287652) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663781805736230924) (lf 9371648634557661675544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 9298239990318203011150) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 13288767508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034554964132026) (lf 9076491719979493965844) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1044936280432255140) (lf 7527109337371195686940) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107132035269) (lf 882794047046451212) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 130855440597066) (lf 1777825) (lf 1777825)) (node (lf 3326229) (lf 1071947981114949658) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112710479093899) (lf 3309923) (lf 945863685028069444) (lf 112710479093899)) (node (lf 11879653521) (lf 9298140890235679752232) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1157562554194542628) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 1126008767890014220) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230218758660702340) (lf 1144031966183538774) (lf 8781596042767016542276) (lf 7822230218758660702340)) (node (lf 12685107371) (lf 9372026953419035902006) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568553951430) (lf 1157562556744679498) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139654621749462) (lf 945849389766295594) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 999887088878043278) (lf 7896107267041817853976) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564849) (lf 9298276025712291807322) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 134150754304026) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 1107976777731325972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1053944578930204810) (lf 8043744272225569259548) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410282221707) (lf 141297580097562) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547813) (lf 666610819571810316) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 9002893898167406329882) (lf 3260709) (lf 3260709)))) (node (node (node (lf 96217938927759) (lf 3277173) (lf 1071972171176067154) (lf 96217938927759)) (node (lf 11363716799950966136852) (lf 9371783753541599313964) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 963886882651390098) (lf 141303217438830) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1144046262788145326) (lf 738671712278970388) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118759605141657) (lf 8855139796094808195088) (lf 1108000970342580306) (lf 118759605141657)) (node (lf 4094124085) (lf 8043744288718243676218) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1157562559697469558) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 127556637540456) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 160532187676709) (lf 7600770212876601507868) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663171) (lf 10805739540) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 14094221394) (lf 6375989279) (lf 6375989279)) (node (lf 9445881518900173848766) (lf 945864783331737620) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11611234445) (lf 6862999530218191224862) (lf 11611234445) (lf 11611234445)) (node (lf 14027432139) (lf 141302814589032) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 891794099475218444) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 9076870025646728658970) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 10000375941) (lf 3391821) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 105015105904783) (lf 8043681222930297585694) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1125988427461771284) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 9076536751577721241612) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 1126008769903280170) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 9298113871936450363438) (lf 16577454263) (lf 16577454263)) (node (lf 134704470319301) (lf 1125993376136511530) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768852) (lf 1071941383239876634) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8043492070650799079562) (lf 9371864802941729341456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 9372026963314640552008) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 1622158) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946306040904549089338) (lf 1099009160492515438) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1333122668064800809) (lf 9371720694350722990108) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 963883583378350274) (lf 17248977012) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 134153572876356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244301) (lf 891802896507895834) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624500363) (lf 3318163) (lf 8781596025174830497828) (lf 13624500363)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 141298385584164) (lf 1712209) (lf 1712209)) (node (lf 15369609389) (lf 7453367388276404027404) (lf 15369609389) (lf 15369609389))) (node (node (lf 1243039680132513813) (lf 981891931754414110) (lf 1044943978355294276) (lf 1243039680132513813)) (node (lf 16711622837) (lf 9372080995515052818484) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 137452242346106) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 107763280756804) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 121506572230797) (lf 7526983234382605828120) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 9150566961834990714964) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 134150351650836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084829) (lf 891802896105242644) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1342130966160048171) (lf 8855274910680699322396) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1044949476249747652) (lf 945844441829752844) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2900074) (lf 130855977467986) (lf 2900074) (lf 2900074)) (node (lf 3522841) (lf 891806195042828314) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293082253) (lf 3309929) (lf 1107993271613702212) (lf 95118293082253)) (node (lf 12550856885) (lf 9298275998224501112872) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 107763280912452) (lf 14027432081) (lf 14027432081)) (node (lf 13503584176538449985582) (lf 9076707888363561631756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3691241497) (lf 5829855753602429288464) (lf 9076870048736472842308) (lf 3691241497)) (node (lf 138001394393259) (lf 8855337977568157040698) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 1157560358258262098) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 1107978976351928362) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 8855364980474223640600) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 9372063014101892137072) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 107763145932836) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227967) (lf 7748398204264028389396) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 33538124898341) (lf 9371927859933582409756) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 17248338062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 765690011374141452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 945864783734390810) (lf 3162411) (lf 3162411)))) (node (node (node (lf 113811198697611) (lf 3252619) (lf 1099009162103128174) (lf 113811198697611)) (node (lf 16443187381) (lf 8855364991469339918380) (lf 16443187381) (lf 16443187381)) (node (lf 48933972369429) (lf 141304022745210) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913457) (lf 108861584424980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029859676187) (lf 6862900443329807499280) (lf 1126030762014883950) (lf 50029859676187)) (node (lf 4094074909) (lf 9150566947541339553850) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 11141218316) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 137452242190458) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517145063557) (lf 8855148809891132719132) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 1360033) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 16510140534) (lf 17114587355) (lf 17114587355)) (node (lf 1056889) (lf 1107994369917370388) (lf 1056889) (lf 1056889))) (node (node (lf 103915460010125) (lf 6863008537417445982238) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 141303619895412) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020815994978472) (lf 747682209934295052) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506497) (lf 882796797436133412) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13221666949) (lf 3359055) (lf 9224254832549881741348) (lf 13221666949)) (node (lf 131404458746023) (lf 8043744273325080887326) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 1157518573057687578) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175161517) (lf 909818393589792780) (lf 16175161517) (lf 16175161517))) (node (node (lf 1220755) (lf 3539325) (lf 9076707904856236048426) (lf 1220755)) (node (lf 3825655833) (lf 9372026949020989390894) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 1157536168062566468) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028069) (lf 91270472122404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8043618172539877081226) (lf 9372062961325334003728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 15973073006) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067163835) (lf 1126034056791670900) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 128104984289447) (lf 6862999529118679597084) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 17249026170) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 14094483538) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 8781388854094412939290) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 9224416962136467374116) (lf 42333143965709)) (node (lf 7583703057) (lf 9150422822457658785832) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 141300533067812) (lf 5436448841) (lf 5436448841)) (node (lf 1080992568731861164) (lf 9076680866765797359628) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 117108257235077) (lf 954870335869190202) (lf 1126008771648110660) (lf 117108257235077)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 1044946175029739594) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684415537923154006) (lf 127554490056808) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 121508719730837) (lf 7527046284777389129752) (lf 121508719730837) (lf 121508719730837)) (node (lf 516145) (lf 9372062998708729348180) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 11141333018) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 9224110708565712601108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96218878664843) (lf 7600977378459460927516) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 1098966829160628236) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 130857453863016) (lf 1908965) (lf 1908965)) (node (lf 3326235) (lf 9002776804577094483994) (lf 3326235) (lf 3326235)))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 127556637737064) (lf 112711552966797)) (node (lf 102266796671122) (lf 8855220876281263800364) (lf 102266796671122) (lf 102266796671122)) (node (lf 1728595) (lf 17248600230) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 9076743917160580661260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838921753) (lf 9371630615761105649680) (lf 945866985710436426) (lf 5838921753)) (node (lf 16845889723) (lf 8043699252721969889338) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 1157560359734657128) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 945863683417456708) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270353) (lf 6198817663272125448220) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 88520082333708) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 130852890460196) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889919) (lf 9224137730163476873236) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11068316686594672459788) (lf 6862945487022662680606) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 141300398669892) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098088) (lf 945833996469288972) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326251) (lf 1126008768829538330) (lf 3326251) (lf 3326251)))) (node (node (node (lf 927837190414786698) (lf 3424633) (lf 7453367404769078444074) (lf 927837190414786698)) (node (lf 12148056213) (lf 9371927868729675431980) (lf 12148056213) (lf 12148056213)) (node (lf 64327135158293) (lf 141300533116970) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 1071938084704993300) (lf 16175194345) (lf 16175194345))) (node (node (lf 1270064576834289691) (lf 6862963493724590800912) (lf 8560235117180634153034) (lf 1270064576834289691)) (node (lf 8389107741) (lf 9298239979323086733370) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 111060070252556) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979483) (lf 1098989369283215434) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810742502202318980) (lf 6641584557038233780252) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 17248583748) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 111062083518506) (lf 14967038111) (lf 14967038111)) (node (lf 2105593) (lf 8781559987581718446100) (lf 2105593) (lf 2105593))) (node (node (lf 6936768500368374268044) (lf 7379535385880762466334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432077) (lf 141304022548602) (lf 14027432077) (lf 14027432077)) (node (lf 7449960523) (lf 7748326142271943819276) (lf 7449960523) (lf 7449960523)) (node (lf 3227973) (lf 1071947981786038308) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 10403029131) (lf 3277139) (lf 1107994370991112228) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 9371927861033094037534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439662223) (lf 1157540563290570778) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517093) (lf 1107976777194455052) (lf 16980517093) (lf 16980517093))) (node (node (lf 1728659) (lf 3539327) (lf 9002956957358282653738) (lf 1728659)) (node (lf 8120639529) (lf 7822239241346715402292) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 1157559257807093828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 909817294212382756) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 6862891440528599253016) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 84672327663636) (lf 120410684874907) (lf 120410684874907)) (node (lf 138004481663163) (lf 6272586620770541846548) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8560118009301034123428) (lf 7379517370382741323804) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 91270270779404) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 16510402678) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 882796796765044762) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1207006484530069517) (lf 3162467) (lf 945849391376908330) (lf 1207006484530069517)) (node (lf 16174686383) (lf 9371846801737359360040) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157555957124677668) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 1044943974597197836) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 963886881576763476) (lf 9002920942854914785348) (lf 117110136283269)) (node (lf 67624193450027) (lf 9371900852629469298742) (lf 67624193450027) (lf 67624193450027)) (node (lf 999917878962176198) (lf 1157559258209747018) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204444672215) (lf 137450094706810) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615890572) (lf 9371765728147973521432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1056825) (lf 9372026971011221946454) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 111061009776666) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 945847191145693204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 129205167055019) (lf 8855355975473992138780) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486246157188956235) (lf 1157562552583929868) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2007269) (lf 134156391448686) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 7453367395972985421850) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7527046286980976582794) (lf 3482023) (lf 1071967773129556042) (lf 7527046286980976582794)) (node (lf 12483739794) (lf 9297969755648862617644) (lf 12483739794) (lf 12483739794)) (node (lf 185823505596499) (lf 115459862306898) (lf 185823505596499) (lf 185823505596499)) (node (lf 140203773255855) (lf 9076870017950147264524) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 7379400270195359711248) (lf 1107996572296069194) (lf 1253401)) (node (lf 16845856939) (lf 9371873833230728282170) (lf 16845856939) (lf 16845856939)) (node (lf 14564384921) (lf 1157562559160598638) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 1107993270003089476) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319057) (lf 6715326497336932417564) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 10805673996) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 11409866794) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 8781532965983954173972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103915460059301) (lf 8043555122140730982430) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 141300801323082) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1107963583054921740) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522861) (lf 8781596019677272358938) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1225005489071464460) (lf 3187075) (lf 9076680883258471776298) (lf 1225005489071464460)) (node (lf 134702591025317) (lf 7822230230848925761582) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1157540564364312618) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145137) (lf 738675010813853722) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407060603027) (lf 9371729694952907980816) (lf 9224317903835385970762) (lf 120407060603027)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 134149814779916) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727731871803) (lf 1071972169565454418) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1026919682631049348) (lf 9371702679952213475356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 17248632906) (lf 125908377247941) (lf 125908377247941)) (node (lf 778333) (lf 134151828045866) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 8781596016378737475604) (lf 3285391) (lf 3285391))) (node (node (lf 97318524510375) (lf 7896044219945569435678) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 1157532866306408468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 747687707492515852) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 891806195713916964) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p35490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180430385b10ee622d43bb8775001e2ad4353923119b6025c8918a80956b003c30186050c0e1dd43b98acb0b3e165c1a9834b016602f44d1922905ca14ac55a8ac5246b03c4919c6ff185948c605086030c0e1dcc3bb8ac90eea2b2c1a9834b0d0e1a2455f8aa1016602e405e825f127e268c17281550542135c2a282f701d648be091922d8f761e0c915c7a901c148a63b988b523dd08c6118800f0b6207cc530c27702fd08c630186070b6200cc3b9877715921de4563877515961da42d2859f244e05840f98a610c7a08c417a81d707f61f6c2548787157e224c343853d0e75489e1ac835306960a1c12d82591023026c17244bd8ee61de456384390eea2b2c2a080330eee22d42cf835f06a61a9c25e8811134601140299225827647d604d800c902315043b485a50b3e0d4c1a5815305ee1cec44988950f0e1e2440887bf07c604941b580eb09422b061729126897b1ddc3ba86a90d4e1dcc5648acb0ed216942cf85970142452c05c80bd0a4a24fc4d18ac502aa135c17b91d523ea15745608abd071a12f290dd2190066172c05087730eee2b243ba8acb0ef21da453086350c7a0bd42f9860307ae0fec2f483972436488c35386a9017202f449f89a302aa0a8426b85450dbe049c8cd8874a447327c910c371243f16bc3fa921d90fe20fa90dc7730eee2b243ba8acb116a0d4c1a586870d122afc55080b304be47bc17252198ee61ddc564877515961de42d4859f06ba0d4c0fb86350c7a18142f483ff06ee1a9c55f86872419485e3bc87750b52167c2e180190c6a18f430283fe95031dcc3bc8ac70b52165c1ae834b0c7e08842148a810c8e2af290ac59f06be0d4c09f80950279484e16e8256a41b32245dc877306ba0d4c9068c40a423048c907c7bf0f12225439d520d83ee0744530520b813a0032904c2e10136097a8a0c5c72281481e0128116a40b1de43ba86010c65480e170810ca27f0f7489f52018b52169400983b4a3ff02748fec025001947ee1318166a22b072c88a51f98ef21dd43038632a3ef178c37851f58a72156c8ea498da3ea0bb4174898ca3eb260417a89b2a3e70d941ca51d5a3aa049a0a5c34b0b2e052a412c01f00b903fe2c78825090102c6181815b016203fc09d411382b6153408951f182b60bf418f8360a3df007c00641138ada16b2088c113000e04428eec363088a15b48f491dd0b5a0f0c270838aa3db165c2cc8360a3d70ddc2a783fea3d3151c2a4838aa3cf025406051e58c1a198a3f4c7e9068144562d79115035d477622291dd0b59478e0c4819ca3c30d8c1c451df82d2069a8eec39f0849476e1b2800ca3b3007c02c51d78f1620f28eac58f0f76223c41947d9911e1f62412c833111e209241cc7891072163a409c83b1025226644d8898a3a740d427e902ca3a3223c3f051cf89ce1bba8e6c81d0f6321bc3d84c33986a30cc1b051cb85ae47261468258a38f180c31d51c585ae0a3412f51c38bce1bc28e0c6030c6d46fe120830102d207da622cc45188e0d828dec15d235a16941b051bb8c2216d28dcc5b70b6946de180824106c1038e0ae80e2a36b138422583770769312e6248c4b06c109f613e819302f9455e06091b122ad46ce1bc85b4a36313948d64bfd84ee03025fdcbfb17fa0d828d7c3bd227b44f40d851ad82ba039a8d5c807103946a63da8887905e221a8cec2f72339469e30685b4a34b0d9c30983d4a3471d5436651a18c220b7c0e4519f8c1216d21c7c365071d46763b685450682049c3f4919b911e1eea8ccc7710ce6465e1a0885d10be1fb28cac81d232721bc44151918b8e16d26f4c0970019205e44d8816908321042d74b27813e025c6f44a358ef21dd43b98b2d0c8a2c9a383c59f0b2e027c04d85288e031dd43b987010dfa1c0c3838b4a94631de43bb8a371462173451a47018eea1dcc3808af30df62bfa380c7010dea2bc28c7c7770b4a167c34284a908f62c1a580c3dd1601463620091328f031e043eb518b8bfe46261e09187a27a06ca8c2c0150019460e1b485b4a3031de43b98660900f21bc40347d18fa2058c3be87c4908b11cc8b147cb8f021f2a40fc5f9223d1dfe3bb87750b5e20fc422877b0efe1f0c40f816508ba098423686aaa2ff0f5c1ba517d86ce45ee30185b4a2f317042da4ae58ef21dd4572517786ce004c1f7838aa2eb1dec3e18166a2e711cc8b8c45d22df0dd48b6d12b103145ae00b800ca2bb1de43ba915ca2d302fc059800c8f4321fc3d05167823603d28b2c4ab08bd20864178820a2c345842d751638b5e11748b0c84522bf215440f515d83c218d28adc77f103e117a572c3ed0c652b8e3bb877515c61a245725159814e302a8abc015019145562d2859f002a00642545153823602ba8a8c8450b5d453e43f87c2a29b444c403514b8eee1dd424986a6a293445c0d85147803a01da8a2c3d72271450e2fb85f918f545063bb877504f21aa2899d133078144fe1df912d06e144f63ea913b905e202a89cd133077d44de0099122a26b1dec3fa8372a267446c4035131877e44be1ba912d900644ae43f87f4a2531ddc3b984b90d8d449e04f825ea24b046c0205123803a0032890c7d10361447e2d791150365447643787d0a2371df4421c8430b5d446625f86c6a22f16bc88ac7d1222721bc42151118ef21dcc1068662a21f0d741ac8181033d) (ReplayFast.packedGroup 6 0x740484b038c1a444255bc5a906be0d740494ab58b7a1de43bb81950bd52a9e90f8374907f20fc2d741758b5e45341de404f8ef21dd41ae83530c72013c0ba85bf23f229068a081f682eb2a9c130804f0eea1de431c81cb0ee61ddc58e8b1f163616a42d2859f06ba0d4c55a8687162e05d40fb91f90b6e170424f8a410da2173458183ab2252328455b8c42948330f45178c9a82eb1dcc3bb8b1d0eea2c7c3438b17009e2a9c3bc87750c7205d431992290eee1dcc58e8b1b02d2290456cc5cf170d2ad6553804f0eea1de431c87730eee2c7458d8ad902d205d452085cf0bd63352553c7750ee61ddc58e8b1f154e18f455a4ad98eea1de431c81cb06ba0d4c0fb8c4123f216dc2e08cd5193e17342e7894d86e21fec0b1463d8eee1dd411ac5bf0d5102d63dd888f0f51013e3bb8773163a1dd458f804f0d1248b4553404f8eea1de431c81e703e61ddc3b98b1d16360d741ac804f034e29042e78cd50b7e18cc30186050d52336405a801f0c79013e3ba87790c72079c019877316361da42e585b70c66180c30282351382013c4878157046e110433a88610f121e7404042358ee61dd458f87690b3e165c1a9834b02a6151417b873b112a1e243df812501d60b942958ad901e22c6205ac7750ef218e43bb8773163a2c7c58d8769053e08d42e780b5009e27042a282f724321cec2c488930cea21763c3885c816b1ddc3b98b1d0ef22c6c2e78235053e02d43b485a506be0d64487805b088219d442d878510ee1b7c26784d7162e253405e80e8a45b1dd43bc863903e600cc3b98777163a2c7c1ac83530d0a1a1c1438b17014202f405c89c1129a054c2a282f7024e135c150922c8c7b1bcc3b98775163e167c2cb835306960b942958ad90dfe2c6205ac7750ef218e43bb8773163a2c7c3b485a506be0d641a980b500a6003c4e0863d01d248ec4a68aa709ae0a8490c868500220a1a31ec7770ee62c743bc8b1b0b9617349008b028c7318f42d88638a4771ddc3b98b1d05361dd458f86890ed216941af8359016a014c00789c101d2486426b894c816b1ddc3b98b1d0eea2c7c3bc8b1b0ed216942cf835f06b20d4c05a817302d600545538a4101d204fc344829b0b9e25344e084d7243102d63bb8773163a1dd458f8779163616a42d2835d06a607dc8fc85b70b7e170405a8aa70d1233542e683b5160502d63bb8773163a1dd458f877916361da42d485a506b20d4c14380b5017e02ec4a68b17076a270426b82a10d0e48ec581523d8eee1dcc364523b8b9a486291cc7770eea16fc353523783e618d2918c5b70bd1489e010800c95930dac55fc0a109512a862d2835f06b203924d1c7790eee16e42f4493f8eee1dd42e286a6916b05a414347af81320996007800c8463008c00640b38ee61ddc5648775159622d43bc87690b5216942cf8353069608c413287af0b8216dc2df86c916b2335c66a86d50d0e1a243698abf154212a405980bf017a028405c89a304be24fc2a282f701c21ea43c187bb111a049c0918739006603ac37982e5001a06e401783ff0c7132d62808cb4a44708dc2208674a4370bc439d521985ee151436f873b241b21d48bac88f111928be5178374958f1ddc3bc85ea957b16bc8ba883e956f0dbc517c7fd0f96059a3fdc7c90fc720bc3fd47af84621dcc45a85b484cb1dcc3bc8ac70eee2b242e68ab70b9e28bc2e582310eea2b2c3b4835d06b21ebc31a8633157a0ddc55f86870a7a069c0b0816915420bc414d82650e761f8c43c8890957b1dcc3bc8ac70eee2b242e68ab71577172c540c5a90b4a0ed23d7c7730ef22b1c3bb8ac90b9a2adc2e585a90b4a17041da44bd8f161eba134c5bf0b6908c63b9877715921de4563835d06b208c413485cb0b9e069c5174269950208c413485b10eee1dd43038603244e1a9c34287730d9218143bc85a50b3e2e1c2f48abd09420fec31e84bd15752af6019868506a60d2c04f848f04be0b9407587730eee2b243ba8acb0ed216a42d2835f06b203a41d6893f02aa0a8426b86df10ea21dc3c187850f76223442d8abd0202268c562c54505ee049255ec7730ef22b1c3ba8acb116a1da4562846b0a6e0e3439d8abd067610cc33a4a818b621ddc3ba86070c0609a411892270d4e18143b98ac90ef22b1c2d4859f0b2e0d741a981f7243218f41ff91eb091e2adc29285cd158a336465c84fb199108c613487730eee180c30286010c0e2b243ba8acb116a16942cf83530696483490d86850d0e08c455f91550946027c12f82e52452488c66991fd1501488e3b9877515961ddc564921b0d0e2afc3428231241a18142d88779158e16a42e785cd145e488c55b4c0d981a1b4460352298c0a16c43bc87770eea16a42f585e9244705a48f5863ca43745045c7520d8b621dcc3bb8ac90eea2b2c55086a9156b1a245c742698b621dcc3bb8ac90eea2b2c3b480a1156a058400a920d154205fc34482f1053618741348abb0fc615043c288910e75483613b8ab581421dcc3bb8ac90eea2b2c3b4920d156a2a8434482f10536486c30e8abb0a821cec44887850fc6099a90dc7730eee2b243ba8acb241a2ad455086890b621aa400786070be61de4563863d24360f5c1fd8cd50b9a488a906c6050c0e16c43bc87770eea16a42cf835d06a607dc31e83ff241a1274353520d8c0e48c49064ab58c0a)) (q (ReplayFast.packedGroup 6 0xa8426b877516a20bdc2a283df82a648ba11ac7730ef20d2c2cb835f02922884077877516a20bdc2a281530ed216941ac83de816f1dd43b9877916a20bdc2a281530ed216941af8359016e08d44a983df81ca028405c9210846b02dc3b987790696165c1af814914421dd45a88777169e167c0688b3f07be08d459a84610a52183c39142358eee1dd4236823487bf1dcc3bc8777169e02dc3ba8b51099e2cd411ac687014a30945fc827b0d5502de3b987790696165c1af8149144223241a9814301da2be424080b7166a497c4a980a507be1bcc172802f046a003205bc7730ef20d2c2cb835f029228840768af90b4a0d64267895301ca1dcc3bc834b0b2e0d7c0a48a2101da2be42678953017202dc3c28029248e2fba3c2c4810ee61de4464800c899f1dcc3bc834b0b2e0d7c0a48a210eea2d443bb8b4f0ed216942cf84d7054203440678b3f0166118426085290d621bcc2678689049e2ab2267c2f70a8a1cdc90686da89031dcc3bc834b0b2e0d7c0a48a2101da492457c43df8eea1dcc3bc8b5105ee15140a980430eee2d3c3b485a906be0d7434384cf0e6e223444888950f061e143c48833104e1efc2c7848124360f7c02783c3165210d492242358ee61de41a5859706be052451080ed15f208d459a8ac5958a1dcc3bb8779169e133c0a9835d06b20d4c1a580a1237a2f0c4a98783054248aa11ac7730ef20d2c2cb835f029228843bb87750b4a167c93c80b7017e005c4a980d1167e118411a849ea4f31dcc3bc834b0b2e0d7c0a48a210b4a167c1ac80e512a6034459f846105be14a293ac461094149ce3bc8773002e0e0459a8ac5958a2da2924c7790ee616941af835904aa025c05980e5249149be1a9835d03ee49763bc87750c7149260678952a46700bc00643898b920e225e1c7730ef222343ba8b5105ee15143bb8b4f0ed21a1c39d4ac58ef21dcc2d2835f06b2028405280e912a508a63b4835d06b20d4c14381a70d0a172c36f40438ef21dcc92f8953158a28840688b3f0eea010c556822924de23242d28597010a130404f800d003a497408c80a301822f0a021c2290ee61de45628a2124de1ddc5a7925f12a60a8426b80330eea2d4446485a50b3e165c1af83530086021493a800d003e04ec4e8854505ee02d40528b3501a2033c59f80b3098211841278b450e4a2be4606c0ef24651eee61086d1184d1ea66068c0a810b1ddc3b982910d91010e11487730eee1de45a7925f12a60a8426b815500661dd45a888c90142025c924800d01c21ea43d587830f0a1eec3cc921b13a20114021804714f22454027822f0876021205ac155016949263ba87730ef22d442a2853d13a202f459a51218eee1dd424786a6963b21e43d542298ee61ddc3bc8b4f24be254c008800f0026448434282a109ae1da41ae8359163a069c2e586df10ee1e143f585b916362b14510822924e544863ba87730ef22d443bb8b4f0b4a167c1ac835322412b163bc87731192492493b800d001e49243b98779119249dc00680130022497c4a9877516a21ddc5a785a50b3e0d641a98ac5224149de2cb835f0696026c0a44ac5a4ee450434287730eee1de45a7925f12a60a8426b87690b2e0d7c1ae83590696000c58e81a70b961b7c43a88770f061e143dd87eb0452097c0a487730ef2497c4a9815500661dd45a880eb01f22b144e84229a4de1dcc3bb8779169e497c4a982a102aa1dd45a88769049e060457c8a9705da0c3c1a0822b045224540258a78963b1de43bb914d163a480293bd14124921de43b988c90eee1dd42d2859f06ba0d6435586a90b721714250809f001a48040d3914ca4e3003c04a800ca4930d7c00e9248a4df1dcc3bc925f12a649bc4649271001a025c3ba8b510eee2d3c2cf835f06a649d4556868924ee302c051809b0276274293bd25f0ee61de44a9926f119249c4006809724ea1ddc3ba85a50b3e1aac35485c5013e128293ac7790ee6165c1af834b04a2026c0598149019e2882939c0cf016549c63b9877924be254c3ba8b510eee2d3c2d2859f06ba0d641a98011001e004c0ce914d240217ac2dc912189520a1c59a9121155949be00e8bcea4db16ec2f451e58ef21dcc8f2526b88424952934c15501c202143d588790f31499e59a80bd155949962d485a506ba0d640d283b32299452e2df914aa4c716f42f440b98eea1dcc3bc8b510eee2d3c3438689166a02e455652618b4a0d7c1ac800f01d1497e1ae835906a60d2c8de525d93a2011c02286388f5b20ec3d6525b845a19d292cc0290019495e3bc87730432198a92ac6010cc1486e17b8126961f02642334a4d8d12486a51fc7790ee628fc2e68a4c947f1de43b98a3f161d494e1ae835923bd48c63bc877724611e6e3c3879aa4a31804331524f86c61704926c017071502d607080b5024d21b6440886ca49710a48f95249803e052a923c27b0c7949160498914949b174c52652438b8e05f251fc5cf147d49063ba87730eee2d4c3bc8b510b52169491fc3b524772c54916c5cd170d48a63bc877506ba0d4c31c85bf23f207da8acc2a1243145363bc87770be21dcc5a78a4d161e174c5c351218d124562888c68905e2099c36f87e1111e21d258ec5b90bd51fee1ba879f8ff605923c5c78b0f3d1df63be912096371ddc3ba86a89633027c0064b178b520d7c1ae806300c2) (ReplayFast.packedGroup 6 0x135c36f887710f2216c2df80430ef216a42cb834b075a1e3425f86a706ee2c7c21c888d0f122b2c14a85eb0302496c54e488d8eee1dcc36348758eee209c2df87790bd1209e3ba87730eee2d4c021923b0eea1dcc1af924706a6167c413813f0276007c465920123e9209e3b987750eee2d4c02185a90b4a209c91f47e186be16941ac87e0904f1dcc3ba8827162a010c3ba87730eee48b45a948278ee61dd43ed8aaf0eee2d4c02185a90b4a0ecc03280130fea2c5c9298ad914a51fd62df87770eea0ddc35347e181d225523edc5bf04c22c6a3dfc01f24151ee62dc85b48db7054c17b806c8793082c03d406d8a8a483c90d40658db601b4032836524ba0f242e287770eea026c353838100190f262d4859f07fe18141e4478d8b8a44823c4c7750ee6035c5a046db86a60d7436d8a408f0f02548c2478590761efa36dc1e10b7e0d9405c922880db0d941a9834b00da1e0c36d82e48f070d94392c60304d11b6e36d86a48dbb17142da46db8b7e06ec2da43df87be273c4da80f312e90f7e36e8a0901de2bca036c06d0c0e08d61b2826883730d942da414b9766308408d8c0680db052c3ba877300da0d4c1ae914103ee167c3bc87750b2e14ac31c83c50791052e2cf835306be04f43b9859706960f7c8a086db02962bcc0dc89b482970d4c8a0859f06be04f403283650ee616a439289cf0dba49bc0a59277046a003491c838107fd1c961a9835d03ee1dd43b98359069603c44ea898f0dfe32445df81d118891b6e1a9835d03ee1dd43b98b9d182e30b460881d114fa29dc37f8a6687bf1dd43b98724846b0d9420b860507a906e60778149141101961ae83530372009c520806483a71dd43b9859f0b2e14ac036c6030e4501960dc8029004e491c2cf835306be08d409e868506ca1de43bb87750ee616a42cb834b079216c435386390c060ffc8f5852b05ca44841c8806500da01bc1ef81d30db61e0c5d68ba5173a2ec40d584fd15e51e0e02187770eea1dcc3b485a506be0d640748035122e246448388d70b9a134c8ac46db8eea1dcc53e89e114ee303453341d38ee6263c0e981ab13690f263bc87750ef506e611a87790eea06e436d925d07921dee2df86348db700c4352c7790eea16fc303863483a7010c3bb87750ee61da41ae835913a623ac4c789b512ea26340ab8441046e0c44352897f0db6223444987830f0e21643ed867503a6172c0b081a68db71dd43b989d50ed2167c2cb873b0e6a14dc379852b139d1a962e7829f0a07465c33a41b9846a0d7c2d4835d0b3e0d4c09e80430eee1dcc2cb83590a0600bc0db81b923ca10a436d81e1245216fc1ff86a52242067c5c3877b13a6173c4bf477b8b3e165c293835f02961dcc5c387270dba2f1a393c0430eee1dcc57e85cf14751b7607880ed143d1a961b287790eee17ac1c883a10d491b6e281802f0b2e16a40db91e508520d941ae83590722061435283a103c2069a352c5a90b3e0ffc914816d02d22c6a281c35306ba29021efc77307be2652267c2c303610f7e3ba8773153a2a4491a8a84846b0f7c11a4481890223ac01d88fc890300dc01c898e87bf00b42d480250ef21dd42df923923d612041ef863489030d942d485970c0210a41c843df8b7e0d9405cc61d0b6902de301872680871dcc3bc835f008602e42cf8353016e274409f9247171d02e61a980430b3e0d7c3b98779016e274409f877516a21ddc5a786870d12499a05bc0430ee61de42d4835f06ba024c48a80b7009e00dc5b040b78ee61ddc3bc8b4f06ba0d2c1a98359237a254c15084d70b520d7c0218093122a02dc3ba8b5105ee151424084cf0d0e1a2459a8aad017247ac8a68b6107be00d405088b514f1133e5c784818b52010c05b859f07fe17043b987770ef22d3c1ae834b06a60d648de89530542135c3ba8b5105ee15143b485a50b2e1a14890873b111a1e0c43a86db0d62130459f84ad170508d68a09228817302dc02187790ee616a42d2859f0b2e0d7c1ac834b01d6052451080ed01de2be45a28527099e254c07280b9229612445dc8c9f197e0ffc1ee804e816f02dc3bc8773046a2d1429187070ef21dcc5628b350ee61de405b802d1192003423687730ef20d742d4835f0086024c48a80b7046a2d1428f8b61170600dc22e804f103249cc3bd8b770fea0dd205fc7770eea16a42d2859f06fa0ed4250849f017e16e43544235816e00b43ba87730ef22d4417b81190eee2d3c3b485a50b2e0d7c1ae835906a60d2c27782350b0215742b0855b1652288459f814d082e12fc262809d0d62045404291bd12a6499415085cb0dba1b2443a824f0f062ab43f086890146099a11ac4ef016e00b408c82350136045211ac4ef016e00b407580430ef21dcc46487750b4a167c1af835d06b20d4c16e848101ca08d44a980a3014a2ab459a860507a60fb425486a5228207dc31a448189de02dc07583b70eea1dcc3bc8b5105ee15140a980a102461ee43df878d0f1220b444a850308ae02dc01687750ee61de45a882f70a8a23243bb8b4f0ed216942cf86050e760f4c342868707da127c59a42358ef21dcc2d2835f06b203942408952816f1de43ba87730b2e0d7c1a58149144202dc5a280ef046a254c06780b30902028c5568785185a183c12787268f0b1dd43b9877916a21bfc1278af889031dcc3bb8779169e))) (q (q (ReplayFast.packedGroup 6 0x21c2442c85511091f5e3bb87d7111228a42e68a24950f0b7c39147c38b5e48743e14a858e9629f64ea8c6494f329e465a8c1e94f313fc27d8c1a94931ddc3b980431692173c52449558b3e165c295809d0a4902ce4aa89190eea02cc4aa86f9158529de3bc877500862d0c37c8aec94cf1b4459749b58eea1dcc4da891915d61bdc5744a5790de214a52ac5f50e96220a529c74b0e1d294616e852a949717ec28083c0936b1dd43b989b515cd220e387911b1105290627f8a208faf1de43bb87d6947f2cac5458645164928ee0e881b0946307e488f4a2793aa1de43bb89950df228c457a85d3159d26563bc87770eea26524eac7770ee6010c51f89d50ba22c4a511c70f232a117a444c5cf0ba22a223ebca93144e174c54347038fae1c3c3f388888dfb1bf438180be9443458422f49e18df21bdc8c449d58eee1dcc51f8a5093a31d2c3274851910221424e7cce1199e1e3465049b596761be459e4849909216ba4cacb4d1496174c58649558eea02cc55886f71565246638286ff017d245647b8b230df22c8247fd1150c6923de3ba877315b62b7c37b8adc919717fc0ba485b8bfe216a45ac5ff235d21de3b980bf15221bfc542487594ae190c52a485f94c6260401b88f690b70f5c0ba483b8c96191c02148359846140466f48298a02209e2fd91389003054c052829d01c11a8635085b48fc315bc3b3464d8c9a173c35c43b188aa092c04843af875e168c1d847ab889615242d646738ee219ca3d4c6a30aa21d1a3cec775055e1a6c376413f82b604fa2a1c36104d607da29ec09f08d5032e17b8738818b032c00180c489a717041c3447d8b820e2a21ec4db0ae611142d643998c0219a2091c15305d603c4091422d873223fc1168914873308dc1158a96824f055c01b8543024d0df60a982f3006a049a1afc76d0a7a1a3439d414b86d20264249846881d3008c1e740e789be039205fc7730eea16a41ae835f017e024c48c815701d21ddc5a987690b4a0d6407389550542135c92085cb029621e443b87ab0dbe2ddc07080a1104d052e3b987750b520d741af80bf0126246407492410b96010c3b4837c817f02fc0a58b65003a1dd43b988cb1bd102fe3ba877302962d9400e88cb0732275405f800c87330d4c3b987750b3e0d7c0a58b65003a232c912414b81d20044007885a817f03a405f87750ee616942cf84a916720e6405287e081d32d943ba877300861da41af85a90b3e0d741a9814b0b9603a421e801d004a04f44ea81530126246411b84412446218441d879d010503a605f87750ee60d7c2d2859f06b20d4c0098019002e04fc14380e913aa2abc4aa80a316d110f63ba87731196003404b843d073302fc3ba87730eee2d4c1af85a506b2302c074895507322ce43458aaf04a249dc56580cf144510f63ba877306be16942cf835906a60284074895507322ce405289d5116a04fa1ccc0bf0b4a167c04f84a282970dac5b287750ee61ddc5a988cb00861da41af859f0b2e0d4c3d48b15087a1734269839916b21ffc400887910be20d4414899510ea44dc0068bb3004a00a4610813d197227540a581210236163c27b8b4b0a4e115c248847d167121d64ca80430eea1dcc3bb8b530f522c542e680bf119616942cf809f012e21d42518388932b00644ca4953841607223d4c7730eea1ddc5a98043170e173c52980bf06be16942cf835312a6027c04d80971542128c3d4813b12aa2ce405289d492a70d643b987750eee2d4c0218b870b9e294c5b289950032232c1af85a50b3e0d4c89b800d004a04f44ea89b501d21ea44aa80a501462ce44a98aae936b0d6413b9156932b2d943ba87730eee2d4c465804306ba0d641a981a714a6173c61e8875002e025c0069137004e2ecc0fb8c8103a229f24c7c7790eee0e84936497f801e489a42dc0bf0eea1dcc1af85a50b3e0d641a9828701d2216c2548aaf12aa302c0538b3892eb07dc1ff863890eb02fc66a8c3d0eea1dcc1ac835310e9254e1bb925324b924fe30389078b86457247ec7790eee498a3d4c0bf0eea1dcc3bb8b5306ba0d643d48085034923260118de8916b1dd43b988cb06be167c1a980a10276007c8fa488d8ef21ddc2db85ea8a7f029429f80b490eb301c1438263155d209e05f87750ee616942cf836b08f6209a42dc0bf0eea1dcc3bb8b530b4a167c1ac8353050e12a4557868b1671209e2548b388fd721843c4c83b0f3910ce11b844101010df642d9222817f21d42d485a5111a02fc1d6837d127d02fe44688750eea1dcc3bb8b530d0a0d7c1ac92470b4a03a44aa82a1104e172c3b484d70dbe21dc43c87eb106a05542df804306ba019456380111636067435380bf08661e24565824f03022bfc54e822d061e0d0417582e913aa014c53e443380861dd43b98769071a11845968b4b086615742c785390a6a275402a8b1e911b21d43ba87730eee2d4c342835f06b2491c2d280e912aa0a8441385cb0ed2135c36f887710f220d40aa85bf1196010c2cf8353111a01941d088b5071a2cb421986a7094211842318b4b001a157400f858f027614e44ea48b5904e223443a83a100ca1dcc3ba92470b4a16fc46587770b52167c2cb91f30d4e16d4250809f001a11ac011801f003a14ac3048428911b21d43ba87730eee2d4c342835f06b2491c2d280e912aa0a8441385cb0ed2) (ReplayFast.packedGroup 6 0x24a0bbc25102ed2f6e0fc8bdaa22b47cc1c884db22294a362bc8422a5170e5c1c95289a2ea1fa2943c46d09de11a2942c4d9095216442625283832a061a940c46d08c949fe290809d08d51efe1b487bea3ff0da48ff527d829201ea93dc30104720d825d8c39109b613025d7cbb1175e0d8293cc6d10bb149ce2778adea4e31a8c394526f88e61a52348c6d10d2149b62398f44a4cf09c463b5265839606c2530c1cb14c1498e2238390a4bf06540c2525d84f2096a92dc4fd108616bc40388211785494e5d2889aa49b12ac8f9524989b615dc26052478022448a922c45b24830e5c2558392a47f47cc25586bc96a32d441e0523b87ae0efa91ac1f90365018e031800100bd48be2348467095e144a916c40f22b148ae394872306561f82912c1810be1488e15486eca43b103c90dc3a30721486604f825c8efb1df43e2521785121ae2908c4ef08d211b41ba520f813212342344b21872e2c828fad1f508d1144e28485130b59482e0098386a3ef123c23391f580060e2a8f5c08700b147a6895837096a7116c40e8819100e44ac1de8b5306dd479630487b8a3af1e4402051d585c22c228e7c3c1238746ac22e51bd8e921af28dbc207235f065c0c251a59f8e11dc790519d821e056c09785aca32f11dc22d4b8389fa2e0a8cad1ab0781463e37685eaa2bb0a843f85159873a0e428abc3a107212c5e58b8872a29b0e841c9514b87ae11b41c551378bda17a4159912d89ba1bb2890c3630b7616d288dc39708da478288cc261056e096288ac3b50b2a1302889c2892223062c0c34cb58da21a4a655cb170b5d31de165825c98430b446104c5784fe064c9214c37880205d2616c5c9161d308616d836085030a040bf4c1b8ab20c2c09f4c178eb21982608c2b7036130361038c07832206125fcc27b163d2c86590839097b70a240c44bc7908644740d781f9107e453c0c2818b02c52f0e44d83c1174b12ac5914b9d89fa0e441c9840109562e0e1e091ab113529360d88167056e29325bbc8210f912da610c818496cb10841c84b4f8312061c0fc818b169d2d860fc818896a70e5c5a8c40107212d3e3e881ae8e7f1cfc3944b4d82c606bc5a5c18b03f206125a1c3630db92d060e5817e967f1b4459ec84110da1aea59dc47308b52ce61cb8390966b17241c54b2d8da20a2435d4b2b856e06ca594c279163d2c962e4801907152c8e20091f2964310041de4b1f85c22c6e04d825c962f208422d4b15a2c2226a587c01902fd2c368b7845a9613007c04a812902292bfe1de912d06dd2936130825c913713f422f488f8ce2220642e883290ff1af422f874909de1caa2a1c3010a85054e0a991d480db054c03648798eda4442437c76d2431219e050918e8a7f134429f486582a64672400c4d11001032e3b680ca90ab1dbc526484d803e49c2417c77723ed1fce15591b68fcf1ddc8e146df8ede1b7a092c15302491d463b587508ea71dac3a9407f82ae01fa39ac76d0e6902060ab80808ceb1dc433a40e182aa038239bc76d0e6d1cee3b6873a8e671db439947398eda1ce2338c7710ce11f7e3f987de8f831fcc3e047b78fce1eda3d3c7e70f4d1e4e3f387928f6b20bc3da47a5905e1e923c8c82f0f211ffe43c87fe901f223c407482d913620b2425c85510cd1ece42a87b28f4721543d1478f90de1e3a423c881109920f643f8864906f21fc42545af908e16ba2c7c83d0b1d20ce41b858e906320cc2c747ef9062163a1a0c7ef06811fb63f6834095f30d8c89b408382ae020a3f0c7730fc11ea63ba87a88a7b1ddc8e744d386d214f2073c15d01cd0e2600c838886bf0d8c26940e986ce03a2178c2f106bd11f61b1847c8867055c21941238a72048a57ac77124452bae008921695d30d8c9264ae786d22c3a572c36323d109f600a827c946b20ec51a409382be024a048c15f012104ee0ad813a870f0d8c1c3408f82be023a09cc15b027104f60ad813c87a30d9c1e8414d82b205320a4c15902911a0e3bc8682870b0d8c1c2438b86c60e2a233c36908cd11961b4846495bf17fc1df438386c60e0a1c9c36507250e461b2839088d30da4234446b86d211aa1e6c36707990f561b383d481cb057407243cf86ce0f3a1e9c36707a52b763028ae48de31ddc37847678ee61d9a377c7770ddd1bb63bb86ec8dd71ddc37546e98eee1ba20a3c159028d1d963b987648ec71dcc3b147618ee61d823afc7730ebd1d1e3ba8746955b008455643b182be0ec2058c54d01612b6e01791a495b3241c63b47f18682163c8eb87f0959f0d043f987f0872b0d942108394959713ec429c3c1085b46ac22f44278b5e444c4294225885a1654213421f843e0d1c1124ac5813e0da42d2859f0b2e0d641a984a9050e11a4528825c93a317d44e84a8984ca0a1a483c8870c0e2f6c62b820b030a062c01381c503962a246558cb10bea241c61b8ac38f86058a1e4c0270791254e0138952956700ac557c2dd03912a1e3bb87730b4a165c88c48878c222a1a405c4ef22651c3e387888710152ab630381e7038d2a861058188953b0d9c2da4a85950a335a54bc5f50bf632f2548c2e3122b1dd43b9872291ef23dc48c87750ee62452545c02700f52a2658187730ef218343318213179d2a1e3ba8773150d28a63bb877516221bdc5844a258da21aea444c7750ee61474390487190aa)) (q (ReplayFast.packedGroup 6 0x25d4962863881f72dec1b2809b004a00342d2859706ba0d64260829101f60e343b48011033a223453e476983f61de43ba85a90b3e0ffc4ba863911fa05ac53e40fb96f616a41ae8391258203ec049470796f64a9c2d485a50b2e10a48f984c105222f3a15fd175106108a62cb87770ee6169436484c10de60d2c1a9805305ca026c12d8b7b031207ec1b287790eea16a42cf8bcf072603ec012800d07fe25d40b9863881f70d941ae8359003e003490080110b6e067456340538eee1dcc15f80530d92097c893809b10ed014e15f86f303f62dec1b292a70ef21dd42d485a50b3e165c3838769030a03ec29284c123e610a443b809b004a0974006811500a608a243bc59f0de6165c29285a5098226d43b98a7915e60b0c61384ad183d03ee3b48b7b030a0afc0fd8365254e1de43ba85a90b2e0d2c04f9219045203ec0e9814910ee20ec47b8429003a01cc00687bf80960ae6026863881f707ec0c282290ef21dd43df80fb00a7014c02a863881f707ec0c28229003e165c1a58115021a03ec0a642298ef21dd42d4859f07fe46fc31c40fb8b3e1bcc2cb852b01d62dec0c2804303f60d943bb87750ee60d741ac835323fe05bc4ba8033109a498414381a70b7e1a9c2e5846123e6273c03480fb057208a44898af50fd610ca15cc0bf00861ddc3b98afd13a6245c15c887a84530d641ae81a70b9602fc0218773099208a419c82a1124e235c43dc545024a2bd442e87bc84530d641ae81a70b960d4c1438685017e010c3b9886f045223ac43d885d15e9273e012810d009201ca3b4c70706b20d2c14a4707857e4a9c54b86f316f6167c2cb91290522149443b883b16b2316a15fd2a7152e2dec3bb877318f60afc89486c718fe12ac33642bf86ba0d641a9834b057e062462542bf991a07ec6398043254e2a5c3bc87770eea0a2415f8c890b7e1a9c23691510b5e21c43f186b906e60e5c2e685e919010afe1448c8d03f631cc63d92a7152e1bcc3bc87770d0a0afc64085b70bd20e5c3838251147e273c63f84fb0ed1273e4e78466947f31cc2368a2ba43e0dca4e7c4ab0eff07f435e47698d0a31cc3b985a50b3e165c2928c7f093e11cc59847078de61dcc2d2859f04ba486404d80970e0e127c53c8c0b166107ee5bd898f03f6062463281fb03121ddc3b986c918d61b645bd81fb03120d942e085b50c061dfc3b48a2a8eff07ec36c8b7b03120d942e085b50c0617cc1ae835906a60d2c41d8c6f18b62d6462547698e9631ba398ca930ef21ddc3b98a3e8db34a9c5c541fb96f60d942e085b50c0617cc3bb877303f644a436bc6c7052212ac62d8c6f22a2457c631866f89f6117a336c4fb144107ee1448b7b06ca17042da86030be6263c95381fb197a32146698cdf19ba19b466d86d116b245442008871249a1aea336c78d2282332c61f84fb14b21dfa0fdc28916f60d942e085b50c0617cc4c787770eea167c2cb81fb0cda335465c8c8119ae3364354878d0e96093c2928b59107621da336c28903f62dec1b285c10b6a180c2f987790eee1dd43368ce319221aa48a08261188e2af40e581d10c720fec5df466d96f617041b285b50c060a240fd866d0be60dac3bb87750b3e165c3378ce1139e3234354878d09f62d64127852514ee20ec32188768cdf2dec1b285c10b6a180c2f9859f0b2e1d2c3378c890f1a45042928c7f186213ec524818b0efd19be3a58b7b16b245442008871247d19b61b285b50be61ddc3ba8c7b197e1aa48a0826104a230e455e8bdf03a22be45d641fb96f60d942e085b50c0617cc4c781fb0cda330c5918cc68cdb2dec1b285c10b6a180c2f98b97057f1de43ba8b2316b63234424878116b220ec549840503661b6436b82bf0cda1be43218a948cdb1da402180bf0cde19b439787310fe12d662d7913b10921e043bc877502ea0f041eb891924ca18e2591c6d10e961b5635c81fd90e245420fdc76916b232e46408cd719b21d2c8a88043017e21c439787310d721af436a86d309562c8c4218a570b5e44ec0ba83c113a210e427a81fd03f61fc2969c5f7152e331a968d13b077928ae4c787770ee62a6c021835d06b2173c0d28a2aa59f00ac17181c8a59b0f0c29252cb8ef21ddc4ea86451666290c2e98b049817300c66684751815300e239847b18052ade0148417156e01da547c35d06b2478a53fca8d151e1a2453f52c9999e1d2c66852c799221d2c64652c582d622341da524b8982492a320c6410b5d4b0e42088470bb14b062cb834b00ee01e495fc02502914af61ac834b04b24864543829490eb1de43b98874a577072c0d752b983a22f1a95bc3d70c71227642e889ca56b203c1f152b38b820d8c8bd4a9390761de43bb87731526190c54d52b18b8618ca538c5ff243d29be3bb877502ca098435449758ef21dd42d4859f06ba0d4c4ba4a5983160614633487594de21d452c4a6f90761de43b98a6f0c8a29c2957c60500460fd41e852ad83a22b0a955c367255318142da4add8b822b72953c7790ee64942952c7790eea18e41ae834b0c0a46041e881b704414a8e30283d0a543197c3b3529f85521bba94ec2fd02794a6e2a3852aa533025c13b825ca52f00641c352958b620e941c984dd0bd106660cc8186843f087c110823b030d2f5e5ea8bd70b594a4e290809d08d1175e36885d6a52301ec03a928f847a) (q (ReplayFast.packedGroup 6 0x105420b822319b617d420081f91086295c4e8808519c11efe07d81ad0c0a460466d85f515ba327c021835d06961f4411092a5120e0f5c3df47d38396058a3e8c0fb035a18148c08cdb0bea2b7464f802907a20f5c36b87bf87221cc61cb92208e071c0c0d946d9910a1f4a36bc1ad195903ee07d81ad8c0a16fc54e40fb99c618143bc8773035a322407d8cdb0cc2106c5f7464987ae0dc20d6c605120e11642c483c307220e5c0d6458980861de43ba87730c7215060da872288b31dd43b98720835b241c634804304162b7464f92a515b647cc1eb84ef0a3a12ac1b88ccd22b61fe207dc63f00860d741a581a90bf2088465680290c0a105c1ea91f309de14742558a211999010e5bd80430db203ec2df858901f6150436c85bf19122dec1b280430c0a08b462092a719b60d741a992af03ee1f445dc40fb8a82010c56e8b7b254e1ddc3b986d7035a175c22c8c8519ba03ec89486c7199612ac239845b1032453c895864902c511660d6854106ba0d641a9834b0f7e11642fc8c8d010a312a22ccb7b008606b456e85410bae1ddc3b985af08b2208464691290d8e31fc2558b3a88b31b5c5bd804315ba06b42eb883f229e44ac3248abd02c609840c58459030a31aa22cc6850b4a167c894849f0e0e11cc22c8373072e4b2a383c08518c5192636b8b7b00862b740d685d70ef21dd41ae835906a60d2c0e581d10c720f5c1fa8375177611cc8948bae8baf32840428c52835b1b642db804315ba2dec95385a90b4a167c2cb81ad193a326c3688731082e2f5a0d6c6d70db216dc2a0804315ba18145bd92a70ef21dd42eb8c8519a603ec36881ad10921f2c0b181cb03a218e41fa8bb4835b1a143bb87750ee616942cf85fd19be1c8428e84ef1996127c2398a8d05e206b43e481628baf1a1436c85b70a82010c56e86050eee1dd43b985a50b3e175c2fc85f519223204390851d0da2127c63f8473166e192454645d780862dec41f9151106e21c438387bf0da21cc420b8bcf03120614144818b0d7219142eb47bf8db216dc0218b7b17ce105c9578ab68e0f1b6436b884314ae21243c085b716f60d940218605045a15041ae83530e0e32043df92af03ee2ecc3e8c1d110e91efe3ba87730802274466c876996561c8a383c6d71086295c42487810d62150402187790eee1dd43b986d115261cc454d89d10e0e4b1c0d781cb03a218e41fa8bbe8e0f1dd43bb8a990dae1a140218add0c0a1de43b985a50b3e1c8428e83c3093e18e454681cb0d1a2af236bc6d90b6e2dec1b280430c0a08b49538c3f0dae310c61e86d10e62105c5e546d9808618140dc8b7a8daf4a9c5bd8365008618141168c3f0a8230c42fc835906a62b741ae834b18661ddc3b991290d8e30ec255863d88e632aa2c4c41717dd15065bd8365008618142da85b706b20d7449f81a7030a2dec0218605005e0d942da81c50c5e0f4420b8bce88b31ddc3ba8a7e85e320843f182f0887311cc22c42f188e60dcc920845880874a9c5c58b7b06ca010c30385b507c616dc49f82f106b20d740d3818487c7181c0f3802103890bc61788043127e2dec1b286070b6a16fc2e092a70ef21dd42d4859f0b2e0ffc31c81cb07c610a43988a3518b630bc63485f70d122af21f1c02706ba16a42cb834b012601cc0a48027155d0bc65bd83650086181c2da85c10b6e24fc2d4835d179e009c0e281e705e21004049807685e30d741ac819f07c632e464d82f117650f8e3eb839718b610e41f18c52887317dc41f43e3a2560dc41ee8ba085e317dc0b9c3dd02e9010e1f187730eea010c301872109de05cc8a1835d06b20d4c1a58c5b18960bc442143e38086180c1f18b7b06ca0d741ac81850b6a16dc0d341fb821247ba021c04318de05cc02181fb19460f8c6238cc71922450c3bc8775030a062c2a085bf19c616bc41f8bc70fc6453c0e58165087218e22a0c1fb07c6010c6518c47198e32440b99143030a062c3bc87750b5e20fc5e387e3229e072c0b28a6f0c72338c21cc3d702ea0dd43458a9287c7010c5bd83650b8616d43018b9685e31de43ba911d100e0f0456f883b009d05ce0218b7b06ca4a9c3ba8773197a321466f86030e461c8415b84ef02e630fc116c5c30b6905ce2ff80fb02e6072c114c7d1036105ce3bc8775228a18e207dd2a714b1010e02186d8809f013c0d74053800605cc12e4043a54e2a5c3798b7b0eee1dcc02191290dae48f2021c0430e962e4a027c1cb256d010e3798b7b254e16a41ae83530696014c1728043009e47fc07d80930ef21dd43df40fb8de60d2c1a9805305ca2dec95381fb0086013c8ff80252252026c1b285a50b3e01cc03b810708d611a41c680fb0c7a12a48aa884d12e903ee5bd83650b4a167c1279169031212a48a089a3151e2754542404fa2521bcc1a5835305ca026c54b85a90b2e10a4027824f03122f3a027c25b051247cc255877f17e5010e379834b06a6014c1728229049e167c04d80bf008607ec5bd83650ef21ddc3ba87730b4a1c1c012800d01f60e4c3b48033109a480425085cb0d56013c0268055045a0bc433a8af50b122444481891711d602a414d887885e3218442c878922ea10cc48882f11205013e01980bf00861de43ba87730c72013c0258541087208b433a88610f12204c21983e3181624423b4c7790eea16a42d2859f07fe) (ReplayFast.packedGroup 6 0x1ddc3b9835d069618fc8a182211086210400e8807108e00341e085d52402190c58946f586f2010c0fc8c6b0b6a170465086b5191a2c0c43c85f719b91ad62ff911e8d1f0da413444638512098412d4379817e2dfa05cc7230e420b842934065817201941bc8463056e17f488b92350085118e2fe85c1017e010c0fc87790eea1a3c0d68cc30da2118c3a58cbd0c0223fa347c5fd017e010c0fc8849035a1e0465f92bb0baf1de43ba87f50c71118e231859f017e1bcc2cb868f0a4a17f4420886d0d720a248934463817e06b46614379957602e210dc6f508c507ee02187790ee60d741a5821d24d6086a032c0b90b96010c2d485a503f6241c303806501662ab41bc81b723b60ed42e0837b23f1118e393891914910de605f87790eea16a42cf86390c6a0de41ff40b38c0e010c3bc87750b521694059406583f6181c05c85cb00861de43ba85a90b4a0194059c1b50c7218d41bc83b480cb02fc379895503f624fc48385cb00860d741ac8aad242a49dc088806508c61bd40cf910f160602cc66e8cbd0d6a20d42eb46f58ef21ddc3ba86f512321bdc57b8afb0b9e28e237ac77514ee175c2e78a470df228ca2ebc7770eea2d1c37c8aee88c71c0405f874b1986309c2808a770c8644ca032c0650d1e1dcc08883df0f7630920fdc0b90de6172c05f804303f20d741a58c7b191a17ec0fd8c890b7e175c1108c85258e2b641b2806524020074006846323e61004213c42713a11a3e3bb87731692246457e44638eee1dd441d84630d4d19262d28597013e1302320c353069620422ebc5bf240a0f5c3b986010ef2198420080bf18f617ec0ba41fb817e31ec2fd80430ef21dcc2d485970da207ec3a58c850c02198420085d7043210941c680bf18f617ec4219151100e212c1e084ef0dee13ec347928118fd175e1ae835906a60d2c62541fb8da20d741ac8353069645444208871108e1ae42ec82890316061c625410b86ba0d2c0c3821c81731bcc3bb87730bae02e43008607021606b46428c8d258e1b4458940b98172175c05f80430ef21ddc3ba877310ee07ec64b8cc318f61b445888b130df21bd456885af036a1f8c324863883f721dc05c85d70eee1dcc0fd8c7319421b44589874b193a2c0c62941fb90ee02e42eb864106ca1bcc05f87770eea1dcc2cf859706ba0d641a9834b10f6323437e86d116222c4c43386f914522fec568852b001e07ea43dc5fb0bae1bcc05f87770eea1dcc2cf859710f21b445888b130df228a45288ad090f31de43ba85af0fc60dc41eb83dd0c72079c5dd48778c8206a42fe839108022d6408548578ef21dd42e192368dfb02fc3bc87750b52167c1ff92b112e9042e32080b90bae0d9437980bf0eee1dd43b9859f0b2e325c66186d116222c4c43386f914523004568852b021621343c38974817319041b287790eea170437e88570c0202e431a4857817e175c2e086410dfa0e4c1c8840110ae17f43bb877316b2330c65e86d10e962c4a05cc8750b8202e243ac5c10ef21dd41ae83530c724a5c1af801303ed215e37987770eea1dcc2cf859718f632342fd86d110862c44589880714521bdc1dc852508c20f5c1c146fd8b820d943e845d7971e19041b285cb00861ddc3ba835d06b20d2c2df87d70d5216d4300821d0bae1bf41279141034e061a2ebc64106ca215c2df85b50c021f5c1c987770eea1a9c230878d0de61dcc58585d7258e321242bc641072620ee2d2859709811bf648c87750ee61bf23ebc5bf0fa3181c2da47078c0e08b237ecad50dee2b4a327c6010b69190605f8ad9194a06b62fe85af109244ec3c081ac8baf17f405f804303f220fc2d78849225644ec3c081ad192e32fc95d836f8ef21dd431c923907ae11b41b741ad8bfa010c0fc87790eea06bc0d981cb123248ec31c40bf817e2dea07dc60506ce08b205fcadd0c0a06b405f8c9d0c82328c2fa80fb008607e495585b70c9e1d2c2eb464f993621044368851035a3274327840123e612ac2eb86d10d6d190605f86fd15ba181402181f90eea1dcc42487810e460adc0d986408dfb2b7405f8605035a32742fc8641910e31ca05fc605035a03ec3e8802f0fae02fc1c891f307a22b6c1cb84ab07ae13bc1b887f90fc6457c21c85af110e21d205fc59f15ba169407d86850fae127c95585c30fa2181401785b7008606b40fc84010c82072c31781b50b120f4c27780bf0e0e21d423982f10f921bf461f85f5188d1c1e2d782f10e0d02fe3bb8773107616bc1788ccb1876332466792c90da22af405f868d166d20ee43a847305e21f2442b883b0dfb059c57186fd172d19061ae834b0c0a06b402184170446167c56e85a501f61a143eb849f25561f4401785b70ef21ddc3ba8639038e0f5c1e18459010a0b7443b921f10ea11cc3208cd319ba337c61186d109fe2cba320c5f50c8121de2d2859706e20e5c26083928c831de43bb877319a2336467384730da20dd459b8b330fc6190243acccb0bea33423ebc0430c0a07e43eb8417111206b443a8a5710862fdc2fa8bea90eb105c2008889225206b45f98bf713a22faa41dcc3f1886274462348138952119a3ebd2ab0b6e2b742d485a50f7d1f4695585b7008618140d68add0b5216941ae834b0442105c3dfc3b507211b5e20b92ae835b1de43b984150cc103ee07d81ad00860d741a587bf0dae))))) (q (q (q (ReplayFast.packedGroup 6 0x16260078de88a83003c094809501911166014807a86df1d2c511435d895a28821acc02d0a3e0f4a10dc6f7141107ee01781c6817f013404940b9805e0722042c02307de0f42038c6b10ea101be00b838680cb1d2c35b404f907a20fa021c0bf16fe2dec021845900de10840278bd280872dec22c806f00860f5c20081750bf6221c1b7404380ca01c449f80b906ba0d640378b03033e16941cb89d50c02010c3bc87770eea18e42c481b506de289c37c85d10b9a28da038cb7b08b201bc21080b917cd01be0378065072e021443a83d700e22dec61b8458809f2dec22c8401009d02ce8c383bc810b2dec22c806f0b8247e41eb8c3700e301bc2e080430ef21dd43b985f30bfe17dc2fd8635190a150466f406f8b522dec22c80bf0b2e10a4021806f041601c42fb8c6680e32dec03785a908b202fc2cb84290086082c629804316f601bc2d48459017e165c214820b017201c4032893f06ba0d640cf85a5072e275430384010ef21dd44218807077a0f041eb83dd0dee18e42c481e7177d01c65bd8459080202e464d8071016605d2037c04316f611642d480bf0b2e10a4037836501720d741ac8085001a07ec0d38b8704362dcc2ff8b7b08b2100402181f90eea1dcc5cb86030e421c8c27782b72311086e2fd85d683f72dec22c840101722bac2cf816b0be607ec2eb8c810436326a2ebcb7b08b210040328397008607e44ea85a513c22dca2d2c3970eee1dd44ca85d10b9a293a0fdc59f0c062dec22c840103f5167e42b86fc83f7013c648408596f607ec03283970726021432444599672019205cc065072e48c2032c0650172263c5bd434b84c605920d6c1d123f501960328b86817316a42d281ad069602e420087be817301940d680b9190202fc0278cb8869701940d68ca8843702fc65c85ff008607e40e581f3035e2ecc3ea83dd25a106b63bc87770b5216942db85e9075a06b41eb80b903f62ad42db87790eee17ac0c580bf0eea086c2f98635039611641a5894d0bfe30e222ccc970bfe31ca10dc1ad07ae1ddc3bc85b70bd6010c05c81fb03022ad405f87752442325c6398c35169e072c31a860304350d4e89587ce8697253461841ad8eee1de42db85eb017207ec55a818b0eea18e431981cb0be6180c0d68ac3186106b605f81ad158630e20d6c04303f20d741ac8353069606bc3e7914f02c606b4622421b835a328a05cc0bf0ef21dd42d4859f0c0e02e42db86350c66074e0f383fe8173019464d80b306e244ac038883e816702fc65c87790eea0f5c1ee863903ce2eca038c0bf197217dc6698b0318c9019605f80430eee1dcc2e5806500e2241c303893f225202e422c80b3155a074c2eb86c70d9212ac887821b198e33446518bbf08e60f741b8916d08b5175e0388607120e0de61b2917883a701c40598aad0c0e02fc03280b908b2241c1b2893f0b52167c0e9917907fd074e2e580430eee1dcc9148ce30d92443c10d40b380e2181c05f8065120e44a449f85cb00861de43bb87750ee616a42d2859f036a06f431c86a50c6a170436483ff093e443c12a80b303a6175c6058379193d175e483836504c90de66018c9908ee2ffa0e9c7790eee2c1c51e810b8b9e2c1205cc9072252167c2cb85251522149a038c5d700ca042c05f804303f216942cf835d06a60d2c03882b706f2074c32082e5010a02e410e81fb06d21c042da84010b821bf442684a908d213bc62d85fb23122b621bcc2b7017e010c0fc87750ee60d741ac835306961c842778085043a1c0462d8c4b0802462a038c06500860d741a5837900ca01c404281fa80e31c0403285d7122a074c03885cb017e010c2d4859706ba0d642128219033e215c37e83630459074e0428c6e80e3245408580bf008616a42cf859706b20d4c10d852512aa074c1b49129045a1ad438084250432009403892bd021a0a1c05d91fe8d6b010c1ae834b06f1175e032804306ba0d2c2eb410b80860d741a5810b0baf18041bcc0850439042e34780b9810a07ec5434065817e1dd43b9859f0b2e1ad422b80650c0602e2032c10b0e0210040328379009e32441b7cb0318dd013e02181f90ef21dd42ff884902ea1e04027410b8d6a019467380bf0086337c969836f19c61b442eb8841108e21b42ec818b02160a242568a248baf019405f86b508ae010c2d485a50b2e241c637820b24950dbe05f806519be4b4c1b78c91127e1a9462381cb0fb62af21b7c0650d6a010c05f8cdf25a6115c2cb81f90b4a212441f8781225606bc0e5836f194613042eb839319611ad603287770eea1ad466886f519c616fc3c68ca30d4e1a3c23685f314551bd603286b519ce0de402181f90ef21dd436886f5192217fc4218841223a211c43681af0bb217540e5818b0c720f5c0ba84010e02337c0858643242d1c063bc877324a91bd603286b519ce1b443428cd106d20de42e580bf0c0e24fc04f85b50b822b14540897f19461ddc2d4859f177e0ffc58046b586f21ad437a888718fd1bd6301804303f21dd43b985ff108644743b446b58c060de402181f90eea1dcc1b4868f0e461c8415b84ef0dea1c0463486b51912162458183d719b617dc89c47018ee61dd43018723056e010c0fc86d1110e1ad430183690ee61dd41a9834b0e4216d42e086fd013e13bc1ae835918961c04642925717a51c062e580bf0086) (ReplayFast.packedGroup 6 0x283623a845c9417182c1ea49f183a2454c0b387c78f461f1a4f4c9190ada0f4a4bdc09b24052526001805a928f12b41b749458eaa19824a0c00f018510e62398b9708710dbe2fa836e927b062c2f7493982be056403a492d82be0564490c41700e923c65f1851f1789234e04d8a3681532b7c2ff913c8147028c0af815911e2057406688d281472d7c0078b6716be2fdc051815d02b224b40ad892100060004054810d128203b45b540a98002000c007815d02b224b40ad89210152043c4a480ef16d502a60ae8159125a056c4908939015225145fe80db128d24e60ae8939049e057449e815901b224b2051cbf716ea2d7c0008011001e2db45ff80a3014a0dcc3fe87cb02ce0bcc4bd823317ee169c0ac85a1019a300406a8a0b13d227c403f8a0d09521a8c127879717fa1a1450889f722ea283c2a286ff0e6d2ffe0ac815b019a258a4cfc1cb02cd25ee5b6835702b2056c1ad8bff12c625ec0ce8c1f0302033c4cf4c1f82b2057c605c07316c5300e3fc8372980305640ae80d901a624b25ffc0a501461e7a5fec5a70b4249d25fdc0a508b52fde0098b5e97e70fd401186390e320f4a5f7c2cb0e45023e224808e97d70aac151818697cf00440f9817e97bf13fc22f4bd785920d825e9c10d0ce7153409f44c7846e110433944c3898e164c2614bcf854a08ec0c081a4979715f40a64bc789fe11725dfc189030e096c12f832104760aac13a83609777138426c8392977314b4295856d176b12d48f94bb38d9a1b2425986f0975b16442ce842883df07c40f5836083d307a40f783609743116c5cbd16d06e52e4e19585750d8a1d9a5c7c93323e52e2e18287a8909f1f8c4274b0b8052105c1e8438986ca0e3458592970a9e0e225c3d1f30cca199c304892696ff2b14931868296f70e448f984db07692dce11f89df158a0e425adc60b08360f425acc4dd0dd12d263d387fc968f156409d4b39830e0c9c1518042966f17240be4b35876a0e4a57bc16f0309241e1538186836f06dc0ff81b5120d07660e381c903be07641048360836f06542de800102f606dc92f4907832a07140e39283120e08241518af69663078411ec5c30c6d023e11e806b011d2cbe2b7871d0ec52cae309832f064a02e2591c4e709c60e22589c613064e0c7c05c4a99865e2a62588c579161b0cac3b14b0b887a15cc1c484d90b592c163098ab515b62c0e1c891f30f5715ac3d54b01889e024a57ec3dd06e12bee0f085c30c752bde17c836095d713ec22e4add838e07140bd817f15a60be456e4ae38c2607ec0e28add864208ec1b04ad98aae04fa56ac553027d2b4e0bf82ab02f52b4626c84c4958f1edc4064ac588a21a0a561c21903112aee2a785ac956f05ec180817c93ab170c30381df069e0d0c0e181c70002009c0bf817b04460c140ca89d4956b00bc1e84aaf888610a254ec5790ec92a6e17e8058953315e49504a978ada15cc2354a95804e082c3068a7794ee254a549c51d08d52a460e482fb03892a3e0ff824903092a3610681c4950f183433447ab89b61eaa542c2a904d21bc2540c1e514ff0b3c0e34a6f8a920ffa320c18514de072202fc1e7155a017c32082fd0202003c09d4a7d87d60e7c2d64a79805e184c05c8a77830a29be0e2831f14c70a945234a59865215dc0a64a4f86460532524c57b0afa19a20fdc61303f5291e12082fb06c128fe0ca85ee947311743d38822946f05640ad82dd021928d60af8159145128b600a815b02ba025c5fe4a29841601ca513c017018528860ad815d012e030a504c019060a18943d48b3493c318d431b83050aaa1d1a112c9df088e1a0c2118225049615ec03949df888e196411f868293ab18ec4e9c635139f113434149bd841a06224dac4d9136715cc2d649a38eaa1b1a4cac71d04bd263e28e83d2930b0c8c2b881070291260e13c825892ef00a430783d292eb0aa444486f092ab1b0c911494d89ba1bba49fc4d908c213023f3c30105f6486426047d985661f9a092c54522ea466c3ec8739024a0b0c0ea49278aea249a499c07900ee15dc19492be924f0cac362876292330fb495148f989d60ad407248df91be00dc01d88f891bf260c01c88de922f092c04949158c46185c2da4913801e0302488c933145a02944bb49078b7a05e2481c20d07c523fe1fd920a91fb00840e28321038d23de2a4854f08d123ae030805b0486024246bc59b026a123406480c3055a46b2446c6770c6d222630191b88087010c93d48878086467243dc043245d144e021851290f3010c61047ab80861eaa21ec0430879150e021854290ef010c8ee41138086044a3f9c0430fe521d602191f08b5b010c2d6436180860d82433c683047e215e0ee81c48d6b1ad450e483b81de26ca41ac6130b6920461ba87e310d11fd634a845d104221a23edcb7708b91e7e3cf83728f9f105c1ea47c389de45923dfc47722c51eee2398b0c8f1b26f450980ed15ad1de604e8521021d1dde531898501da27723bac95913be03c44ed477393ba033449b4769895a32aa2ecc84710da176488986ba8e4f00640bd470190420f04200916523e51bf6255918d23e51bd616181b28d6f184496746b595e203b44e646a58276018a324c5010586462a320c02100b9175e8a781648b531a242d2c7c302c9167e27e845c83fb11cc1b9406583fa01922cbc1cb1585)) (q (ReplayFast.packedGroup 6 0x2a940ae894305420cec0af890502a6299401a822f0d0a047466885a706ae0d442d08287095205841bb81d7159a1eb43ee47bd8d0a057c482815314ca08bc1778aed0eda04740ae894319a2169c1ab814f0de2324441785e114662b3414e87ad06810cee0af890502a6299401a833982b6018c5af41538d0a04740af890502ba250c0ac8a0119a2169c1ab8351023e1ad43b68545024e08cc11b8a3315da20bc31489ef15ae1a2426b843b006e2a940b482870142050c0a94127823e1ad40af890505de2bb43148ad7087600dc093879b0101049e0af8905023e1ad41778aed0c522b5c30b8623023a05744a185a70b421ef409380a1014a2b848c184a285df15143b6811d02be24140ae894302b2280445c8cd10b4e0d5c0a7815b193e11044f786f11922172c57a886110c621743c48acf19b60a5c519899d0fb2326456683df09aa15a4419411f8c3618b445c85b4823b334419c833b05e6047c177811d05ee29945528af10c4e2bb40af8905088205744a185a7010249a43c484d109ae218457089ef0cea172c24c4503846e110428148818b320d243278764905711044408af4901f10ec01b8831101e0f8223fc15902b63344613895d014e03bc29c891f0d0a057434c869b018a27f44f384d1014a0a6423f40a799a2257448f8c270d0a05640ad815d114a2bbc1ef89c50d321a6c06289ab132e14cc2688299014e11fe60784ff08fe20ac25e80e0938b05640ad8961063a158441d8a070a6e2714399495d984e1a14668815902b603c407988a315de0f7c382855f062625744b982ed0e6a271644588990ea21d4c358863f171125760ac815d02b6246c34c869b018a25a44ae80a7181d099e0ac815b19a2309c4548aef07be25b41888c6b0d0a053c15d8c690d321a6c4e2899b0532029c3f491d104cd27260ac815b139203b450c4b9182b2056c668859906921d8c5c883de99b333645c84cdb853a020408f8ace9723169c1ab86ef0cee2e265ca8b910e962e2266cc5ab06b61b8466bc64f0d052bbe2cc834919961d924f7ccd113de2bba35accd102b2056c35a4ab186b60d240e381c3004e088a50dc1e1038527be0ac815b14352676668815902b62ac44f780ef1339335641f883d0d29334e01183d299a305640ad811116d5176636885d8999f074455e4ccd8c0618ac2da44278bea109a665c60104d1332625c846a998f46e43784cc38c0246e265fc41b141532f61ab83510522096412f800b012e09a41168286997308dc338488f846e11044474cb789ae4572658c74b0d7932b6302802307ea0f4a3d4c09f24321ea42344a1f841a0612216c42d077d1bfe27d91388437086c37f86f9143d086e10d8a009953007449c4ca583f201ca646c4bd0f163232651c159071a10544fb85cd196d32862cc85ab084612e465944338286110411b87f1068204843c48432993f050c17b8545088208dc26b82a102821fc2648c8b902b228040ad831d062a0f7c64c8ab08f5b1eb43c484d5192132762d38159053a0a644ec89ed0d3e1f6264bc5a706ae056444f88970ea21ac437686850d32325a61dc5a70b320d5c1a486bf0dde30ec3764c9b82b222bc0ad830d062627d439bcc9907bd131e0ac815b01da22bc64c83df02be23d422082eb0b4e0d5c0a7879d0dde488c6378a1d016e172c3428ce50e6e224c44a885d10721d342634c998b4e16641ab83490d821bbc61d9222992f1cdc50e4c91887e3236070811b0101322604f825f0d8a134a642c69f138932060ac815b01e603c437f897298ff057c0ac88ef046e280a63dc15902b6281407789b0907705640ad883a939b057c0ac88ef088210d4501865513f5247e0ac815b02ba247c077892a9397057c0a7815b02ba26b44e689cb11ca24944e482bb05821db4150823708822b3c43186709437272c0768a1a98df03b42a28a1c98d705640ad815d126203b44924c6982b2056c38286f90d69281e0ac815b0dee20ee41d8a068d3b16642d58027005e10a22efc2910c121d54364869d04b6002c0c385b5056616fc2ef469d852218243aa8c690d9248248d182af18de31ac39082d70ad6061c2ef869d0b6a0d9c1b4852703121684639c20706c131be3aa82910d921a6c0c385df85221d5436491a309ba1bc43048c6b05ae31a456185df105e065c2da866106c247b41b383650b561092635c2910d92137412c825f224e1c8c395800b0d36310c0c385b50bbe2eca634c2cb17de0c1412c408587de004c04283d3161621dc1c34c6785460a52632cbbb0b591cfe2a4873e98c70e448f9839709562e82629cc531e6a11d48094c5b812e026c2bd814906860d141948323050e0962629c47308ee3cb2625c09b05920972623c3b508a2112c31c4c4583a2058a59acc331669310e2b584be9883082c0c24c3f8c1a199261ec54d027930ee3b191e50ecd30e62bb8148956b184c55a4499855e1a7c37842438486024a24ac495093216b261bc3ed07a530d63068213039130ce1c9844523e530c6301872a985f0f4c22183d4984f180c39e8728984b1d1c17f82712431308e2238682941307cc2e18be707f618dc504863a984315f43b14c1f88e632d2600c5f90b5d2ffe04e851f08d52ff6107820106c12fde04d8a6384ba0a8c12f40fd800603f40304a3787de0f3a508c31f02fe298c92149b5888623dc23589b508d1) (q (ReplayFast.packedGroup 6 0x239411b89c9045e262c3118617115216d2067c5990b560d6c1a4865f0eca08842148ccd0c061a741e9407180e204940ad806d135a33440ac896d06220574492815f11ca22a40a783510b42033c37982bb0e8e16fc44083df0ed6099c10d40cf80e204940ad806d135a05644b6831102be23942d38357029e020c3c480cf028627bc376811d0f3a309c4cd8b5d05ce0d020a1c15b02be01b4472812501061e2403889ad02b225b4188815d124a169c2cc814f0ede0a841a080d105d2271c4c584c10c3618b48c140cf82b6057c03688e5024a020c3ca8899135a05644b6831102ba249466886b1019e03440a189a1138e1d4436283de8243186c31685b4823b05740ad806d124a22a414b82991342266c64c812080e304940ad806d135a33440ac896d0622057c47281d70afe047415f83df01061e54160889900e10b060eb811d02b601b44d686b505da1db40ac896d0622057449285a706ae053c3cb878922ea0d0439a82a10d0a1bb44f742bf82b601b435a8159135a0bb43b6812512da0c440ae892502be2394454814f019e268464c821b93de0a843f6879b0105047635a815902b601b40af89ad115233442cc83490de60b0c37c872f023a0f7c3b2860104d22fb4643821300f1075e0ad806d135a1ad4176876d024a05644b6831102ba24944548cd1029e075c37c83df023a270c2b380cf196e268464c89ee823b1bcc2cc834902b2056c66886b500da26b437c83df0eca18fc45485a706ae047432d8269198e272a0ebc15b00da26b4176876d024a05644b6831102ba24944548cd10b4e0d5c0a787391116225444b8899159e0a5c1508299134227bc4cd8c9907be15a43a888390d62134464286ec824b056c03689ad02b225b4188815d124a057c47288a919a2169c0a7858d0b0e10ec22084350f1a27244e186290c2a189435a898d023a1ce444b8acf053a0a5c150897d134227bc2f18a84823b33442cc815902b60d2437986f900ff0f7c32a876480db33440af815900da31ac07688f5024a075c08e83350582326c4f784d704361ad463780cb1122224c58e879b01c2046c03f421b99a201b4076812503ae047464d89ef02b2056c18983df061e279418689f5057a057c47a82eb0436272422082ef0eea18c43168a13006e0cf415f8860867b057c0ac88f5088222bc2cc835b069219d465c85cf0c7e276419dc765030246ec10e42ef888200d40ea87dd057f1e24040421b82b222bc0af88f50b32056c1a486250c3e195c3138a1300c61d9401b91bb1745075e0af815919a201b407688f502b61dc43b689c9143a18943138a1300c600dc5ab41538cae1ca43b2412582be0564668806d01da23d411b89c902b608bc3ba86230c2e22bc2da411d82b2334403680ed115e0bac635814f02b60d442d0811d0b02161426584d109ae135450b8a1513de283c61d8c9d07be2b3c64b86f318d21a643a3411d82b2334403680ed115e31ac0ad811d052e0a8414c89f513de27b464c83df02421ad463780b718d2032c44a888b113204942b18a170d862e4426389c8824b057c0ac8cd100da03b447a814f107211043a889c90d622e42090c3510b421a6c08fcc310e8d04760a7806d05d61fa408e8acf112e1fb442e879b02be056466880ed11ea16640ad8349024202042bf8035006e1dd43c686310c521ad44e4873919721bcc10d863f0ec904760af815919a201b407688f505d6056c21d84410f1a272431286290d6a1dd401a812480db33440af8159029e056c2d5835b02ba22e45008943120a04740a9806d03ae27bc3b784d7023e16fc613888107be0c742198aed05de172c66b41218fda1fc43cd81210101047e0ae894303ae27bc26b876f00da04740af890502b22804668814f023e2bb40a08432823f056450088b919a216640ad85ab06b60d2408f831d06320f7c54186570d06049e4448764823f05744a181d713de135c3b7806d02a604740af8905029e056c2d5835b05de172c341811f159e049c44b8a65006a2edc03186250d6a151439d411f82ba250c0eb89ef09ae1dbc0a9811d02be24140ac8a0119a2053c0ad822f04562994541811f0c52195c35a8ad707be151439d843b0ad20afa177c76f10de1b7c578887d0c4e2b3c1178a6483af054c5c68cd1192201b40a9811d02be24140ae894302b2280445c814f02b616fc613888107be1dac0eb8aed046e10cc567858509a2225c570873b0d322bc20ebc15902b633442df88b9184e220466c83de80db054c08e815f120a05744a18159140222e4668814f02b60cfc14b82a1053226744f78aa519320f7c2b481d70d361a7c35a8ae10a8a1344052873b00da225401a8037107229943c684410c522bb20ebc15d12860a844f78297133a0a74519833d1172169c1ab83510b4220bc4ba8aed0e8e0bbc35a415382ba250c45c85a706a2168434281d715e21d1c0a98297054226744ba89ee82a70d442d0868503ae2bc43a3860302ba250c45c85a702a602840528ae122f212a20a9c15f120a054c532822f023a05744a18cd1029e0cec2c5858509ae0df44f7878519220d0219dc15f120a054c5328035045e05744a1833b0b0e49a219dc15f120a05744a1815314ca00d408e80b483af057c482815314ca00d4117815d128605645008cd10f7a27bc15081d70142050443241d78f7a27bc3438ae10d12) (ReplayFast.packedGroup 6 0x186c2da40a780da334404180ef02b2056c03f85bf184e22ac44083df0abe14e4038891f0542135c3b789f9014e18542da40a782b2057c477814f140631fc22080ce810705640ad896119a201b4066891e80ff334403680cb014e03bc0ad8535134e14cc4d5807f135e01c448f815f02b6237422082370542135c2d385a101061e643c48b1d10c2038457a80a10b9a12a41bb89a48197057c0ad806d19a2029c07788dd00fe26bc22082370ac201c448f84d70ede053c08f407f82be056c0368cd1014e03bc46e856100e2247c15084d70ede16640ac814f0692050c03f89790196163c41c878b097a22540a08981045e049c4d38625024a20ec4c686f30dee1fc41ef83190eca195c4c841418286056c48f82a109ae0d5c1a88627107621544cb8169050e0284070412782be056c46e822f00720202092c14302b618a4312898d0e7220ea065c06d19a2029c077815b00fe25e40af88dd00e2247c150876f02b210ec21a843f134e26a44d286290bca2604092822f07be0c740c780ca80ff334403680ef0286057c0ad88dd0ac201c448f82a109ae1dbc2cc8159029e0d24093843b086a269c4d486251076050437986f700fd0506077815b02be23740a785610286049c11981410195050e0ad85370a6a20ec31289a6824f08cc08fc58f0f16020a065c15f02b623740a785870876269c3148625131a20ec05acacf112e1ce2053c07119a201b448f82a109ae169c0af815902b6168447789610a72029c1ef811f031e10ec22089f9140618a43128775016e0bcc01a8bbd0a7e02d41fd8abf13f9029e0ac80a713ae057c477807100da33442cc8349019610ec22089cd13f2280c3b286150c4a1ca2065c91f02b2057c477823302b6258429c88ab0542135c3b7814f06a21684646889710c6163c27c855d019627ec41d8747023a280c4448124823b173c57a40a782b222ac0af88ef19a2056c2d5835b014e31fc117822b0eea278c31489f90876047c08e86570d05029e036815902b6258429c815f11de01c4668891f0542135c3b7814f014e0f7c2af814313ee049c0c7811f0876110421a89f9140627ec314862513be1dd441d89e305e61ce418d9288823f3344036815902b60f7c0c7855f12c214e4038891f09ae1dbc0a783510b4220e444a80cb023e20ea0c7c3510b421bcc3a38a06824f05640af88ef029e172c2f28126828710fc067cc8d0b1d029e036815902b6258429c88ab02be23bc0388cd1123e135c3b7814f014e033c2e5811d024f20ac501411d8b320d2408e40cf82b222ac0af88ef029e16ac1ad80cf14061a0c092863f139a27ec3f78817080d033e2cc8357029e0d6c1a4888f0c7e1d94301822d034d029e0ac88ab19a201b448f80710b320d5c1ad83490b0613dc279855d0ab627ec4ff80a7024a280c09387670eca328436286030e5208b4666819f12ee033c0c4412782b2056c4b0815f11de0a842d385ab0c7e328c65c88610f5a0ecc4fb41258b560d6c32a8682814f05642c188ab0b320d242e580a70cea280c08ec677024d029e0ac84f902b6258429c88ab06a2168442c9175019620ec444874680e301b466885a706ae057c0ac814f02b6057403880ef0a7203c4477892b1156281408e81250fb21bc441789f70b96029c5018c7f09aa1dc457a88610f5a20e414b855f0e6e2672092c11d00da334403880ef02b203c450288ab0a72056c2d5835b0d0a16fc613888108fe0f7c41d855f140e0bdc39d888b1132049419b8c7f0ea6178c31f8682824b1a140388cd100da03c40778159140a11fc41d82f70a721cec449885d111622640ad85bf184e22ac44083df140e157c08e815f11de169c1ab8125066a1d4435886ef0b96178c053867514050496342807119a201b407880ef02b2281423f883b05ee14e439d8897112a056c2df8c27115622041ef876b023a053c5678125062e2672092c76b0b7e0564455815d1256057c47785a7029e0d6c1a487ad159e27dc18d85e713c60604327821d0c0e2a1208ec06d19a201c4077815901e22814455815b13ae04742df8c27110211fc1ef8a0717290476668806d00e203c40ac80ef02be23bc1198a051156169c1ab815b0de2029c08e8081006a00dc3ba89f90c3a46e208ec15902be23bc1ab85a70de2029c2e5815d125608cc14e85a10f321e2458e87ff10c2200433a89fd140617844fb84d507362b2407040a7888210fc50185e113ed01c60368cd10b4e0d5c0af815b023a029c3788071024a247c46e8143088210fc4d785e11349050e0af815b11ba25e4119808302be056c46e897904660a740ac89610ac20d5c2d386f10b96053c2d087990f121e2c58e87ff10c219d44d785e1134a2d5426a839b0b1e03841b58533014212a44d5412586ae169c03680a70de2172c668815f02b2056c0ae80f311b2246c4ab829d0466050c4b785e112c604943e6818e824b056c0af815911b210fc092414382b2056c668806d01e6057c46c8233028501c6668806d023a0d5c2d380a70de2172c038821b02be056c46e81d7135d086e1ab85a700da029c37885cb19a2057c0ac815b01e623644b781d7846e050e2208af510c204963c48082823b05640ad8c7b01e625c2038c06d0b4e0d5c0ad80711362029c417407180da33442d3835702b2056c079897112ba20ba036c06d00e233440ad89ad02be)))) (q (q (ReplayFast.packedGroup 6 0x8c27c8ea50bf217d474c8eab0b6e079c55683e303fe2dfc1c4452f8b5e1f8c2d8852f0f7d19ae148809b04b5196e75384731d41195601185b30f5d190e04f825a8c830adc90c4631895e0e4a314c55b0725189e13191510b5e212442587e30f961a4c1b9834b0ba616dc77e4625995a0fd40118aad03ce0f8c43388fd044618e41c4834f014d14be277852e8b1b3a942fc85f51d321634755461f8bee151230dc5470a9e0f4a30cceb90bf217d47568ebf0b1b2ab40f383e305b20e2411f82228b1717fc1e045878e5a18e22c2c66b0c7114d62368bed08f614d22c1c41523e5160673885ff1cd515fe26f8567801e031a2b1c2df243115162d787e30ab615122b0cb0307a9157e28e82eb136a0f522aec5470b59156e2558caa8a8b4a2c1b944a785ba2c6a252c4a70b36129229fd1c3077d14e62fd85ff1da114de27d85fb22c514d60ae815b018a2f02299c023099514be8bf83d281df078c077452d87e616b2281c2e507ea135227cc41509ef0e448f983d10f560f52279c097013e135e739847b1e0113561a782fb05fa01fe01185b107a201fc03144d1882a4aba265c5b108fd131e06091b1019112f61e883d507ae13bc8b8449988e611d473c447fa2c62a9c220c4ef087f0f5c1e9443b88f6098c8a88849154e1e8c3e583d7086b02bc8fd84338232072c030440785be2ab21f0c155196d01962fa806482af055c28143df863e2f5a1dec5fd0e050e6e00f8886823f170c08f4085804602121c4c60317e50df62e38a1086ef17241c441b7837e06da1a0c02f15c5017e010805e867f0e7453e433d8c82062211bc00f11ad020611b808086770fb44f440fd800e03f219bc20903090cd653c8188866707fc60343198b8a47da18bc60714350c462208cb88347181461b41a183460d540d0430f8c122512186c02912410bde0118a3685e72a5456142ef8ad624fa176c61115010bae307898e85cf009c51a42c1804e28a215fc5bd147d0aee1068a86853b17fc1de40f38c2603ca041c5c3010501c6192807085330ca461c429789c61262133c027186908ce014892c845f170c5f3422b8662308210dc3311795075e01588d283ab139c3ec418f86c62c8a0a9c4dd12a9053e22a89168287170447f4141813e119a093c325165d02e630980b8824b172494b412186ce20d208fc60703c205e40bf8001000607145e7825a823b05ec00081c681e700bc1e940ef8c2229fa070cecd041a3c3a067c2c717f9020622080810fd632e2065c52f0b2214b2053c54b0e8d020e00881f302f501fe224809080e31c742b7876480db16640ac815b06923344036807f01e203cc04183df01c2029c2bf85830aba259c038897305da1ce4449885d01961d9430187288197056c0af815911b218fc32a8cb912dd01c60ac815b19a2020c1ef806d00fe03cc07880e1014e13dc2c1857f00e2057448d82a102be2364451876f029e032c3018ccd0b6a2594316877500c600e45d583e103f620545d182bd019d032e1a885a1019503860ac815b01e203cc45183510b421bcc64080cb95de1d1a053c15902b6334404183df00e201b403f80f102ba03cc48d84d702be23643b78599029e0d240658333061e256c08f80a712e61ce444a8839087611044b2896f0c2a054a053c0710ede3344036807f01e203cc0ac815d02b6246c26b80cb0666020c1ef830d12be0c3c4ad811f01de1f7c15e833702be23644518599029e0d6c1a480a710662174070896502421dd4313862d12de223c08e863f0676255a090c03903a90386053815902b6189430c863101c225ba08fc15902b6228c1a885a10a6e14d4299897312ca25a430c8ccd0d421d1a070c15b02be056446c835b0692047433889570c7e0604558821c819705640ad8cd101060f7c038806d00fe03c40ae80f31236135c0af88d911461dbc2cc83490196218c070877505d208bc07785870a6e14d44b989650c4a25bc338863f199a1d92077c89702b2053c0ad858f0e72029c4b940e182b6057c0ac88d9029e03842c7843b08822594314896e81c305640ad80e0819701c4668806d00fe03c40ac815d02b603cc48d82a102be23643b7814f019e1dd406580e18a6e14d44b9863112c9032e668815b02b201b403f80f3029e01c43b780f102be23640ae891b0542033c3ba88a3019604844b940cf85d208bc56740cb80e23344036807f01e205640ae815b01e6246c15084d702be23643b7814f05da1ce45678895046e08bc41c896f0eea10ec3148964810701c4668806d00fe03c40ac815d02b603cc48d82a109ae057c46c876f029e1c142af8313010625cc29b82ed0e72225444b8839159e10ec220822f12ca25bc3148774810701fc189806d0abe1c140388cd101e205640ae815b01e6246c150815f11b21dbc2d3814f0b56020c29a853312ca25a4312863112de1dd411b82e90a062b3c2e585cd113e258c3a9875106ee190c35983ab12ce0e344b5408399a201b403f80f101e6029c189855f0e0a1d24038815902ba056c48d84d70ede053c1a887ef11321d4435886b312d6020c2d385990981029e0ad815f02b2236421d844112ca18944b7408398621ea203fc06d02b2056c668807f0b7e309c04180ef115622041ef855f02be23bc29c868500e2247c26b876f029e029c1eb843b006e203c41c8501112a2ef439980631076) (ReplayFast.packedGroup 6 0xbe40f385b111fa240c04f80ef050e0b741278135055e1e643b2929b0d9219c23a8c5fd107d140e178809f00fe0fd49578cad00be16cc1328287068a0a2c281912680ff0fd41a7830303ea01fa39cc0230e07027c359c5b30019195626c84a885e31ce413082f10b6e15fe74e8eeb0dee3b9c2a0c6a1107d14d60c5816489d316c41298beb038e0c0414342f184c216dc65684ef1d3a3bac7728ee70d66117202fc56d1206017c2ce842a8163000c0588beb00c207d414340ef81de0bc21d8c2d30afd0bc614382df0516097a09ac09f08ce11a42b581e7155a0be40538a5111ee15343d44113864e010a023c0b100c101162d98d09022611b429a875105e2003c2a084e9013204d4573865509aa032400684b5008e01142d680992432096c14583b08cf316c420786790cc21c4431c44e988da1d4417885410e061dc4236875105e2025c2db856706d61e141c98c3309d20ed23c2c2f10e0611cc77885b3012e25fc76385ff0b6e3bf4255915110e219d412d8b2d1e051dc67808ef71d2213f439786fd0e5e2c54780476b8bf221223a8c46d0ea214b42b387390f9a2b9a3a8c52d01321ce677584731dc914b6775847b1cdd135e2d184c489330c7c1b043e987d214b2212c41317690bc6682847b1a3107b624c84d682273424178842503da02640078771026a135408984b50b5a16cc0068023097212ac4bf825b051216dc3c287058f7a45444388d151a32289468d43b18132032423488750a561c64340863886b30c7c3d641ed9a1210941ac82f1013e096c90c809f03da166c2d185930fb107b6145828d0b6e027c5b1862706d61d440f688f70fd20ec431c87050e82249a1d8c3b10cf621d403147058b62198c3b5863883db0dac3a8809f16c612a439c84690e0a07b434087dc8fd316745d68b7a8fbb1cec25a87d909520fdc23486390f671c643d945818c72018417f8b4686b3342421282f1004616dc1fa8cad05d6141c2c083588fb32d8c2d684d5895e2eec233435980460bac2d88359013e486426a87dc8b03079c55683e30b021ece17f8746884b0bc468484250caa16dc04c87d908d613bc5738487243219d412d828b056e0a243f586f71d0e45443d9887101ee036c3f447eb801e04a48d691e68fbb486412d828d05c91f663ee80990fb2118465685b70956003c3b885b1243219d412d828b05120a342bf87eb0f7b1ef477a85f91d891fae8a888710fd33bac7768a251dcd1f763ec8461195a121c48185b7095602642d892190cea096c15b84c5051215d42b9866903f21bdc3ee47df9d1217fc74147dda2a22124438878103663b347648a251d9d1f6604c85670f9b11a426f856b0a6613123dec5f70bfe3b2a3d7c3d5185e26ca212cd09084a0bc237bc6f71dc51eb619081888f53018c1d886388f3b01840c383d703161fea3cdc5b1042e062419586688f3316442c984a88f2f16742d184a88f2b16c433d82070cc91e363a38638884b16dc1b585b1013e486412d828b0a6619c418f81271d3a1e5c0a087510a8e168c2d3857f0a061094382878d0f2a3bb47618ee91dce17e48a88eeb109632d23cbc5b70a663a7404f825b05161bac1b5867108c21e545558ee71dd61b4477647959cde098c775478d8b6219ec330478b927603444f5473b88ce1cec2354705863e027c1b083df05961c12281c51d0a3e140a2bfc0210afd1e26196814c8f0b486412d831f051616c420786790eea1984103892705960d8209ac099001e123409a80c88eeb103c33c8b868ee305740ad80c08227026457391f3186611ac2468bbb0ada044c2d6815d01811dae17f8c728ea30504269873b8a8e12a21d2c4af074a0e4a39cc4b5095e2d8c2d647378ffa0dd2382c52b0b2615ac40946fb841a2a4235ac221030919c604f84d3250a11a22bfc2c70afe07fc1b04425884a15b42b984d28c4f07d40f6836080bf15b4481805f089210aa2bfc2c7038a076c1b04533813e19c2178cd090a66343c17886270e063bc42d980970cea25fc2bf8ec7072e1ad2313cf010b6239cc31385b70df61c1477846fb97c6008c27c92af1dfe10242fc85f51d8e1bec78242f185e2132e2658ef70a8a1cbe2fb85ff1e1e240c76644cb8b6e2fb42d8802309a232b42658f0f0bf217d47668f17067a079c55687190b010bc617887030b66213404b86750afe0e5c1b987f922be116c22e84ad0e6d1bee0f38aad10ce0e22178c53306d61294178458189a20fd45b9863885e316c42db82f10b021cd43fe87f90fc61f2c8af884b0b5e059422d845d0d2a1a4c0c584ab09de1cb437d8185030e47cc4ef829115522a642e787211e1916061318581095612b41c9872f0e7516061318cab0ea2240c2c042f189a20fd49578cad09de0bc42d7875104c61ce450647519cee17e42fa8e6b080e39f239dc45d072e2e5a39cc73310311cde77c84fd1d251cd61ba837307ae0e5c1c9839109561ccc40c845a8e67453c41e816502ce1a540c581cb0e5a06144ef86388e5f39c473d84fd0cd639922bfc393072215cc26084d90afd1c162fb85ff1dfe240c7634703801e16cc46446f78bee17fc77489031d851ad653883728d672064350d14f225620f40b283730ba61a4a30fc4fd077d14ce74e85331d3e3a8434f8e991206187c752469f8bfe151233ac0970ce30a4412d45339d423a7429985b11792)) (q (ReplayFast.packedGroup 6 0x22ae0228dc691530e54210821915862da43ce8932914b2d4c255839323e60e5c2008afe9147099c109842102062a2a44fc61f173a200c1cb91e8913312b458b8a24912f2084439489584661582449c41704662c123fec8230ffa101a415c47509d118a623a86291055110600387e310420dd4220845c8c530e5c3144891800e0e5410c8ac308420a6403d488f8afa0522445c0070842099c1ca821300f60c8c61c4137826e0312443c5b1000e221a259c4b30725221e30d8c649103158473a487d8b62001c30d8bbb0941158658584170ac11fc604f87f090eb29240a448598b822162437c47708b9219615486f090c7027c04d8fd890c30b640e4485d8b82170c80548598b7e3f1a41dc40100f520d62df910290673cf439a8e70905f170c2df9028905711d451548179536017240ac5bf2129204e2df8f788b3f11cc2cf44cb8996454a407ce890e6a3e8a400c5c30b82380a3ffc5c30b823e323f8c0971eb91fb623d86a08af715ec0a447eb9e9e1f7673987351e7d1f660c581cb030e09540e347cd84c627c23d4c3070f511f1e19181488f53046c4cc430782720bf418381c6871311d41c445819c02372c39a8dfe871311cc7a940fd8522061a030c5b10b6e0fd49578cad03ce2ab41f180fd0ada277c03083890a510fce00180070b6e0fd495781e7155a0f8c4ef858080c3000c00383f319a6153403040f181e202ba39ac0070e691e7e148911106951e7612386f68e7309840b2473585ce1cbe2d88705841629dc550470388e607d237bc18503120a940d3462584c611dc31246198b7e10d604f8097013610d42e086188d672ddc1a54625815a1f1c1a546199b2e35446ca8d851b3a349c69e861909fa283440c87a1229e44ac8bf83fc8c3311d42ecc4771b1d175616f81c68aaf026c04b8003000e079c55683e3058e01ac02e44cb96920dd221ac435013e365a21dc003000e10ea25ec47b154d10d62df8434893f0a44550447985221b2a21acd51012e0fd421a84790b8242ca23cc5b108f217047ac447988ee334c277845d10321e848a783fc886b0cb41fa8cad09de117440c87a1229e349c6ce83fd8006001c131843487630354056432d88e611d47b642f18522062211bc32d029107d600385b1097902d61488b4e81630a2c0c4408d9e02098c739407f8eaa0a52038c4d90941017602c805d0aae04ea02fc36123da169c25f4045808a017c03880b1013e16dc05a8beb00fe023205ac4d506d62cd2046c189030e08ec0d3407f816212e45f5809f03ea003c139807f016a0a24146824f05e2189c1b084b5097212ac2db84d5046e16b41fb808d0d0218e40318747017a11a433c870485e301b41778a2083eb16dc5f580b1013e02d426a836b050e1cec1a1834f06a20c140fa84b5188e069c1c8818513be088431c840f057b0ff42d6418d8ada4a6a05ac5b30b6200844bf82f1050d02c62db849f0c3201fc2ec83b1003e02c4683826109963c045f08be51d8e3a2c23c85ff157a20fc42481cf039a453c41e878102ca062c0c68185030e07e414881b31e060af416180b50d21132e2398e910e5e496a24fc5d504e617541d88001016201fc68385b717d609841b5849f0c4a132c40c845b09560e4c1cb879f031606140c3832706c2081c3de883e8bab02c403f8d070b6e2fac1308287060a0be42ea86259e023bf47638ef10d4217fc41f45d58b62132c40c845d107e13bc3948670899716dc895873509950ec6058807f0b6e2fac1b585b30b620ec4006800f03da0a1c1a1834f060a07d417c81a704be06141488221222a2a6432c8bef0c7219c41eb8aa68763341c39c809700062fac130828704a20c0c0fa879c81632fac2d88b63076101fe5f585b3004602c403f8a88816332b41fa8023012e02c21d8c3b1155916363e485858fc644ec590837089d31f8c4108407a48a0dca077c007012e13a2038c05f008a0984038809f01de101c236846708d212e42778e970b6e3aec75b8eb31d7a11ec3688e69001e1acc0108ead0bfe20fc55e9139106e20f40e583d706da1a442ea872d0b09101e022805f00e2101c74b40ef96c603ba203c5b704c22f3475d8eb701de1a842038eb281df16dc2d884d1255e32b428387030812104c37b84870c4a03ba038c0710b191ce604b81ec8b1b011402f858d0b6e098474b8ebb1d663adc3508407907e17ec2ff8ebf080e3ab230ccefd08e63c222c6c0710b6e134465684ef04c2163475d8eb70c3215022c6cea10b1a458a381c09f08ce12bc25a84690b62141c3b886f706a2056c1ab8941050d1bde01183e90b5a10241e8449f8b42127a2eccef708e63bc224fc5a7093e2882296c2e504bd140e2d882d304be0c9c0e442f1858e0c040e3421787aa0f442b585490a5101c675d84731d69017e0228eb105e2027c281846d08ce11a425584ef0b6e017c29687390e06007c7758ee71dc61bdc89c884106da176477684b10522085c3c2912700e21b22381c52d001e1c0c1784785855e1bc239cc52d001e1ce4178452d8a5a140a077c07f0a3e1474143834505462b0202fc2f1013e140c236846906d616cc01080ef07ea017c9574771855a15fe26f91ac8a0709842db8503004615fa10bc2730bbe0a448938189042e0b92281c5b704c2140c2bf46718a723bec2fe8ec481df25fc077413582b6057c02c40ef955a) (q (ReplayFast.packedGroup 6 0x3552057c8a3111502361838061028e02bc04b809f0a5e02341f983dd03ea1fac2ff85851e7e026c04b809f112202ac7bf43f3828e0fcc1838061013e10ec5938e270bfe16dc21a8e528877051c18384cb0bfe10ec0308097013e34aa15ec3f70579132e1f9806108b7027c6bc408d8a5e0c1c3428061028e025c04f8161011a39cc279845b099514be030809b0883027c6a043f3860e01840a3809b012e027c0b080070fba098c23d83f308b6110439a8d6688831a1404f84ca87e73074745872f1f490c1e030809f0b7e36c2057c09b012e027c0b086191f9e3d9c71e80af03eb098c23d845a828f0fcc030809f012e0c1c0a381f5013611046d1847b04c61a1404f816111a63b1c4f884ca87e7018404f8097060e051c0fa847b04c61a140b083f2899701146eb43f3813e001c265809706d6027c2528147013611042d8800711a63ad407783f30f52375a0fac061013e07d418344cb9de232cc397905c860f018404f809b0882025c0b086191dca3d9c71e830704c611ec4f890550e6a4212183c09f060d11067e784411d15116e1ee84ca8883234c431443588f6098c2a0441f8bee21221fec47b1e9d0eee20f84110b590cb625d841f23e50c562c285ae860f018405741f58b7e43ec4698f00828f3dcc4698e72815f16fc872406180c2170c2df80af03ea051c239809701360c542cf881922560c1c74b837318c60e5c2108b9d0bee3fda18acf1b1f1e39fc4158c63015610847cb42f58aee01d20fac14708e602bc2db85bf0b86018404b82f50b3e206441087a1229e44ac1ba83d707ba0c5405586a104c622ac79d81f51e850c5670d83fd1e810bd60a38473015e018404d80971e3a3a047d0882b18c602ac2108fa683eb1084631414783ea01842df80af01363ea475d814720b107d604b80af0b7e11d47a2414798c60384210906e81c313f40a340af815e026c2df85c300c20384239809705ea167c40e8819100e44ac0fa8307886a38141ee837485eb39fc7c78f1b112220ac0558f9683eb13f4631837508020f741e085f70bfe160402287351122401205ac54b0a4d02be07081f5013616dc2df85c300c202d46318401012e02bc27e859f103a206440383c1077617dc2ff83d707ba1ccc13188ab0e6a22447a840af812e03840fa80b50ffa1f2c3d38061013616dc2df80af0e6a224417a85ff114a0f5c18383dd0c52378a183c09707fa347a17acf1f01bb03747da40b580c207d407085b70b8602d42cf881922560dd41ee80970c32379c47a8e3e816b018404d81f50b863a1c39a8faf0bfe1da47ea8619016a07446f940e1860e026c2df85c300c2038417a85ff012e18a469740e18e6a2fb4070430783ea026c2df85c300c223bc27e8eeb0e6a422c2ff913107ba186472141f5812e07d217acfb71d9a13f444890a5028f17dc0a340e18b62001c0d48735067a3a4407085f7113e0f7414fc0451bb907d623a84730b7e34ba0f6c0ab200902b6056815781aa116a0a3c0ab1042494c89940fd89fa037e1e091ab141903762fb862881af12ec20e91f2815717dc2d740618b860182047c52307a501860478061015620bc74f847318c6108481380971e6220ac60090010e6a3fca055c08f00c2115c1b58097013602ac2df85b7094a03f463187fd18b61e9c0a3842102ae369406e82630d4202b440c80df08b61e2c06b80d104a227ca06ec0971e9a3ddc2fc8cab0ed23cf406e80db1ef60a444f94157902a20d440985f90c51051e04b80fd0ffa1e9c63185bf01361cd42ab90611066203c0f68e1681fb11cc23a8812815739c474485bf08ea3bdc3fe82630f4e454c0228dd480c3115c2d8800711a603f45e485bf09f2196c75281f50ffa102420987a7110e025c04d8c5b1cce39fc4158c011d32018418380ab1b9503f60a388d30b62025c04d80fd03ea11043fe84150f9221a43d385bf0b6e02bc0ab829f05ea098c65a9153008a376c600879e85eb39ac6008e76853f234c2b08ec9035a01146ec41579d9a3004787414786d6115c04b887d0136055c0d488d30b62001c0fa84410ffa104c3e488690f4e051c2df85b700c20c1c057829f05ea0c541319153196a1e7a18ac09711a6341217ac7a71cf23774055c11b015603344b4429f91a615847848dd903db098c8a940af9d22399474682630d4202b4057881901aa2fea0abc09701fb11d42df81ec811f023c07e9019210616fc86e8473012e026c30c8f651f9a1f3471d40fd800e055c30c829f0e0616dc07e88c91ffe3a7420d901d0bf214ba07ec703012e16c422087c910d20bd418a832d04c60d2c0d68c1f0316391407e8e14865b39bc20d8c011ed50c567b481ad1c7d0bd646b90871e96388c131834b22a61a4c2e987a318050a7e0ab85b103ea16fc775908b0882106c60090ea82af025c196408f91ca23fc22b836b012e16fc25285b7065a18642d88007122e23f438182630882316c3e48869069647ec34a869303960bd43b6829f038e071412a825313be023c54f89eb1552240418a85cf02ad245e73787351e750cb62df832c91ff3a7439a8ff091fb3bac39a905891eb098c35048ef8b7e3f4a472cee30e6a414a46bc09b1f5d1e7e34280450b02377c3cf8dcc91a716c4440c007112915862d88007180a22020f6c4570b62001c23981ed18121582464c0971e5d22be04d80971e45) (ReplayFast.packedGroup 6 0xc0c56a4a35891611a22bfc2a70afd126615184989467002c5df4211840a301a09ec4771472454a089c2a30baa044c8d040c18182031c2a9813c815f009c057800c81af084406b4a29945228cc27e84ff218528ce8658501217128a67e58fc109f63efa510c60d151e198a50eca1d1f3a3e4c27d8f90943b474c28084ff2045286e1468148943312b480f4a1798ca10aa50ac613005e0b4c10481c89423006459b4a0f805e184c0ec4a07800605fa44fc89f20d63e94280905c913f227c27f84fb1f45227e44f8faa940b027c23449b18c3626c2501c60715f528062a483c30a5527fe00081c493fb00bc30981c493f7170c31a49f984f2171c0bc49f785221b324fad12718ce48624f9c9f1208e413423b8f3893e327c49368f3e93e311ec23a906893df2ec426149ed813604344f5c32904bd077e0ef8271038e16c40bf800304b915ee039857b00ed27a630381c893cf115434149e58ab204f24ecc2dd005607024ebc37d04b92736193823f06c1272e0ca85bd0c2e05e24e4c41d182d25b62db896c938f16dc33b89c58c6e18cc4e1c309136b15443a349b3891e119a4d8c4d90f5d26be2a384d90ad616b24d6d1bf0bd9269e4d391e093570f741df49a988a218ca30fc89b2356187a4d3c38b0f5611a24d2d1e1070e136455d49a18746498c2f4499d87de0e1a1fec47307f902ee142924280ab015405d8ad8928700444a1479f888a1e7a350c3b70d41157e307855e8db71db436d49798b7a25e2267c5fd099d1f362dc87cc914b170c45246fb8c1a1bea37ac5fd0de9175630885d48677181419d408f805a023a07ec02b01f9266e1b392328e0b0d9489140d784060d8205ac75501ae30c405a872285cf0b9c01387049333164c29349978e7a1c824c8cd27131f00546a848758052086420d887500f51cbe173872e931b114426d83ac8b0316f42c0498b84160b9c0138607067926068d6859b027925f601381c68e5f009c3974979800a16024bac605112925ce1b3925892e3105c1c84895805222524b7c73d238d25b633b85e8808f000c003804692d717e466749698bfe17e486d42f385ce0bca166c72d039618ea047c60f011d037606e86030599259e04b8f7492c7002c8dd495b88ea14da4a1c17d02fe064c0f44293852608540c448af89de32b2407cf130bee3bea3e6c6e10d4d18a61ee913881bb1f3431480dd115d18a63e68629012e03747b88f4b0bfa210c8a887b122be203a3e6c7cd0136037469e47cd88ea18a406e87cd111622ac8b1493b8c0218ea455c8ab21c217fc84748ab8bfa17ec84147cd81ba18a445589010c0a1f32480c90121de17e484749018bfa17d484448ab800e182c480841b0c5203743e68ec30bfa3bba445c4ff09fa4382440c4ff21c120ce39e8632905f12b43d14709a05a17d481347038e961c22350c8ab0bf63fa2314c607059b018441740dd80c2002c3e880dc81fb181c0f282cd038d037606e806100161a8206ec0dd0c52025c030800b25523d3206ec06100160374381895b01f91c0e4a180dd0c52025c0708f5081bb18a404d870308ea037404d80610016467c7dd866d8bf6222a314c0610016250c33686290d4324ec2da462980c2002c4ad8061001616d431480970c0a180c7be84ff14820d742558f3d1ef647cc14886cd10660622314c09b12c618a42f985f90d42220474749638136025c030800b25523c92336c5ff24b6018400585b50bfe18a42ff809b012e180c3368f28808f32b41fa81f3008e08ba048c247012125862ba875e92bf13f4411880d178525762108395158608641c884db0eea0ed24adc5f30b69255e3a583bc92ab1814417494588a60ed24a1c0610016193a4a0c5fb109124fe2fb85ff213924ee2f98628925b17ec336492b8bf6496a492c4ad11fd24862fa8a528f4717d43d1408d89de0f5c046491fa39a459a480c47507a20f541eb84ef1201245e39e86ae920345bc50648ff89f632c444b845e91fb06540bd48f59afa17d46c148ef8c02078454648eb91d6428c2fa909c91d717f42fc910c91cb239484885fb214523962fe85ff21fd229630388a491af42642fa9092919337d42fd8dfc915717dc2fa8fdc911713ec4458c628e0302ac37ed13b0e0102a61ee81d10151101e23984068cdb13ec37e866c914b000c00381e115b9228e2fd84fb1089037e2fd84fb01bd227e27e9064911710048e7487d801645ea434d29f0d59218e3b387208f9b11d43e6483588ea1da23e9c5750ec9132e3e981c088bb11d422e84cb06e920ce1978a9c8b2f165c0e0482f801616d240ac4ff10270b0c52a480f89fe0b0c3f5cbdf01b603da3e1c7c3079d1f7620b91f2811b0e448f9839709560232297c42116d222a429785e507211f36003847e8f5304f406244cb89de132a3d1d15110e232c23d0c55311d51e7e2ce8595089614a41e7478b841a183419e47358dc21ab2399c60b0b691c0e04b809b1e3d1a8604d8fda8d2b11cc3b446938c22072232dc501077d173e0c3825102f9078e0f181c08b03497c0ca817d167205ea2b0c44b16f5155e5f580428a830c943b3452f884208645c38ac289f31abc35382af129913ce30584f889970f5c079443b865e197c54e43f38bfe496a07ec47518c6100407e437189562f7a183c62b0e51051e54c8722811b117c8b6837080c3027c2e1808d00c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c5a38bd49213057c0ac815b13ba256401b88ec916b2d5c0b6c99b15c229fc5be8b530352252401983dd12120a7445a880d02da1e0491a49098136057c0ac840116c6261c03c84ef03f2461c5c2477382b205743b948b582be056c4848a69006a26da0b6c1a9129205b40af8159080222d455585990b5610a45718bc88efb07443be8c4496a717fc2fe8cc495c3266c5708b99175206a40af8159046625245d5809b168f00944c3807500e613bc20081f923152b860d4815f02b6018c0198a7f96f228b61198b62933716642d082b700da18bc04f8b4714fe2d4c48a8b99056e01b43179219168e027c000899b16a61a5c48a84ef17a22e245ea8bdd0bfe0f745e48a2d04f22b848984b89856e01b4317809f168e00044cd8b53122a2f4490c8bd50b32168453f826117321a5c27781d102ce1f2489d8bdd170b0f7456f4b53856e18bc04f806d168e00044cd85990b4214ac0148bd1178a0b0c5fa4b4998e22d4c6274b478b32168415b806d02b2056c317809f021a14ac5a48ab501722d4c5bc835b069208cc5a34b5382b2057c1608b6296930adc317815902b6027c08685990b4201b42958b49183208cc5e24b49856e18bc0ac815b013e04342cc85a100da14ac5a482c316a518be036859902b2056c2d085290a4a026c3174b7781ba2eba5aecb9f05822e62497c15902ba034c06c892e959717ec5654b5797aa2d561198c9296a72fd41198cae96932f441198c749673181431d4b37994a06ca578c0f305c91a5e04e8696826b002400281348cd7026433549a3897227da34bc15902b61a5a48ac15902b624520d6c1ad03a21df248ac02502191a5e28f802d021d088e04d91fc82e32cbc1b291a1166e175448a82df03ae2c8c2d3835706b60d248dd817104462d245788b3913461a5c3784af18b062bc25a4c5a70b320d241c6830f13ea13020b8c365237646842ea82df0c2208343c18171052218b4915417184be09640c3817101dd2d1e20a822296732c8c308835b06920724391875504452cde59186110b4e16642d58b6f07260e4416f91a100da0834214851d197a130253cc1e114f12cbe1b28888965b0b7c12f4b2785be449a591c15f02b22c861608b6e963b16642d0836706d2149a58dc47517412bfe23a8caa930f05640ad8afe916b074445a48fb930e00dc47d4b178b8218ea02dc15f02b604d430e805a962b07448a448fd8b7a23f24cdc5990b4200ac4cd852a837b18440de820d2455289e01980628cd7056c0ae8491144d0d7e1f6835e87030e04234462f805a04320b6c59902b2056c2d0800900160da4292810e806718bc58a80330522061c0b681690cd6096c43e8948962b057c0ac815b16c62c5458b8949004a02740398075021a043c0fc8401056e13bc58d918b16e12c6e0ac815b16c62c5c4a48025162a027408784ef021a0adc317815f00e607e45678add18f233046d6895719752c5e58a8369093600ca58acb63160600cc5668b63160618bc0198acf0012126a581c59902b2056c2d089490a4a026c57fc025021d2bee0ca818295eb17fc0d7462f8c5e3152578c5990b420d2403689f50a4d2bbe1b2919e8c5f00cc3178949159b0d9424d49498b320d442d08349129118be317836500662b34571c60104592b760af8159084201d2566c15f02b20d6c1a4821d17d22aae01280728c5f0d94019859906a216841a4862f179a0094116860312930b94295806c9223126c172462f86b60d2431f821d02be05640398bcc8937180c116403382be056c1a8835b03ee1874051803306c61704009849b00b5028e0af815b000e2522019c61d06b60d440fb815f02b600cc051805b0012126e00f917b15a9028e019835b06a207dc0e58001000a028a1e0c0050b69028e5b68b7d16e217fc051862f02ce1f243e2913b223a126c1e0462f96e217fc130825d056e06c43ea913b078213bc8bd862e8147057c0ac8401159900ce5ba861d06b60d440fb80330b4e0d5c0af815b0b5616842df85b70de22b7402d800f034e0ed425480a3170a0d5c1a8828702b605745b68b8d16ce2b8c1318aab0ba62442571c47b16cd2b865f6847b17812b761ad835103ee2b5e00e8b6295ab16642d0852b0c5d0b8e2cc815902b61684087810d05c61492566c07516c5074e2d585a103a518be03685a70b3205641a885ab06920b9404d839a8c3b18743178acc959f16640af81590b5601cc03a821908452b360dc8b78893706c427782b700d9125e24b849b0b592b2619282e495830e840d24abf8326061a55dc5730981063e0c786ee956312742e286ac95530e5c2f74aa584f2171c3564a9f87ba44c24f5c09f064627aa072c4df01c92a762698a0509b215cc2624a9b85222a5239dc4c50e752536377894d1533138c2334a95830e08ec0c44a91840a0612546c207030a09245c347e18cc610743b144e58ece1f842ba84d289bf137c27284668f0b1b244fb84dd0f092a261238092950f05a40b686ae950313642a885ac94ff007c011852a94fb0c9c190825e913b0c143a34881913a3f3444090d6913b227487485011f9d227627e84fb1fad1d4e44e875294f3170c0bd4a77889e18e2538c24103ed294e18f829494a317240bd4a418b6e17ba36fd20d0dbd27a6193831f13d1275e13c89d6947f093c04f84d3140a02f40888115004a296251cc111146f) (ReplayFast.packedGroup 6 0x842e483630b6a04245878349049e0d44079818882e32b040d281250c2a17a2084c351069206ec172917d006503ce0df891081672dbc05985990b4e017c07984c10042057c1b181590b560d6c160839323e6453437b820d08521a74309817123662aaa059c0f3004202cc1a8834905ca18ba079c02100be0d441ad834901e604240e982e5129201b44fa82330c160f2c11091570ded074e3038109804219ac1b1835706a2042436e8286821303cc1a8834907024862079c0210167180c1bc405f8042169c1ab8351047a017c335809f03a612e426989b301660a1c90c871f0e3a448407940b380420d8c25c809f09a60b8c05985c9003246ec019810902f5074e11e805f004219ac1ab835106fe0bc40e9828708561c7c175912683a716c404f89b3091e11a438f871503a6449a215c05f004228141bf823d00da1c6c0598611006616c400c8b0f049e1b2414b88fd18a90dfe02f80210cd60d8c1ab835105e20dfc14385c90b690dfe5a1802085e3017c2998c548167027c2cc85ab0a3a183c5498a0505e212e405983cd12ee10aa059c02106fe45f202fcb6b1702008411e80b30c1e2d0c51680212242169c1ab86f106a20d6c1a4805f08f23152059c23d0b32168429380b305e300841b185c1233d02ce5be806d05be0adc27e80b308022dc48c581f905e22dba059c06d05be00842d3859906ae057c0ac835b069214b403c821d0522061c30e84bf22ae02cc0d3461d852200842d383570d9627dc38d912116861bc2296c35b069208841788bcc847b0d441a4823d0c5e0e0609a82e4847b08f401083630b320d441a4838100da281426982e5091e12e48d3876518aa0084335836306ae0d4414885330b6a0a1c3c281bf15f50e0604f823d0b320d442d083490a562dbc14881210a590ce61f686050c650bae1488c54847b170401041d780060e020e9c6c30d4d0426010835706b612e45608392816700841b1849a80b74ad4418402194fe2dd405985a10b5600841ff83d7026a016c23d837516c61fdc5b88b7d1952201c200829c80b7016c5b340b38b4216ac01083ff02b2056c084801f12f62df409a8109016613bc01083d703a60efc56f85fb191d074e08485a10b5600841ff801f0166028c09a815902b6043415b880d0f02057c0ac8b9516e22d8c2fd8b368213042409ac15f02b22c845b141098b56168401083ff15aa180c30e813504d22e3202dc5a10b5600841ff800f15ae016a059c0210b4e16640af815902b616ac2d083ff01660e6c00191d88167074c01940a382be056c001810923b22ab4019402180422f540108b550042057c0ad815d17aa2c8c019806301462e9c066823d016600dc01d88d08167057c0ad815d047a247401c88cc814700840af815b00c6075c5d34021814600840148b628043008405182eb01662f8c1198ca68167028c010860f07a613bc1e880b306b60d245bc8233082a2f441108be90bf22f340c4829106ba2fc2171c9f705222652059c021014600bc591817117b1028e0af815b01661a5c0518b9b00c61dcc01940a38d2e00841ab815902b60d441ad8349067200ac171877901462dda19cc6970066057c19c42e382b2056c015877905c51dce5918bc48d2f1a5c1ee8b7c8d2f2d8c5918033047a03340ebc1d7121108f60ad815d1246057c0ae8937006a23520ebc15f02b2056c0eb8965006a23ca0ebc15f02b2056c01d803911b105b62df896e81e71bc436340b38042057c0ad8b63164600cc0318b7d01662d7c5918b71056e05640ad83dd0eee03ac0368b1d03a2126c5b640b396de057c0ad8b63164600cc031815901e601cc03a840101660f745af40b383f22dc42ff80b281e700845b18b23006616ac1ad800101e623f45bc895d0d06180c11e40f382be056c5b18b230066018c5af8b7116da0f740e88772804316640af815902b616840b6880501e603ac45a88510a5601b40eb8063004206d460541d782be05645ae40f3900a05b44cd815902b624bc07981d701361a5c0168ba3021e31d427784d113b903ce497816d1556305422b80f3183208cc478492f900a05b442881d716d521460af815b144e2e8a402c8b5100a25244db815f02b221441608c13116a20144a489b710a2057c0ac82c10b3216842958939134624bc2cc85a10a5605746368c5f113e17ec30f80d5129524be0af815905820d5c1a4809f08d631544978c6d0972140414a8ab8934726dc45a8805129221440af81590582316249cc3dd18b1214642883dd17b921465ee85990b4214ac0ac815d17ea2f142808a13019a252a402c8b5136e05b42cc834903ae323c63c83dd15c22b3c3b28bd103ae320c63c85fb013616640af81590b560d6c1a48025130e24e4277840108460efc402807310a207e410e89d11346322a567c8b515e2009456e8acf18a92bc60b681d717a12b860eb8b0317a122d60b6899b02b2056c45a81d701361a5c016810f09de27745348bd093bb323c63e859906ae0d441ad83490eca320c4a38c8b18920a444fb805f0466087c0c448b582da277411988b502be05641608c74955716641a885a1069218bc2948af094d300a45ad48b5916a27760b68bd1133616642d080f3156a13bc2948bd917ea16641a484150eca2fa45e689a314aa2fc24dbc16d169122d61198c5482db05b40d4899b02be056445a8949192a)) (q (ReplayFast.packedGroup 6 0x404062487580520f7a3cdc87508361e6a507c46b08d2281e25a848902e1013e0278cb48feb11dc13187f493bb09dc4ebc97704b521d6305887493a32fac0af49cd852248224e4c44508a601d24dbc40d07a10e9e2dd839307220e9c2dd85988ee70e4c55d839083af1714247838303ae478230ac5fb0c29107620e877293670b9412b49af872e11cc89a49a984f6096a099c133098d20c60c3817d030a20c40bd48258516131a33ac2770ce91d861fa8b388cbf0c7c194810c8cbb018c31d88250275195e00e91ea8337066c0bd447986d2467a0bbc2950322057a029c347051a0692002c9a7065e001402986570cba081c0af82fb05fe27ea029c9af065e269c02987650fa61d842c9829108f24a0c37885c704f2281c92e4053800a0cbc4d4823f135e1c6c38989fa800b0cbc4d38053135e05dc138815f0476197c12f82910ec2170c0bd80050935197e1288a9482ef096412e818102ed014e19789a7040e057c13889b3065e269c103815f04e2086432f825904ba0604493817723e6014a4d8c27103de05e2029ca1100a609744d88ab69367086432f92190eaa499c3ac8259001627bc0c0919f23e628444d8c0611da526be19789a703dd26a616582df02be08744d3c28b157d05de001817685ef47cc8ac82f68f9f00a43e749a58006268e25c815a933747cc619856d0a8e2eec0b848578c0e215a24cc2f9093126562b6844302e1261e27386ec8b3315cc2cc49798b7a13dc2da4977863e05fc0be82a506a125be1028182929720744038b5092930b7c49bc25d126e097a497d14d22ae0e842b9892e896311a42338507096205c24a1c6d1258524e60e88af4869310541a44937854602e40fd8b13008524c6127922a8177005405d492f802e0e1c8f08443092d0d5e1c8839308860d5a494c073089201ea22ac45514ed248e0878a4f0229221e33288870cc1246e3168722922b147c48a846a8ee3142c90740c38ee2030a48ac5b10a3e00b42ae846882b7056c23547a98ace1ea2488c51d08d12426249846691fb134c2ae8a0491e3026c12e8bf70085236601592090226129a468c249054a057a467c2d70e560cac12f48b586860d3c11048a58b8a47d2443c32f0ec521ee24485c123e91b7620a83d5079a1b741f883e70c4247cc1c889c909b605c243cc31f06a121de17f815e8043008492e45e189262b9a1b6c2490bca2b1207fc4cd06da03fa29ec5e10a7913ae3718170856b0ad427591ac80a3113c02848558b7e1aba25bc4b708d5214e17c832102bd1eb63d6835090a300640c2818714222944418c3270aad2016015849483a724642e081a303a60d7a3f9c5b1226d0bde8bb852d05ed11262248a888f5f11140b847ab8f021daa25dc4bb23e51e2e22589a88ef30e8c0b84773881e05c2393cc53201a40c423d8f3287fb0ff483c84771e910e261c4907c8e3f1f543da80f48dbf090431a429b8536215434486de8b4308e410e40e3855a038a248c099002e12442d0471d8a42482451f8b1e8e2b15b48f946dd8012467a34ec1d102cd1a5e2b8857709a519ae308860d0ec918be16e825e8ab30b0c1de413b8ab20c2c09d43a788860e9c1c3418d88ce06342354627891e168230ec36911110d8600a83608c2b13ec89945ad8c1e22522d0c5a108cd0c3e2228451061d16ae12f825b06b20be40af40218042275a2d3c0211465168601089a68aaf00842ab40d78042035a2ccc0211349125e01084968b030084540455f804227322aec0211361150e01087ae8a7f008450741138042044a296c021135d126601084988a27008450b44f7804225e2279c02112850af601082bc897f00842c0449580421e2a21ec021114910ae01084f6877700841dd43e98042221a1efc0210abd0f1601083e887030084279437f8042189a1bec021092902160108084819f008406741e9804207a21bcc02107bd076601081d883df00840f7437780421eaa1b0c02106f90d6e0108bbe86af00841bb41b7804206da1a0c02106810d460108a46867f008419f434980422c1219ac02106690cf6010833c8087008402142f1804221ea175c0210a250b8e0108878847b008421e42338042150a0e9c02110ed06ee01087f282e300842d6415f80420d820aec4730a7d056e01091f30ada30cc23384d50ab9056614484ab144904d601083ed0b8211f41c1800107420e7c1ce833b09e6068c2d6854b0c6618ec1228ac4821317ec27d842c81e748241708289237a1caa06ac029197d01460288242816707ac1248a50814700a419d4033804a0514948402196c600840ac815b004a00cc04d810e806713bc019406d8b921c9a019c06d0042057c0ac815b02ba036c06a891b1262233c5bc813516c62dc4119802500ea01cc5be8033080207e48c58929056e00d448a80a316bd01b65bc8a2d026a01b4010815902b62d8c0128779004200940af815900ea10045c08b7d16e217fc429406d96c60084036809d02be05640128915056e2df403a8073080207e48c5813516e101b62cc85a10a4a008404d898716c5017e2e083ed123200041c3402196f200841b185990b4202cc2e485b501e601b402f8b25078a042202fc05f004202cc079806d0b920d8c2da85990b420bbc8f983cb0213126c29540f380420d8c05985c90b6a006402f85a706ae0d6c0848b0f02f609e437681710166) (q (ReplayFast.packedGroup 6 0x17567af85f91e9218b42ea481b80c20954144809b1e421fc42568f590b62001c1c08f5b1136206c436925b0bfe17ec35e8f491ec61d2448d85d487e70adc030809b1e421fc47ac800705be3d2443c8f5f07020fcc7ad48798bf2447c5b08f38902f08240af43d58006001c40b43ab8b6e01841d5809f21890eae03083d5219a21e485d85f7215e496c1d5487980c242bc4698ed887ab01848578ed912ba41221bbcb2b0ec90bd61c885b1000e47cc1ea837707a1032600391f305ea08da061c0c30191218e28381708f9b0d9466547b38d521abc271929e8ea7274412f432986520522188c75306211e2e4eb825c80a31834028477b813a1dea0bbc2a502ed1b7630786dc8dff17ec37f40338b2a00ca3c2c2910f091db630089c689d713ac61647038bea1c0a289c4770a251d9e2df8a1280a70d14029475d85aa27b23adc32103dd15062e4854080af0aac02b4757812a244a011c36700450c6e18d85488e7f112c05f41018132040239ac09b24251cce24788a48c5f16ec4974361813618ba142c28506c104d630281348673170419c40b3803202ca377c60716611b8e1b387328d9707fc51046c184f62ac235fc013133915b62b68a0083bf0b1c0ef46b78b721cd2353c2a510f11a4e04b8a108a9315244ca45a7813a24522bac54b0f6515a636585750d9115060a183fb03e6020c117836d238213aa293c1ff10ad024622980908a1f2dcc0c244eb80da00642e4847d024a2e2c31c863b0c020db226ec36322d512564678862886f000c1d341398006001c03d8075086e04e49474437800e272494843ad800e12521d5c09b1f850cc62ff9064865f069c0d082a503110c8e2b985750cd10b8e2b985750cc10b6e223842885b3136c229817083ef092c4f34151869e087209cc44f070d02ee82d84ad20a900260048724814b15d42a040578482477a004c9170b4e0c042df873d0d4e0abc301836706ca0d8c1b480570176029409c80090956054411c824105c507762cd85a307fd0546157815f09320c944cb86cd0dde166c4cc41398c061ca4391856f0a4e166c2ce85490dde18cc3aa80ff848a1a0a052c78b0755002639e89170b7e1a9c15785a700ae0da41b383010c060024191815f048a18cc44786be80131cf448b85bf0d4e0abc2d380570602180c0a882d9001204e4319824502be0c9447c85bf0e7a1a9c34284dd01fe22fc45380a51141002639e82af0012077416c91bf06d20d8c1b382db132e07dc171c185086d0b6e2a485270b2a0ffa16cc2d706fd054613d891681771cf448b85bf0d4e0abc2d38301017609140af82d705b103fe45688bd118a22fc45d88c702a215a407f42d981761cf433b87cd0016180c915825e81ff1db407f40bb8e7a245c2df86a7055e169c00481dd06c60d9c301863301762a1c0f780830bda112c1ff85490e7e0c944cb41dd8602180c0ee815f05b21c8c0fb869281771cf42df86a70dc6169c48b82af0c0618cc05d85ed037609048df819d057a0d643ae872281770d8c1b2844b0759015e48b85a7060216fc39e86a7055e180c171863309d60b6c0fb86b701760c040dd816900ad07de1978042817716fc39e86a7122e0abc2d383010c060b8c31984eb05b602ec1b183670d6e015c1bf83ff05c21cfa05dc00b001202ec0f7808315b20c94198810c80af002c0048347064a0cc40fb805702190b6e1b183670c061cf4391899705b615241bf83fe89d71cf430185bf0d4e245c15785a706020b8c27582e10e4513ae301863308960fdc2d182af09d606ec2f686ef0d824822275c2af0eae0cbc37786b713590b8e301873d048a0b8c0af87290e461d6c3ae87570a1e13ac2d1867d0ddd13ae27586828d7f180c39e8723132e15242b881070a4d169e2df873d0d4e180c31a89170b4e093c39487230ade0cac36087670cf6159a273c5490ad605c226ec36906ca130c26e8c430d7e265a1d5c4e70755169e39285a7086d247e507851502e114ce2998291142d24262b584c50b3614aa478cb270226158a351c02b05ba2acc47881c68187030c233456784de09d40af414b8a424a4c58f82e124121a8c93880b70656182464484e4820309ec12e89090926052c06285670202153494e47f58c1e14741e647db87da17041af84e1071501be2e083ed12320cec0374599800616641c9471f80520e02203c7e31042101a24bc4ff123e2f1a222c4cf05861c7a166c7f5059a144a037cae900de111424b45138fb647ea023c893005e181451981a30676246409a83490a8e144a011c0230022011c0064a7f85b2057a028c213004e0714028807694ef01445448453070d294611d8327030208724f1c2df2342001c12e477b8a3e00b41e78413081211a4235892309b2154c0b84713867e0e2a1d3c3a1074d189e39e877a846f01d411b8076863b001c00085c50c4d0c6e2c9859b25990c4e189831d0636278a29dc3cd07a200b429442d185a21c8a21bc3651ac50ff6360871304bd03fe21b853b01fd0e261fe8389213d01561818054949f006425f496d89b613744b643e587ca05c248bc5bf122d27764ee9298852f138c14b929f04b5265e3018996948f285c3214a3388124562516c0a300520df42068918944f096c50bc9d1224d284e2db85b30b62054c54c8a8493a30be41ac8a9513a128461398c76922704a4489410188c2) (ReplayFast.packedGroup 6 0xc9c5c747ff8b3a12bc42c45238b3a12d425785c10b7e172c01e8289067a097c12d89850aea1ffc2918b2705ae215c42cc3bb1a11215e1c884531a12311c03c823904651ffe2d888951a11148e2df8289067a00f412d826104be15d42ce84ef0a560fe470b85230bf617fc7154523957a44cc89c81cb08020f5c31c8451072103663d08cf50f761f64680803d08d213bc25a84af095605840b882eb0a0e142c06c85bf0ffe148c72887a31c9614bc6ea45238b7e148c7318b3f0bee37842978e608a4716fc3d185fb167e148c2978ddc8fff387471087ff1c2d036601e8289067a097c6f78e211c2e0adc06c89410f6e03da40dc59d0b7e14ac20483e7156a33fc6818cf10bfa2cfa332c5bf0f420fe42d385ab10ae206c7268e510cca2cfa42bc289067a33ba40dc5ab0b7e1e8467f8d030fff17ec59f47f1858644cc441864b103d1a9e35386388fc3110c1ff47d99a021eec67a82ef08da12d425784ab0b7e33fc3d08cf519de0cf40ac828910e621ac3f1883d196a098c3618373167e33ac1cb920f072205c4207840919fa17dc67b47bb99ea1e9e01e815a8f4b097412f89f505460d0c143413784e6123409b45ab8a4216aa3d0c5b719f51e6e3a18bee8f27057c17b874312611d4e16380270e5f215c0af46d5805e23f22c6c41b0b191b0e2e08cf28d7f2cec44b8a248d671cbc6e546b1880e3002355c4b5091605c2346c56705ed1a2e2df8cfe8ccb17f42fd8e248a47397459f8e5e816f097c39480b70c122e4a047c09f06860d3c16580e9016e18242724055800600041708b1f011e148c02a81148c33249c30c46318b62057c5468207030a23443f0462d852226f230ccb1123e516ae2d882e10c3200942d5462584e6312a311ca05013a449c90c8115147e28da30cc09d0e3a0b842908729183604522eac4070b5d16ae01e846908d6097c12e8a59147e28e22c6c5b1004e084c0e286230cc9144e2d985b10b6e08b470544bb969624e2259c3dd0bfe10642c2818b0faa06140fc8938883317fc1ee858d18890fe601e85b10056140c35143f3813e119c32186ab05521b0c4a643ef895a1eea1f4c75304b5056601e833d02b2056a1eac32110ed0f2e012807a8763114c04943ad854a0aac32140ef868e03ba1d5c6010b6e2232156c03d054e0ab412d423186ce08c21cfc1c3037609721c2c29106790cfe36886d4867b2a5401e85ab17d6096a17bcc7704b60a2c0af40e984be1ca412e83050546057a042c03d0006001c1f791770d7e02140748bbb073a105c20987a102e1021601e808507960bda17acc2f07a60fc40b84147883205c2056c0ad007a000c003839109760cfc0b88ae5079d03c61cf8630807b170401e40e780d6039a077c2470af5038607080ef14e61a3453d40ef8d161a2453a40e194be29743438a5a816b0a242568b3e815b0e7c259406b8562241a030c6d100c901761fc838480b30d140d3403d81de018402c80f1013601744488059007a01843ff809f00d6170c070900c80d7170c808405d80b201842e18fee80b301846b08147013e026c01e80610b621cbc448805905ea3eb4070907a80b3025c04d8147112202d404f803d00c217fc02c8fc11f8a017413184770ed632ac3d383b080bb026c030885900b30164030809f1b11016601e85ff012e02d427e85bf0f7e00f42ff80970756172c04d814700c2000c003835d21a20a440c48b4f0396074471a80ad00d60f5402e805906060962183c35d21a9051e04b80b50136058401e8061028e410c30c8fbd0e5e38b427e907503a2144c2df90b285eb41e4173904681931acc43740ad872247cc06484db128900f601e88d300c2411401e88d300c20bd4397907700c242f404b809f217202d43b58c010f4e208418385bf217e11dc13180ac860f018442e42f5807a234c03083ab0b962574822403d80c200f4078c5c3201100f6030803d01363ef201ec16100c242ac07580970c3202d4716811b00c203c40b0861900c238b400381d120861e6c858876b0bf21e4c3c08b4f007a06bc146807d03f215ea078d0750e5e410a077c061060e01840788061013e3b5c04d8e851da603bc76a84fd0756025c05a826302ae11dc437818b10323abc41e8187196a0bd2183c5c31d3503be03088d301de027c76b40ef80c2234c0b080ef012e02d413180f18b7e3b72077c007070201844698edb012e02d407780f11d810bd61488ede81e317e42df8edd12d61efc4578dd081df0c1c04b80b500c2234c04d8e85000e0bd4204841307d216c419e85bf1dba03bc0ab87d901e10c1e03088d31d5d06d6809919510dd051e030814681e311dc13191fb0a26296c3e481b50f4a03c4551415786961f24410847702ae18920a3c09f215902d60308f59016a3d6c4698e6c816b018404d8f210fe23d6405a892b1ec502d60308f59028e3d8404d809f076e0eb47a482df016a3d7c2fb8306875b01847ac85ff01360c1e790925b0fe102d62d880b4828f01847ac80070fe2026c79081471ebe0e047ad925b0bfe3d241d68f38828f01843588f590b62001c31f83070bf217dc2fa8f491eb63d8c16f91a105ea17540a343078c5a018404d8f210fe23d642d8800724b60d747ad84ef09fe0f4c7b183f3060d18b603087f1095a1ac42d880070512095440d8f5f0f463d8c91585d510824544436915f10fd)))) (q (q (ReplayFast.packedGroup 6 0x7e4144864c864b15a419241c984020722067c0cf05a61d4a063c097002e1b0413d849d018d07f60fe884f24f11c662e3827924ba48643d9831f0e321d1408f82e48cd706544d3827913f248643ad925e8b4b005413b877a857f06542f5898d057d119627c846900121eba21cc1870b6a062c2f985a4864b1b24192871b0cd62b2218cc465063203c42a491f2873b12e425a84af0b8a123c21c839d02e1218e933815e90b315741c84857897214b2411c7992535207600c83a68f5f152c295477b8c8625dc90c475f851a0d644c1405384f2171c92e87b300a605dc38bc2ff04b911865038772856b142451a419782be065c14a407188c201c2063c2b5018d1ace32291988af315cc2d184110989157625783ba86e31acc82242538af21d7a0dfc4690aba11aa0abc291067a14cc6c4815710fa097a0abc29102ae274412d41578136037469d8255056e00f400581571b2606242da81bf1ae60dc46c68ac31a19055e04b80dd1a4a095412991cb0596037401e800b030e2a542da818b1036057c38b8d4f0566055c3548d8e86e317e427f89471b2206240fc81b3077a1f543a4882106e227da399d1ab15d50eae0f983aa8e631b1c43286cc8e3f03fc31d46a58c0a2c5a185c30b13c912c631d86a50c710c86258851108d10546190815105c91b76193866680bf111c228805e8d4b16dc4ef423d8b8a123c18c823d0705150e2e086050672068c2a186368b071704206c6051389051e20681468a870c24053453b9846017a1a8c02d0a3e0d441e7452d813e056a227c4e109b60502205c50710f50f4e30583d107a6102c36e40bf848e113c05f4529813e24da286c11b08891196247846489a308340c14489810a004c11843c580521b740b883cf078a23dc04e83e686830d0449b4351882e1dea16cc029046e0b641c84341875a0b1c1698351068110e62e284f90aaa152c399405d8026122402e4415869e0904352439d873a0e0c221915887cb000c01e91e0870f0f9424487f50f5e0e1a0ebc3a103ad0fc63ea879122490f9e11b8093251e0d1c93e43e587d60f921e6c60507e20f9c273854286ab16dc33e9136829f024c544814f06aa463a1e3c605026a0fb4519852d03460f34000838d06bd0e062b5857307990d2601489b6861f11ec66a42e385860f1a10bc2170e3e0d24685421789a2143418784150c161c7c1718217141600b42c184ab07023b8429d8e84878f17f427f8a228703105430583ed0799085e2c183810a1a115c187856b0a5216742cd84150722215c187850d08ae15ac29485470c16105410b83c710b211f2171c2e3070300b41c042e3861e1c7c1718e950c161054286858305c60e441cb84ab0e3e0d9c2fe87310872117c411881d23223a4240ece7f1b921ffc7404731882a182c27783cd082a0e441eb85fd0e6114ee27f853a85c7143418784150c161c7c1b382e3079a13bc1c88583072e12ac21c853b19963c5a29dc5fd05862f7c511881d0e92447433481f90de90b8e1f8841505c60e4426d858285c7105430583670722160c225817105c618842da450d882a14341c8858309b6182c1e6844b0a760dac42b450d861e0e04016853b0a1a160c2b585290b3a0dac20a839109b6215e42b83b490bb0a1c12d42f984be0be412d46dd8a22218a29dc71f0a1a14ec1f68ed68a77143418784150c161c7c1e685830ad614ec2a381351dad143618784150c160e442c184db097212d428b83cd0a0e14340b8451787e20f9c0b8450d88a2221a187c4150722160c26d86dd0a3a145c2868171061e13020cdc19b02bd2166000838090af16dc371481b8322064c0af48018ed61ffe0e887cb0f022d323fbc26102ca062c0c38185051a08142b344a380520fb43ed81a307162b9451684a28553054c154898707251f664a19241167d1ade13c8aa524ba097435b86e514a51f1e2dc835b236e0a2c146815f0ace097417f86ae8f770dd451787f704c2447460892188f4309ec12e416782ce28bc3e4846d227649cc50247638ec6238c01c89b88ec700d401d890a8d87027c43a46bb813e0d9419e818904be06fc2da46b3a0a213ec823461b807a2a5a107c61b09c205c2100c201041e010c429897c8d171a5c3e346658b62198c61f85790ec50e7e01e85b1058e0e7a2d5c1ff0b430b1c0af452389c60502289c4731131101e2d985b1045a049c1778e09080e12b42894407824e200434585b30b6208b41778e091676206441e84070a27383c09383851bfd101e09385130d1620042d985b1045a0bbc704803d183e098412d82890d7d0bbe09385b30b6208b434585131bfe14cc70784070a4638042d585a105de381419e8289167e17fc2fe85f91c0e384436e8e0c8b43049c203803d0b4116ae01e84ab0b4311ac4cd8e048a47049c3594407824e14cc707868b0a2600f423384ab067a0a2459f84070d663802203c5ff0bfa381c4888e10824f049c1c28cee85af0a2459f41278b7e33fc3d080d919ea34043618cef0da20cf414484ad080e21cc35d40d999f2049c67a87a10f7600f43ec84691a02036429184b50956199440d412799ea1e843dd803d0fb211a468080d90a4612ac0b085ab0a3a049c67b868b167e17dc674852f19f9049e25a85bf0ffe0e44229844b08a2342411b802710ae049c4c2857505ae495403c85a10c71215e01e825f13ea) (ReplayFast.packedGroup 6 0x2d605a861105ce3a1205acfad0bfe1e0c7e3860306ca222443280b51f8506f60fe808f037a34dc69f841f13163a4c1b287d7131634fc1f788f91d210fbe06e83651a7e3f8c7f5847308721a8448188c907ba0fba21cc04f154e098c1ee84c8883f107c749887b06b63a5220fc87b01ba25746a584fb06b63ee47f38c01083e20843ff8a0d1bf6193479343db94aa20fc15b914f09950d6e27d835c83fb0d944438d491a7e023c0de81c390f616bc41084ad0cde352a0decd37011e07f459780dd0c220d9416f8873238a09741458113037a061402b81c283fb023c69b8d3f165e35241b2860310ca0a243c181fd0bfe3ecc2898fb683fb17546a34159811e3e347c781591f2a34dc06e84571a7e07f47ce8a1d0bf616bc89d8821135628346f68f1b001e1c1473f41fd9f3622f43c18f990d3e3e2c2a285f71f2e26f450f818b03f905667cd836501ba115c69b8d3f11123e7450e88a506ca22247ce8ccb06b63e5c1448924811f023c1ed843902b234da21ccd371f623f3c7c9836505220e143278fdf031207e41b2881f223210e2298c60308cb0e140dc43db9a6e14cc047439f807a21f20e7c2911659023e0478d4082b3262c745408f811e35220a9c2c104161e74620408f811e054c69b8d3f02b23f2c7e18fbd0bf60da404f852d144e12ac14487a3167e3f146658fc682b334f404f8d3f1a6e054c04783690a5a289c255828902b21f5c3e882c50d42073c3d18b3d1fc61b447f542c5851a0a2c1068a1f073e18c20accd37013e289c14682890a5a12ac69f8153011e056443d8531167e0b141ed85bf1d210f6e69f887b0a5a12ac59f83690c9e0f6c69f887b0a5a12bc25a809f08ca11b424581710a5a12ac4248b3d154e28ac3e583d7072e174c1c8816302ca111c0e582610c72158c90c42c590f6027c51382890a5a12ac4ae82c50b7e0f6e7f587a3039d0b1629684ab013e289c144887b0b5e21242c287cb07b617bc16281ce8bdf0a343fb92190f66158e3a282e48a6b3eec3d18fb48a6321ec144852d09560da47d98fe30f46059c7f08df91152332c26ac0450c9d05667ce85fb1f1e027c1b4852d144e12ac14487a302b2193c7cb408f811e35221f0c509241d022e25a84af02e21574102808b1265023e69b808f07b30da430185b5007a23c416f8563164e471414dcbeb037a06140ffc1bb038506f60ff81bd0e86057a0acc03d10fe3e52047c3690c061c940a98d371a7e023c7e18fc71f5a17fc1b485b502b23ef2047cd3d02a634dc69f808f118a22a43ef40d9811208da047c3690e4a180c2da803d02b612ac14d8865051214c406c808f02ce0bba047c28b007a47140ad84b509aa0dfc15e808f040e0bdc0af824f0e8602dc33c82ea811f056c25a82bd051647141bf81850eea0bc41758581011e234431c40d986d2180c2da803d02b612ac43282890e4a03640e741cd81de1bda06cc3690c0616d401e815b10ca0a2c14484ab0e4a059c06c8c0110822cf42c2886d07b20f6c0e686bc839f3f8459f8fe4839b00f40ad84b509aa0af48e2837f0e9e1d340e681850a1e18e43a1815f040a01120e6c76f10921f2c01e815b096a135415e91c506fe062c0b18165039e073413083e105ee486412482b7235a18e488f87410c8a192c022855d129d14c67d98b3f1f6d0a6e7ca8f991f1617fc0acc84110da05620a9c1531f9e054c7de8153122a34d469b8fd5111a0a6a264cf2912fe37f214dcd3f1fae21ec7d785b706d2027c6618a2705123f442e5874b0ed61e8c42091510f9612ac43688850282134c35c846d09de1b3c2648aa714561c0c1ed8397053614d42f7415382a63502282c76b223e1f2c15b816504c2095a0a9cd49122a054c7e58d3706ca027c2968cc3144e12ac4858fc4836348741d2809f0a5a1aac3e3415382a60d9444341539a6a34dc48a89171a7e16dc1d28365013e14b46618a27095612d40a98289134205c429882c51a89059e1ee81d1222e06c43208166858b21ec3d188410b5e212459e8feb185230ac7dd886d0f021b4c35e85850e9e1d341ec88390fde1f9441685052266192c88f8af5039e0b1248bc3651996027c1ad82891a8a14b425587a31a952456597861d1f9d244e1b48cc28e1f17ec387858a92170a243d1490782e20e8c42c48f988e613ec2fd8aeb103226bc4a548e382262cb2469c3fb249d1cc62b78730914b22947cc48c788021852462c5f70bfe3ed245ec46d08e600247cc45bba28a0e2a2b6c34723c5075e1d085bb091e075c8ab856d070522ee1b185c10fa10e761b185c10c9d0c661ce8318915f1854200924d0cdd22b61ee8584914f12ac33748a58bf62112450ca051212050243fc5bf02b621fc7cc489987ba2a9a447c1cb038522361b488878b6e1f4243fc4ab167d21ee2fd85ff1f7507f614481fd24821afa43cc3dd22724a1c553464184c2190243bc01d0b11044e16f811304b921d623684ef1409216642c839290e72cb401e91ba90d725b43b94865867a16d2427c20d0c320614365832e8f5f15043008a0886af06240028bb2824b0d5c092477b934e07bc4fc432585220d8c1c28187153616d40d3834d17d60acc19282588d1b4714346475b81ba1d4e14883e88e37097412d87b3056e1cb438546c1830a061c0fc8289084e2e943d1464d801e1c122b4c56704b912760c58185030e)) (q (ReplayFast.packedGroup 6 0x6c40cc865080bb0da402e88871da1017604f8a27051214b425589a306d201743d188871d9d01761b488871d95010e0218eb700863a5c1db8043013e0174047815b06d212e46618eb91d7e3af4093c5011025017604f815b06d2330c021805d071a12e425a83b708522abc22381270b7217a42f686e5033a0d1c12082950c721a6c3214127808601741db84b508520e3425c835480bb455c02e814109a60e3c27085150a161de202ec391096a12bc1cb83a302e2142c1218a0508da35841b9832522561d447104043876e107c047805d1d4614b404f8a271d56268c30c8043080219240fc812703621772093c52d071a027c513828d051612d425789a3076e193a021c09f144e0a3414589a30c3214b425a84af07220e8c0b888f70a96010c0d8829b0bb5010e25a84af074605c40d485b7024e488c29e85e70916010c3574127824e179433f86b4824f16dc31c85eb0fce0dfc538405d876e107c047852d095e0da42f886590c7e3c3434c866108020e3420e8a4b101a1e0426781d1024e017426a8ed88cc31964330869986d2332a330c09f144e0a2c1468659151a057c1c8841f0be21bdc0fc839d072e17c429684af0bfe0edc1da859d17722814236879704e6486415b81b30faa1f8c1b98ed8865f0cbc45a822104721e32197c185065e0d3c120878c8cb317c43dd454b8a9616045024653876a167432c8185065e09041a786528cb30ed42ce88b5044208e4329c747188d17c604f89a3144e186429684af0be206c414d86518bb60e342ee8659244917761c681850ca6177432881b88ca71fcc33145db872219842ed85e50372194c0c24661970e19840c085b10bd5193e2148bad155e111c5dc8a0506aa16e44d085ed0d32065c3f38638845308a40e884068be3027c4d1852d095617c2021c043030917c62f88d1c8087010c31c45f1813e289c1448d170f46346a20fc41f1d4617fc2f891570c9d17c604f8a27051a0a2c2968a59096a12bc4d183b708020e343a284470be20a34145874c8be329642ff829b0be2065c1648c4b0606202c088464f813e289c146828b0a5a296425a84af13460e441cb83a302e2142c502846d0aa6044415b82c9032e06140fc81b30faa1f8c1b98d4e883f107c3ce852d013e289c146828b14b212bc4d183690f7610742858a050aa6044416486310c9d1eee296809f144e268c14484ab0ee91e7620f809f1346289c30c82890a5a12bc25583910ede0ed422892550eeb36dc6dd87a31b791dbe29684af013e45643adc91f0a16283a3a7c28d076a167422584510e9e097444e8c470aae015c0c2474f85160b241bc87470c72090411c8184883f027c513828d051614b452c84b5095e268c2ff841f0722455c1cb83a302e2142c502846d0aa6044415b82c906f2065c8db818503f206cc3ea87810fc60dcc3b58d8c883f027c513828d051614b452c84b5095e268c1db838d0e8a111c20f92230e9b16e42f6819704ea312a3a2c42902e246dc285837902be04c4088441f8802111c2f8818b032e0b2462582610606059408887c909de107a0ccc6ed2446066239bc09d0a1628d2334c46d154d090e00f809d0b2204bc2858922842718241ca866906461d544f740af967e404a025c365015e10845b28027042630fc03b81c508a2012c121472788224562390cb65072a108411bc44f128a12d411b4703928a08da380cf770c9a392a369c03d000610e235ec4fd087310e48b141279c7e049c72d86b986ca193a355c843107e44748a783848d43496c047469f8bfe17dc83d4679896a241a2a7c75d06fe195c0af44a18a9e12821f8c1d107e224e2052c721014a1ca2332c32510ea17fc4d58803101a453c3c083848c830f748b9462b804e238a2f7cbd3022d16ee897829c8b3349fc290814b163e4824170871d016e0a8c3a182868b1700f44b144918b8212422c2c5ff036515161ee87368a6b035c430815e8a3b16fc13d89a90e7a1eca26cc5c107050936301824c80ab00b404d8054899700f42cc44c991b23b0a02ac36700aa0032028c41b00a229a2251c46d00121c9a126c5670cf6189a0edc08703b6093224ac1f900ed08c6007823088c311848be406f805201bc25143878e7a0a1a1c0c51d09a6281426c860f11fa00041f68381070d118601e8948888345f401e8a93096a147466489110c1e12542c0862b08121fd221cc46d0b75107e89d858a87df223c0b1438583a22932192c5ff03a20f743dd41c9907e453c39e800908da0a5c55386a907ae09844cf816c819f009c06781c924310c665478664837b213c4de408f811e22ec0de42af9882082c01381cc85371bb491182af04b509966208aa108222a2414c82c0837b34f40de808f1a6e075e19284370ea5070e33b8634837b34f46a480b5037a070c69f41bd816a023c2e08d3f10f60d8c69b81bd03ae351c13284411a8214b451384ab05122cfc6a142659a7e17048a683a122ae0d54200826510b60e0a132c3a1229a2eec23041d79f62027c296864f144e12ac1448534837b35040eb8318816b4acc047cd37037a023c4c58e84811f06f47d68fbd016a34dc0de808f070a06e41b28d3f0bfe115c301864f14521c047e241fd803a09920dec08f016a1d6c69b4159840a46ba089c60305be2cb48e2825d0536044a05ac1591a7a023c69b8d3f037a3f2405a892d1f95) (q (ReplayFast.packedGroup 6 0x17fc6b2804312ba369a0e4c04306ca1c0c0e44237846e010a0e4c09f1aca35a43328cef107e00742c48d21047635b42df81c88e07027c021852d056a0fa42558289016e0074175809f0d550bae67f8b3f19f502de04f804307d20a2c29684b5238a052425786e505ee057c1278305016e142417589c910b11b9610280ef03090b66021842505b10ad604f804307d20ad429644258bf217fc822852f21790b666b0809f0a5a0fa425582891b162cfc3c18d8e814b0294016c043084a105c296802d16f6167416c40a5814a1b9232dc65b12ba1072372c6e50086357c523895d05120bc2052cd730b32029215ac2b501161a32052c043014a1c0c4ae8d5e8e0735f438185f71aed1c0e6bb809f10f233c2052c043003a1c846be8d770bee35dc2968043003a0d942c484af096a0294200870307210296257913309de029450244638f46118c4b5475187ba2a9c43a91388e9b17fc0b347098ace122c1f9455590f2387a074c0e90e110d461a8855480bb017482f85f520c9094e4b0825323e50e661e5822b07311d163a48398813302648c243518e6e0274021851f06a221648da84688aab010c0148417112a1f742d884b505b2141c24583cf0aaa13e238cc5ff0d490f361d28043082e1f741e684b50789107e04e841f0085176e2808882883325d402143f187ba10645a583f08883409481b85db1c15081e2808a5480873424021809f042e11042968a47134612ac1448217040d1c5631b863303e2029a035c06b23590b164d382c48dd3027c02945398a7247ca352c6a511ae17e488346e5895614b2204c289040d0f36204921a805b147c1a8802d09a612bc1e646dd8a3e00b447e466987ae19a236ad101167e4422021c0431a211ad62fe92b88d4f261c2f546a58bfa235a2a8c5f5100102963c18603095215440524059952a061c02c821e8d27027c12f89f5124e1b7233cc59d0f2e14ac50246598b861692329c29510b9194604f87a4868b096c17c8287068a0b92318c4d31046050229ccc330ca22cd2223c60703c227fc53c44298bfe17ec840441d8bfe17dc2fd90a687c317cc8dc40e98bee17ec81c405380a61dea021c0431a121e0c07443d99a661e8c69642f19afa1e8c6c140e9813e268c07483e9051214b425582079a36345c3d18d1c83330a2c146879280870664684852d013e0fa402189a307b20edc074828909561ef435a419983323452021c0e91a12027c1f482890a5a12ac4d1819906ca081c02141f5810608bc138881a80870bc40748d09013e0fa4144852d0956268c1db8043011e0cbc1f081f51e323c4476785010fe1103e120818487c3342429684ab013e0fa414480e9065e010c14589a306ca22ec3e883e105de0c5435243e1955a16ac1f1432f8bee17ec78942f181d2342404f83e9051214b425589a303320edc1b282f1040f08b42f982070ee90bc6296809f07d206c414684b5095e0bc41c8876f0ca50bc62148aaf175a111c19742cb8666057c13882c72431081e68d81f5967e3c3c3d18f1681d31f34684809f07d20a2c146852d096a12bc4d1819906ca07d4304919f05e20b141f08207069e0b2c3f3874301d2142433c4207813e0fa4145828d0a5a12bc0af82870f2a19ec1039219081e10740c2854b11ee1a9a1f0c365233e027c1f4828b051a14b4257869307c2057c20e8794858b303443141f59a12027c1f4828b051a0a2429684ab134606641db8365058a0e7457186b9008618c436a808f0dca14e435280431a12027c1f482890a5a12ac4d186591cf63c5475481f5008a0bba32ccb3f0cb11b9604f89a30a5a12d41f484af0fce0d3c1b28ae3073a0a2c139857f0dee486409b83d50cf3311c33c46d5813e268c29684b507d212bc146828b0d7218c43f3839d14b2312c16483050606311c088850b0cf11ad668d8b3f1a311a9676f86a3967e3b7234dc15f04e20972249c4930bc212bc2df84e104f621a233cc393072212bc20e431587ba0c52330c189030a0a240c587d88cb717fc2fd904085e311e4916803d0f4e17c41784659807a3b7443c829e893b210c52b86d10e96019424e84ab251649e2328c593085114762ff8d828333147468485bd06ca06541d29283030a12fc4d2866b134e16d40cc85eb139609c42af464f8802292a2edc3dd0bb514762e5861d00850d5e04f8718854b0a441ab4053832a014a0e7c0970a39044e0e78112832f0a940cb464986ca219220ac2470829160e1f685828a870fb42a140e9919e03a211dc2630fd903be11d80ee827300f409c454b8b22152a0ccc1990dd101be2e0806e819f181c0674627842e11022d5c2090b5517c62418a068a772b1429d42f58c0a0bd217bd1c505ed17a62b587148b33026c2cc40718a8e01c2205c3ed0d490d0604f834087d70fac20545e786d22c622f2c6130da9177630186268bb717ec32d453d807a1d9a281c03d0a05138604b89a889ab025c3d042cd88ee0b32061c099018512e604e875a883f1cdc0ad83a3895e19e2025c60d00950d565ed842685b726f430c82ba84870b6c8ab405d8bf617dc8384043808601741218eb6864b0d8435183271565090e04f83691346289c1218ec9058b183416285b48487027c51382890a5a268c2558f0d1e161e8c78341b186d20fe43e8405d8086342404f89a3144e186402e819d813e289c1d289a30a5a) (ReplayFast.packedGroup 6 0xf340348dab005a006c0348d9106ca34046ad83e102ce3602016c04300d200746b78043013e01a400d83cd02b618741d183e9051a0294098808f053236ac1b283e11b0208ec6e2401b811600b420c852d003601a404c814f1add0266296809f008618ac02580af1ff201747a3904f20da10d4839408b80d2010c016804b013e18ac20c802706ca25fc04c852d015e01748318555209d00b601686590036022c054829b018608e2054c08b005a19640348043013e006c6b789a70a5a25741f4821102a20a345bf84af096a057c33c87e702e2152c47b8638811700b4021809f00d2041c6b7402d805a022c034809f1ade36040548d5b1a0219946d540a98a5a12d4257809f00860fa4146828b12ba006c00e80a9057a1d9c1bf874f07222164208812f0a96018c0fb86388153166405b408b80d2364200dc0430926022c013804b0a5a179c05480af003606840d880d90b3a122c2a584f907e616c4281826f0ace219c10081da8153047c045c069011635bc13c9219013e497418f86e8811701a46b7835100d2022c0ce808f1ab636446c08dab056a37141618501015234020cec08b0e1104de161877c80d30d940348707026d053e25a8043013e0d94923820b0d7605441328a1b151504de09b8043013e0d940349247033a0e941e685bd02b616d41d185f30b3a054c11b814f1aca098c012850b140a188c23682b7008633bc1ee8d5f222e16ec2c284010929098e021809f06ca491c1e685bd0b4a056c1d285b50746054c11b8d650be618746778d211ae234dc6b6850108f62a7a11bc09f09161ada0cec043013e0d94034819d004a1e1c0a8823704c6134c28f8d6484c7098c6b2423780d2010c0ce809f02a20d9492382cb026d067603482d90cb20674175823704723594061c0430052105c06142eb808614b44ae802d09561a94175419d80d2010c04f8365248e0b6432c8137076e196c0ce84ab05960bae0348043013e25741f48289051a1ba43ba8b3f1b7e1e8c6e142d9826e010c04f836500d2491c31381071aca0b2e6af85ff0ea233ba14dcbff04c712d42578043082e0d441e2851f0f2e281211cc4190c6108de04f827924ba171c90c87b3063e158a08fc279023d067626983570c6104de0218069026e0e942de81b91ac2054e2de89a7032a497c108866b0dda17ac10a815f04e2272a09bc137005a361a09bc069026e358435d89a7051a0b2a0a8c9a707d208441bc828d0d3504de03481371ac2027c03484290a5a0fa42558289051a362c59f86e91b1d04de021809f1ac2041e93389a7238a08440af40f98586459a034c36500d214b44438069083202bc6b280690832010c04f862b015e06c4047804b00ba009c6b8850122661004061c237072102be021820b0d7631040a986f7053209044ec406986ca01a466180af00d20f3430e80f9020e010c04f815b07460e9409b80c302a2107c28581310536194450282d508da194c1d685b7155228aa0a8c3cd0736023a061c59d013e010c3268771091a483c2a680c30002067417c825f0d1605441728073068e024a0cec57f053203141368295068e0c9c0498072826f02bc6b040f99abe02be034861d0086027c0ad83a30b3a152c25583cd074a0fa40358289051a1864052819d026e02bc14d80f905e21c64021809f02b60e8c098808f033a0fa414484ab04c608e46ab87a31ab9098e6d687a31b4d08e604f804307d20a240ce815b09560f641d18131096a286c2ce854b015e0fc4390801d047208ee1618501223e44cc0fc883a8473370c23d82630b6e28ac59e830f072e24f42d44131813e009428582c9026204520e4d0990f46424a07cc2d91b1902be2dc848b04ea1aba052c3e90516065c548815e80d303e46a6823901f2029404f80430a5a257401683e9095612bc25a871905120a2c14681c9015e01a404f83e9051214b4255802d011e1d9c6ac8b3f0b5e44ec22041c9805a022c38481c91a9d08e607c8d4d0c4e029407c809f008614b44ae82b507d212ac14480af047217e42ff90268473010c2cc80b7003a189c0e4cd53062a33b2057d00f084a02ba07cc419014a072438182eb020e03e411c8043004a041c1b2883f013e35946b48d6d10f208ec67785891a4108e61a981078bfa0cc207cc493014a072438182eb00860d941a9802523fe1cdc00d810719961cdc07c41078086134c0a085e9090a05c41dd808900ea27ac4c289f481f3010c01284af096a15740b8808900ee01d44f589f5043a041c07c8239140a19a403143538086023c1cd842116ca0e541cb844f076a114c22884b50b3a1a4c29582b70d16281403c846d03f20dcc1a981b2873735946b881271ad50bae04f804307d20a34145895d0e3214b425a84af0eb60bac034d1ff0e9e0e4442c841111ee142c3b88a050036154c1bf839b00d2018a175c767013e0fa4144852d09564ae41754767813e010c1f4828d051614b425a84af12ba0d9400e858901b20af41bf86e50cf22dfc2a586388eb71d6c045c09f00860fa4146828b0a5a1cdc04583790ad11d6e04f804307d20a244ae852d09561c2495c872199fa1e8c6814709813e010c1f4828d0a5a007406c86e50b3a152c38447038392358404f804307d214b44ae8d8d051212ac16cc7a31b25072605282d90b321c0c0e440d98086007425784b50aba03640b847038bf2))))) (q (q (q (ReplayFast.packedGroup 6 0xe445a2836d030903ae0248da281931d4c0648db51b661d2c3b586c1076a45443e5818b051222140b187a3039612ac8f9839308020db4465842707ae06ac2c3870a81bf026472c40c980921d4c87f90fd0e961dac36091510f96062c442834b02ca43ec13085bf04b6312c38d828d032d01d605280490192023c29780df036a1d4c849909721320fa4144807481bf023c297871924b61d4c6d684ff1b560e6c6d340c9814a01243a980c90a5e037c0758f551e9a3d5c20e835a81d701243a987191a5203ac69883cd1a5903ae0758365043e3d8c2598166843f2be404c8dea81bf029429780df053210746c184fb043e0d743a9895b20fd087e3a98af90066100410f8d80853301246bb40df814a0124064852f0e3214bc14c875307760f141ec83e1095612b48f990cf0802037a1f0c4fb0cde252c1cb8b1b1b190f663a98299078a0f343a9895b1b210f1657c88c700650eee29783bb0ea6371441a8d9287772be414c80991a050e664008e4e853301243a982991b5620d46c34299809236b457c87531b4e33dc6d584ad08c506d620e925a8193029429780d31aad01260248298814b1d4c6cb8d75036a22ac1dd83c504320e6404780cb1102130c0648f6f1ee23d9425680a48193023c5b4818b043222ac06483d31b2a02942568d9e87a743d487984ad1182332a1ccc3c5036a36846ca8d9f043212b4565840107310f467228af921690f3e86d8a5521bd0f166d081b511560eec1e28f6f06b63d921e2c8ab078a13ec1ae8d9e879b12b447f828907d10f1686d90df095a1da423a90ab15f2118c71d43bba03e40841ad9018876b06240c381f903161412171c5ff014b2e0c05282e2874f393c3d18e4a874b0744286434da57237da178ce3721aa074426742ab830e062454a81a7042a0d345f589b285370b0c4ab41b592e602fc3a989011aa20a6c0da8f6b21c643b441a90b0836b365c3a98d9f12e602fc48084ad06ba1da42778cad109206d423a90751c5a118c85b429b92e602fc48087530052365c6cf81a309de0d720f1c28b06f106ee35385ec817f00a420d8219017e29a20dacde70ffe3d2a05fc077017e06120abc5c303de18da089c2ab034e06ec14382490bb9034e069801b1aa1039e30881b9007a044a069cd0701a6039c30882df12a63532073c63f01ce341a069cd55036a0a6c31f80d31a9a1d4c06e8156836b078c6a981b50bee0a6c0f1863f01a6354459784a30ab614e20dac1e31aa6353431f8d510bee0a6c0f180d3072a128c3c18603011e06e427e803d03720fa40cc82050dca061400e8247080e2e3c54f8401036a3cb2121c3a1224245348ab87730ae6090c94a429b8c7e4acc06941e38c7e354406985ad1a0d01d6256807517bd043e013820b0dca31045508b9d01620a340af857b058e114c0f18a8881cf034c4c58d4c81a735546a682131aa2043c1db80d301ce1a8210fc4ad1595039e04d87531d52026c2568eab11fe0a240c48a7d043d034e08783b704263544350810f0426354404d875304a60a6c6ad809b0ea612b417884fb0e962b2c47f840101a647cc4f780e70ad62542178c4ad1e6e2bfc80b429b9aa2026c3a98af9006610046ad84ad15963572019d1f3006627ba087cd071aa2043c1d180dd053640b4800808f143a402c16181d7128e40aa14dc0070fba105c1d289ef053615dc09c82f0874b105c1c887dd03ae0a4414981870fa61b241b786e103a90a6e3ee84ab082e03744f7857702720a6c80b4139882e122409c43a38ea60a6481690012056023c50e839b8586251a14cc75312e61f7420b802907220fa426d829909821b94186856b0e7e0f3a087c0491aa501d644b8cb08093026c3a9802506ca088c3ee8417072201d426d84c10a3205140198049021d0e56301920905c22c7c145922b070f0c141c3438d8b2a05221c0c50f04922dfa1b9c50113562b1c8b3436f87221e7c5bd4361a2ce46a44904357912634221a9cf2b08ea3fba1a8c3c70346266c09a423b89c61b1a067c5e50a22141c0a3823b019d0d161058361094e276414681bb18810cc628a842283cf181c0f3431d8026489a187c4fb104e452c8b142f19ffa0374801429ba02a0a6c7c642eb8cfa05c215ac74b0a020ad216cca0515a2134a165c56704b50ad6161870e83a70d1412f406f8006001c03781d285371d2c171426581361d4a131c5c1070106c61f6831d07d606c211ec2dd155908ee2df848504de1b9c35641e783ce2ab211cc0d70e5d08de28b83d28427084c81c85f9200d084e2fe85f52009079e95783f507c632b40f382018aea12c20edc487064106c611e8918834313bc302843e828f181401481470a2e0f420cec821115d059e6a58d03109a34ca0add0a9015238a20a9c0991c71054627d874b06de2e94387414f9bba1e0c6f0412f9cf21e0c73e411f80020e9a083c61105cd03c601580d9812a1372061c929030902de00d83651b621c946da40af87ba1bfa054c4fb07ba44fc9208108814b10043a2409990924ab43c084ba80eb009400d91f300ea05144f7408b8d7e3bda034c4210425010e2fd85f7221900c62e1822f02fe0784018402d9b4e17d46d6401b90ae027c021801b15f214b40788727096a12e450785f109ce11f426c8001071a0f9a00dc3650036221c00d802d008601a41d285bd0372054c6b7402d8036) (ReplayFast.packedGroup 6 0x1f543a48821114e27da04ccd9500eb005c035c03d12a9012600180070586133c21980f48067086456180d50836182c22c810514920ca200bc0750066005c024864d0a5e01ac05280e90086023c3a98099214642748488e272142140405f909f09aa0adc10f40bf9052454442083dd10e2211c83c849d0c5e426a04cc75304a6010c06580c7058602fc04c8e5502c6395a05fc043017d031e02180df21fd0296019801700d6023c06580490a5e40d481790230ea60294129903302c6400a035c9750093029400b9085002e0124019808f00d601d4063821915862da40c580b1051a04cc874822b026e38f2063d08521d208ac06580c707d20a2c14690d703fa003c16185011172093c17282fd098d031e161875321c638f444080d921cd02fe58a8e4880d7005c80d4049802e00cc03a901b014a25cc05f836703fa08ac874806b210a0b0c87180491c7901ae1a68fb0802f00cc03a80c70c9a14bc00b808f00d60294075810924b613fc05287530c9a02841a282c302560e64882412b94aa4ae43804109836a0592035c033018e01d4326806b01d3009c550815b188101ae063852f002e03a4019808f24b600cc063852f00d6005e06380750c9a005c1b580330052105c3ee839106de1e7c0ac8093061a01dc10a8c38818f005c019807502a6032c3a980a5018e08645618b690162023c14684c3025604cc455888102ce0aac841908d0212388a155c18b05861df471d82e31c89059e72390e10c820f4a099c01d001e03bc0af8273026504ae04790211ffe4064171901e818f02943a9803302a6032c00b8075018e03ac095808f09fe0aac27f80a50586059c00781fd11720fa4127831f05ca0bf44124167814a03ac0b3412b80661d4c052815301d62204095415b93d2009c105857b08922a241c683c882a7005c019807512e6003c05f8753014a031c6d0815309fe056c48082aba11a422452a8845056e1354845415b89fe1d4c16186b51c82295472241539f5e17f495c8df2818f407c7c7901d204220547ff4081a11a295484440498f5628ea00bc03300ea1d4c05280170c9a14bc024808f01d6032c0ad80811452031c92d815282a30b0c1788151147638ca0a9d077218242f471782c301b1031e07590c302a64202040c0a50c9a1d4c06387270c5e0aac14682b5125a023c27f852f01d6094c1a282c3146214bc1c081850dee2a241a7824105ca02021a2c35d212d02061618af3150629944828aed03a2191404042b5851218bc29780eb011e06d488584ad0da9056e01980170092056c052852f01d61a820adc017009214bc052803300d70e8c8134017814a1d4c019801700d6023c0ad8219056a42dc8559075216a0b8e25682e2856b2da40c580a50ea62be415a88ab068a35d45b4818b04320b0c3be82e3095a0f421a2ce3b026e420a15ac8ab211e4ab4723415b814a1d4c0ad90b7215641d485881272169056e05280eb0ea62be40ad84ff02ce0d74846416789fe1d4c16183cf02ce2c54722416782ce07260938e4082cf0b0c27f8a3b0faa1ed441087ea82b703ac445812b86ba43d2035c033002e4084035839d201101ae04780a50ea640747ff901f024e406200bc0a50ea600cc03a836712e600a42c48017017e42dc0358fbd20ea13fc2fe82c3216238b485a80d994761b64490406b80ea25cc00b9008806701d41a28753019201ac2978049006603ac200812b01b2056c0b381c91c4e05cc84841c9809207242598cf8839339242a890f882cf428c72c84b321fd056e1a2852f01d638240b9902281b304ac1a2806b009214bc07580750192009406c9079201a38c404c90b882571d4c03a80c900d600cc2008345009214bc075812b056a059c1a581c902b6425a0e4c0eb095a0d6c849835503910d2e1a58d01096636aa1a5c4ad06962b2c7258355074d0d2e25987ff0ed6369a0b3c0eb02ce38ac0b9909882cf059c68142b5856a3572084c4ad02110ad63a98d5b095a2b2c6a9412b82561d4c01280d9053212b46c842999596361a095c02501b2364a035c07501920d14035812b0456421495c8e3c845723ac4728213817e25ca095d01b00d701d4064834500d604ac4558d75257233d2095c06b025601d20f1c5fd0d5504ae4b980bf01921d4c1a2812b042608140f189010456391434a8e42845708ac84686952115084e4b980bf01921d4c1a281890512084c48082991c8220bc722429984564224417908c84571ffc3b58d9a8427240484790ef1002391a0f1c4d503c61382095c02501b23612035c07500d60326012800f02521d741f486250516057c102840f0cad01ae14c875300ea0d1401280d9042608645b480c9028a08ac810806b0dee0924333840120322864565406b95860a3410c80b116d21d4c0128159032e0de4139812b00d60452109c21320424024702901909f628641ee842c853301d4050899112e5010e02190ff0bea43e210fd09d14aa42820b3c4b31b59059607590991ca22004883410987ba0422035c2190162131c05f85250b36151c03580c481d7107435240c9804a0f2c0398449030901d603a80a5868a009c1058aa1188202c414680ef02be0b1c12e8301038101d603a8d2b00ea35e4052852f00ea36bc052852f009201d447580d30192023c065875304a603ac6da8db302c71404161874b056a255c200864703f2)) (q (ReplayFast.packedGroup 6 0x57c8a782c707dd043e77d84ad1dea041441a87a30c7a39c414484e11ded0426106802f0df62854145815f06321b8a081cd130206085c6874103808e03743a98d0f008e040c0848ecf1e221ac40878f14821303740844103808e04ac09981a9020612b409b8f1301ba32ac35a84751bb608c473b4137895a03743b588350ffe0fa414487a31cfa08c46f04133808e04ac06e813302123b2a099c4ad01ba04241f4890b1da104ae06e894922fa04ac7888ecf0bf21e0c78a804508e6377c3ff87fc825704ac06e83e9051204cc3c184ad1e1e1afc5978f06826712b48be85f9257218f43c1829e825703741f48289129212b4089c1130f063b32089c6bf165e3b22087c605046904261f4828b066a16ac49b40f38bf217fc6d340db81b617ec28e40db9b5a17f46bb4047808e343a052c5fd06b50166420886d095a0d7444d84ef01e63a1a023c047042e016476b8ed501b6177c31687531dc23b0404d84fb014a3a1206dc04700b23b5c06d8ee1042e24b476a40db9dbe085c76a8ed706ca031c08383e91d820a2425685ff11121e0c3518ed880b3344c10b92b30212044c0de86710265011e6868109008e036c12140478256011c68980590512040c0848d1b095a21044368d1719623472023cd1302120d9402387d7021e0414047883f1082496c41b886d1a2a3be477d8ef5093a3bda099cd1b095a45448af845f1a3a13ec688412b8a622cbc9598ed71dbe12b476c8edb01ce3b042fc86030f06192416b8edc823f15c40a64113874221ac8a6410f8c0e0b7401580fd1566071c29382090aae057c1458734821309940eb4107818e4714304820d05be287c0ff89e280870ce402f8042820b0cbc40785f51de9040e0818ecb0bfa3c4a081c5f90bea3b4207fc5fd1b8103de1b1831c81d7024432e40e98bea17dc6d640ad8bfe02b204cc6030131016602c818881bf00f400180070c1e28cc21584130996083c38940db823e0d4206ac7831ded02fe28083a4816f0da43dc40b581a64072019c0330425005e00b80bf0b5a14bc08387830c0602d42328b2f0c924acc0dc8289007a066410281850316091c5c7840101aa24fc05b80db01be05cc20340df802e02fc29786030c9211940dc803d03320d9400e8589072a1b9206dd0c90fb2431205bc0bf002e02d437980b681ab424487c90fd21f643dc2fc87d8816b005c30180bf0f06041c29785ad08ca2cbc32492b3037200f40cc8205030a062c1238b8f0802035405a80db01d203ac23983750ff61fe4130915f163e037a075cd7f007a12cc2dd840708ea193469740e99ab211cc1ba85bb0fc607b206dc017017e16b429781070f06180c2328b2f256619240dc803d0332081406a80b5030a09041c083d707ba18e420387410c9a0e5420a40b5830a062c34f80db24b6212405a87cb0e722c7a06dd00f2026198480a40d5817e005c2978783020e16b406a8d771b5217542fc8da681ab02fc00b852f0c06192423281b9007a0664102818503160a249598b2f0f06041c2d690bb20ee42fc86084250fb102fe00b81071b2e005c1cf80be818f00f4005919e817f005c3a980c715862da4144839d01aa02fc06d908d20ea421c289908a81b7471410c8ac316d203643a480bf01aa0e743a98d9f15860a2410984ad1b321dfc2ff90dd0d7e42aa063cd511aea005c06386030ea6036c6cf8969095a16bc420882110da117c27780f3011e13f46ca40df8b3e023a06dc7531b3e00a425680db0bf2366a06dc5af1042117c2778cad03461aac7218b3b1c59036630486630f36234206ac60916d22b0c3a991c502b219dc2db819705ee1d0c1808634818f180c06a8753238a1a342df80090e7a031c1a782970d5224c4089896e81ab1d4c0ac819907d1031e3a9868d02b2073a05fc6090d1a16fc39e867b0dbd02b63ff854481331d0c1684075835622c2024c13b03ee018a021c40b01fe0ce200bc049015a0bcc00b8097013201d4021820b000e2a8462082550316165a056c0491af2005c00380ad01361b94024852f00ea023c05f80c7065a0a4c14887650312061c36481f901b21bd40ea87d5072244ec3278da2818f368c6d981271b5d02fe0248db4815b01246cb409981a640ba024c017000e037404c852f015a012410582e7112631042f9818b012e026c24f80d5011e28a4183810f217a0f6c8604049815a0264297801701ba001c06380bf01d6023c3728049065a0a4c1488765030e1b2436684ab01b207541c88b9d08020a6486140d98522061c15986e1034d012600b80dd013214bc05680c7017e023c075804924b641da024c01701ba026405680bf0a5e03ac063808f14520c1c16180dd012e035406c895f0f6e1e0407b815100920f5c06d861e81b303746c340d581a64042063c09b002d02fe4ba8098815b026400b8007086e02b41058c41055e1bdc12382410582040c0e040ad802e026405684370a5e001c07580bf0136023c0eb86e50dee07e449684ff068a369c16189571b5502fe00b8099015a14bc075803d0006026c04786bd1b5902b639384170fba04e41c880ad2491026600b80dd01323612052c29116c2029204cc075002e026c01e80030132127c05f888108720d7486f40bf8416026c01e8003000e17cc4a981c507c60b4c12a857b14ee060a04cc017013601d404c888111561b4a052c6f50ab2) (q (ReplayFast.packedGroup 6 0x12640bc41678136068a09dc02d157903fe01682b72432449c13082890d221be419f40f38326094a074c0330161031e4d380c70666059a06dc5c302fa05fc0f8881a818f0ccc063831713aa205a06bc46d001227ca063c20d062d01a600d8125002d01461d4813a8063170c079402d805a014406380e91ac900b60288069022600b4179820d11de26f44028317049e00c2028c051018e35c42fa823b1ad501460288069018e17cc00b8059866600bc47781e10b8627f40fd81b700b20f540c9817904fe065a02cc5c303c2274c5014051818e01a42f9852906820164028844703c2170c05ec17913f202f202cc069003601646b1405d87da120c26c405181b617d4028806902263ae2028c0690226035c02e80511ad503a62fd8d7080bb01a408980c700ba01a406d85fb0226012c82940db80d2044c0638d7081af035c2f988950bea031c6d040d78c7e08d2016c0c701d200b42fd8dc081ab0ccc11c853e818f01a423080c681a7034c7fb40c7818e036c03481e10b862b4c00080fe818f076406d80690be6090c06380d503c2170c18b800102f6080c06b81a50e86070a063c1d9018d090e16f806883b3036c03485f30666090c12a823903b1095606d819300d207842e1825397d605e2121c06901b60004121819314f1090e03480db066608e418b80690666082410689d502bd08e61678a7e81b7036c11ac0690226031a06ac2ed04720d1c06a4217842e1e5c234421788d211ac3cc858082131d8c47d8a6a81ff162c47140db80d2036c16f82671a11036e17980b0818f35942fb8d6a8177129426189f3017622fa034c069046a031c00b80b10d8601a411a80c7002e02c4019801b1201017e10b85c300bd031e06385c300d21b8c47a85f901fd031e2e1917d00d308d403485f70bfe036c6be80c7021235d2063c0c7238a0b12079c81b03de0a02034c2351aee036c0798d951a22086403442359abe17fc6b282350477085c6b142359abe17e46b54231804a01da115c01918ae07bc0368c2d0506206a10fc0171fd9084e027911b128504d669082cd1ad90416519810506760df409a410189c204042bf85e0841f1f543e48384841700a40a3850705e903ae2e48011010607cc3d783fb0286180c0754151802205420ffc365044504f627e813c817b170c13580bd13c107f686e84771ec907b616e809b005604520ebc5c907da010c1c589c309d507561388c4a839f38fc0278e44831b063425b40bd847e214a059c0110f5e02f405941bd836a006c4848630836b28143cc812e80e301c411d84a88357006c39d41a385aa097a02fc01907da1f6c073835f07160ecc02f840c82730f7423a87330271066e0ee84a082cf0b4c2d040c182ce03020cbc9e10d06273c2ce889d140506362c9856b0e6105ce13b803d002a04a43ab82ad098d059e4c084c682cb1f8c89d83dd24222e120b1c3690935056e00a809713b9054e1ee840682a307a40bd40b38b920fec0f9808315a6470405981a4817b05442a04091817a0244031415187f60eaa0a7c1ef0335009e01391da8277010c562834f0e8d04e627d8ade806300040184137934e0a92099c5bd057d032604d80c8825f006c16c412d8c0620ca034c01b00d104ae00d8a9c8227262c058410f802e3fd2084c52f016101160b08044802f005c0584107812a003c0948757054e131a082c217026a0f1c2c1914d0a76010c1a789b48207025c12b40e787da19dc3b68543000211f206ac6110a69016631680588163011468340a98c0a1b72022c045014b006c6874059820e201402c8107013e006c106860d014a24240a0818d253615bc15d40a58036134c19182d88117027c0f14059868204242684045808a344a023c01f163e04b4182897b04362fba022c04701ba040c05481a9008a19c43a98059011602947768f1906ca23e46658f14814b02a402381030352011433880dd0ea6016404580b1014a3bba058c04701ba1d4c02c8365199602a402381030352011433880dd0ea601640458d1911f23472045c0dd0ea63b8c77c83650d2a332c77b40598152040c022804700b2022c7768f111e320674600408b895a011c02280dd08120fa202cc10f1df10116054808b00b2011c68784b315de101c3c180448117016430485df008e040c7718ef90c9212b41448b2f0f06022c7794059808e03743a980a90206011c05880591dda12cc0738dde80b302a40d481030f7a035477486031802208402c40d5815206a408187bd01a9039e3c18603008a06e206ac0a9008e12cc25686f3020620d41ae863d24b613bc097814f23aa023a058c1a90f7a3b8c77c84ad0c7a0352054c04701ba1d4c0588103008e039c082811302563bb47678f190152240c6ef412b808e040c05880e7020a044c095835b1da104ae2568113100a023c5c1861f08020f7416d89031ba5044e33885fb100a240c777808f1bc20d9427e86410fae3c5a082cd1b0206039c08284ad0162040c023883506ba18f427e84fb1e2e023c7688e7d04f6129a073c04701ce12b409581330c12041c76186490512044a073ceed01ce3b3a099cecb01ce3ba2095c0b10206011c2fb883506ba16bc27784fd011e132446c82e1115a39ac5848dce8163011c06e81031d8a3b8c3a98ef9095a039c77d810f041a18344028a1f137a02c4047818b051a18645ef86cb1032) (ReplayFast.packedGroup 6 0x384c0f9869c807f00fc023871d05c24a6400b8bf91ada01546b2804d012a2c7c904826111b20f740a98e1900ea1cb4031926e80eb180c3948723010618cc19582450465018e42581ae807f011c38e82e12532005c04a8bf91ada236402a8d65163e09843018063002e3fbc81d8e130d3a07443e487c50f2244ec88e803f053a24e403e840103f208c4757404d808e1c741709299002e2fe404a8b1f04c2236402a860307ae35946b680631fde40ec709869d03a201343e484ef0f221cac02081190221018e00b88d900aa359458f826105c2026c02684ef0e561ca4088872d0232018c0878e1900c640fc0e891d7041d018e239881124dd013600b81931006453c02680630d3a38640ae8e1280c7005c087815d1fdd013681f815d2075011e58f92090546180c0a580750b6616fc2e18287002e0e1c1a1830306022fbc07184ef00ee018c31c83d7163e48241518287069e0d0c0a5801711b2015414a80470eaa0874111804d228e100400b8d6503b2061a031c5b7163e4824151862100c601fc0fb4077963e482415180750b860e1c30185bf050e2fbc18083030686052c00b84a50b6e101c03b8621052a1d540fb80d7021101de301814b00ea170c00b80e30b6e2c7c90482a30b7e0a1c1a7819f070e2fbc1808343094a015431c8a6f03ba152422586f1052a005c362838f01ae042c82b40758c06052c58f92090546236402a82e100ee005c07183870e460cac03a8083060208cc1228287025a066c00440838c7618d42268a6e80eb482430182e1163e0a8c03b83870e460cac0a58017052a2c7c90482a306fe01dc30181b900ea1d541268099050d01d61708b1f24120a8c1bf8603029601dc00b88d900aa026c06b8083043a15a425285b5207a22cc03a88b681070a8c301834f050e1cf40b685dd0e460fdc11f824b251a451c68440778136180c03b8083119e07d407140778136499c594860302962c7c90482a304c2015417080bb02ce2734566815f03de35940718d6d01ae13bc28d8673019219ec03b40c983de055c4fd83d70e5a032203bc249047e092c340817b0846000403b811e8193064c11c8115208d02ee301809b24ce2c7c90482a3017647140f7881b019102ee59480ba822b200c404883d22be21bc9378f3881930f040bd408389de03240418b290136499c9048177238a02ee05d849a8193020c04d92670c062c7c90482a300aa059c4e68d6511a203240ab40e38c06052c58f920905460b8404d8c270e561ca446784a50e821d0c14385c3022204fc00f80110106045c0a788d10afa055c15e811507fa1b1456680e3075e13b208acb1f18ce4822088c2e10136045408880250435052e170809b0296148410b87288253123c502809f09de05042b585c5003605143a981b1098a113c1c183d703d23652083c01b1b41040e70c8e1311463882064c3d703d1025604a827304da04a400f800f0a9e03246844095812a041c12d40c982060324058404384c6010a147c475051d051600d8d62813b027428a8145240d00b601685da841f00b41074213805a084a14fc02d2291073e01681ce853300b41b94297805a12f2149c02d0d7908a60168228851f00b444c4283805a0c52140c02d1679013e016804e84ff00b44d5426b805a250a133c02d223d0996016888284ab00b43be415d805a05720d6c02d0359094e01686fc848700b492d423b805a211211cc02d226108d601687be845700b45534221805a458a0fdc02d226507ae0168caa83d300b489c4175805a05d20d9c02d173906be0169150834700b44214193805a0efa0c3c02d0771039e016870c814700b40d7405d805a06ca028c02d0c51010e1f583ed0c0a17040d880510b9601740218747069e0c2429d863680bb0fb400d8a691d610146073801b1d6206c430283ed07d600a41a480a30a8605c4028805c81cf06c40738d6882e700b4424416b8346465a0b3c28f02cd040e04d8011003e04a413b817302fa1d5c0bf82b103d20b5432f8102826f00b43b4410b8216291452185cd1479042e0858b330ba22c1a085c5d30215047e08a811f021902ee1b4836306ca02ea033c0670f1104964d3829104b6061c12c8003007a1eb40bf4005a50609e43c2800503110476016869480af343c02b8d19023a02c43af822a823b047402b8d190162049401080dd1a19049600d8d12823b015c68c80b1000603aa029c05324b90166302805880af02c407d8685024a07ec687811d0702064c05881370fd205ac0f5805701b60d648e441eb8b8620c208ec0b125060a4408e416b8162000c0928d0f03261a140fd8381026e1fa40f5818515ee05ac31c87170e8d07ae05886ef116a1d1c31c81eb02d60884101c28d030d015e44e80570c7104de1018aaf0ae6164c59a41259a1e02c45278d15005a02c40c981fb0032293c34281d710a2062c09283970036170c4a181371e323c0c1878ef883270d9424d80b0823b02c42e18195023a4a0c92f82a9064e064a018c0150b8609f40f7803102f507ee0fd8d0e841b00b491042038ac20e420fdc36515c602c20f9d14f03e300b441f41d9a27606920e1c475036f13a40d2c02d0b5d068e0169160832f00b423f4143a25a148c37640eba4ba0a44029c28d00a50246075822f0106050c1fd81f30122234a0c9c2210cfe17aa08ec19506660784303811d2506)))) (q (q (ReplayFast.packedGroup 6 0x359a06fc36300320032001c003023d037600180ea80a7000c02940d78006074a06ac00302c9030600180c0819f000c2f740c9800606aa013c003004d031600181e2817b000c2b440bb80060b2a05cc003033102ce001864c8157000c3a940a780060fa2051c00305f1027e001878a8043000c010409b8006039204cc003248d025e001870480e3000c4b94065800623da031c00324cd0166001825c809b000c8e2404380060432006c003001900f6001825e805f08341cb89711a110016002804d00b2006c026802f019e3ac2017c121000601346b6802f0086025c0f3801b0b6e169c031809900e2166c2d184df013600f4243846716b2019405181cb013e0f0c1f38d088147000c09d8261018a1ea418581e501c101960268ff0807b000c0268043013201c404d8d6d007a05cc3e5809700360194233846d04560f5c7f8809f039647ec690409f956a00bc30981c50402071a032c003009a010c04c8071013613bc0318d6d007a00bc1ef8d71035e221400d84ab1d62163404f852907ae0adc115829701ce1a1c032409f8006013404c80710956010c04d84ef0b46018c2db8d6d005e0f7c6b881af110a05cc3e5801b012e184c7f888670a520adc2ba80e70c72072c09d91fb0d1201967a380651e85026e001859b08d211ac24386548133144430d8ada80e301341058d0880c7000c2db804d007a010c01783df1ae2006c30981bf031a141c038837700c6051c75840638006141c2d181db00c501c6001802f0c2606fc28384ef0b6e06341ef82370b46076c190846d00e208ac3a483d704ca2ad415b843b017100f60268043035200f204bc461012e00bc30981e1038e07142e183410179025e002804d00b334244499054809b01640894005800a115c02c8016800b001404b804d1a11025e001802f11c635c40f8912b000a0694410845d035e221404b82dd056e184c0cb846d08e635b47d084ff01ce1cb479d827b10a9025e0018936800b06a401e8003005e1374001802f11c60414001802f11c635c4309804f1c2a3cec19289371f420adc27f8004807b00f4821408d9c32025479f40858032075a041c00314c501f6001825680df135427082850202005a035c5c30e2901a60018af8809f000c07b404d8c26105c3e7808d1615003e01e8d09001e013c0018027002a0d94923804c801f00f468483571aca000c013804b01a6003c1418dfe809f224c6b2404d99de0a3c690403da076002c4498eae801740ec0018d650036411c684862b00960dc482582530155001e2eb81f0800b01f48b34003800e028c0038005013601ac6b280030486023a001c3b7000e001406e809b007a000c8218293011d001621e8004800f001404f8007002e0ccc4d381df02be0b4c1468209066e09640b481c0800b026c04f8003010a005c25f800b1a86001402684ad0006027c0428017007a013c0be818b0016037404b809b013201a4037846d07ca0e5c1358d4680df013409b800480d346940f5404f813e021400b800b000612fc04d8d43013e021400b827904c20014005804d01ba025c04d806f00d23f1c8d2804e80df3edc78f8477009d01a6042809f002e094401e800300d2020c0bd4069810a027c00b827904c20014005809b007a000c0c582131a8d00160058085013e005c002809b1a91002e059809f010a005c04c80bb10a201a40c5839700de002c13580a72566370a053c06f010a02cc05d8069072e027c00b88510316002c13580a70132013404d8815019236fa005c09f010a005c005804d00de12b404c8003097e36e40b5804c801701340378085016602ec0348397013e005c428818b0132029c00184bf012e00f400580d501ae3e0440a8f8301be0a4c4b340d784d63e1440a849b1f0d035605d808501360326448805680df0134042809f002e001401e80b300060a4c0378daa8177026402680bb095a027c00180b3009a025c01e81eb052601bc0fe40bb813202cc042809f002e0014026809721e23dbc11a84fd00de437a059c0990166021404f8017000a013406e8d908167013425681af03d6457c5ef889b009a037404b803d1b0e17648be8f62814f021404f8017000a013406e8097014e41fc2568099071207aa053c085013e005c00184bf1af6021404f8017000a000c25f89a7031e013404b80a7211a3d2c256816b03d6422c2368aa4814f021404f8017000a2144034818b072e029c1358d80814f026404f80c900de425204cc09f010a005c3af8098810b358c053804d01ba02141cf9050810b026c02680dd014e3e7c04b8f39010a384c08d903b013e00f400184ff05860e9424b8fef13e609e45a08444814f029c01e804d013e01bc05d8d64810b013406e8d61013602146b280c90166023a064c04d007a02ee0018292814f026c69b404d809a028e04f8d66809b013422d4099813e005c001827901b5013604f8017000602640268189051a036a026c03d013e005c001809902fe072c0264099813e005c04c825104e2206c0c4821500ad026604f8017007a000c2e74083839601340c14005824a0a44002407f807e3e7c121904280fb1ec40d140598b86016406a81e101e501de280836080eb2e2c0538a0480c701c41904055829a164409f404d834607e488e80a2808f0f7467a403fa566011c38e82e12532005c04a8b1f04c2236401f8fef2076) (ReplayFast.packedGroup 6 0x449c13780eb05ca15b40c14007828a0094058806906d221dc1db853300c20514003828b014d001e00381450a6600941b480b110ee01a402581b50a1614540b8844f09de00ac0a1837f030a08140758c4b060a29040a280250066001400d8683034618e440383d715be35d2003c1450162006c299802500660da443b80b500d200740c583ad000e03ac0c080a2800f012c0da8515076e006c211807b130a48641308006806714cc01a83690c02244c5718699073a16d4058833d003a21dc5b48219051600f40da81a70a2a09245868662804b05142998035000a00cc1db8025006e486432182b7051a0b941a780430162023c027849100ba244c10c86f680bb00d4002801b00ba423c84682072111017600d803500ce0174810874d216d017600d85010116407c52a901c809f00cc1db80250086486401a82b7003614cc0278129073a02d402e806503f206140c5825500cf391c0e48e4480cb01940338f71035a43ca033c501017e0ef47b5874b1edd0176002801b211e388c8468f4b00ee4222027c033076e009402180b10c86486401a8005051a0b9417d82ff069e1a2c15b8533003601842df869911421ecc35480b508da122c027818503f201748478e231e960a6483a405d803600cc1db8533006a01743ea806501aa02b405f90b680cb391c2808084809f29442f1863916021f8403c4043a43200d40028643051a0b9417d85330b8616940298c2d00c100de0a2802500660edc2998369006e16dc2da8043134e1694029819500c206ec30b806c808700dc4898145004a006c0028033076e00d4058808f02b22fac523828d049e057c119804f04e6026c05a8107008633d416181d113b6033449a4043800a006c6ba403784c205140128033076e14cc01a8005003600dc13a827104e6023c030839d016a068c0b981af000e44743e5884b031606140fc8043211e388c843908d1e964224845850101fe0d82021c69d0dea391a01bc261028a14cc00d804300a601bc34c80b5006e062c00340378a66014c01b4043800a010c8df8037000a46fc4d3820303dd010e299802500660edc02185c30b4a0184036881b051a291a030c0350379010e058803500ea029c5f58037051a03ac14388d102be013c2488639048e01e403287e0806f02c40c28beb01d50096012828b148d009601983b700c202c40128533006a01ac1a78625189609d4051813105920c04182830304c2050c311809d008613bc58680e5012608640c08067006e16dc52081bb089e0baa01bc01b016a00d4002817303d21f2c1eb86390d0600dc083814108da02e434e8481211a1d2c84440b9839e390a049c23108aa024a035c06101620094015853302be03ac0359219018602a634b8985025d01ae0c2803500c202c40358533049e0274586802b000a006c8df88d1048e08c405292510845029601a801b006e110c0a08b8b0c7101ae0128533224e25bc123892904622614095406180c200ae16a802a80c300d406e81d50b8616944d3853303de206c0bc806d00ea06d4025850b07fe18e4053855f0309017e0f7881b02f500ce00d8033008b02a46ca4033806a001400d80331f5e3f5c69f8df301f603147c740338066015c00d8005210600d487082c31c7614cc86f804521b6017c80c85c3134e169402981431eca43741b084ef09a612ac035806121b101ae527813280bf006c002808b2105011600d800521060da43008ae316d216d480c818b045100ce00d80051aea0294022801b006601c402f898f0169017e302802911fa038c2d185070a2200cc29980350b8625e40298c2507ce0f0c38f806a808b1814022802911fa13bc0b080e900bd02167238e450536390202fc533006a006c01dcda11b3e204c6cd403980be021201bc59509ad00d6959860306d208b40a285330162013401a80f309c900d6058860306d2219401a8205043202e201ac3690c06219414585b50a7a1a3c026803f01621b0c047861d0de6006c0c280d901720ebc113834f01de09041248247003a03f41778149025e03dc03c8509187a108c3f0842f0b4615e431c91ad0aea0c4c01a88df0072217c01d803701da23b201dc98912b2034448e4039807600e446688dd11ce23a446d815505420ba42e686b2806b0c4c3bb803512ca23844df8993137615943228310806b00d446a890d01a223ca07ec6970c3601e207bc6c3029204bc03c8509187a1f842408a6d138200d448740f3809a2da410c8ac301b211e40b18369198600fc3ac8755028a03a4058812f007a2da410c85090e22007437b8795048209243f0863881e3206c0a840eb840a08540af40d580363d6406a8f6481c7144410540c98e5a039c8c981a2818f006400a8f62809f1a5c0a4403d96d208640e6402b851a00f2002c02b018e0012025c5950b460322015c1130009009e00c8020801f14dc6b2400b89fa08ea002c027000a3594070800b011e090c6b1400b81c2009c6b181a90016341c007804b01e2034a005cd6306ca05140028d65035223646b8802b0016013c1ee823d0fae040c6b6404f800a359407084fb1ac60d940ae87d71ad900ae46c8d6306ca00ac0068145009e03c4071837b07220c6c0f680fd15b1039620081fa81c703c40028d6501c223646b884fb07f2358c1b286070fae04d2013cd6303520584070800f0032009c68440e1828a)) (q (ReplayFast.packedGroup 6 0xc6b3400980160024000881d0009002e00080050b9245f401c40098002000c7588001003600160008d4d0007029c003801700320a3400940018012015c004800b000200ec0038005000633e414189751b45000e0028003036e00a423a8d29050633aa002c0430131000e01883430b8609f400a8277045e0122000c0010076361c4ba8d0c80030024005800d000a001c0018fc1000202ac0088013051a432486581271dae2b0c863400d8016002400080030b86003413e8031068609dc11780c0801b003400080208027269c06d8271002500464d3804d00c6004a006c00700060edc0068a29006a4694110400d8b860032000c5c30002003630181b90075000600380050022005400183b714520374006800121963f047ae8e3103461ec407c4001800e269c05586eb002a12941db80cb1452007400091a51f863f245338fc6803b031c11a90d2800300140088001003a1f5437a81f9030a06440c4828d007606cc68683b10af500760ce803a801b037405589a70b86065492f928303760a344d8855e800700740068003007a003400e8003134e170c0f7817903aa206a001c9a7002a00040b782710406057c54a824f0422033c02a8002803b007401e80da803b269c138802b0027170c02f400d8022007c021800c80133584005801d1ae2008c00480128047008c01280071aca0a0c01b8e18804b001c82a40239ae200ec3078d0916160f5c017401d81c2002c00e8d65004600540388d088047004c005801d1aca11d479d80291a110076003801d01c202bc4ad8de5002214dc01089f0803b001c00e8c6118ba005405081a3034a1e3c40387e3004602341ee827f15fa08ac0ba84f109ea133421885c30b1e1f04012812314c20102012c0050b860054530829e8047001400381a32326201c88e801d076e1bcc7d2889f10520b0c01686f5099e292c1eb80e70c96072c2e1872d1276419a00ec0a10dfe068c0d283dd0f62464c410801d004609dc0124023800a13ec161859f0045007600a803b03fe3422005c007002e043c7f7800b003a359401f8ffb09f600cc00380171fde002c00e8d65007e3fec08783530cda00ea019c09500a237fa00ec0071a0e005c00e8fee8017001c00b8fef001600cc6b2400b800e005c7c48007021e005c02380d300760d940058ccb1ad9011e003810f09fa341c00b823b1ada00ec05987831bfe02bc7fd4033800e043c68380291aa1007608780291fe10016002803b0066007402b40339d5a0076027804b006601c4023836b003a3592025c04b0386011a027c04b0066025c0ff804f048637c2027c283008d00ce0038033009e005410f404f808e012c0d28d23105600ea025c0071af1011e0038d79008e35ca01cc3630c0a09a401c404981b600f406040478076001c019821f0032011c1218d0b00e235da023c01906c6342c1118d38805306bc8af8029082e25c41cb820d07ae1f0c3ee4035848600ea019c00702c2005c007402381ea1b6c0734013834a13a401d400988da11cc004400f8076003c0238013080e18140dc4013806a003e0708d650026003c0198d7109f6008c0258d6d0b7e348426a827b00921abc236866c8097004c0078d65006635c401188a301c1004e023801319dd008e0238022801f001c6b280331ae2011c07080a112b63134628800f08e227cc23785bf0d72412c30a86ff0806101402d40239e72008c7094049856e03246b84047808e00146af404783a207c414f914f056e1a741308058806b1b5c684403381c200d40b083b7006600ea01ac00700fe411a009c013006900260048d6c808716cc021828d014d011603480908087269c279827101e100f614682d500f900ee6b180ab1a1e001c0228d6302c2010c01e803b1b2a012400c89911b0a11d41158011008d01264d38d9f0b9600846ce86eb0da2069441080071b3e130c256889b1186088c69e4043800e010c022c0171ac5010e6b1803d000a00ec0b089a71aea36546cc84f7149e12fc92f80991b0a26440758cf50272018c6d0403d800e365a01dcd63000e00a400b807101be365c003801702c226446c28475044206841154037802200d604b8d0880670d9401f8725011e002c6b64025845e37ba011c0b31a110076003801721223d3483b806f0cea425408e9096803700a406f40078036001c0228007028a009400d8369004602c443b801d006e0a2c146837f1b2a16fc019860507ea1d8405b80490c6d0076058836910ee01a400e80330a6600d4002806101ae06d430283f5255e0a2c146850706fe00ec3b08639096216dc0fb857a807700d444e85752431008e01281450a6600d42e185a500a6008c3d78060800f05140128533006a0edc00385c30b4a014c0fa87af00560182003c3b7028a009401985330162001c01d802b007a0b240548043040a03ac14580ba8087007400d807300f60224198812a807b00ac00e80330a66006c90c8083013a02f41bf808702b208148a38423044a029201dc007028a0094058801d006e0a3401d80bd010e08142bd403b828a00940588007006e0a2c146837f05120edc299803500360da404780050b7e00cc00e800d056e093c17282ff0f661aa4367803d030a07e402184ab09a613bc01d8005003602048474043800a006c1338281211900f600e8a510bc60ae42bd4037816200d400286430146) (q (ReplayFast.packedGroup 1 0x5a001c1610003003400580050002000c0048d650032172401d8cef02b6027c0138d2104c235b4684813d03fe34da006c001008a0012005c0070002) (ReplayFast.packedGroup 0 0x3001e0002001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35490 : (runProg 6 (evenMask 217) (s35490,get4 s35490 0) p35490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h57 h68 h75 h89 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u11 (R u3 (R u1 Z90 1) 3) 11)
  have u7 := (R u11 (R u3 (R u1 Z99 1) 3) 11)
  have u19 := (R u11 (R u3 (R u1 Z102 1) 3) 11)
  have u35 := (R u11 (R u3 (R u1 Z103 1) 3) 11)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35490 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7504,(R u65 Z20 65)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z1977,Z6204,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6947,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z377 u7 7),Z3868,Z7651,(R Z377 u7 7)⟩,⟨Z1350,Z5531,Z1350,Z1350⟩,⟨Z2162,Z6472,Z2162,Z2162⟩,⟨(R u118 Z2882 118),(R (R Z7069 u7 7) u19 19),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z654,Z4831,Z7807,Z654⟩,⟨(R u96 Z1556 96),Z5758,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R (R Z6729 u4 4) u68 68),Z2315,Z2315⟩,⟨Z3119,(R Z7155 u7 7),Z3119,Z3119⟩⟩,⟨⟨Z967,Z5091,Z967,Z967⟩,⟨Z1756,(R (R Z6002 u4 4) u68 68),Z1756,Z1756⟩,⟨(R u48 Z2457 48),(R (R Z6827 u4 4) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3328,Z7279,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3704,(R Z7538 u35 35),(R u65 Z226 65)⟩,⟨Z1198,Z5309,Z1198,Z1198⟩,⟨Z2022,Z6328,Z2022,Z2022⟩,⟨(R u118 Z2772 118),(R Z6970 u19 19),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z459,Z4100,Z7671,Z459⟩,⟨(R u32 Z1432 32),Z5597,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2184,Z6564,Z2184,Z2184⟩,⟨Z2989,(R Z7088 u7 7),Z2989,Z2989⟩⟩,⟨⟨Z680,Z4911,Z680,Z680⟩,⟨(R u96 Z1600 96),Z5830,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,(R (R (R Z6751 u4 4) u19 19) u68 68),Z2340,Z2340⟩,⟨(R Z3152 u121 121),Z7192,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z1038 u68 68),Z5133,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1847,(R Z6052 u19 19),Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R (R (R Z6855 u4 4) u35 35) u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3412,(R (R Z7414 u19 19) u35 35),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3767,(R Z7577 u19 19),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5389,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6392,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2789,(R Z7005 u35 35),Z2789,Z2789⟩⟩,⟨⟨Z506,Z4676,Z7746,Z506⟩,⟨Z1482,Z5697,Z1482,Z1482⟩,⟨(R Z2238 u75 75),Z6622,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3032,(R Z7108 u7 7),Z3032,Z3032⟩⟩,⟨⟨(R u11 Z736 11),Z5002,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1642 32),Z5862,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R (R Z6786 u4 4) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3192 118),(R Z7221 u19 19),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z1089 u81 81),Z5164,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6102 u7 7),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6880 u4 4) u68 68),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3458,Z7446,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z298,Z3831,(R Z7609 u19 19),Z298⟩,⟨Z1307,Z5453,Z1307,Z1307⟩,⟨Z2110,(R Z6423 u19 19),Z2110,Z2110⟩,⟨(R Z2834 u115 115),Z7033,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z591 u4 4),Z4759,(R Z7775 u35 35),(R Z591 u4 4)⟩,⟨(R u89 Z1511 89),Z5733,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2279 112),Z6704,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,(R Z7136 u7 7),Z3080,Z3080⟩⟩,⟨⟨Z883,Z5062,Z883,Z883⟩,⟨(R u96 Z1658 96),(R (R Z5956 u4 4) u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6808 u4 4) u19 19) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3259,Z7255,Z3259,Z3259⟩⟩,⟨⟨(R u118 Z1128 118),Z5221,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),(R Z6141 u7 7),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2671,(R Z6900 u7 7),Z2671,Z2671⟩,⟨Z3564,Z7475,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7522 u35 35),(R u65 Z30 65)⟩,⟨Z1185,Z5267,Z1185,Z1185⟩,⟨Z2004,Z6222,Z2004,Z2004⟩,⟨(R u113 Z2718 113),Z6952,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,Z3872,(R Z7656 u35 35),Z383⟩,⟨Z1360,Z5548,Z1360,Z1360⟩,⟨Z2167,Z6484,Z2167,Z2167⟩,⟨Z2959,(R Z7074 u7 7),Z2959,Z2959⟩⟩,⟨⟨Z663,Z4868,Z7816,Z663⟩,⟨(R u96 Z1560 96),Z5780,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R (R (R (R Z6735 u4 4) u7 7) u19 19) u68 68),Z2327,Z2327⟩,⟨(R Z3126 u57 57),(R Z7160 u7 7),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5096,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1762,(R (R Z6014 u4 4) u68 68),Z1762,Z1762⟩,⟨(R u48 Z2465 48),(R (R Z6841 u4 4) u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3337,(R Z7398 u19 19),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3712,Z7543,(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5337,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6345,Z2027,Z2027⟩,⟨(R u118 Z2776 118),Z6980,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z478,Z4172,Z7687,Z478⟩,⟨(R u96 Z1446 96),Z5634,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2188,(R Z6580 u35 35),Z2188,Z2188⟩,⟨(R Z2994 u121 121),(R Z7093 u7 7),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z702,Z4922,Z702,Z702⟩,⟨(R u96 Z1604 96),Z5834,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,(R (R Z6756 u4 4) u68 68),Z2344,Z2344⟩,⟨(R Z3156 u121 121),Z7201,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1042,Z5140,Z1042,Z1042⟩,⟨Z1858,(R Z6066 u35 35),Z1858,Z1858⟩,⟨(R u112 Z2484 112),(R (R Z6860 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,(R Z7420 u19 19),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z284,Z3774,(R Z7591 u19 19),Z284⟩,⟨(R u96 Z1245 96),Z5411,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6402 u19 19),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2802,Z7009,Z2802,Z2802⟩⟩,⟨⟨Z510,Z4720,Z7752,Z510⟩,⟨(R u89 Z1498 89),Z5706,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2248 48),Z6632,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7112 u7 7),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z773 u75 75),Z5016,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1646 96),Z5867,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R (R Z6791 u4 4) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,Z7228,Z3211,Z3211⟩⟩,⟨⟨(R Z1094 u81 81),Z5183,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1907,(R Z6114 u7 7),Z1907,Z1907⟩,⟨(R u113 Z2558 113),(R Z6886 u7 7),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,Z7451,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z335,Z3848,(R Z7615 u19 19),Z335⟩,⟨Z1333,Z5473,Z1333,Z1333⟩,⟨(R Z2134 u121 121),(R Z6440 u19 19),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z2839 u115 115),(R (R Z7040 u7 7) u19 19),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z617 u68 68),Z4765,(R Z7781 u35 35),(R Z617 u68 68)⟩,⟨(R u32 Z1521 32),Z5741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6713 u4 4) u7 7) u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,(R (R Z7141 u7 7) u35 35),Z3099,Z3099⟩⟩,⟨⟨Z920,Z5066,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5964 u4 4) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),(R (R (R Z6812 u4 4) u19 19) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3264,(R Z7259 u35 35),Z3264,Z3264⟩⟩,⟨⟨Z1133,Z5237,Z1133,Z1133⟩,⟨Z1954,(R Z6154 u7 7),Z1954,Z1954⟩,⟨(R Z2675 u115 115),Z6910,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3615,Z7485,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3675,Z7527,(R u65 Z67 65)⟩,⟨Z1189,Z5275,Z1189,Z1189⟩,⟨Z2010,Z6296,Z2010,Z2010⟩,⟨(R u113 Z2725 113),Z6958,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3876,Z7660,(R Z404 u68 68)⟩,⟨(R u89 Z1401 89),Z5580,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2171,Z6492,Z2171,Z2171⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7079 u7 7),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z667,Z4888,Z667,Z667⟩,⟨(R u32 Z1575 32),Z5786,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R (R (R Z6740 u4 4) u7 7) u68 68),Z2332,Z2332⟩,⟨Z3134,(R Z7168 u7 7),Z3134,Z3134⟩⟩,⟨⟨Z1016,Z5104,Z1016,Z1016⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6022 u4 4) u68 68),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),(R (R Z6846 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3378,Z7403,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z244,Z3758,Z7549,Z244⟩,⟨(R u32 Z1216 32),Z5363,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z6356,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),Z6994,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z491,Z4344,(R Z7737 u35 35),Z491⟩,⟨(R u96 Z1456 96),Z5658,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,(R Z6600 u35 35),Z2218,Z2218⟩,⟨Z2999,(R (R (R Z7098 u7 7) u19 19) u35 35),Z2999,Z2999⟩⟩,⟨⟨Z707,Z4932,Z707,Z707⟩,⟨(R u96 Z1608 96),Z5846,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R (R Z6762 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3165,Z7207,Z3165,Z3165⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5145,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1868 u68 68),Z6076,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2507 113),(R (R Z6866 u4 4) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3445,Z7427,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z289,Z3820,(R Z7596 u19 19),Z289⟩,⟨(R u89 Z1283 89),Z5416,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2073 112),(R Z6411 u19 19),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2816,Z7015,Z2816,Z2816⟩⟩,⟨⟨(R u11 Z519 11),Z4736,Z7766,(R u11 Z519 11)⟩,⟨Z1502,Z5714,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z6652,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,(R Z7117 u7 7),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5050,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5871,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6797 u4 4) u35 35) u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,Z7234,Z3234,Z3234⟩⟩,⟨⟨Z1101,Z5189,Z1101,Z1101⟩,⟨Z1920,(R Z6122 u7 7),Z1920,Z1920⟩,⟨Z2647,(R Z6891 u7 7),Z2647,Z2647⟩,⟨Z3521,(R Z7457 u35 35),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z346,Z3855,(R Z7629 u19 19),Z346⟩,⟨(R u89 Z1338 89),Z5487,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2143,Z6454,Z2143,Z2143⟩,⟨(R Z2864 u54 54),(R Z7045 u7 7),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z628,Z4774,(R Z7794 u35 35),Z628⟩,⟨(R u32 Z1532 32),Z5745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,(R (R Z6719 u4 4) u68 68),Z2303,Z2303⟩,⟨Z3104,(R Z7145 u7 7),Z3104,Z3104⟩⟩,⟨⟨Z924,Z5070,Z924,Z924⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z5982 u4 4) u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R (R Z6817 u4 4) u19 19) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7264 u35 35),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u118 Z1139 118),Z5248,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1958 118),(R Z6162 u7 7),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2679 u115 115),Z6934,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3619,(R (R Z7492 u19 19) u35 35),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7531 u35 35),(R u65 Z71 65)⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨Z2018,(R Z6314 u35 35),Z2018,Z2018⟩,⟨(R u118 Z2768 118),(R Z6964 u19 19),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7666,(R u65 Z441 65)⟩,⟨(R u32 Z1425 32),Z5584,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,Z6544,Z2179,Z2179⟩,⟨Z2984,(R Z7083 u7 7),Z2984,Z2984⟩⟩,⟨⟨Z671,Z4903,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5810,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,(R (R (R Z6745 u4 4) u7 7) u68 68),Z2336,Z2336⟩,⟨Z3141,(R Z7172 u7 7),Z3141,Z3141⟩⟩,⟨⟨Z1024,Z5120,Z1024,Z1024⟩,⟨(R Z1839 u35 35),(R Z6030 u7 7),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2476 112),(R (R (R Z6850 u4 4) u35 35) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,Z7408,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z263,Z3762,Z7563,Z263⟩,⟨(R u96 Z1229 96),Z5371,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6372,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2784 118),Z7000,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z501,Z4536,Z7741,Z501⟩,⟨Z1475,Z5675,Z1475,Z1475⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7103 u7 7) u19 19),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z718,Z4981,Z718,Z718⟩,⟨(R u32 Z1632 32),Z5852,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R (R Z6781 u4 4) u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3182 u54 54),(R Z7217 u19 19),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1076,Z5158,Z1076,Z1076⟩,⟨(R Z1892 u33 33),Z6092,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z6871 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7432,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z294,Z3827,(R (R Z7602 u19 19) u35 35),Z294⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5430,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6418 u19 19),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2823,Z7021,Z2823,Z2823⟩⟩,⟨⟨(R u11 (R u3 Z529 3) 11),Z4751,(R Z7770 u35 35),(R u11 (R u3 Z529 3) 11)⟩,⟨Z1507,Z5724,Z1507,Z1507⟩,⟨(R u112 Z2269 112),Z6672,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,(R Z7131 u7 7),Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5058,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5930,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z6803 u4 4) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3251,(R Z7248 u35 35),Z3251,Z3251⟩⟩,⟨⟨Z1122,Z5203,Z1122,Z1122⟩,⟨Z1925,(R (R Z6134 u7 7) u35 35),Z1925,Z1925⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6895 u7 7),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3528,Z7461,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3861,Z7645,(R Z351 u67 67)⟩,⟨(R u89 Z1342 89),Z5505,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2153,Z6462,Z2153,Z2153⟩,⟨(R u118 Z2869 118),(R Z7050 u7 7),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z647,Z4803,Z7799,Z647⟩,⟨(R u96 Z1546 96),Z5749,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R (R Z6724 u4 4) u68 68),Z2311,Z2311⟩,⟨Z3109,(R Z7150 u7 7),Z3109,Z3109⟩⟩,⟨⟨(R Z931 u81 81),Z5077,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1750,(R (R (R Z5994 u4 4) u35 35) u68 68),Z1750,Z1750⟩,⟨(R u112 Z2435 112),(R (R Z6822 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7269,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z1968,Z6176,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z6940,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3637,(R Z7499 u19 19),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7505,(R u65 Z21 65)⟩,⟨Z1178,Z5264,Z1178,Z1178⟩,⟨Z1980,Z6208,Z1980,Z1980⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6949,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z3869,(R Z7652 u35 35),(R (R Z378 u4 4) u7 7)⟩,⟨Z1351,Z5537,Z1351,Z1351⟩,⟨Z2164,Z6478,Z2164,Z2164⟩,⟨Z2891,(R Z7070 u7 7),Z2891,Z2891⟩⟩,⟨⟨Z656,Z4837,Z7812,Z656⟩,⟨(R u96 Z1557 96),Z5760,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2317,(R (R Z6730 u4 4) u68 68),Z2317,Z2317⟩,⟨Z3120,(R Z7156 u7 7),Z3120,Z3120⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5092,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1759,(R (R Z6004 u4 4) u68 68),Z1759,Z1759⟩,⟨(R u48 Z2458 48),(R (R Z6828 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,Z7282,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3706,Z7539,(R u65 Z227 65)⟩,⟨Z1199,Z5312,Z1199,Z1199⟩,⟨Z2024,Z6336,Z2024,Z2024⟩,⟨(R u118 Z2773 118),(R Z6973 u35 35),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z471,Z4124,Z7672,Z471⟩,⟨(R u96 Z1440 96),Z5601,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2185,Z6568,Z2185,Z2185⟩,⟨Z2991,(R Z7089 u7 7),Z2991,Z2991⟩⟩,⟨⟨Z694,Z4912,Z694,Z694⟩,⟨(R u96 Z1601 96),Z5831,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,(R (R Z6752 u4 4) u68 68),Z2341,Z2341⟩,⟨(R Z3153 u121 121),(R Z7193 u35 35),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z1039 u68 68),Z5137,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1850,Z6054,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R (R Z6856 u4 4) u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,(R Z7415 u19 19),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z275,Z3769,(R (R Z7588 u19 19) u35 35),Z275⟩,⟨(R u96 Z1241 96),Z5399,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6396,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R Z7006 u35 35),Z2795,Z2795⟩⟩,⟨⟨Z507,Z4684,Z7747,Z507⟩,⟨Z1486,Z5700,Z1486,Z1486⟩,⟨(R Z2239 u75 75),Z6624,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3035,(R (R Z7109 u7 7) u35 35),Z3035,Z3035⟩⟩,⟨⟨(R u11 Z737 11),Z5007,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1643 96),Z5864,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R (R Z6787 u4 4) u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3193 118),(R Z7223 u19 19),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z1090 u81 81),Z5167,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,(R Z6104 u7 7),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6882 u4 4) u68 68),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3488,Z7447,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z299,Z3832,(R Z7610 u19 19),Z299⟩,⟨Z1327,Z5455,Z1327,Z1327⟩,⟨Z2113,(R Z6424 u19 19),Z2113,Z2113⟩,⟨(R Z2835 u115 115),Z7035,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4761,(R Z7778 u35 35),(R (R Z612 u68 68) u75 75)⟩,⟨Z1512,Z5735,Z1512,Z1512⟩,⟨(R u112 Z2280 112),Z6708,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,(R (R Z7137 u7 7) u35 35),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5063,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5958 u4 4) u7 7) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R (R (R (R Z6809 u4 4) u19 19) u35 35) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,Z7256,Z3260,Z3260⟩⟩,⟨⟨Z1129,Z5224,Z1129,Z1129⟩,⟨(R Z1950 u54 54),(R Z6142 u7 7),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,Z6902,Z2672,Z2672⟩,⟨Z3566,Z7478,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,Z7523,(R u65 Z32 65)⟩,⟨Z1186,Z5270,Z1186,Z1186⟩,⟨Z2006,Z6224,Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z6953,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z3873,(R Z7657 u35 35),Z389⟩,⟨(R u89 Z1388 89),Z5563,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2168,Z6486,Z2168,Z2168⟩,⟨Z2962,(R Z7075 u7 7),Z2962,Z2962⟩⟩,⟨⟨Z664,Z4869,Z7817,Z664⟩,⟨(R u96 Z1561 96),Z5782,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,(R (R (R Z6736 u4 4) u7 7) u68 68),Z2328,Z2328⟩,⟨(R Z3127 u57 57),(R Z7161 u7 7),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z989,Z5097,Z989,Z989⟩,⟨Z1763,(R (R Z6016 u4 4) u68 68),Z1763,Z1763⟩,⟨(R u48 Z2466 48),(R (R Z6842 u4 4) u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3339,Z7399,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3715,Z7544,(R u65 Z237 65)⟩,⟨(R u32 Z1209 32),Z5339,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,Z6347,Z2028,Z2028⟩,⟨(R u118 Z2777 118),Z6981,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4212,(R Z7733 u35 35),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5635,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R Z6588 u35 35),Z2189,Z2189⟩,⟨(R Z2995 u121 121),(R Z7094 u7 7),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z703,Z4926,Z703,Z703⟩,⟨(R u96 Z1605 96),Z5836,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,(R (R Z6757 u4 4) u68 68),Z2345,Z2345⟩,⟨(R Z3157 u121 121),(R Z7202 u19 19),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1044,Z5141,Z1044,Z1044⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u112 Z2485 112),(R (R Z6861 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R Z7422 u19 19),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z285,Z3793,(R Z7593 u19 19),Z285⟩,⟨(R u96 Z1247 96),Z5413,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6404 u19 19),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2807,Z7012,Z2807,Z2807⟩⟩,⟨⟨Z511,Z4732,Z7753,Z511⟩,⟨(R u89 Z1499 89),Z5707,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2249 48),Z6640,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7114 u7 7),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z774,Z5024,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5868,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R (R Z6792 u4 4) u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,(R Z7229 u35 35),Z3222,Z3222⟩⟩,⟨⟨Z1095,Z5184,Z1095,Z1095⟩,⟨Z1911,(R Z6116 u7 7),Z1911,Z1911⟩,⟨Z2628,(R Z6887 u7 7),Z2628,Z2628⟩,⟨Z3496,Z7452,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z336,Z3850,(R Z7617 u19 19),Z336⟩,⟨(R u89 Z1335 89),Z5474,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2135 u121 121),(R Z6444 u19 19),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z2840,(R Z7041 u7 7),Z2840,Z2840⟩⟩,⟨⟨Z618,Z4767,(R Z7791 u35 35),Z618⟩,⟨(R u32 Z1522 32),Z5742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R (R Z6714 u4 4) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3100,(R (R Z7142 u7 7) u35 35),Z3100,Z3100⟩⟩,⟨⟨Z921,Z5067,Z921,Z921⟩,⟨Z1712,(R (R Z5970 u4 4) u68 68),Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R (R (R Z6814 u4 4) u19 19) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7261 u35 35),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u118 Z1134 118),Z5240,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1955,(R Z6156 u7 7),Z1955,Z1955⟩,⟨(R Z2676 u115 115),Z6916,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3616,Z7487,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3677,Z7528,(R u65 Z68 65)⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨Z2014,(R Z6298 u19 19),Z2014,Z2014⟩,⟨(R u113 Z2726 113),(R Z6961 u19 19),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z405 u68 68),Z3877,Z7663,(R Z405 u68 68)⟩,⟨Z1404,Z5581,Z1404,Z1404⟩,⟨Z2172,(R Z6534 u35 35),Z2172,Z2172⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7080 u7 7),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z668,Z4893,Z668,Z668⟩,⟨(R u32 Z1576 32),Z5787,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R (R (R Z6741 u4 4) u7 7) u68 68),Z2333,Z2333⟩,⟨Z3135,(R Z7169 u7 7),Z3135,Z3135⟩⟩,⟨⟨Z1017,Z5106,Z1017,Z1017⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6024 u4 4) u68 68),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z6847 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3380,Z7404,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3759,Z7550,Z247⟩,⟨(R u32 Z1218 32),Z5368,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6362,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2781 118),Z6997,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z495,Z4396,(R Z7738 u35 35),Z495⟩,⟨(R u96 Z1457 96),Z5661,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z6602,Z2223,Z2223⟩,⟨Z3005,(R (R Z7099 u7 7) u19 19),Z3005,Z3005⟩⟩,⟨⟨Z714,Z4939,Z714,Z714⟩,⟨(R u32 Z1627 32),Z5847,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R (R Z6763 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3179 u54 54),Z7208,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5146,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1869 u68 68),Z6080,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2509 113),(R (R Z6867 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3446,Z7428,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z290,Z3821,(R (R Z7597 u19 19) u35 35),Z290⟩,⟨(R u89 Z1286 89),Z5417,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2074 112),(R Z6412 u19 19),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2817,Z7016,Z2817,Z2817⟩⟩,⟨⟨(R u11 (R u3 Z520 3) 11),Z4741,Z7767,(R u11 (R u3 Z520 3) 11)⟩,⟨(R u89 Z1503 89),Z5715,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2259 48),Z6660,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R (R Z7128 u7 7) u35 35),Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5053,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5872,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R (R Z6798 u4 4) u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3235,Z7235,Z3235,Z3235⟩⟩,⟨⟨(R Z1117 u54 54),Z5191,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1922,(R Z6124 u7 7),Z1922,Z1922⟩,⟨Z2648,(R (R Z6892 u7 7) u35 35),Z2648,Z2648⟩,⟨Z3522,(R Z7458 u35 35),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3856,(R Z7630 u19 19),(R Z347 u67 67)⟩,⟨(R u89 Z1339 89),Z5491,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2144,Z6456,Z2144,Z2144⟩,⟨Z2865,(R Z7046 u7 7),Z2865,Z2865⟩⟩,⟨⟨Z634,Z4775,(R Z7795 u35 35),Z634⟩,⟨(R u32 Z1533 32),Z5746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,(R (R Z6721 u4 4) u68 68),Z2308,Z2308⟩,⟨Z3105,(R Z7146 u7 7),Z3105,Z3105⟩⟩,⟨⟨Z926,Z5071,Z926,Z926⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z5984 u4 4) u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z6819 u4 4) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7265,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u118 Z1140 118),Z5251,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1959,(R Z6164 u7 7),Z1959,Z1959⟩,⟨Z2681,(R Z6937 u35 35),Z2681,Z2681⟩,⟨Z3620,(R Z7493 u19 19),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3699,(R Z7532 u35 35),(R Z87 u68 68)⟩,⟨Z1195,Z5304,Z1195,Z1195⟩,⟨Z2019,Z6320,Z2019,Z2019⟩,⟨(R u118 Z2769 118),(R Z6965 u19 19),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3881,Z7667,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1426 32),Z5585,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2180,Z6548,Z2180,Z2180⟩,⟨Z2985,(R Z7085 u7 7),Z2985,Z2985⟩⟩,⟨⟨Z676,Z4904,Z676,Z676⟩,⟨(R u32 Z1581 32),Z5813,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,(R (R (R Z6746 u4 4) u7 7) u68 68),Z2337,Z2337⟩,⟨Z3146,Z7188,Z3146,Z3146⟩⟩,⟨⟨Z1028,Z5122,Z1028,Z1028⟩,⟨(R Z1844 u4 4),Z6042,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2477 112),(R (R (R Z6852 u4 4) u35 35) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,Z7409,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z267,Z3763,(R Z7568 u19 19),Z267⟩,⟨(R u96 Z1232 96),Z5372,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6376,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2785 118),(R Z7001 u35 35),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z502,Z4568,Z7742,Z502⟩,⟨Z1476,Z5679,Z1476,Z1476⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7104 u7 7) u19 19),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z720,Z4984,Z720,Z720⟩,⟨(R u32 Z1633 32),Z5855,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R (R Z6783 u4 4) u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3184 u54 54),(R (R Z7218 u19 19) u35 35),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1077,Z5159,Z1077,Z1077⟩,⟨(R (R Z1893 u5 5) u33 33),Z6096,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z6872 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,Z7433,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z295,Z3828,(R (R Z7603 u19 19) u35 35),Z295⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5436,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6420 u19 19),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2827,Z7023,Z2827,Z2827⟩⟩,⟨⟨(R u11 (R u3 Z530 3) 11),Z4754,(R Z7772 u35 35),(R u11 (R u3 Z530 3) 11)⟩,⟨Z1508,Z5727,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z6692,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,(R Z7133 u7 7),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5059,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5946,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R (R Z6804 u4 4) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3252,Z7249,Z3252,Z3252⟩⟩,⟨⟨Z1124,Z5211,Z1124,Z1124⟩,⟨Z1929,(R (R Z6136 u7 7) u35 35),Z1929,Z1929⟩,⟨Z2666,(R Z6897 u7 7),Z2666,Z2666⟩,⟨Z3531,Z7464,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3862,Z7648,(R Z352 u67 67)⟩,⟨(R u89 Z1343 89),Z5506,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2156,Z6464,Z2156,Z2156⟩,⟨(R u118 Z2870 118),(R Z7051 u7 7),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z648,Z4806,Z7800,Z648⟩,⟨(R u96 Z1547 96),Z5750,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R (R Z6725 u4 4) u68 68),Z2312,Z2312⟩,⟨Z3113,(R Z7151 u7 7),Z3113,Z3113⟩⟩,⟨⟨(R Z932 u81 81),Z5078,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1751,(R (R (R Z5996 u4 4) u35 35) u68 68),Z1751,Z1751⟩,⟨(R u112 Z2436 112),(R (R Z6823 u4 4) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3318,Z7270,Z3318,Z3318⟩⟩,⟨⟨Z1152,Z5260,Z1152,Z1152⟩,⟨(R u118 Z1969 118),Z6186,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2698 49),Z6944,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3639,(R Z7500 u19 19),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7508,(R u65 Z23 65)⟩,⟨Z1180,Z5265,Z1180,Z1180⟩,⟨Z1991,Z6210,Z1991,Z1991⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6950 u35 35),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z379 u4 4),Z3870,(R Z7653 u35 35),(R Z379 u4 4)⟩,⟨Z1353,Z5541,Z1353,Z1353⟩,⟨Z2165,Z6480,Z2165,Z2165⟩,⟨Z2946,(R Z7072 u7 7),Z2946,Z2946⟩⟩,⟨⟨Z657,Z4854,Z7813,Z657⟩,⟨(R u96 Z1558 96),Z5770,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R (R (R Z6731 u4 4) u7 7) u68 68),Z2318,Z2318⟩,⟨Z3121,(R Z7157 u7 7),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5093,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1760,(R (R Z6006 u4 4) u68 68),Z1760,Z1760⟩,⟨(R u48 Z2461 48),(R (R (R Z6839 u4 4) u35 35) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3333,Z7287,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3708,Z7540,(R u65 Z231 65)⟩,⟨Z1200,Z5330,Z1200,Z1200⟩,⟨Z2025,Z6340,Z2025,Z2025⟩,⟨(R u118 Z2774 118),Z6974,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z472,Z4148,Z7682,Z472⟩,⟨(R u96 Z1444 96),Z5603,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2186,(R Z6572 u35 35),Z2186,Z2186⟩,⟨Z2992,(R Z7091 u7 7),Z2992,Z2992⟩⟩,⟨⟨Z695,Z4916,Z695,Z695⟩,⟨(R u96 Z1602 96),Z5832,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,(R (R Z6754 u4 4) u68 68),Z2342,Z2342⟩,⟨(R Z3154 u121 121),Z7194,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z1040 u68 68),Z5138,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1852,Z6056,Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R (R Z6857 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3418,(R Z7416 u19 19),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z281,Z3771,(R Z7589 u19 19),Z281⟩,⟨(R u96 Z1242 96),Z5400,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z6398,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,(R Z7007 u35 35),Z2796,Z2796⟩⟩,⟨⟨Z508,Z4688,Z7748,Z508⟩,⟨(R Z1489 u25 25),Z5701,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2240 u75 75),Z6626,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3044,(R Z7110 u7 7),Z3044,Z3044⟩⟩,⟨⟨Z765,Z5014,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5865,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R (R Z6789 u4 4) u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3202 118),(R Z7224 u19 19),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z1091 u81 81),Z5173,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1905,(R Z6110 u7 7),Z1905,Z1905⟩,⟨(R u113 Z2556 113),(R (R Z6883 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z7449,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z330,Z3842,(R Z7611 u19 19),Z330⟩,⟨(R Z1329 u25 25),Z5459,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2130 u121 121),(R Z6428 u19 19),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2836 u115 115),(R Z7038 u7 7),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z614 u75 75),Z4763,(R Z7779 u35 35),(R Z614 u75 75)⟩,⟨Z1516,Z5736,Z1516,Z1516⟩,⟨(R u112 Z2281 112),Z6710,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3093,(R (R Z7138 u7 7) u35 35),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5064,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5960 u4 4) u7 7) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),(R (R (R Z6810 u4 4) u19 19) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3261,(R Z7257 u35 35),Z3261,Z3261⟩⟩,⟨⟨(R u118 Z1130 118),Z5230,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1951,(R Z6143 u7 7),Z1951,Z1951⟩,⟨Z2673,(R Z6904 u19 19),Z2673,Z2673⟩,⟨Z3595,Z7483,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3670,Z7524,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨Z2007,Z6228,Z2007,Z2007⟩,⟨(R u113 Z2720 113),Z6955,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z3874,(R Z7658 u35 35),Z395⟩,⟨(R u89 Z1397 89),Z5569,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2169,Z6488,Z2169,Z2169⟩,⟨Z2965,(R Z7076 u7 7),Z2965,Z2965⟩⟩,⟨⟨Z665,Z4870,Z7829,Z665⟩,⟨(R u32 Z1573 32),Z5784,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,(R (R (R Z6738 u4 4) u7 7) u68 68),Z2329,Z2329⟩,⟨(R Z3130 u57 57),(R Z7162 u7 7),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1004,Z5100,Z1004,Z1004⟩,⟨Z1796,(R (R Z6018 u4 4) u68 68),Z1796,Z1796⟩,⟨(R u48 Z2468 48),(R (R Z6844 u4 4) u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3341,Z7401,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3733,Z7545,(R u65 Z238 65)⟩,⟨(R u32 Z1210 32),Z5345,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,Z6348,Z2029,Z2029⟩,⟨(R u118 Z2778 118),(R Z6992 u35 35),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4232,(R Z7734 u35 35),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5649,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u11 Z2205 11),(R Z6592 u35 35),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨(R Z2996 u121 121),(R (R Z7095 u7 7) u19 19),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R u96 Z1606 96),Z5837,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,(R (R Z6760 u4 4) u68 68),Z2346,Z2346⟩,⟨Z3158,Z7205,Z3158,Z3158⟩⟩,⟨⟨Z1046,Z5143,Z1046,Z1046⟩,⟨(R Z1866 u68 68),Z6072,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2487 112),(R (R Z6862 u4 4) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3437,Z7424,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z286,Z3794,(R Z7594 u19 19),Z286⟩,⟨Z1250,Z5414,Z1250,Z1250⟩,⟨(R u112 Z2070 112),(R Z6409 u19 19),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2809 u51 51),Z7013,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u11 (R u3 Z517 3) 11),Z4733,Z7755,(R u11 (R u3 Z517 3) 11)⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R u48 Z2253 48),Z6644,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7115 u7 7),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z775 u75 75),Z5028,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1648 96),Z5869,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6793 u4 4) u19 19) u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3228,Z7230,Z3228,Z3228⟩⟩,⟨⟨Z1096,Z5185,Z1096,Z1096⟩,⟨Z1918,(R (R Z6118 u7 7) u19 19),Z1918,Z1918⟩,⟨Z2645,(R (R Z6888 u7 7) u19 19),Z2645,Z2645⟩,⟨Z3514,(R Z7453 u35 35),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z341,Z3852,(R Z7621 u19 19),Z341⟩,⟨(R u89 Z1336 89),Z5480,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2136,(R Z6446 u19 19),Z2136,Z2136⟩,⟨Z2846,(R Z7043 u7 7),Z2846,Z2846⟩⟩,⟨⟨Z621,Z4769,(R Z7792 u35 35),Z621⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,(R (R Z6717 u4 4) u68 68),Z2292,Z2292⟩,⟨Z3101,(R (R Z7143 u7 7) u35 35),Z3101,Z3101⟩⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨Z1723,(R (R Z5974 u4 4) u68 68),Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R (R (R Z6815 u4 4) u19 19) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7262 u35 35),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u118 Z1137 118),Z5242,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1956 118),(R Z6158 u7 7),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2677 u115 115),Z6932,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3617,(R Z7489 u19 19),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3679,Z7529,(R u65 Z69 65)⟩,⟨Z1191,Z5293,Z1191,Z1191⟩,⟨Z2015,Z6302,Z2015,Z2015⟩,⟨(R u118 Z2763 118),(R (R Z6962 u19 19) u35 35),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7664,(R u65 Z437 65)⟩,⟨(R Z1411 u75 75),Z5582,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2176,Z6538,Z2176,Z2176⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7081 u7 7),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z669,Z4900,Z669,Z669⟩,⟨(R u32 Z1578 32),Z5788,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,(R (R (R Z6742 u4 4) u7 7) u68 68),Z2334,Z2334⟩,⟨Z3139,(R Z7170 u7 7),Z3139,Z3139⟩⟩,⟨⟨Z1019,Z5114,Z1019,Z1019⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6026 u4 4) u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),(R (R (R Z6848 u4 4) u35 35) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,Z7405,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3760,Z7551,Z261⟩,⟨(R u32 Z1219 32),Z5369,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z6364,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2782 118),Z6998,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z499,Z4512,(R Z7739 u35 35),Z499⟩,⟨(R u96 Z1458 96),Z5662,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6604,Z2226,Z2226⟩,⟨Z3006,(R (R Z7100 u7 7) u19 19),Z3006,Z3006⟩⟩,⟨⟨Z715,Z4955,Z715,Z715⟩,⟨(R u32 Z1628 32),Z5849,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R (R Z6779 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3180 u54 54),Z7212,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1070,Z5147,Z1070,Z1070⟩,⟨(R Z1870 u68 68),Z6088,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z6868 u4 4) u68 68),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3447,Z7430,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z291,Z3823,(R (R Z7598 u19 19) u35 35),Z291⟩,⟨(R u89 Z1292 89),Z5423,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2076 112),(R (R Z6414 u19 19) u35 35),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2821,Z7018,Z2821,Z2821⟩⟩,⟨⟨(R u11 (R u3 Z521 3) 11),Z4742,Z7768,(R u11 (R u3 Z521 3) 11)⟩,⟨(R u89 Z1504 89),Z5716,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2260 48),Z6664,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,(R Z7129 u7 7),Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5056,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),(R (R Z5875 u4 4) u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R (R Z6799 u4 4) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3248,Z7236,Z3248,Z3248⟩⟩,⟨⟨(R Z1119 u54 54),Z5192,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1923,(R Z6130 u7 7),Z1923,Z1923⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6893 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3524,(R Z7459 u35 35),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3859,(R Z7643 u35 35),(R Z348 u67 67)⟩,⟨(R u89 Z1340 89),Z5492,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2145,(R Z6458 u35 35),Z2145,Z2145⟩,⟨(R Z2866 u54 54),(R Z7047 u7 7),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4779,(R Z7796 u35 35),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5747,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2309,(R (R (R Z6722 u4 4) u35 35) u68 68),Z2309,Z2309⟩,⟨Z3107,(R Z7148 u7 7),Z3107,Z3107⟩⟩,⟨⟨Z927,Z5072,Z927,Z927⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z5990 u4 4) u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R (R Z6820 u4 4) u35 35) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7266,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u118 Z1141 118),Z5253,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1960 118),(R Z6166 u7 7),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2692 49),Z6938,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3632,(R Z7494 u19 19),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3701,(R Z7535 u35 35),(R u65 Z221 65)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨Z2020,Z6322,Z2020,Z2020⟩,⟨(R u118 Z2770 118),(R Z6968 u19 19),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7669,(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z5586,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨Z2987,(R (R Z7086 u7 7) u35 35),Z2987,Z2987⟩⟩,⟨⟨Z677,Z4906,Z677,Z677⟩,⟨(R u32 Z1582 32),Z5815,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,(R (R (R Z6747 u4 4) u7 7) u68 68),Z2338,Z2338⟩,⟨Z3147,(R Z7189 u19 19),Z3147,Z3147⟩⟩,⟨⟨(R Z1036 u68 68),Z5127,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1845,Z6044,Z1845,Z1845⟩,⟨(R u112 Z2478 112),(R (R (R Z6853 u4 4) u35 35) u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,Z7410,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3764,(R (R Z7569 u19 19) u35 35),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5375,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6380,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2786 118),(R Z7002 u35 35),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z504,Z4600,Z7744,Z504⟩,⟨Z1480,Z5686,Z1480,Z1480⟩,⟨Z2236,Z6616,Z2236,Z2236⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7105 u7 7) u19 19),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z721,Z4992,Z721,Z721⟩,⟨(R u32 Z1636 32),Z5856,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z6784 u4 4) u35 35) u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u118 Z3189 118),(R Z7219 u19 19),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1082,Z5160,Z1082,Z1082⟩,⟨(R (R Z1894 u5 5) u33 33),Z6098,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2552 113),(R (R Z6873 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z7444 u35 35),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z296,Z3829,(R Z7605 u19 19),Z296⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5440,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6421 u19 19),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2828,Z7031,Z2828,Z2828⟩⟩,⟨⟨(R u11 (R u3 Z532 3) 11),Z4757,(R Z7773 u35 35),(R u11 (R u3 Z532 3) 11)⟩,⟨(R u89 Z1509 89),Z5730,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2274 112),Z6696,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,(R Z7134 u7 7),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5060,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5951,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R (R Z6805 u4 4) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3253,Z7250,Z3253,Z3253⟩⟩,⟨⟨(R u118 Z1125 118),Z5213,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1931,(R Z6138 u7 7),Z1931,Z1931⟩,⟨Z2667,(R Z6898 u7 7),Z2667,Z2667⟩,⟨Z3533,Z7467,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z353,Z3864,Z7649,Z353⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨Z2158,Z6466,Z2158,Z2158⟩,⟨(R u118 Z2878 118),(R Z7052 u7 7),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z650,Z4812,Z7801,Z650⟩,⟨(R u96 Z1548 96),Z5751,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R (R Z6727 u4 4) u68 68),Z2313,Z2313⟩,⟨Z3114,(R Z7152 u7 7),Z3114,Z3114⟩⟩,⟨⟨(R Z933 u81 81),Z5083,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1753,(R (R Z5998 u4 4) u68 68),Z1753,Z1753⟩,⟨(R u112 Z2437 112),(R (R Z6825 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3322,Z7271,Z3322,Z3322⟩⟩,⟨⟨Z1163,Z5261,Z1163,Z1163⟩,⟨(R u118 Z1970 118),Z6188,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2699 49),Z6945,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3641,Z7502,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3665,Z7511,(R u65 Z28 65)⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨(R (R Z2002 u7 7) u35 35),Z6212,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6951,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z382,Z3871,(R Z7654 u35 35),Z382⟩,⟨Z1359,Z5547,Z1359,Z1359⟩,⟨Z2166,Z6482,Z2166,Z2166⟩,⟨Z2958,(R (R Z7073 u7 7) u35 35),Z2958,Z2958⟩⟩,⟨⟨Z660,Z4867,Z7814,Z660⟩,⟨(R u96 Z1559 96),Z5771,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R (R (R Z6734 u4 4) u7 7) u68 68),Z2326,Z2326⟩,⟨Z3125,(R Z7159 u7 7),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5095,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1761,(R (R Z6008 u4 4) u68 68),Z1761,Z1761⟩,⟨(R u48 Z2462 48),(R (R Z6840 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3335,Z7291,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3710,Z7542,(R u65 Z232 65)⟩,⟨Z1201,Z5336,Z1201,Z1201⟩,⟨Z2026,Z6344,Z2026,Z2026⟩,⟨(R u118 Z2775 118),Z6975,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z475,Z4168,Z7684,Z475⟩,⟨(R u96 Z1445 96),Z5624,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2187,(R Z6574 u35 35),Z2187,Z2187⟩,⟨(R Z2993 u121 121),(R Z7092 u7 7),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z697,Z4920,Z697,Z697⟩,⟨(R u96 Z1603 96),Z5833,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,(R (R (R Z6755 u4 4) u35 35) u68 68),Z2343,Z2343⟩,⟨Z3155,Z7200,Z3155,Z3155⟩⟩,⟨⟨(R Z1041 u68 68),Z5139,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1856,Z6062,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R (R Z6859 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3420,(R Z7419 u19 19),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z282,Z3773,(R Z7590 u19 19),Z282⟩,⟨(R u96 Z1244 96),Z5410,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,(R Z7008 u35 35),Z2797,Z2797⟩⟩,⟨⟨Z509,Z4692,Z7750,Z509⟩,⟨(R u89 Z1497 89),Z5704,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2241 u75 75),Z6628,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7111 u7 7),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z772 u75 75),Z5015,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1645 96),Z5866,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R Z6790 u4 4) u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R Z7225 u19 19),Z3207,Z3207⟩⟩,⟨⟨(R Z1093 u81 81),Z5178,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1906,(R Z6112 u7 7),Z1906,Z1906⟩,⟨(R u113 Z2557 113),(R Z6884 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7450,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z334,Z3847,(R Z7614 u19 19),Z334⟩,⟨(R Z1330 u25 25),Z5463,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2133 u121 121),(R Z6436 u19 19),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R Z2838 u115 115),(R Z7039 u7 7),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4764,(R Z7780 u35 35),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1520 32),Z5738,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6712,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3094,(R (R Z7139 u7 7) u35 35),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5065,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5962 u4 4) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),(R (R (R Z6811 u4 4) u19 19) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3262,(R Z7258 u35 35),Z3262,Z3262⟩⟩,⟨⟨(R u118 Z1131 118),Z5236,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1953 118),(R Z6148 u7 7),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2674,(R Z6908 u35 35),Z2674,Z2674⟩,⟨Z3613,Z7484,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3672,Z7525,(R u65 Z66 65)⟩,⟨Z1188,Z5272,Z1188,Z1188⟩,⟨Z2009,Z6230,Z2009,Z2009⟩,⟨(R u113 Z2724 113),Z6957,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z403,Z3875,(R Z7659 u35 35),Z403⟩,⟨(R u89 Z1399 89),Z5570,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2170,Z6490,Z2170,Z2170⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7078 u7 7),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z666,Z4875,Z666,Z666⟩,⟨(R u32 Z1574 32),Z5785,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,(R (R (R (R Z6739 u4 4) u7 7) u35 35) u68 68),Z2331,Z2331⟩,⟨(R Z3131 u57 57),(R Z7167 u7 7),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5101,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R Z1812 u115 115),(R (R Z6020 u4 4) u68 68),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),(R (R Z6845 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3375,(R Z7402 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3756,Z7548,(R u65 Z239 65)⟩,⟨(R u32 Z1215 32),Z5362,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6352 u19 19),Z2030,Z2030⟩,⟨(R u118 Z2779 118),Z6993,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4236,(R Z7735 u35 35),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5652,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,(R Z6598 u35 35),Z2217,Z2217⟩,⟨(R Z2997 u121 121),(R (R Z7097 u7 7) u19 19),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z706,Z4928,Z706,Z706⟩,⟨(R u96 Z1607 96),Z5844,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,(R (R Z6761 u4 4) u68 68),Z2347,Z2347⟩,⟨Z3164,(R Z7206 u35 35),Z3164,Z3164⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5144,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1867 u68 68),Z6074,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6865 u4 4) u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3439,(R Z7425 u35 35),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z287,Z3799,(R Z7595 u19 19),Z287⟩,⟨(R u89 Z1281 89),Z5415,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),(R Z6410 u19 19),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2813 u51 51),Z7014,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u11 Z518 11),Z4734,Z7764,(R u11 Z518 11)⟩,⟨Z1501,Z5713,Z1501,Z1501⟩,⟨(R u48 Z2254 48),Z6648,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,(R Z7116 u7 7),Z3052,Z3052⟩⟩,⟨⟨Z777,Z5032,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5870,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R (R Z6796 u4 4) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3229,Z7231,Z3229,Z3229⟩⟩,⟨⟨Z1100,Z5186,Z1100,Z1100⟩,⟨Z1919,(R (R Z6120 u7 7) u19 19),Z1919,Z1919⟩,⟨Z2646,(R Z6889 u7 7),Z2646,Z2646⟩,⟨Z3517,(R Z7454 u35 35),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z342,Z3854,(R Z7627 u19 19),Z342⟩,⟨(R u89 Z1337 89),Z5484,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2140,(R Z6448 u19 19),Z2140,Z2140⟩,⟨Z2847,(R (R Z7044 u7 7) u35 35),Z2847,Z2847⟩⟩,⟨⟨Z622,Z4773,(R Z7793 u35 35),Z622⟩,⟨(R u32 Z1531 32),Z5744,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R (R (R Z6718 u4 4) u19 19) u68 68),Z2295,Z2295⟩,⟨Z3103,(R (R Z7144 u7 7) u35 35),Z3103,Z3103⟩⟩,⟨⟨Z923,Z5069,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z5978 u4 4) u19 19) u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R (R Z6816 u4 4) u19 19) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7263 u35 35),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1138,Z5247,Z1138,Z1138⟩,⟨Z1957,(R Z6160 u7 7),Z1957,Z1957⟩,⟨(R Z2678 u115 115),(R Z6933 u19 19),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3618,(R Z7491 u19 19),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3680,Z7530,(R u65 Z70 65)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨Z2016,Z6304,Z2016,Z2016⟩,⟨(R u118 Z2764 118),(R Z6963 u19 19),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3879,Z7665,(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1419 32),Z5583,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2177,Z6540,Z2177,Z2177⟩,⟨Z2983,(R (R Z7082 u7 7) u19 19),Z2983,Z2983⟩⟩,⟨⟨Z670,Z4902,Z670,Z670⟩,⟨(R u32 Z1579 32),Z5801,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,(R (R (R Z6744 u4 4) u7 7) u68 68),Z2335,Z2335⟩,⟨Z3140,(R Z7171 u7 7),Z3140,Z3140⟩⟩,⟨⟨Z1022,Z5116,Z1022,Z1022⟩,⟨Z1818,(R (R Z6028 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R (R (R Z6849 u4 4) u35 35) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,Z7407,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z262,Z3761,Z7556,Z262⟩,⟨(R u32 Z1221 32),Z5370,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R Z6368 u35 35),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2783 118),Z6999,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z500,Z4528,(R Z7740 u35 35),Z500⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨Z2227,Z6606,Z2227,Z2227⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7101 u7 7) u19 19),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z716,Z4957,Z716,Z716⟩,⟨(R u32 Z1629 32),Z5851,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6780 u4 4) u19 19) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3181,Z7214,Z3181,Z3181⟩⟩,⟨⟨Z1071,Z5157,Z1071,Z1071⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6870 u4 4) u68 68),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3449,Z7431,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z293,Z3824,(R (R Z7599 u19 19) u35 35),Z293⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5427,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2083,(R (R Z6416 u19 19) u35 35),Z2083,Z2083⟩,⟨Z2822,Z7020,Z2822,Z2822⟩⟩,⟨⟨(R u11 Z522 11),Z4750,(R Z7769 u35 35),(R u11 Z522 11)⟩,⟨(R u89 Z1505 89),Z5720,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2261 48),Z6668,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,(R Z7130 u7 7),Z3066,Z3066⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5057,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5879,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R (R Z6802 u4 4) u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3250,Z7237,Z3250,Z3250⟩⟩,⟨⟨(R Z1121 u54 54),Z5197,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1924,(R Z6132 u7 7),Z1924,Z1924⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6894 u7 7),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3525,(R Z7460 u35 35),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3860,Z7644,(R Z349 u67 67)⟩,⟨(R u89 Z1341 89),Z5502,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2146,(R Z6460 u35 35),Z2146,Z2146⟩,⟨(R u118 Z2867 118),(R Z7049 u7 7),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4802,Z7797,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5748,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R (R Z6723 u4 4) u68 68),Z2310,Z2310⟩,⟨Z3108,(R Z7149 u7 7),Z3108,Z3108⟩⟩,⟨⟨(R Z930 u81 81),Z5075,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1749,(R (R Z5992 u4 4) u68 68),Z1749,Z1749⟩,⟨(R u112 Z2434 112),(R (R Z6821 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7268,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1142,Z5258,Z1142,Z1142⟩,⟨(R u118 Z1966 118),(R Z6168 u7 7),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2693 49),Z6939,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3635,(R Z7497 u19 19),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3703,(R Z7537 u35 35),(R u65 Z225 65)⟩,⟨Z1197,Z5306,Z1197,Z1197⟩,⟨Z2021,Z6324,Z2021,Z2021⟩,⟨(R u118 Z2771 118),(R Z6969 u19 19),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3886,Z7670,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1431 32),Z5591,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z6560,Z2183,Z2183⟩,⟨Z2988,(R Z7087 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z679,Z4910,Z679,Z679⟩,⟨(R u96 Z1599 96),Z5816,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,(R (R Z6749 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3151,Z7190,Z3151,Z3151⟩⟩,⟨⟨Z1037,Z5128,Z1037,Z1037⟩,⟨Z1846,(R Z6050 u19 19),Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R (R (R Z6854 u4 4) u35 35) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7413 u19 19),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3765,(R Z7571 u19 19),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5381,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6388,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2787,(R Z7003 u35 35),Z2787,Z2787⟩⟩,⟨⟨Z505,Z4652,Z7745,Z505⟩,⟨Z1481,Z5692,Z1481,Z1481⟩,⟨(R Z2237 u75 75),Z6620,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3031,(R (R Z7106 u7 7) u19 19),Z3031,Z3031⟩⟩,⟨⟨Z723,Z5001,Z723,Z723⟩,⟨(R u32 Z1638 32),Z5859,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),(R (R Z6785 u4 4) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3190,(R Z7220 u19 19),Z3190,Z3190⟩⟩,⟨⟨Z1083,Z5161,Z1083,Z1083⟩,⟨(R (R Z1896 u5 5) u33 33),Z6100,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6878 u4 4) u68 68),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3456,Z7445,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z297,Z3830,(R Z7608 u19 19),Z297⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5441,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6422 u19 19),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2833,Z7032,Z2833,Z2833⟩⟩,⟨⟨Z565,Z4758,(R Z7774 u35 35),Z565⟩,⟨(R u89 Z1510 89),Z5731,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2275 112),Z6700,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,(R Z7135 u7 7),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5061,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),(R (R Z5954 u4 4) u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6806 u4 4) u19 19) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,Z7253,Z3258,Z3258⟩⟩,⟨⟨Z1126,Z5217,Z1126,Z1126⟩,⟨Z1937,(R Z6140 u7 7),Z1937,Z1937⟩,⟨Z2669,(R Z6899 u7 7),Z2669,Z2669⟩,⟨Z3534,Z7470,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u7 7),Z3866,Z7650,(R (R Z374 u4 4) u7 7)⟩,⟨Z1348,Z5514,Z1348,Z1348⟩,⟨Z2159,Z6468,Z2159,Z2159⟩,⟨(R u118 Z2879 118),(R Z7068 u7 7),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z651,Z4825,Z7802,Z651⟩,⟨(R u96 Z1549 96),Z5752,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R (R Z6728 u4 4) u68 68),Z2314,Z2314⟩,⟨Z3115,(R Z7154 u7 7),Z3115,Z3115⟩⟩,⟨⟨(R Z934 u81 81),Z5087,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1755,(R (R Z6000 u4 4) u68 68),Z1755,Z1755⟩,⟨(R u48 Z2456 48),(R (R Z6826 u4 4) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3324,Z7274,Z3324,Z3324⟩⟩,⟨⟨Z1175,Z5262,Z1175,Z1175⟩,⟨Z1972,Z6196,Z1972,Z1972⟩,⟨(R u49 Z2700 49),(R Z6946 u19 19),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3654,(R Z7503 u35 35),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35490 ok35490)
