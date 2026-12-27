import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35096 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3506553) (lf 111060741341206) (lf 2113546)) (node (lf 1351112876781576204) (lf 7822203200455068467230) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 119310502125705) (lf 9150666037728258162766) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 1933473) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 9297915697060171284496) (lf 13288898630) (lf 113810124972175)) (node (lf 32439284441139) (lf 9297942731852075089960) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 1157516373094875148) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 801730902752641032) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210772) (lf 7379454317788934766616) (lf 1125993373519167530) (lf 84628054252200188107210772)) (node (lf 3825655861) (lf 8043618181331607306286) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 747686058896179222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 1062960572129689612) (lf 3482023) (lf 3482023))) (node (node (lf 87421577519247) (lf 6715398554930970476572) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 765703206922960934) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 1107963581578461198) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342585993) (lf 3408255) (lf 909817295017689114) (lf 11342585993)) (node (lf 8707709976289488486540) (lf 7379535385880762466334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13826097355) (lf 9298239994716249522262) (lf 13826097355) (lf 13826097355)) (node (lf 1974385) (lf 108862456578118) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 8043618164838932889616) (lf 1107996570014367818) (lf 79724190736521)) (node (lf 134702591025331) (lf 9371783751342576058408) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 1125988426924900364) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227422780) (lf 16375676936) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 32437673631771) (lf 9297978751853001097240) (lf 1108015262651564082) (lf 32437673631771)) (node (lf 16711622825) (lf 9298086850338686091310) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1157560354231730198) (lf 14564384921) (lf 14564384921)) (node (lf 3178773) (lf 7453160223793056235534) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 9371765730346996776988) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 8855401027962940342330) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 91270270533670) (lf 6375989279) (lf 6375989279)) (node (lf 3195211) (lf 11007066132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033385995) (lf 9297843639466133225488) (lf 7305712378589747757082) (lf 5033385995)) (node (lf 105015105904807) (lf 7600977379558972555294) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 1157503178686709768) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 141301337931858) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 8855391997673941401616) (lf 97867675353126) (lf 10537345173)) (node (lf 65424767508531) (lf 9298113868637915480104) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 17248141326) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975227999) (lf 9076464693983683182604) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119857371906203) (lf 8855392002071987912728) (lf 16376283218) (lf 119857371906203)) (node (lf 138001394393243) (lf 8043618184630142189620) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139091) (lf 1157536165243994138) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375389) (lf 129753379094542) (lf 3375389) (lf 3375389))) (node (node (lf 11745435815) (lf 9371846795140289593372) (lf 11745435815) (lf 11745435815)) (node (lf 1564857) (lf 9298086864632337252424) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 1157536166317735978) (lf 1056857) (lf 1056857)) (node (lf 3359063) (lf 135249863294996) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13758505101) (lf 6862900443329807499280) (lf 891803996690890790) (lf 13758505101)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 945844441561317384) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783927) (lf 5534653800828964536328) (lf 17114783927) (lf 17114783927))) (node (node (lf 1252047977422454807) (lf 9371648634557661675544) (lf 7305712387385840779306) (lf 1252047977422454807)) (node (lf 135802102669479) (lf 7379535393577343860780) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 141298251235348) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105597) (lf 91268860657676) (lf 2105597) (lf 2105597))) (node (node (lf 121508719730843) (lf 7822131141761518780444) (lf 1126035163148402806) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 8855364996966898057270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 1343521) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244331) (lf 97866064740366) (lf 3244331) (lf 3244331))) (node (node (lf 828759099802173576) (lf 9371927859933582409756) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 47834058006599) (lf 9298276015816687157320) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 141303083319346) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309935) (lf 129753379160086) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1220749) (lf 3277179) (lf 16375791638) (lf 1220749)) (node (lf 95119232770189) (lf 9371729702649489375262) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746303624) (lf 9372081009808703979598) (lf 118760746303624) (lf 118760746303624)) (node (lf 138554573168812) (lf 1999009) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 113261375783055) (lf 9371720687753653223440) (lf 1343598) (lf 113261375783055)) (node (lf 168229171806259) (lf 7896026211044618059816) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 10805673996) (lf 14027448525) (lf 14027448525)) (node (lf 1702429936633724986) (lf 90169081184264) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 101715094462613) (lf 7895981166252251250712) (lf 115460666966066) (lf 101715094462613)) (node (lf 3825639449) (lf 9371783754641110941742) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1157522970835828758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 81373390077966) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 7822203199355556839452) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091037) (lf 8855337977568157040698) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 11140382753) (lf 16980353229) (lf 16980353229)) (node (lf 3408193) (lf 6124994653782087483412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490266249) (lf 3539327) (lf 1125990077131866138) (lf 13490266249)) (node (lf 26941189349415) (lf 8043618172535514284062) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 9150666044325327929434) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663525040) (lf 1157560357452955718) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6493974569610265067656) (lf 7896107262643771342864) (lf 1126015366570393682) (lf 6493974569610265067656)) (node (lf 134702322573477) (lf 9150485872852442087464) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 1157507577135939598) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245757) (lf 9076707886164538376200) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673615371) (lf 7600959361861928157208) (lf 13288456262) (lf 32437673615371)) (node (lf 33539064422427) (lf 9371900848231422787630) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885001) (lf 141298251284506) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 738675010813771790) (lf 3293463) (lf 3293463))) (node (node (lf 1319057) (lf 7896044218846057807900) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 1157560355305472038) (lf 17114587355) (lf 17114587355)) (node (lf 3342667) (lf 7748380189865518874644) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42332338626571) (lf 6420169578360718196752) (lf 15838953498) (lf 42332338626571)) (node (lf 7010555477762724118670) (lf 9150512888952648220702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 90170759118856) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 17248911470) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295441557) (lf 9298239956233342550032) (lf 15839051814) (lf 14295441557)) (node (lf 30239992635415) (lf 9150548923247225389096) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716114) (lf 1157536164438687758) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578889951) (lf 738675010679554060) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1286173) (lf 9298122867041077215256) (lf 1999084) (lf 1286173)) (node (lf 105015911211163) (lf 7896044233139708969014) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139035) (lf 141297579835418) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490077) (lf 91268994875406) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 9298086840443081441308) (lf 1384489) (lf 1384489)) (node (lf 1548473) (lf 9298113886230101524552) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 141298653577258) (lf 1827025) (lf 1827025)) (node (lf 3318163) (lf 7748542319452104507412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13758603405) (lf 7895918111459421437968) (lf 1125991177314582566) (lf 13758603405)) (node (lf 11879702701) (lf 9372026940224896368670) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 1157560353292206088) (lf 122609439694991) (lf 122609439694991)) (node (lf 2039929) (lf 78074452492296) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 6862900447727854010392) (lf 115460130095146) (lf 118209782161559)) (node (lf 100617327796375) (lf 7896161321232462676012) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 10805739540) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 9371657643955939688476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 7896161326730020814902) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 108862658322502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325))) (node (node (lf 1342097980676988938) (lf 9372080982320913285148) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 179226167279687) (lf 9372062994310682837068) (lf 179226167279687) (lf 179226167279687)) (node (lf 16510402726) (lf 1157560356110778418) (lf 16510402726) (lf 16510402726)) (node (lf 3482023) (lf 1125990076863430678) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1122313) (lf 3391869) (lf 1098989369819742230) (lf 1122313)) (node (lf 130304007577765) (lf 7379517371482252951582) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486237360290627659) (lf 9298239993616737894484) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 16778535034) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 7895990169053459496976) (lf 909835987386449990) (lf 9346855575561)) (node (lf 12483723443) (lf 9297978760649094119464) (lf 12483723443) (lf 12483723443)) (node (lf 14027432137) (lf 909815644810723340) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217658) (lf 765686710825992200) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 119309428007063) (lf 7895990173451506008088) (lf 135251876560946) (lf 119309428007063)) (node (lf 12416639157) (lf 8855337970971087274030) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 909815645481811990) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 666610817558544398) (lf 3244301) (lf 3244301))) (node (node (lf 8191075032088930599054) (lf 9371729701549977747484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 891803996489564198) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 7453160227091591118868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 6420151563962208682000) (lf 1062940781859618842) (lf 1006739467)) (node (lf 61026049810471) (lf 9371783745845017919518) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 9298276037806919712880) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028021) (lf 1157540566511796298) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 9371846788543219826704) (lf 1126035157779693686) (lf 1220629)) (node (lf 134702859460757) (lf 7822347321140702724136) (lf 134702859460757) (lf 134702859460757)) (node (lf 14631469267) (lf 141298251186190) (lf 14631469267) (lf 14631469267)) (node (lf 139104664527037) (lf 6272532573176966791180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404224882845128286218) (lf 9298059816646293913624) (lf 115462277578826) (lf 10404224882845128286218)) (node (lf 67623924949019) (lf 9371909855430677545006) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 1157518573057687578) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 7453178238191565750286) (lf 3424537) (lf 3424537))) (node (node (lf 12148121765) (lf 9297996768450533867548) (lf 12148121765) (lf 12148121765)) (node (lf 17114325151) (lf 9150666026733141884986) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1157522972178006058) (lf 14967038111) (lf 14967038111)) (node (lf 3195219) (lf 7748398204264028389396) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42334217707533) (lf 7379400270195359711248) (lf 137449289236506) (lf 42334217707533)) (node (lf 855780697969049742) (lf 8043735266125826129950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556295) (lf 9127075848) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684415537855774774) (lf 137454792482938) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117110136348821) (lf 6420169582758764707864) (lf 137450094542886) (lf 117110136348821)) (node (lf 65424633159703) (lf 9150566937645734903848) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 88520216395790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061709118423230) (lf 7748326142271943819276) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 33537051025421) (lf 9372062965723380514840) (lf 16509747310) (lf 33537051025421)) (node (lf 138001260109995) (lf 9297996782744185028662) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356811) (lf 1157560354500165658) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522847) (lf 747675610851360782) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824421) (lf 9371900838335818137628) (lf 97318121824421) (lf 97318121824421)) (node (lf 1515697) (lf 9298122893429356281928) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 1157562554597195818) (lf 1810641) (lf 1810641)) (node (lf 3473761) (lf 9076743921558627172372) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1171471) (lf 6715371526736136437776) (lf 909820594223661098) (lf 1171471)) (node (lf 11879686313) (lf 6862972514117985091624) (lf 11879686313) (lf 11879686313)) (node (lf 936862535504150670) (lf 725160913262510092) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641107641) (lf 5534689829625983565832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870386419859607) (lf 7895918115857467949080) (lf 135251339690026) (lf 963870386419859607)) (node (lf 135802505322647) (lf 7600878309163263246382) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 141303083073556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 115458116829196) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 7895963154052764991516) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 115459728089170) (lf 6241869853) (lf 6241869853)) (node (lf 3277107) (lf 9530359822) (lf 3277107) (lf 3277107))) (node (node (lf 102266259734699) (lf 7822176178857304195102) (lf 102266259734699) (lf 102266259734699)) (node (lf 14430052551) (lf 8855401038958056620110) (lf 14430052551) (lf 14430052551)) (node (lf 991305) (lf 13288874054) (lf 991305) (lf 991305)) (node (lf 3252619) (lf 1098969578610147350) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 40134926082057) (lf 3506557) (lf 1126034057328541718) (lf 40134926082057)) (node (lf 130304812884109) (lf 8043600158137004769310) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486237360290619402) (lf 9150566962934502342742) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1648386740367253582) (lf 945864784204152902) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 44533509398537) (lf 7527091316375616405520) (lf 1126008769500627014) (lf 44533509398537)) (node (lf 33538661834773) (lf 7896044225443127574568) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 88520082178060) (lf 14027399313) (lf 14027399313)) (node (lf 2072701) (lf 111059801817096) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 7600878297068635340824) (lf 1098987172675502130) (lf 7969822190145161576584)) (node (lf 12416622761) (lf 7896134300734210031662) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 129753177833494) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 6272568603073497448462) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298086856935755857978) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 945847192018108454) (lf 6376054863) (lf 6376054863)) (node (lf 3227975) (lf 738675011216424980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1812062219) (lf 7600743184681767469072) (lf 7305676349792728727578) (lf 1812062219)) (node (lf 91276186993368266130636814) (lf 8043681222930297585694) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 88520619204628) (lf 130306155323533) (lf 130306155323533)) (node (lf 138555110105268) (lf 141303620386890) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 46732801187861) (lf 7896134284241535614992) (lf 765703203500408870) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 9150512894450206359592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995624981) (lf 1157518572252381198) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445872513899808129212) (lf 7748272099076415275020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120407194837147) (lf 8855364980474223640600) (lf 135253487173706) (lf 120407194837147)) (node (lf 103916399648923) (lf 9298239972726016966702) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694811) (lf 17248239642) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244315) (lf 747687707626749966) (lf 3244315) (lf 3244315))) (node (node (lf 161631296618535) (lf 7822320292945868685340) (lf 161631296618535) (lf 161631296618535)) (node (lf 1056825) (lf 9371864833728054919240) (lf 1056825) (lf 1056825)) (node (lf 778329) (lf 17248370730) (lf 778329) (lf 778329)) (node (lf 3342675) (lf 115458653700116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9887797121270329483274) (lf 9371648630159615164432) (lf 9224480007033692536858) (lf 9887797121270329483274)) (node (lf 3288719401) (lf 8855401012569777553438) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 891801246032773128) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712130775) (lf 141304022384750) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238650343447) (lf 7600761203478323494936) (lf 945847188595556390) (lf 30238650343447)) (node (lf 101717107957927) (lf 9372026945722454507560) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1125988427059118094) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056893) (lf 891802895568650252) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 6641539521041959993372) (lf 137455463252086) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 9298059833138968330294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 141298385584166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7453250295785603809294) (lf 3260711) (lf 3260711))) (node (node (lf 101716168335497) (lf 9371909845535072895004) (lf 101716168335497) (lf 101716168335497)) (node (lf 2105521) (lf 9371927884122838220872) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 1157533967831318578) (lf 2105561) (lf 2105561)) (node (lf 3211631) (lf 747687708163620886) (lf 3211631) (lf 3211631)))) (node (node (node (lf 43433863667727) (lf 7822176171160722800656) (lf 134151828439082) (lf 43433863667727)) (node (lf 16174686377) (lf 7895990182247599030312) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1157509776025010188) (lf 1712209) (lf 1712209)) (node (lf 1153058410180837560) (lf 5682272789415183171592) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13745439023113) (lf 9371657641756916432920) (lf 9224263843047671382058) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 9150404811357684154414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 725164212468531222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 135249326424076) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431771) (lf 7895981168451274506268) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 9150566945342316298294) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 17248977060) (lf 8389369885) (lf 8389369885)) (node (lf 3424565) (lf 891790798927478798) (lf 3424565) (lf 3424565))) (node (node (lf 12483674283) (lf 9150341752166807830558) (lf 12483674283) (lf 12483674283)) (node (lf 44535120453641) (lf 8855419053356566134862) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098281) (lf 17248632906) (lf 8121098281) (lf 8121098281)) (node (lf 3375481) (lf 1062942980614471702) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 1155209) (lf 3187075) (lf 115458787917846) (lf 1155209)) (node (lf 97318390292645) (lf 7895990176750040891422) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761216090310) (lf 9298239990318203011150) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507057627309) (lf 2105580) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198828687) (lf 6420241635954756255760) (lf 13557334090) (lf 113811198828687)) (node (lf 1378133375436881971) (lf 9371729708147047514152) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 765700456734605324) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 11006967816) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210760) (lf 7895963151853741735960) (lf 9224480015829785559082) (lf 84628054252200188107210760)) (node (lf 3825655849) (lf 8855274920576303972398) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 1157516373765963798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1108015260101427212) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031895) (lf 6862972507520915324956) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1157518573862993958) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 1125977980356378638) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490069641) (lf 3441023) (lf 945846092036718618) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 7527109338470707314718) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14631403723) (lf 9372026971011221946454) (lf 14631403723) (lf 14631403723)) (node (lf 13577380161132323012656) (lf 141300532625478) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 97316511015053) (lf 7527172381168909221904) (lf 1126010968523882570) (lf 97316511015053)) (node (lf 103915996995749) (lf 7600959370658021179432) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823237144659) (lf 1157562552583929868) (lf 185823237144659) (lf 185823237144659)) (node (lf 14020102025499227422780) (lf 135249057988616) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50029859676187) (lf 9371765728147973521432) (lf 111063962566726) (lf 50029859676187)) (node (lf 16711622809) (lf 9371873826633658515502) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 1125988427595989014) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 7748308128972945932302) (lf 3277077) (lf 3277077))) (node (node (lf 1319071) (lf 7379535384781250838556) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 9150548933142830039098) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 141298385141798) (lf 8523603999) (lf 8523603999)) (node (lf 3244363) (lf 909817294615035924) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 9371630615761105649680) (lf 108861986488346) (lf 5033517067)) (node (lf 96218744414351) (lf 7822347315643144585246) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1157506477221642248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69827109511255) (lf 1108000967859552338) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99516339658901) (lf 9371900831738748370960) (lf 108862791794726) (lf 99516339658901)) (node (lf 31339772698647) (lf 9371900844932887904296) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 891801246435426318) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186634616894) (lf 6272568601973985820684) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983952629915) (lf 9298113859841822457880) (lf 135254024044626) (lf 981886983952629915)) (node (lf 105015911276715) (lf 9371846808334429126708) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439131) (lf 945844442769276954) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 1107975677817045006) (lf 3391773) (lf 3391773))) (node (node (lf 12282306727) (lf 9371864809538799108124) (lf 12282306727) (lf 12282306727)) (node (lf 1564849) (lf 9371873840927309676616) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 945849391041364010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424599) (lf 137448886583316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112710479126669) (lf 7379409277394614468624) (lf 945847192219435046) (lf 112710479126669)) (node (lf 3288670225) (lf 9298140884738121613342) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 141296371875848) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310192311) (lf 6272523563778688778248) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033067543) (lf 6198817661073102192664) (lf 801734199542693930) (lf 1252047979033067543)) (node (lf 135802102669463) (lf 8043618180232095678508) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 747686058761961492) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 7453232280287582666764) (lf 2105593) (lf 2105593))) (node (node (lf 6936696433977169445004) (lf 7895918118056491204636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124085) (lf 9150512902146787754038) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675162) (lf 1343649) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260715) (lf 7305712371992677990414) (lf 3260715) (lf 3260715))) (node (node (lf 828759099802157192) (lf 9298239962830412316700) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1468220762757857351) (lf 9372062992111659581512) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023623) (lf 141299190448178) (lf 2023623) (lf 2023623)) (node (lf 3342703) (lf 90170020708374) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1351821) (lf 3309947) (lf 135249997512726) (lf 1351821)) (node (lf 130303739125925) (lf 6862999530218191224862) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211819656) (lf 8855401042256591503444) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131957301805228) (lf 2105588) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 927837191354318991) (lf 7379481334988652527632) (lf 1999012) (lf 927837191354318991)) (node (lf 102816619602099) (lf 8043600163634562908200) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 9396297740) (lf 14027448521) (lf 14027448521)) (node (lf 139105067032763) (lf 91268592222216) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119307280507029) (lf 6715398552731947221016) (lf 15839150130) (lf 119307280507029)) (node (lf 8120639541) (lf 7600959373956556062766) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 10805755926) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 7305577264003856629774) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 7895990175650529263644) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 11141390374) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 6272568606372032331796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 5756068777307456864272) (lf 6272640667264605274138) (lf 110511187435657)) (node (lf 61026184060971) (lf 8855274911780210950174) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132458688525) (lf 9298239996915272777818) (lf 51132458688525) (lf 51132458688525)) (node (lf 140753663295664) (lf 1126008769299300422) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7674638256168252850316) (lf 8855337954478412857360) (lf 15839035502) (lf 7674638256168252850316)) (node (lf 134702322573461) (lf 9298059825442386935848) (lf 134702322573461) (lf 134702322573461)) (node (lf 119861130461395) (lf 725164211931660302) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180253) (lf 1108015259832991752) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 50029859659787) (lf 7822320290746845429784) (lf 16376184902) (lf 50029859659787)) (node (lf 67624059232283) (lf 8855401021365870575662) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 747686059164614682) (lf 14564270233) (lf 14564270233)) (node (lf 3326231) (lf 6272586617472006963214) (lf 3326231) (lf 3326231))) (node (node (lf 99517413531813) (lf 8043618171436002656284) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 9150566947541339553850) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 1125991177113255974) (lf 14967070879) (lf 14967070879)) (node (lf 3391821) (lf 9224119715764967358484) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42333143932939) (lf 6641530507245635469328) (lf 10335666202) (lf 42333143932939)) (node (lf 855780697969082534) (lf 9298086841542593069086) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028331806791) (lf 747686057956655112) (lf 61028331806791) (lf 61028331806791)) (node (lf 1684415537923154006) (lf 17248977132) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117110136316053) (lf 9372026932528314974224) (lf 11140972582) (lf 117110136316053)) (node (lf 65424633258023) (lf 9298122875837170237480) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679573217428) (lf 945844441963970574) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204578889919) (lf 6125012663782550487052) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 15944730714125) (lf 9371909843336049639448) (lf 16510713974) (lf 15944730714125)) (node (lf 138001528610987) (lf 8043618185729653817398) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245066955) (lf 134151224377370) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359007) (lf 7305658328797149446158) (lf 3359007) (lf 3359007))) (node (node (lf 26940786663433) (lf 7896161312436369653788) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548465) (lf 8043744296414825070664) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 141303620124714) (lf 2105567) (lf 2105567)) (node (lf 3375457) (lf 1098989369685524500) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13758734477) (lf 8043492064049366286352) (lf 801734203166572586) (lf 13758734477)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 1125988426656464904) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872528070710259286072) (lf 7748272096877392019464) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782210711) (lf 7379409281792660979736) (lf 15839084586) (lf 118209782210711)) (node (lf 135801968418983) (lf 9298122878036193493036) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 891801246838079508) (lf 135804250415315) (lf 135804250415315)) (node (lf 3219847) (lf 97865930522636) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 7379454319987958022172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074925) (lf 9298113876334496874550) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 141300533067846) (lf 6241869909) (lf 6241869909)) (node (lf 3457327) (lf 111060204470286) (lf 3457327) (lf 3457327))) (node (node (lf 1342104577746755594) (lf 6715371534432717832222) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 179226167328839) (lf 7896161339924160348238) (lf 179226167328839) (lf 179226167328839)) (node (lf 991345) (lf 1125997774183022642) (lf 991345) (lf 991345)) (node (lf 3506545) (lf 6272640665065582018582) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 22541666230281) (lf 3416479) (lf 945838392502534166) (lf 22541666230281)) (node (lf 130304007577741) (lf 7600878300367170224158) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175256455500821782538) (lf 9372026969911710318676) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826572574767) (lf 17249026170) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 8855220860888101011472) (lf 108862657904710) (lf 44531361898505)) (node (lf 12483739827) (lf 9371765736944066543656) (lf 12483739827) (lf 12483739827)) (node (lf 16174948557) (lf 945844441829752844) (lf 16174948557) (lf 16174948557)) (node (lf 1144052860663316666) (lf 9076563770976462258184) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6789122479188201341064) (lf 8855220865286147522584) (lf 137450899849266) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 9150485876150976970798) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1157536164975558678) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 9076464695083194810382) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843104918) (lf 6862999529118679597084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309039) (lf 8043708259921224646714) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 1157533967026012198) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 7748308132271480815636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 6715299469142098378768) (lf 1098969578878582810) (lf 1812045835)) (node (lf 61027123585067) (lf 7600959365160463040542) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629963) (lf 9372063014101892137072) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905641074869) (lf 141303083515978) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 7600977371862391160848) (lf 93469628776486) (lf 29139004497941)) (node (lf 134702322458773) (lf 7896134297435675148328) (lf 134702322458773) (lf 134702322458773)) (node (lf 14631485651) (lf 747686058359308302) (lf 14631485651) (lf 14631485651)) (node (lf 139104127525053) (lf 78074720927756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404368998033204142090) (lf 9371846792941266337816) (lf 15839346762) (lf 10404368998033204142090)) (node (lf 67623924883483) (lf 9298140893534214635566) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978075) (lf 801729254693158938) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490073) (lf 7748326143371455447054) (lf 3490073) (lf 3490073))) (node (node (lf 98967590600869) (lf 9371783744745506291740) (lf 98967590600869) (lf 98967590600869)) (node (lf 516153) (lf 9298239979323086733370) (lf 516153) (lf 516153)) (node (lf 17114587343) (lf 11408850977) (lf 17114587343) (lf 17114587343)) (node (lf 3227987) (lf 97866467393556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42334217805837) (lf 7600761199080276983824) (lf 9224263834251578359834) (lf 42334217805837)) (node (lf 855780147877691534) (lf 8855392005370522796062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 43435743043599) (lf 10805641224) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114800375) (lf 141304023318650) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295670933) (lf 6715317487938654404632) (lf 7453376409769309945894) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 9371927866530652176424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716052) (lf 141296774529038) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1153061708849987774) (lf 9076491715581447454732) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 51129237069837) (lf 9372080980121890029592) (lf 16778215534) (lf 51129237069837)) (node (lf 138001260109979) (lf 7896107283534492270646) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245001371) (lf 1125988427864424474) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 1098969578073276430) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335525) (lf 8043744272225569259548) (lf 101716168335525) (lf 101716168335525)) (node (lf 1515681) (lf 9371909869724328706120) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 11946696754) (lf 2105565) (lf 2105565)) (node (lf 3490145) (lf 6272586621870053474326) (lf 3490145) (lf 3490145)))) (node (node (node (lf 25840603766799) (lf 6862945479326081286160) (lf 945849391242690602) (lf 25840603766799)) (node (lf 11879686289) (lf 7379481348182792060968) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 1157506477490077708) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153058410315284664) (lf 738671711876186120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117659959230615) (lf 8043492068447412797464) (lf 137450362978346) (lf 117659959230615)) (node (lf 135801968320663) (lf 7822239238048180518958) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 141297177182228) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 15838838796) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915351) (lf 9297915703657241051164) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107757) (lf 9150548930943806783542) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 17248911524) (lf 6241820749) (lf 6241820749)) (node (lf 3309875) (lf 16375726094) (lf 3309875) (lf 3309875))) (node (node (lf 102266259734699) (lf 7895963155152276619294) (lf 102266259734699) (lf 102266259734699)) (node (lf 14430101703) (lf 9150548944137946316878) (lf 14430101703) (lf 14430101703)) (node (lf 991273) (lf 13288611910) (lf 991273) (lf 991273)) (node (lf 3277175) (lf 9224119716864478986262) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1188989886728896521) (lf 3539325) (lf 765702106941571098) (lf 1188989886728896521)) (node (lf 6936768500368374268044) (lf 9150404802561591132190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 9298140915524447191126) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740367253550) (lf 1157540566243360838) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 82209907429036952849072140) (lf 7822239221555506102288) (lf 945866983428735050) (lf 82209907429036952849072140)) (node (lf 11363464596172608782356) (lf 8043618178033072422952) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948497) (lf 141296640311308) (lf 16174948497) (lf 16174948497)) (node (lf 68727731888189) (lf 115457848393736) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7969822190145161560200) (lf 7822239225953552613400) (lf 9224263847445717893170) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 8043708253324154880046) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 141303083089942) (lf 14564384981) (lf 14564384981)) (node (lf 3440913) (lf 6567716508253387145230) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 7896026204447548293148) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 9371873833230728282170) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1157540564095877158) (lf 8523604055) (lf 8523604055)) (node (lf 3260743) (lf 84672327663636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885804043) (lf 7822104113566684741648) (lf 9076563780872066908186) (lf 2885804043)) (node (lf 97318524510375) (lf 8855337962174994251806) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 17247879201) (lf 130306960629901) (lf 130306960629901)) (node (lf 136355885252788) (lf 1157560357721391178) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1243022086335823893) (lf 8855364976076177129488) (lf 1098971778707177510) (lf 1243022086335823893)) (node (lf 9002857885867424645268) (lf 9298086847040151207976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544200349672429731860) (lf 801729253887852558) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9445872510601273245884) (lf 639588120282644492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120409073885339) (lf 9298086838244058185752) (lf 137452510462026) (lf 120409073885339)) (node (lf 138001394393267) (lf 9372026949020989390894) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072629275) (lf 891801247240732698) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277083) (lf 11007016974) (lf 3277083) (lf 3277083))) (node (node (lf 161631833489447) (lf 7896107269240841109532) (lf 161631833489447) (lf 161631833489447)) (node (lf 1056817) (lf 7822347338732888768584) (lf 1056817) (lf 1056817)) (node (lf 778321) (lf 891806195512819754) (lf 778321) (lf 778321)) (node (lf 3391829) (lf 15838904340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121271134789642) (lf 6198817656675055681552) (lf 765703207124287526) (lf 9887797121271134789642)) (node (lf 3288719377) (lf 9298122870339612098590) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465358) (lf 1157533965012746248) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 141303754948726) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836387863) (lf 7822122132363240767512) (lf 134151559561254) (lf 47830836387863)) (node (lf 101717107957911) (lf 9372062974519473537064) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 1157562552718147598) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056889) (lf 945846091097194508) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186389) (lf 6715326497336932417564) (lf 1098989373040967750) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 9371846809433940754486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 141298654019626) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309863) (lf 765690009360875534) (lf 3309863) (lf 3309863))) (node (node (lf 828759099802173604) (lf 8855419025868775440412) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 2105505) (lf 9150666034429723279432) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 909824992068845618) (lf 1777825) (lf 1777825)) (node (lf 3244399) (lf 765702106673135638) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9961448981879765196810) (lf 7895963147455695224848) (lf 1107978977828323370) (lf 9961448981879765196810)) (node (lf 16174686353) (lf 8043564134837543878696) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 90170759151628) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 6272568599774962565128) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 6420223625954293252120) (lf 9076707904856236048426) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 9297978763947629002798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1157509776696098838) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 137448349712396) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798358) (lf 8043555121041219354652) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107357) (lf 9298140897932261146678) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 141303754293366) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 1062960572263907342) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 9150566958536455831630) (lf 48933166964745) (lf 48933166964745)) (node (lf 7583899689) (lf 14093533217) (lf 7583899689) (lf 7583899689)) (node (lf 3408249) (lf 765694407407386646) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 1220745) (lf 3219847) (lf 15838920726) (lf 1220745)) (node (lf 130304007577771) (lf 8855220868584682405918) (lf 130304007577771) (lf 130304007577771)) (node (lf 972891882211819656) (lf 9372026966613175435342) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127393965) (lf 1319022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115996815) (lf 7600833256674315042832) (lf 14094205010) (lf 95668115996815)) (node (lf 168228903354419) (lf 7379517376979811090472) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 801729253753634828) (lf 5436416017) (lf 5436416017)) (node (lf 1702429936701104186) (lf 909817293809729544) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 84628054252200188107194376) (lf 9297915701458217795608) (lf 108863597101106) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 9150422825756193669166) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1157518572789252118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 738671712278839310) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 7527055294175667142684) (lf 122606218076311) (lf 122606218076311)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 801732003941990438) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9224480000436622770190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342651529) (lf 3473791) (lf 90170289143834) (lf 11342651529)) (node (lf 8707709976289488437388) (lf 7822257243650597011486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631420107) (lf 9372062999808240975958) (lf 14631420107) (lf 14631420107)) (node (lf 132507057660081) (lf 141303620354118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114908697059469) (lf 7600959357463881646096) (lf 129756466282578) (lf 114908697059469)) (node (lf 134702859460787) (lf 7896107275837910876200) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823505580115) (lf 725160913396727822) (lf 185823505580115) (lf 185823505580115)) (node (lf 1711438235534327868) (lf 137448081276936) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 50029725442059) (lf 7379535382582227583000) (lf 115462009143366) (lf 50029725442059)) (node (lf 9150418326558640242840) (lf 7896161322331974303790) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885013) (lf 1157562553255018518) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 675618016813301774) (lf 3211543) (lf 3211543))) (node (node (lf 1319069) (lf 7527109337371195686940) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 9298122885732774887482) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 141303620091942) (lf 14967070935) (lf 14967070935)) (node (lf 3260747) (lf 945846091634065428) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155085) (lf 5829873768000938803216) (lf 111061009776666) (lf 1155085)) (node (lf 105015105904783) (lf 7896134291938117009438) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472097464460) (lf 725162012505718792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69827109511223) (lf 1157560358258262098) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117108525703317) (lf 8043744265628499492880) (lf 111061815083046) (lf 117108525703317)) (node (lf 34638307680295) (lf 8043744278822639026216) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 1157533965415399438) (lf 134704738771093) (lf 134704738771093)) (node (lf 115457138711704186097745982) (lf 82472767504396) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119859250954395) (lf 9371900836136794882072) (lf 137453047332946) (lf 119859250954395)) (node (lf 105015911276699) (lf 9371909858729212428340) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003542139083) (lf 1157540563290570778) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440925) (lf 1125990076326559758) (lf 3440925) (lf 3440925))) (node (node (lf 12282355879) (lf 7896134290838605381660) (lf 12282355879) (lf 12282355879)) (node (lf 1564833) (lf 7896161336625625464904) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 1157540564364312618) (lf 1827037) (lf 1827037)) (node (lf 3539287) (lf 7748524305053594992660) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112711552868493) (lf 7526983229984559317008) (lf 91270471860262) (lf 112711552868493)) (node (lf 7583703081) (lf 9371927861033094037534) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 141303619846152) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577650871) (lf 76974940848136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252047979033116695) (lf 6420178589958019465240) (lf 108863060230186) (lf 1252047979033116695)) (node (lf 105015642841255) (lf 8855337969871575646252) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1157516373631746068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 93467883945996) (lf 2105585) (lf 2105585))) (node (node (lf 8117288054694580748428) (lf 8043492070646436053020) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124077) (lf 9298086854736732602422) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1343617) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 7453286324582622838798) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 9372026939125384740892) (lf 1400875) (lf 1400875)) (node (lf 1468220762757857351) (lf 9372081006510169096264) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023591) (lf 141303620190258) (lf 2023591) (lf 2023591)) (node (lf 3375473) (lf 134151425671190) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1351829) (lf 3342715) (lf 137449020801046) (lf 1351829)) (node (lf 130304812884139) (lf 8043591150937750011934) (lf 130304812884139) (lf 130304812884139)) (node (lf 118761216090248) (lf 9298122900026426048596) (lf 118761216090248) (lf 118761216090248)) (node (lf 138554371571884) (lf 16510099574) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 113261375897743) (lf 7527055287578597376016) (lf 16510124150) (lf 113261375897743)) (node (lf 102266796671155) (lf 8855256902879259574312) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 17248124940) (lf 16174948559) (lf 16174948559)) (node (lf 140204578660539) (lf 9224119709167897591816) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094462601) (lf 7600842268271616311320) (lf 11946278962) (lf 101715094462601)) (node (lf 3825541145) (lf 7822320302841473335342) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 891801246972297238) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 7453151216593801478158) (lf 3326217) (lf 3326217))) (node (node (lf 122606218043535) (lf 8855220867485170778140) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341815) (lf 9371846811632964010042) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 11141128230) (lf 16980353181) (lf 16980353181)) (node (lf 3473729) (lf 82473304375316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 5829855753602429288464) (lf 91269800181786) (lf 110512261177481)) (node (lf 34637770743847) (lf 9150422816960100646942) (lf 34637770743847) (lf 34637770743847)) (node (lf 1495245659191222346) (lf 9372026973210245202010) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1153054011597390000) (lf 1157562556476244038) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252850312) (lf 9150485859658302554128) (lf 135250937036910) (lf 7674638256168252850312)) (node (lf 134702591025317) (lf 9371846801737359360040) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 1157509776159227918) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180221) (lf 5682236762817187397644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738740763) (lf 7896107267041817853976) (lf 135253218738246) (lf 50031738740763)) (node (lf 32439015923739) (lf 9150548926545760272430) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 1157516374034399258) (lf 16711884953) (lf 16711884953)) (node (lf 3375385) (lf 84671925010446) (lf 3375385) (lf 3375385))) (node (node (lf 11611218085) (lf 8855274910680699322396) (lf 11611218085) (lf 11611218085)) (node (lf 12819226783) (lf 9298140900131284402234) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 1157562554328760358) (lf 14967038159) (lf 14967038159)) (node (lf 3457359) (lf 93468420816916) (lf 3457359) (lf 3457359)))) (node (node (node (lf 24740957921293) (lf 6715317483540607893520) (lf 16375824410) (lf 24740957921293)) (node (lf 792729753094504590) (lf 9371873817837565493278) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 44535523106831) (lf 765700456466169864) (lf 44535523106831) (lf 44535523106831)) (node (lf 1684415537923153974) (lf 135255769227382) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12147990677) (lf 5829873772398985314328) (lf 16375922726) (lf 12147990677)) (node (lf 65424633258007) (lf 9371909852132142661672) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406036) (lf 1157540562485264398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153061709118619870) (lf 6272586616372495335436) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 33537051025429) (lf 9298239960631389061144) (lf 16779149434) (lf 33537051025429)) (node (lf 138001528610971) (lf 8855274924974350483510) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356819) (lf 141303619993626) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440927) (lf 7453232281387094294542) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174537) (lf 8043735265026314502172) (lf 31338833174537) (lf 31338833174537)) (node (lf 1548449) (lf 8855401035659521736776) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 1157560355573907498) (lf 1826977) (lf 1826977)) (node (lf 3408225) (lf 9076707892761608142868) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552966797) (lf 9297870661063897497616) (lf 11409850410) (lf 112711552966797)) (node (lf 11879702673) (lf 7379472340983537303592) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728646) (lf 1157562552315494408) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905775554777) (lf 1062927586511929352) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100066162573463) (lf 7600770210677578252312) (lf 11409408042) (lf 100066162573463)) (node (lf 135801968418967) (lf 9372026947921477763116) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 909815645347594260) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 108861046964236) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 7600815248872875294748) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 9371900852629469298742) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 111061681578058) (lf 6241869901) (lf 6241869901)) (node (lf 3195187) (lf 115458251046926) (lf 3195187) (lf 3195187))) (node (node (lf 1342104577880973322) (lf 6862945487022662680606) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 118211393167559) (lf 8855392031758801862734) (lf 118211393167559) (lf 118211393167559)) (node (lf 925769) (lf 1157562555134066738) (lf 925769) (lf 925769)) (node (lf 3539313) (lf 91269531746326) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 40133852274697) (lf 3441021) (lf 1108015260772515862) (lf 40133852274697)) (node (lf 130304812884133) (lf 7822239229252087496734) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486230763086635018) (lf 9372081013107238862932) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 62129856700463) (lf 909835987185123398) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 9371729694952907980816) (lf 134153707487302) (lf 26939175837705)) (node (lf 1482805) (lf 7379535391378320605224) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157540562351046668) (lf 14027432081) (lf 14027432081)) (node (lf 138555311210682) (lf 97865662087176) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7969714099905612644488) (lf 9371729699350954491928) (lf 7453376416366379712562) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 9371846805035894243374) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 945844442500841494) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 5682272792713718054926) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 8043591149838238384156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 8855364999165921312826) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 909818394999078950) (lf 8523604059) (lf 8523604059)) (node (lf 3162439) (lf 675621315348185108) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 6862873421732043227152) (lf 9224119719063502241818) (lf 2885787659)) (node (lf 61026049810447) (lf 7822320294045380313118) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849485) (lf 9372081028500401651824) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664330421) (lf 111061479833674) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 7453250308979743342630) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 8043708250025619996712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 1157516373229092878) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 7305550241306580729868) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404369013426366930954) (lf 7822347312344609701912) (lf 13556891722) (lf 10404369013426366930954)) (node (lf 94905178124558541550600218) (lf 9371927869829187059758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1157522971104264218) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522841) (lf 693632415322816526) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 1056829) (lf 9372026955618059157562) (lf 1056829) (lf 1056829)) (node (lf 14966972575) (lf 11409825834) (lf 14966972575) (lf 14966972575)) (node (lf 3277139) (lf 108861583835156) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9887652997286160605194) (lf 7822122127965194256400) (lf 134156257542170) (lf 9887652997286160605194)) (node (lf 1450033) (lf 9298113863140357341214) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 9127862280) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204444672215) (lf 17248977006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087519273109) (lf 6862891440528599253016) (lf 891803993067012134) (lf 954862087519273109)) (node (lf 93696104730989123407757334) (lf 9150666016837537234984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 141303619895310) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 9224065668171392303116) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569883) (lf 6346391615862070296604) (lf 16510779510) (lf 51131384569883)) (node (lf 138001260044443) (lf 8855337975369133785142) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356763) (lf 1157562553523453978) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211559) (lf 9224119712466432475150) (lf 3211559) (lf 3211559))) (node (node (lf 92919941079177) (lf 8855401011470265925660) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105529) (lf 8855419050058031251528) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 17248436274) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 84672461881366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43432789811215) (lf 7379454313390888255504) (lf 129753781927978) (lf 43432789811215)) (node (lf 16174686381) (lf 7600842277067709333544) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378695822) (lf 725162012774154252) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9445854497302812229816) (lf 81372987424776) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117659959279767) (lf 8855148807692109463576) (lf 7453376411968333201450) (lf 117659959279767)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 141303619944468) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 9396142092) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870927) (lf 9371702679952213475356) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107741) (lf 9298122883533751631926) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 11007172718) (lf 8389369941) (lf 8389369941)) (node (lf 3326259) (lf 135249460641806) (lf 3326259) (lf 3326259))) (node (node (lf 11678351531) (lf 8043537107742221467678) (lf 11678351531) (lf 11678351531)) (node (lf 117661570236615) (lf 9298122896727891165262) (lf 117661570236615) (lf 117661570236615)) (node (lf 598057) (lf 17248600134) (lf 598057) (lf 598057)) (node (lf 3309943) (lf 93468555034646) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1188989886728962057) (lf 3359103) (lf 801730903960600602) (lf 1188989886728962057)) (node (lf 8707709976289488486564) (lf 9297978755151535980574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860593524939) (lf 9371927891819419615318) (lf 119860593524939) (lf 119860593524939)) (node (lf 1648379043718479918) (lf 129755660951622) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82209907429036952849072136) (lf 7896026197850478526480) (lf 111061681160266) (lf 82209907429036952849072136)) (node (lf 1387141674337476628) (lf 8855274917277769089064) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8855378520966094717072) (lf 141303619878924) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1711438235534573660) (lf 15838806024) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1269787) (lf 7896026202248525037592) (lf 909824988646293554) (lf 1269787)) (node (lf 16711622837) (lf 8855364992568851546158) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 141297311399958) (lf 14564384969) (lf 14564384969)) (node (lf 3457297) (lf 82472901722126) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 8043600157037493141532) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 8043735281518988918842) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 129753513467942) (lf 6376054815) (lf 6376054815)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033287691) (lf 7895891089861657165840) (lf 9224137733462011756570) (lf 5033287691)) (node (lf 97318524510351) (lf 9150485867354883948574) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472298815690) (lf 725156514947497992) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 138554908508340) (lf 1157562556744679498) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1243039678521868309) (lf 9150512881256066826256) (lf 9076563787469136674854) (lf 1243039678521868309)) (node (lf 1499191) (lf 9371873823335123632168) (lf 1499191) (lf 1499191)) (node (lf 1531274456747122708) (lf 1157522970298957838) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2089087) (lf 9224011624975863758860) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 9371873814539030609944) (lf 15839412306) (lf 120409073901723)) (node (lf 103916399583387) (lf 9372062977818008420398) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 1157533966220705818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293467) (lf 909817294212382734) (lf 3293467) (lf 3293467))) (node (node (lf 161631833538599) (lf 8855337961075482624028) (lf 161631833538599) (lf 161631833538599)) (node (lf 96718788214909369626001440) (lf 8855365006862502707272) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1157533967294447658) (lf 761945) (lf 761945)) (node (lf 3424597) (lf 9933013012) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10537279629) (lf 6346391609265000529936) (lf 801732004143317030) (lf 10537279629)) (node (lf 7583703087) (lf 9371909846634584522782) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929432590) (lf 909815644542287880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775308983) (lf 141304023384186) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 7895909108658213191704) (lf 1125991174495911974) (lf 47832447000599)) (node (lf 135802102669491) (lf 9372080988917983051816) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 1157509776561881108) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056881) (lf 90169349619724) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230805) (lf 6862900449926877265948) (lf 1108015264262176842) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 7822347328837284118582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 97867542044722) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326247) (lf 1098971777096564750) (lf 3326247) (lf 3326247))) (node (node (lf 792726454291169416) (lf 9150566931048665137180) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9445588753034933305504) (lf 9298239987019668127816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 1157540564901183538) (lf 2105553) (lf 2105553)) (node (lf 3260783) (lf 11007082518) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9961593105863934074890) (lf 8043537100045640073232) (lf 11946721330) (lf 9961593105863934074890)) (node (lf 8855234388183685070992) (lf 8855220874082240544808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 141298251169804) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979483) (lf 82472499068936) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 129753781485610) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 7600896323561772761134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 90170759233558) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 7453376395475658784780) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798350) (lf 9297933718055750565916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 9150666024534118629430) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 137449960644730) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 9076743918260092289038) (lf 3424567) (lf 3424567))) (node (node (lf 26941055131661) (lf 7379481342685233922078) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 9298140911126400680014) (lf 4899528713) (lf 4899528713)) (node (lf 8120770601) (lf 14094180434) (lf 8120770601) (lf 8120770601)) (node (lf 3424633) (lf 97866601611286) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1351817) (lf 3244411) (lf 10067230742) (lf 1351817)) (node (lf 103915460059301) (lf 9297942726354516951070) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699792520) (lf 9372062995410194464846) (lf 114362699792520) (lf 114362699792520)) (node (lf 138554573168844) (lf 2105454) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113260302041231) (lf 8043555114444149587984) (lf 1933476) (lf 113260302041231)) (node (lf 168229171789875) (lf 7822239234749645635624) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 9395511308) (lf 7583965201) (lf 7583965201)) (node (lf 1702428837122097210) (lf 945846090828759048) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84122774184073) (lf 9371702677753190219800) (lf 111062620389426) (lf 84122774184073)) (node (lf 8120639543) (lf 9297996778346138517550) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 801729254424723478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 6272559595874242691086) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 7600842270470639566876) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1157522971909570598) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 738672812193136660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490135177) (lf 3506559) (lf 1107975678622351386) (lf 13490135177)) (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 140753663525072) (lf 1107994370789785670) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114908697059465) (lf 7822320286348798918672) (lf 1108000968060878930) (lf 114908697059465)) (node (lf 99517816152213) (lf 8855337967672552390696) (lf 99517816152213) (lf 99517816152213)) (node (lf 185823505596499) (lf 725162012908371982) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067245805) (lf 1098989368880218120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50031738724379) (lf 8043618169236979400728) (lf 15839313990) (lf 50031738724379)) (node (lf 1531963) (lf 9298113871936450363438) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 90170759266330) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 9224047654872394416142) (lf 3277079) (lf 3277079))) (node (node (lf 1319065) (lf 7822257242551085383708) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 9371909862027747311674) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 1107976778603741222) (lf 14967070927) (lf 14967070927)) (node (lf 3293515) (lf 91269397528596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 15944059559947) (lf 6198808649475800924176) (lf 115459056353306) (lf 15944059559947)) (node (lf 105015105872015) (lf 8855364983772758523934) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815628) (lf 725164211529007112) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 66528440148023) (lf 1157562557281550418) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147957909) (lf 9298122862643030704144) (lf 115459861659686) (lf 12147957909)) (node (lf 65425170161715) (lf 8855401018067335692328) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206549) (lf 909815644944941070) (lf 134705007206549) (lf 134705007206549)) (node (lf 115457138711701987074490430) (lf 675616917301673996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119859250970779) (lf 8855401009271242670104) (lf 1933422) (lf 119859250970779)) (node (lf 138001528610995) (lf 9372026952319524274228) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733373595) (lf 141303083122714) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473693) (lf 6272640660667535507470) (lf 3473693) (lf 3473693))) (node (node (lf 100067236446375) (lf 8855364982673246896156) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105535) (lf 8855392028460266979400) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 141303083253802) (lf 1827033) (lf 1827033)) (node (lf 3359067) (lf 9076689878363098628116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11611119757) (lf 7822131135164449013776) (lf 1107976778805067814) (lf 11611119757)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1107974028146950152) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371592886) (lf 9076428662987640897544) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615985504407) (lf 6715326495137909162008) (lf 111062083518506) (lf 100615985504407)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 801729254290505748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 9297870667660967264284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 9371873831031705026614) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 2105508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 801718806379905038) (lf 3326251) (lf 3326251))) (node (node (lf 25841543503883) (lf 9372062967922403770396) (lf 25841543503883) (lf 25841543503883)) (node (lf 179225630408775) (lf 9372026965513663807564) (lf 179225630408775) (lf 179225630408775)) (node (lf 1630375) (lf 1107983375673507890) (lf 1630375) (lf 1630375)) (node (lf 3457393) (lf 1107975678353915926) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 90169886736520) (lf 3375485) (lf 891795196973989910) (lf 90169886736520)) (node (lf 130303739125901) (lf 6863008537417445982238) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9371909876321398472788) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 17248993398) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1187857) (lf 7822203192758487072784) (lf 16778559610) (lf 1187857)) (node (lf 12215287987) (lf 9150404808059149271080) (lf 12215287987) (lf 12215287987)) (node (lf 14027448465) (lf 891801246301208588) (lf 14027448465) (lf 14027448465)) (node (lf 139654890217690) (lf 93467615510536) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 119307280507017) (lf 7822203197156533583896) (lf 16376021042) (lf 119307280507017)) (node (lf 8120639513) (lf 7896107279136445759534) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1157533965952270358) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 7748299121773691174926) (lf 3178765) (lf 3178765))) (node (node (lf 7010483411371519295630) (lf 9297942725255005323292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 8043699252721969889338) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 17248337958) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 7305586274501646270484) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294652559497) (lf 6198790635077291409424) (lf 7453232287984164061210) (lf 900812294652559497)) (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 9372063002007264231514) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104933028053) (lf 945866983227408458) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 9298059812248247402512) (lf 137449960325230) (lf 7674638256168252833928)) (node (lf 134702859460773) (lf 9371864816135868874792) (lf 134702859460773) (lf 134702859460773)) (node (lf 14363033811) (lf 90170759168014) (lf 14363033811) (lf 14363033811)) (node (lf 139104664527069) (lf 738668413609689100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738707979) (lf 8855337958876459368472) (lf 137452242026566) (lf 50031738707979)) (node (lf 67623924949035) (lf 9298122879135705120814) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 765700457674129434) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3408153) (lf 7305604285601620901902) (lf 3408153) (lf 3408153))) (node (node (lf 12148088997) (lf 9150422815860589019164) (lf 12148088997) (lf 12148088997)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 801734202965245994) (lf 17114587351) (lf 17114587351)) (node (lf 3539279) (lf 7305676346494193844244) (lf 3539279) (lf 3539279)))) (node (node (node (lf 42333143965709) (lf 6862891436130552741904) (lf 135250265948186) (lf 42333143965709)) (node (lf 855780697969082510) (lf 7896161313535881281566) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 52232104534087) (lf 801729253485199368) (lf 52232104534087) (lf 52232104534087)) (node (lf 1684412239320891446) (lf 141303754883190) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295474325) (lf 6198808653873847435288) (lf 135251071254566) (lf 14295474325)) (node (lf 34638307581975) (lf 8855419032465845207080) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 141303083024398) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445881521099733975230) (lf 84671790792716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069845) (lf 9372026936926361485336) (lf 1998958) (lf 51129237069845)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1107974029354909722) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490079) (lf 7748380186566983991310) (lf 3490079) (lf 3490079))) (node (node (lf 2751782921) (lf 8855392004271011168284) (lf 2751782921) (lf 2751782921)) (node (lf 2105533) (lf 9150548940839411433544) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1125993376136511530) (lf 1810649) (lf 1810649)) (node (lf 3440993) (lf 945837292990906388) (lf 3440993) (lf 3440993)))) (node (node (node (lf 918828892453732493) (lf 6420223621556246741008) (lf 891806195714146346) (lf 918828892453732493)) (node (lf 16174686383) (lf 6715398561528040243240) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 725157614727577612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775554745) (lf 9076437670186895654920) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117658348617879) (lf 7822131139562495524888) (lf 16375955498) (lf 117658348617879)) (node (lf 105015642742935) (lf 6863008546213539004462) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 945844442366623764) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 111060070252556) (lf 3252619) (lf 3252619))) (node (node (lf 17044242358287) (lf 7822176177757792567324) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107765) (lf 8043744286519220420662) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 141300801503306) (lf 8389369947) (lf 8389369947)) (node (lf 3227955) (lf 15838855182) (lf 3227955) (lf 3227955))) (node (node (lf 102816082665643) (lf 7379454321087469649950) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893181639) (lf 8043744299713359953998) (lf 13893181639) (lf 13893181639)) (node (lf 925737) (lf 13288128545) (lf 925737) (lf 925737)) (node (lf 3211639) (lf 747680008897871894) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 40134926016521) (lf 3473789) (lf 1125982378402889750) (lf 40134926016521)) (node (lf 130303739076749) (lf 7896026205547059920926) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486237360156401674) (lf 8855419057754612645974) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69826438094895) (lf 1157536168196784198) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361882121) (lf 7379517363785671557136) (lf 1107994370991112262) (lf 44531361882121)) (node (lf 31339638579221) (lf 7600896320263237877800) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948553) (lf 141303083008012) (lf 16174948553) (lf 16174948553)) (node (lf 139654822838458) (lf 108860778528776) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7969822190145161576596) (lf 7379517368183718068248) (lf 891810590136778802) (lf 7969822190145161576596)) (node (lf 16711622839) (lf 7822347324439237607470) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1157540563022135318) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 6124994650483552600078) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843072142) (lf 6863008536317934354460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 9150512904345811009594) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 1157536166049300518) (lf 6376087583) (lf 6376087583)) (node (lf 3211591) (lf 9076473705580984451092) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 7379382255796850196496) (lf 93468823470106) (lf 5033271307)) (node (lf 61026049777679) (lf 7896107270340352737310) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 9372081032898448162936) (lf 130305886871693) (lf 130305886871693)) (node (lf 138555110105300) (lf 141300801060938) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 46732801155093) (lf 7822347307946563190800) (lf 7748398214159633039398) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 8855364989270316662824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 765700456868823054) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445872513900345000124) (lf 7453124193896525578252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404369013426501148682) (lf 7896134288639582126104) (lf 16376217674) (lf 10404369013426501148682)) (node (lf 103916399648939) (lf 9150666020136072118318) (lf 103916399648939) (lf 103916399648939)) (node (lf 50033349713947) (lf 10805788698) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 1098962981003411470) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 7600959364060951412764) (lf 30239724216359) (lf 30239724216359)) (node (lf 466993) (lf 9372062984415078187066) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 11409563690) (lf 17114587295) (lf 17114587295)) (node (lf 3293523) (lf 111060607123476) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9887797112474236461066) (lf 8043483056850111528976) (lf 1126034057596977178) (lf 9887797112474236461066)) (node (lf 3288719405) (lf 8043744273325080887326) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330887) (lf 17248092168) (lf 61029271330887) (lf 61029271330887)) (node (lf 140204444672183) (lf 141303753916526) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 7379400274593406222360) (lf 909818391576526886) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9298239969427482083368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1157560353694859278) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056895) (lf 11007000588) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280084) (lf 6420178592157042720796) (lf 16779214970) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 9150485880549023481910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 91270472278054) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227943) (lf 93468018163726) (lf 3227943) (lf 3227943))) (node (node (lf 97318121824393) (lf 9298122869240100470812) (lf 97318121824393) (lf 97318121824393)) (node (lf 1450145) (lf 9150566955237920948296) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 891810593559330866) (lf 1777873) (lf 1777873)) (node (lf 3539297) (lf 1098962981540282390) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43433863553039) (lf 7600815242275805528080) (lf 93469495115818) (lf 43433863553039)) (node (lf 11879653521) (lf 7822203205952626606120) (lf 11879653521) (lf 11879653521)) (node (lf 999912930287337614) (lf 725164211797442572) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153058410315055288) (lf 9076464691784659927048) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253401) (lf 9297870665461944008728) (lf 1098987172138631210) (lf 1253401)) (node (lf 9076653869361651925158) (lf 8855256906177794457646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1125988427461771284) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 16375709708) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 8855419040162426601526) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 17248321646) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 137448483930126) (lf 3391797) (lf 3391797))) (node (node (lf 12483657899) (lf 8855193846986918133790) (lf 12483657899) (lf 12483657899)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 8121098313) (lf 13557309514) (lf 8121098313) (lf 8121098313)) (node (lf 3342711) (lf 7748398205363540017174) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 10268844169) (lf 3383707) (lf 11007115290) (lf 10268844169)) (node (lf 8707655931444491223180) (lf 9371765731446508404766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860593524939) (lf 9150666042126304673878) (lf 119860593524939) (lf 119860593524939)) (node (lf 1648386740299874350) (lf 141303083483206) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849055752) (lf 9150404794865009737744) (lf 134153975922762) (lf 82209907429036952849055752)) (node (lf 101716973740197) (lf 9150422822457658785832) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1107974028415385612) (lf 1728595) (lf 1728595)) (node (lf 1711438235534573628) (lf 9127706632) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 17044376608779) (lf 8043600154838469885976) (lf 129754318356530) (lf 17044376608779)) (node (lf 12416524441) (lf 9150512897748741242926) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 1107974029086474262) (lf 16711885015) (lf 16711885015)) (node (lf 3490065) (lf 7305586271203111387150) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 9297978754052024352796) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 8043744288718243676218) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 141303083221030) (lf 8523604047) (lf 8523604047)) (node (lf 3342663) (lf 747687708029403156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885902347) (lf 8043465042451602014224) (lf 97866870046746) (lf 2885902347)) (node (lf 97318524477583) (lf 9298059819944828796958) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769868) (lf 725157614459142152) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135043461982617780) (lf 141303083581522) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1243039680132513813) (lf 9371873810140984098832) (lf 9224137740059081523238) (lf 1243039680132513813)) (node (lf 31339772796967) (lf 7896161319033439420456) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 10805690382) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243729007) (lf 81373255860236) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102265185861787) (lf 7896161310237346398232) (lf 14093762642) (lf 102265185861787)) (node (lf 138001394393259) (lf 9372080992216517935150) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 909815645750247450) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326235) (lf 945846091231412238) (lf 3326235) (lf 3326235))) (node (node (lf 100617059377319) (lf 9298059818845317169180) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564861) (lf 9150512912042392404040) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 909820594022334506) (lf 729169) (lf 729169)) (node (lf 3539285) (lf 16375775252) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11611021453) (lf 6715326490739862650896) (lf 11141414950) (lf 11611021453)) (node (lf 3288703017) (lf 8855419026968287068190) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 1157536164036034568) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114783959) (lf 1157562559697469558) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447049751) (lf 8043483061248158040088) (lf 97867943788586) (lf 47832447049751)) (node (lf 101717107859607) (lf 7527055302971760164908) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 90170759217172) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105599) (lf 6272640659568023879692) (lf 2105599) (lf 2105599))) (node (node (lf 121506572230797) (lf 7600770212876601507868) (lf 1126035154961088622) (lf 121506572230797)) (node (lf 9224218816401005428890) (lf 7896134305132256542774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 141299190890546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 9224137726864941989902) (lf 3195179) (lf 3195179))) (node (node (lf 828755251310133384) (lf 9298140883638609985564) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 129754318774322) (lf 1712289) (lf 1712289)) (node (lf 3285391) (lf 945846091768283158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961593105864873598986) (lf 9150341744470226436112) (lf 97867541626930) (lf 9961593105864873598986)) (node (lf 1466419) (lf 9150368779262130241576) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 747686058225090572) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979451) (lf 84671522357256) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 48929945329673) (lf 6862945483724127797272) (lf 1107978974741250090) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7896044228741662457902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 141298251251734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 1098987170125365260) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550765582) (lf 9371720694350722990108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 141304022728826) (lf 16980353243) (lf 16980353243)) (node (lf 3473719) (lf 134149948948494) (lf 3473719) (lf 3473719))) (node (node (lf 33538124898317) (lf 7600842271570151194654) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 9371927887421373104206) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 17248698450) (lf 139104396091597) (lf 139104396091597)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204294fc0cb02351cd63828734a53b1b8c37083d907aa18e42f381ab8356076a94dc1270d02355294cc6e50dc2182294bc34f05194a560068224a5270f3c1e386ef06b54a461a98292a51f00f420a528d9b8e39241188d9ea51738b42288e58a5130cbc8e05287894e4a1600087b50fbe1bc2941c353027d4a060c08140a4ff45f43d9527d8bba1764206527b8bba1764001840c8ea706e400d87530e13200c3845279837a460e8c18754a4ef174c1ed83cf0962050402e80cf02d549d637086df0d1e156c3775273859246e2938c535094949be37186e10c720a548d18de3065e0a1a936c6e50dc2181a935c6df0b661782934c39306020ef24bec271246125de4bb836906ca25f24bbc97706e626c2933c3c70b960652927c5c3249e12f2932c5c30d86492c3e5526384d606fc0f0526180ee01d4472525f84d2088292ec79707d1496e6448c8d07b933862c1843e8c5b1b943164cdf99c2337c1ee525991da01cc48652578f120ef292ac0df123127f692a807700ea27f292aca3300e62c2a926d24d0779494e19782888faf1c143eb5241871a4902928c1a50b1601b40b4524f8f9a1eee40987ba8fa71c0c3e985c2a49b1e1c925c81f1039492620d8560a48f20143925245a15214dc851524186c60c04140829b877a490414d477790261dda921c29d077a49063bb88130f1148fe2948676a47b1ecc39cc7f10e71359e6b38d6307b948ee19890dea473173c2065237868e31f6172829298f731f463d83dca46b09c41bf81ab043535fe6be8d7f07b948ce0d381190bb20f72918c1ab03c51de63ff8778a45f0dfc13883dc8227069c089522d99c633941ee522b8b121aea914cdb11b5e0f72913cd811b060f72912c7df0ec5468620a91a103d504660d38118831f068c1d1818ea447382c3d952218e7a487e3e4880aa43b45b43d0521b86ea484a90cc7f10e2d485e1a881f88d8f1b5c2cf86c6a42b1b5c36352138db215e41de81590f12204c3a148078f660b3e3f8880685870b0c16783bc8f83207c3e05211a34246aa907c7590e4f1f7c393520d8dca1b8436f8c090c26300a905c231046e32e2904c5dd0ba6000c22352078a724772902c5dd07b60f6403280aa953f1b943718a9f152a17dc54e51e9a3d20f9a901c7c90f39480620c91a103d91bee3ae84a70df61ee28ffc03b045e07b26bccd790002466c39c51fd83f647ee3048e02a3bf1b9437191dea3f31bec3b351f78eca1bde00086f70de947d620c91a1231147ce37d875ca3e31d741f586fb0f3d1cde0b7813700fe1cdc38ac8050e2947be27c80f498d331a40038d7aa37346e40de51ed8a6e47ae8d484189c670b2c7198dd4a3d31e743e4875a9bff13746ff51e7839206ea8f2c6071c9d478e0b680f496fb1b9437185fb0bfa2df28f0d1d707d5477e2fd85fd183d477626e91db87d6476625391d78f2e20143d84e0b8fe21e8a377c6e10dbe1bbc3474dd585960a22377c6e11baa174c37786e30bb2382c31b86390556132a8e4c6e50dc247226eacdd50dde14c437086df0d220c9c3758dfea3ab00cc6bcc14b02692d8630b861316c11bae37186e123aa129c25284d5096a18dc8eb82890eda1bac3aa81bb1af2073c0038c64a3af1b8c36f82bd0596199c72d51d58dc61b843db86f70ee60a1c14a86391c15474625a829523a1474e26e91c0a3a30a1c8df84a4a39f1f243db51cd80a2325a8e5c7df0f6947261058608a38f1b9437186df17062df43088b62a38b18445af51c3846207a28e0c4a7051246fe3db87c90ee546f611b81bc9c73395c2288e288ddf1b8436f86910aae38e41a886e50dde3784304820b1abd1bbe2ab86e10dbe1a4471c83510ddd46ee0dd91b98eaa1bac3b6828899eb02dc67a51b78bb2174c00684d28ddf14c43774283850638ce0de916d0ed91bce1648d208ddf1b9437086ef1c6618241058d6e8ddf0c9c37286e10de61bbc21386071c0546d637186e107aa0f3c31c91b305691bce37286e1008200dc6a38c79041e1822377c6e50dc61b8420b87a30f4a1bbc379876f0e7646d43038e4b0c720a5414351b58dca1b842ee85d3236e46d42ee85d30012110a8dbc5dd0ba610f437286e30dc20f541e786090416083c15a86391a5204d467a814b19391c3e401870ea36b1824107843ea3671b8c37084c30c6d46c63ef8770a35f105c8d4c0010f46466e3f886ec9c730c9c29886e50dc238e46e48d492336181c724519b9c6e00fc37286e1084e46ac3d386f70eca07ac0fd86091c9138e61e783c706ae1b9437091a50c0e0c9c1e783c706ae46a4298842723361d9437b87a7235638e48d18d6ea35b192459e51ab8086105a8d4c3cf078e356e6ad8356a34f191c6034d5b9b96468c6ad51a59ae6392c8d1c6e30dc20aa431c51a18eca467e3e487a6a33b010420c519b846245a40f680431a812b5637286e30dbe2b6c56a861314fd4666228919788320fac8cad17f0f41464e15e81bca3231d7c8c7c6eb0eaa06e28c6c6ed0001462e8b781eca31300fc0f6518787d646163cb91838dd646063748000a2ff20143cb517d8fe21d828bdcd491c6e14dc7205171a2e207b28bccbff0c262fe28bbc4f9096545d61189173a2d245c60de916f8ebe45b64028754a2d711441f55169807e08c40f65167846206f28b2c6e30dc21b7c333828b0c71458e72082311b35) (ReplayFast.packedGroup 6 0x1c0c40c87c690234b8c2ee85d3088e108a3e3c6e10dbe1b949744743812a047418580d70292172c1ed83cf078e0d6421284230e8614f40a0819708ce00149584307860e0e4c1de453d8616035c97186e50dbe17641ed83d5022e31cc29e894e8e870c2c06b92e30dca1b7c2ee85d90ba60f6c1ea83cf0162045c4a780b3168e0ad48e484468e0f0f541e382f50bca0be208cc5310dc21b7c3474095881e0c2c06b92e30dca1b8436f85cb07b60f1c0c98a69012a30b4091859718f204644a780d9152614f40598b470e0e1a3c6aa47078dc21b7c3728c35079e0f1c33d8681176a0a2c1ad453d8dbe1b8c3728c33061e14643708c3506ea15e40ce92e30daa17741ed83d902ae1d0c37e872f0f9a04142e18011012e4ada08cc6df0dca0f1c2e5830b01ae0f6c0c98a690b2e048c3708c3506ea15e40ce85d907aa0f3c08b80b102ae35343a087070f8e14f433d8681176a4ae41ad40958616035c37086df0dca30d41ba8579033a1b542ec83db07aa025408c894f022e1d1605886a182ae13363a4870310321a9208cc0950dbe1b941e385cb0616035c1ed819314d21b8461a86e31866174c06d80d918462a4c08c84cd182612a43488562899b0c3c28c83750af2067437186e10daa0f541e384b5016a35340ab8cdd0c7e0aac3a186a105f1046618586df0dca0f1c2e580d707b6064c53480d901b61b8c6198519012a14c43708c3506ea15e40ce83271022304c05a8d4d02ae337431f82ab0e8a34d437f91c10f7a12ea04ac6df0dca0f1c2e5830b01ae0f6c0c98a69079e04845da8c43182604644a780b5099a19ec04a835c82330c2c06b83db0bb20f5408c8005022d310e36f86e50616035c1ed85d907aa20444a781170dbe1b9440880c9129d204636f86e5078e172c18580d707b6064c53485d901b603646118a930952199428146a18dfa19043fd866a899b1b8436f86e5186a0dd42bc86e318661b5428986a1102a026637f87bd0979025636f86e5078e172c18580d707b6064c5348121176a05cc0b8819d0dc21b8c61986d50bb20f5440884cd1826144c04c8117012a253c00880d9016a4b5467a8a930c8218fc14582f881331b7c37186e51866144c18580d70dc230d41ba8579033a4b8c36a85dd07b60f641ea83cf078e02c400280af24664bac465894f0dfa0c3c39787890f9a04141de80990b85133636f86e5078e172c06b83db032629a437186e10bb2174c26680c901a6253c06d8c23095218e426444cd8dbe1b941e385cb01ae0f6c0c98a690dc61b842ec85d307aa0f3c08b894f01b6308c2548563099a0d4415a863890230c2c06b86e50dbe17642e983db07aa00340038117129e036c6118095182612a426540958dbe1b8c3728c3307b60f5418580d70bb2045c4a7830f0bba0f6497180af11961b8461a8375033a1b5497592e50dfa31cc6218789012a0ef2185c6e50dbe0c2c37e8810a5d71b7c372881190221b84974cc3506ea15e436a86a4a5cb1b9436f85d907b60f5405880b50236253a185c6df0dca067497186e3186617742ec83db07b21cbc185894f0a320c3c0818011015e232c967c015081a2f7a185c6df0dca0c2c5a380c70dbe1b943718c330bb20f6c1ea92e486171b7c37186e518661cbc185894f0bb20f6c1ea92cf25cb4b9408d52e78c8e2a4a972c027004a2f9a967c3d907aa0f3c1e392cf000a48ca967c6df0dc61b9461983d907aa041c93e92ce86170c2c0ce851901660402962c19f25891cc63ff8730a5c7002c9714cf58dbe1b942ec85d307aa0f3c67a52e387b20f5400181e325c51e2e3c583bca5c749ec5734cf589a60aec6098cf5168d4b860cf8105013e4b7e39887ff0e354b762ee85d907b20f540f0840b15cd4b6e3828780a5b308d46d1477b903e1dea96bc5d907b60f54004800302354b56187866b020a2004399c7d50e6537fe6ff8e0ea5a7364c6de82311c454b466dc8e070462363a967cbe917cd4b3658a8b2307c22cc2965c6e50dc61b7c6198be3180e309459e83e10c2a388a074c0e902314b261ba8158a5631b8c36f85dd0bb2101462b92b117c5315e62b83fd1be94ac61ec83d517d217642ee840517cf1b9436f8be70bee4ac25f3c6e50dbe2f9c5ef52c78e961f2a38ec7310ffe1f3a380c7010e391d2e40f874aa58b04149568158a58719443b692c1900a1fba95fc4a3237e0a1295ecd1b1bc20f541e382f91c9e0b345494e3f9c3e38fc26e8e4ea577023c00d52b98dc61b841558638a51314d494452b7815e232a95ad26d1c054ace06386e30dc2032431f52b18bfa2b625f4c00d03c52f9e2fc8aac97732544323894a95cf1b9437186df18662b642fe8bde8de737a43798da8955f09440fc48b5916a1b7c3718be90dca2f9c1ec83d50bee17e45dc8aaf0052078a45ac00b1169270e37186e10c7122d637186df17d21b945f385f9155e06b436f86e317d21b945f385f7177217e455792b1116a49b42e983db079e2b9c64b804d138600340b552b18bba0f6c1ec802d015d4abe1658a92a55b1d0c409872e8fcf1c043f352ab87b20f3c0d8800304494aa637286e10bce182472782d11b3d4a9e056800301552e0e1ec83d516b7076c00381e095271b9437186df17022e0c54985f716b52a4e2ee85d9081a1b7c3728b810dc62e0c2fc802915254a96063811aa54714ec71852a19026)) (q (ReplayFast.packedGroup 6 0x350471b8333046214f46cb8c37173122262e985cb0aca0f3c1e3835d0bba31cc5ef8c791c9208c429e8b99111211b25ccc6e10dbe2e4c5cd867d17312f7e5ef8c73879e0f64639822098f30ccc6a34c7380160872632c43f0c0d2cd602191a0940b1b7c0148b350d022c22449c611112601d45024c438dc239644468c22986f17742e585e708d930ce6a683331cb930b62ee85cb08e5308e580867d160d30168d18cb0931b48440f54513881e174c2e585652356105445985130a7b185c30a80808a271b9429e86111606263434185129167352429d8e58911b35241998e5890cb2234459807910c92f9635f8e3a97bf1b943708bb98c12394a4ffc6e50dbe2934523861313fd2ed65858bc30c262ef25a3c5e704952d0e0b7871780fe00048cd871695db067405a830d02092b9e067838513c12a862d486d294cb2be48d68b2c88130b9c14983a301d9101e20385d7081128c6248857d0bc1279e12e862293cb18d42c286b693c306940b549c383de497a4e0c0cd02d525fe1ba86a28f13170c963817e84af0dbc36c825724d21e244bf4159833a0dc4026815892ff1b642ba86a492a3130c258471d8b861c740804933848607e2465c55909fd22d600284d28e3f1f5438f409b84ce121c04d40298dbe1b843718c37010217742ec8029081a22d2014c6df0dc21b8c61b80810bee17e45f2802915b922c631c80d30c6d13362bc84cd25911c0e27c80ee827304e437286e10f8e183c701413987b20f3c09c870304350c2e25a863682730c1c08e85dd0bb20c2c0588139000a4acc20680810dc61b7c45889510bee24ca458c0810dc61b8436f86d5033e22c43508c37116b17dc5f248b181021b8c36f89e70bee2702350c57906ea1a823a8c5dd0bb21d1620683f48e371b8c36f8bb88e0706c44e1430b860e0c2c1058e0286170f3c2e983db02d6179c1ec83d5078e0c2c1a7813f052607e42f182fd03020942185c3d5079e0ad44e143078dc61b842e983db07b20f541e783c702d20c2c3a2875106ba0d6c8d185e70c724ae40ed828b15261c0c0f7871b01021b8c37086df0daa2b6c4ba8add150606742bc837504ba0c1c3528789a5421e2238dc0810dc61b7c2fc89e7167a32340a581b719c91c0e94c85d3079e0f6c0b480810dc61b7c38d87028ea31bbc3a888898dca1b842f388118c12367a3a8c0810dde1b8c37086370c721d142e983cf07b605a436f83d907aa0f1c2f3929d1902034c916814b0e051d163a286ef0bce34b23a2c3c7079e0c2c1ad8443a34634a2185c5d3079e0f6c0b486e10dbe0c2c408875103ee4ad43a286fd1aaa34a4105844313d2278434089b28dfb1bf44f089b3025a25a23a2c5dd0ba60f6c3a2444390221d4495a86df0bba174c1ed84430e86499c6a386fd8dfa28c40918bae8ea30c2c2e985cb0aca158c0fb81f90ea20f3c1ed816901021b8c36f85dd07b20f548d984470bce082c0ed8703191a34a41ec83d5079e0f1c0a58cde8ea30f641e3842108ce179c128430b8ba60f3c1ed81690dc61b842ee83d90ea218e400381b10f8e02bc18548118dc21b7c34847fd804602ba3e3c5dd0ba64a642234751879e0f6410d92991ae51d16933843f0e87119c212472f8e5e1d0c19883331b611d0e6e8832d1bd91c1638287508e5f34c46aa832f1a690c2e37286e1116a183c185471b9a8e325c0a58cf08e07279c2fc89748dff020437186df176e17e455046fd824e0484532463f87b20f3c04a453d8dbe14f44c845bb866607aa2c9c14b245914f637086df167e2cd494d8b088a27049c6aa430b8dbe0f641e78c9704420c2c42c805311110c2e027805112fd046604086df0daa22c44e08933171a2d0c0d0826701664902040c6e50dbe174c1ed83cf25c602044f2816b000a4b8c185811919390c2e97186df0dca02044f283cf0ba60f6c0b581398dc61b8406680cf0c7d046608c86df0dca17741ec83db25c602bc46585d3079e02044f281690bb231940488cd50616253c00a8bdf087e101423384250272021a185d2e30dbe1b9404089e504b70f3c2e983db029303040b541198dbe1b942ee83d907b64b8c05788cb023249b42e992e3079e0f6c36f86e5010227940b583d92529046645a92e30dca1b8436f8aed0c1e4732040c0812569025693682248103177497180810ba610fa040c30b01ae1b8436f86e5186a0dd42bc86e3186617641ed83d5012a047408c80110102304c0a4894f0e06045a0a4c513033a0c3c05a8105255a055a040c0950dca1b7c0408c2d0ab204743708c3506ea15e40ce86d50bb2174c3a284ca82331b9436f80950232304c1ec83d5010230b42ac85d90ba649f457381e3001a132a08cc6df0dc61b9461983d9078e0f3c1ea830b01ae48cc4a7830f0a3217741ed92e3015e232c0ce85d9016a4bac37e872f259e0412040c30b01ae1b7c37285d90b960f6c1e381190b7216ec2c985970b2230145348c23032e01c4040808308ce232c59d850704b619042f292dd0616035c0ce86df0dc61b9461986d50bb20f6c1ea8011000a027408b871b129e1bfc18787fd0cd504662988095029205142988095023a0c2c06b92e30dca1b7c37085d90ba60f6c1ec83d5079e04643a1834f0e06045c29e894f016a304c40884d323461d2610d86088e07025408e86e10dbe1b9461a83750af2067405881570e92) (ReplayFast.packedGroup 6 0x30cc62f8a7314fa17dc53f47219c6e365c11883d9078e092c71e86e30dbe34c471d46478bba17642e583d5078e11b4611850705fa2992069c8890bba172c1ec83c70086191c2f285e3049611b45e180d30e422e0c6198d290e4a200c2288d93103a0c9c0f6875f100a1d5440fc1b9039e35ac0038c5a903b178c37286e1052619947018611160619fc59c48038bc617947118da31b620c9c0f6875f100a1d543b0cc6303711c9602186e10dbe2c8c590867f0cfa4802390c3d9078e179412585dd0b96178c2368c23079e0d643838c331a52327458584511b26343c6ec832f24e5034e2f285e317860f641e3824b0dca1b8c9698c171a8e2e0c61980d30a7a1ba66b986c78c262adc60085fd1779034e2f28da3045208b46d880d30cca113e8b28e5481a7308c6d885e51b46178c6198b830c821b9437186df0bb2172c333828f09aa140463180d305872adc55c85f71545034e56d8c3b0086047422786c7103a209c40f87d50f0e1d3c0be8295064e308c68e8c3b0daa023409e84b1096a034c67980010dd21b9c376880510061fc439287210ec2039405f81eb06e20b0a56dc6e30dbe2f9c56d4db18bca368c2f18c3317061b8414986651c06318c54f867f1576466c1f08aaa98c7073c6bb800718c5351e2f28c1707b20f1c1258c230bc61b941e783590e0e2e0c6198c9d046214f46c38d73065e184c5ca4c9d8dca1b8c6d18d1d1bc60cbc1648b4f969a17ac5a74c179cb208c46d64bc387b20f1c12586e10dbe336c6698cb5198a482c2288b23164219fc537cb35199d191e44486e50dc2327453785e7186e191c5e18c17038a07046a38293051e0c9c6d891a5168e182435f81b11aed468635f861e9b634a2c59a8e529a8f1b7c2ec85cb079e0f1c1ac8db10a0e351c5a486bf0dfe0cbc6ec8d0908a2337a6a3d28b1a8e37b26d8c181010e35be2e983cf027e03b402e80c113c1351e71685d90b96141c69284e3059a2d7a60bcc370bce17642e583d5078e308c046850714ca0be40e18c331a52305c35f8e029a534a2c5854a658dc61b7c5324bc38c8e179c72f8e391ade30cc58581c51a8e0a4a585c6e50dc62c7c58e85f71615191e2f386e30dbe17642e58227184602342838d291b62191c6198c170a7a1afc60380810bee2f0a60bc5e70dca1b8c7118d1d09c6468409e84b31c8214d45e58c170bee30628d0c5e70dca1b8c14981c31c06466c33f8ba1174617e454f519b8dc22b2c8ef8bd09c072f9c96546478dc61b7c1e783c706b21c1c5a4853d0d7e2a4c603864717ed2d267118d1d1bc6138c19782cd169136c62f38227184634a471c8e571ade30cc6d88d47864e351a6d8d20d0dca0a4c0e18d730c2619fc5ca4d738dc61b7c5f38c069adf37a41978d47966a393a694c5cb0bb2141c37286df1cb2397c716928b1a4a138c57acbf70c262fc2537c88914de3272532ca651a5219143218af49a531b7c3718a651526191c5984cdf89c62fda611c181011929be1ec83c7049629bc02192d1184634a466f8b8317ca0c9c0f687610fe21dbc5a386bf1caa49bc6bb4d2987b20f1c12586e30dbe0f541e7835905ee34a4698c6bf01022cf42fc8b83150534a66d18de305960cbc5774c2387b20f1c1258a6f25a2010c72b8c2319be2f9467ac32719e347dc0f64cdf80861b943708cdf0f4e1f243b291fd03d1308e37286df07aa0f3c1e3835905ee37a41978b0916062bbc3088b3518453396303860900d610fa3ecc8050fb1337e2988af719bb112420c4c799cae08c46d44af9a3e206f2537ce591b5a08c41ec83d5079e0f1c63c8b8314dd2bde046813d188529be72f8dad0dca1b8c1ea83c71bda0bdc1658af915ee17e45374c9d8dc61b7c2ee85d907b20f1c66d8c2d19a6335c12786bf0102325c905853d196a301c2f385f708062f0a64bc0810dca1b8c37086df167a2c8c2288cc519aa17e46678a83253a1822646c5d90b9612cc0a381810a0d306e60d867f18392ee60de8755100a1d7c0f481fb177131e66bf91a31cb9310e1ed85d307aa0f3c1e3829105260bf40c08c43010d317e6b781cf000e317a621c13f00ba2702618cc3115ae17f45ee4c338bba17642014b358dca1b843038609084e07ec59a4c239b3e393c1658de096a31b845498b4b0cfa2d425fec4dd1bb91a06341868100512f961ea83c70526051c0c082fc97bf35ac8d18e24968f1b8c36f80810bde17ac56d48898ba6172c1ec83cf078e0d742b288890a2637446e08d310a7637245a385e70bc6092c5ef8dcc968f37246e086e10dbe17742e58dbd08da11445cc8bff116719fc5fe45138ba6172c2b283cf078e0d7437085131c7a350419988b318462812459ce3707b20f1c12581c10bca2f9437f4513879e0f1c1ae86e50dc20f640218b471866181c304842724a207ec0f487650f921e9c20a91ab0a2622cc29d824b08a2179c69e4c33968e174c2e58565079e0f1c1ae83d91866179c2f1824b140a310c35f8e4e98672d1c2e985cb0aca0f3c1e3835d0bba11b463c8b991c92114470f4bdf8d7e28125a3c043079e0f1c1ae86e50dc20f6472986070c12109c92881fb03d21d943e487a7082a144c5a3928a911336e411383cf078e0d7437286e107b22f7c02188890c0e1824213925103f6144c3d387c90eca07ac3978c33234631ce035821a97bf174c2e585651c7a))) (q (q (ReplayFast.packedGroup 6 0x34c18587fd170630cc44482bd05da19945028aff1c262a645ef8b1594f21b9436f8b0515aa11241f092cd0c222c42582cd0309be366a56ac1bd0eb61d743e487850f3a1f8c1f3861d0bee17ec56a4a798dca1b8c53c4a999c462a647204aff98662e0c9698c1722c62a64118853d1a06137c1f58a7123361e5c33e88050f62129a54ccc331706347426f8a71233619fc2278d08911330cc5c183d9078e092c37286e30dbe17642e58667029214042ac8e1325a229ec53e8889166d29f62fc85fb162529ee37086df15062a0433e8a7a91972cdc53e88898bfa2c423fec5dd0b96334c65a8475198a08c421285310ab233343fe82bd05da06f4654875b09be317a3fecccd0dc61b7c33384d50df622240dc430b87b20f1c125844301a60f6c2ee85d90b960f5418582fd0ffa0604042881d09fe2df4077481d8ab249da3fec6df0bba17642e58cdb19a632d466b8475198a08c435f84250ab2333427f84dd16610c2e1ec83c70496110c08c80d30dca1b8436f85d90b961ff440e81490a0e232c1858a651c5234845028e4509be2cc45958b2f0c2219f48ed4a058ab212ca185c5cb0bb2141c37186e10dbe31e4969853d04621afc6818ce509c60fac5fb87970836201425987b122c6369418584a29197172c2ec85070dca1b847118da31cae347427182d115262dc45ba867d16de156472084a70f6220143cb875507d217ec0dd481d8bba17642e58cd3196a335c23a823114ca232c21247fd8bb2172c66d8c171cbe299428381498302207404241198886034c1ed85dd0bb2172c1ec83d5078e04642f385e304960bdc0a4872108ce10942108c230112156428187fc8e430f1c1ea82f719a632d466b8cbd0d7e4aba0a4c5e30bce17642e58cdb182e397c2338a65084a308c2ac850282330f3c1e383590886034c36f83d50e4217947098119038a0be40a48cd319ae32f459986bf065e2c220a4c5d90b962edc27f81488233034c22183cf078e0d643908e130bca17642e58b05023228145db84ff16062bfc0e08a990d7e1bfc538832f17fa376254cc5d90b9613fc37286e31c5237a47228d21065e137c5d18a990bf22e8257fc5d90b9613fc5328b151c52391469084df15fd28161ec83c7049e281466b411981a6110c1e783c706b21c847098b050bca1b942ec85cb044e2ccc5db81c709fe2c0c08c86bf0c2638a46f48e451a420cbc26f8ba08233179437286e107b617742ec85d307b20f541e78a93257a181c30484370806086c91a800d03aa045c4f080af18ae0462599c5dd0b9611d465e832f17292c162f285d90b96334c5a48bb709fe2c0e0c080f494e31b8c36f8081184a17e45664721879e0f1c1ac84430dca1b7c2ee85cb07b2092c5cd8e130bd21c843328707029232d423a8cbd04620cbc5848b030c222bf20a4c3db0ba60f3c0a4472181a6110c1e783c706b20f641258b9b1c261b943718721162a2c1458185f9170629c258ac6e50dc21a041978b150cfe2ce459986111642378420d8606962b1b8c36f85dd0bb2020459e85f716291c8636f86e30bd2199c0698443079e0f1c1ac83d904962e6c70986e50dc217642e58231196a361c1978b8d0c262ecc33e8ba90ab21c842804a058bb2172c35f8a6511962812646c181028d2c562018b14976f15646464b9b87b6174c1e78cd31cb22e6c5db86650e0e05260c0813f010a03bc02e8148976f1c8464e4b9b87aa0f1c17b87211691110e1e783c706ba110c7098bb71a0a34e419985e5173534162f285e70dc617642e58e231cae2234619829305d2070c2838d1d0dfe2a7c2718b4d0bf22e8a5dcc6391ca92ede22185e51c261cbc1e783c706ba381c5cdcb9b0d7e383a5cdc6e30dbe02042f58bb69693395c2ec85cb0a0e2d225a6c6e50dc617642e58bb10c8a190c5a68ba105d2141a53ccb2d14f217e45954a9d8dca1b8c5d88645169a070c2f98a9c88870f3c1e3835d0dca1b8c1ec83d504962ee46828443173534266d18b831866318c54f44438666110c6a64d0587b20f1c12583cf06ba1b9437183d50e5e2e6e9688b05160617e45ad8a70971b1b8c36f85dd0bb202045db85f708062e325cac53d0dca1b7c5ca861317352ee61ec83c704960f3c1ae86e50dc2355472c8dad182e00fc682872f05260af45dc4d058dca1b8c5828b0322d217e48c84cf387b617742e985cb07b20f1c2338425084202240468563032613e43fec3f500c21ff23b3c7670d121e144064ce58dca1b84303928c95df1b9437186df15fa2c245828b0315de19143088e5699bf0f6c2ee83d901de021c5bed2d716af007c0574b55900a4972546c6e50dc62a345be8b550bf22d5a62fc7c90f6e129a62dc287052a310631c8da495531bcc16582d11a112a3e2f68aa8951b1b943718a8d151e17dc5424c3b87b20f540d781da9113073c65880071881034e06988888dd330cc3748b0a9787341437283d907aa0f3c1e392290e0e0b245498b6115e1222637286e10bba174c6728dc6903b0f6c2ec83d5051e03b4063801f0235200e5b88a890bf22dca390c1811ade0212069c88901a6332471e8e370e42179c2f28c371c761afc401881d03822d1a40ece3b1c2e1b7c2ec85cb1846344c28384e31661200e71d8e170dbe17642e582270a7a308c689850719bd1c8671b86e50dc60f641e3824b1b2e08c439085e31706) (ReplayFast.packedGroup 6 0x36b46c38d2d06622d3a5dbc4d503f2089c0de875b0f921e741f483f717062a325d9c67d23812e868da84d2971b1d54402876d050a0a545bec6391cb92d863cc8b358d7e2bd63f887db0c3d29c65388ba11c5129c65ba8b8c94df0f6c2ee83d9030203b45be80848fdf023c3c0ccb12392333a389c4a70f6220143cb875507d60fa429e85f503711b1e2988535084a332216bc6e505ad164e37286df15ea2c6216bd1b916c22a4a069c2272371023e37086df079e0f1c0698691011e32e46ad82d70bca37342f38dbd1b921b7c370868f0d2217642e5855d027a156c61b8dc509fe023426e81c514e10b5e36f86e10d1e1a441ec83d5079e0f1c91386ef06a604f491482d70bc6092c5c18dcd05ee023416583ef15190b5e36f86e10d1e0f641e383d5079e489c377855d1b821a441a985dd0b9636f41258dc908da11446118bc2811f034c1ec83c7011e179412585930bca178c36386df0dc21a441a986ef1b46364c696827f05ae0af41768665160a1fba16bc5e3186617945c18adb007e364c32086df0cf61b8c36a85d90b96199c54684d50a020e5c06b82d70f021e4c41486c30b3e461a363c6df0dc21a441a986ef1a5a00fc6d18d930d1e14c419386e50dc617742e5855708da365c5c18c3308a22b6c36391f48b270f641e3808f0bca092c2f186df0dc2034c34883270d1e1b8c2ee85d90b960f3c1ab855d0ab611b42c98c230ddb1c1c28086668b27334c6628cc908a229ba047c0d3011e164c376871295ff1b8c36f8081184a17dc5e94a718dc602340e08a71159218445af864517e52b2637286e3183e19145b846ed8bce17642e58aff09fe1b7c370869106a61a3c29886e318662cd43768bb1038a070456d8a8d0c922b225d8c5e715320ba40e18b9b16ea2e8670d84e11a1d2e6e56d8a790c2605aa5bac4dd09c6345a0b5c6e502d52a6637186e10bb2174c1ec83d5079e0a3c0e381af15311bb636f86e10d221a3c1a98aff0b96174c2b086e50dda106c8f246ed8dbe1b8434883531aa200fc19386ed00412cd672b8e231c82352426e803f250d1bc63788000962b0ba407a4aff8dbe1b8434883530bce1a3c29883270bba172c2ab846d1c0e00841138df9008607b43b287c90f4e10642288df480430f6c2e583d907aa0f1c046808903260ba414781c7035e00840f146ed844e00048c4917d0dd92bde25486371ca91c4e6028cd48b27023c2f386df0dc2034c34785310d220c9c37286e30bba17642e583cf078e0d5c2ae813d0ab611b427f85931866337c046870703822bfc3898a8d15b619243228c1f0c222fca389ce3b1c7238a47228d210086191e26f91868b2717642e584ff0bba11b437186df19ae334c6628cbd1992333422884dd17e62fdc32291c0811f1b7c37080d30d1e14c4348832707b617742e985cb07b20f541e783c7162a092c5ba8647166a0d4c3778d2d1b5200fc57b856108ce10840468089084e05b404781370e7601843ef8c81015e1c4c02b80050b252bde36f86e10d220d4c3778d2d0d1e1b8c2ab8d9717062e2457b828b18812e261ed85dd0bb2172c1e3808d0112064c27c83f50046103257bc03f0dbe1b8434785310d220c9c37286e308920fbc1f991f5151a2b6c309864915ed2cd61ec83c704960f541e782f706ae04f40468b8307de0fcc58187b58de62a32323c6df0dc21a44347853116ea0c9c32383530dde34b46d48d93166a365c2ab8d9b09ba129c3da87df0ec6462429e91dc966b00fc22891f5166a4a32323c3d9078e092c37285dd0b960f541e782f706ae15742368c230de62a4c5b0864715e238e471d4b75864e0f541e38da31cae1bbc93a83531c820bdc6f182cb238213542708b031a392aa63778d8e8de72aa468186f3059a361a58ac6df0dc2034c34785310d220c9c1ec83d5078e092465a8cd70dde49d42ae8353199a332461682f7197a334c16591c10462325c32191c681a7034c6dc47ef8dca30cc5c18b1515b6184c0b5444395b61b94371830b0cfe2a7c5d885fd17110c2e37286e30dc230c20a4ca7b14fa187208cc6e50dc206dc3098ad70cfa2b3a069c0d30bb2172c22181190616179c2f28149057a0ba40e18507140a30cc70987ef16df2dbc56d867d0d7e2dd48cd4b8d9c8a137c69049c1a4060faa3f7c5cb0bb2141c7118e571c822b6c26e919b0cfa129c3d888050f2e1fbc1f487fd8be2193a0b5cac723be2f320a4c30b0bca179c221811901a60a3c3fe8c33029207040b58a051606384c57f89c10a622dbe5b78adb0d7e2dd67228d2109be38a256dc6e30dbe02045f38adb0bf62f8a5b7c6e514e21afc7148e45094e1ec4402879707d60fa430891df158d27061ed85d3079e10942118083028201a44e04b338d12201c2534aff8dc6388c72b8e41151a13745388ac98c8a2b248ef8bce95ef191460f416b87b617642e985cb079e13fc2838559030203b40a080c725ae05aa0a4c28f0bca179c37186e10bb2174c2e583d907aa0f3c0a481c70a0e06bc5028a9983c60014265863705751ff618585e50bce110c06986df0bba17642e583d9078e336c669824f19ae11d466286bf084a156466684ff09ba299429e8bf68617046422180d30dc61b7c1ec83c704960c2c2f187fd19b6334c65a8cd704621afc444c0810bd62cf23fec5e308ce2bdc212430b87b20f1c12584430232)) (q (ReplayFast.packedGroup 6 0x17742e58adb0d022f0c221867f0c22113c23680830bde051a227cabb0bf62f0208cc08f0232052670f91c91ad5046604781191ca60f641ea83cf078e47246bf41198dd6023c3f781190bd20f6c2e985cb078e05242b2844f0be6199427d84a90526064c3ed86e30dc218dc72547db8dca1b843038609083607bc04645f38dc61b7c1ed85cb078e199c17681930d0217be6c78c3317061b7c3718667057a1b943ed8227037a1d743c287e30bde18741f08aa70be62f6a2f7c6e30bdd1f6e0fc91650fb6106c04647dba4da392a3cec44901191a066198b830dca1b8456d868123362e6c33f88111785113e04786eb0fde052408c86e30dc22bdc185c6eb0bd2113c6198b830dc617bc221416b8dc617bc0b541498bd204646198b830dca1b8425984d50cca0a4c185814903de47ea0a4c42508921b8c3ce83eb0f321fc43ed8b9902911e767248797a39235da185c1190bd212cc332829309aa30cc5c186e50dc21e5c11381ef0c1239246cf879d15b618441858ace8f2f17742f485cb08da0f1c1ed8119096613ec0c9808c82331b8c2e985cb0ac604647168e1b1a7a14e45c18c33151d04662e585d30ac617a437186df170604646d68e471aaa1e5c26a84df0cce0bb469247979cb230cc2ec85cb0d021994280828f0f2e38f421284230892461c0198ca3086e01ac53d81f48f2f4a2c3cb468195b61b8c36f866702d60af4309861115f104666198b830dca1b842ec85cb0d021354332850105260a3c08c822703de182453d8b5715b62ae422886111c62350429c8ace957339046a4917b1c6e129c020928494f70f6c2ec83d5084a108c0419209254a03b208cc1f503621c1c212842300d611243718ab9023229ec53e88ca82332b6c546861302322b3c6cd85391a592ae66a48c9b0066461a383c6e50dc217742e985cb07b20f3c236808900be3194112468198662e0c37186df0cce0af41768ab9084a112456281f90e0e089c5828ba51786110c34085f718092b1636f86e30cce0bb415e8ac5160a307c56a8227174a06f43ae87850fc617b430e4ad595aa2e665cc8acf0c262b6a5cccadb0c260c2e33e830a958b1b7c3718667057a1b943708bcb158a2e6c11381ef0c122be46cf4ac59c82352429c91df15892ae61e385cb07b6064c2ee846d17de2c1460f8c25044e2e640de875d0f0a1f8c3718ba50c3a17dc2fd8ab8984b17742e5846d01192ed637286df17692fbe5e5919b15b6477c33e8ac497a71b8436f8bf517ee19f45f74bcb8dc21b7c5e98bcb0cfa2f425d2d1e903791c1e37086df0e0e1a045d3867d17492e662288e3109be344a459c6e10c3e2e6434088b2983f390426f8d1c96c32d841f54c1b8fe21f6a60bcacf17ae30162fd8ad097cf00dc8f54be38a6e47725efc3d907aa0f3c1e38d7e976f1afc3444a8f959e17be2f585ef151d2ebe0208b8d8a7610623cbc041230d1c4e2fe8c008e0f1b8436f8c1b173d1bb631c8cd48dd7023c3f785e90e0e1bb43898d931bb2386c3758b8d03021e5a375cdd91c361bb43328b8d03021bac0764b8d9c3638b46ec86e50dc6174c2e583cf078e0d6c2b18bb71a791c4e38386ed0dca1b8c37086df0e2606045c6866701de0af412d8b4f027e021419381ef044e18246cf91b91bc12e360c086e50dc213543328a6f01da089c12d813f03de18245a7808708922d5e6cf879d1c912d3e96b83db0bba0f645ab479781de1bae12d813f02820c9c29886ea84b74b5c12d47138e0e1b9437186df0ba6172c1e783c706b6158c0fc8227169e0af433384d5171a1c4c6d18d871b3634b429c8331094e2ea45d58baf0f6217dc30888050f2e0f8a389cbdf1bc634d43898ddc97bf2f7c3ce844908a210947188d410e2714e4389479d87d61e643ce87f10f921f6c3ad861d0bde06e25efc6e50dc6352472083310a72129c5d48bab0f6217e48c74b8d89aa0f3c1e3835b0b96174c2b18e471cb22e346aa4bd587b20f540ed91c91ca52e366d683d907aa0f3c1e38b8318662e3454f81cf1afe001c6364b8d95b62e34567812f0a6e461c71e8bcf88921092567c6e50dc62f5461485fd159d2e363088713025e461a5a7c3cf078e0d6c0fc82270b96174c2b186e50dc62d3c5c68d871b3634b45dbc53906622ea42f58baa971b1b8c37081bd0eb61f243db8b8d1a6a377429c84a5096a18dc6f24b8d837a1d54402876d0dc61b8414291b9052a0cc431c8d4c969f0f3c1e3835b03f2089c37186e11b5a37b45c681bc8ddb1b8c36f85d90b961bb2383c6e30dbe2d3c6c98dd9176e1c1c5c18c330cce2a3427d82c91a1d2ede7168dd9079e0f1c1ad8bcf1a792d3e37186df169e2e0c61987070cce13ec5468bb717bd20460f7881091971b9437188ca97bf367c8e48d58976f2f8c1648d1b239233fa383c5dd0b9619943838a05030211b466f4b4f8dc61b7c1e783c706b607dc0fc8227169e199c15e84af176e2f9c6028bdf18662e0c0de875b0f921e7456d84430c2217b41f34c059b5a35546518bfd806649e25f3c5d90ba608240048ba0976f0f3c1e3835b1cb2378c5e78d48969f0f3c1e3835b0cca13ec5a78bb71b5a2f7e6c38bcf1a592ede1e383cf06b62edc5ef8be39bc247246af4bdf859233ec5e7c33117871b8c5c18c33153e110c2fd8b8b8bf22e2a5dbcded059234925a7c3cf078e0d6c37286e3176e) (q (ReplayFast.packedGroup 6 0xadc264816901a91a0634081190bce179436f86e100421a44193808f06a21a3c2988029057a08e40e18c33048607d4007820f01411a0604780210dbe1b8434881190bce0d441218c330bca00a40e183270d1e14c415e823907aa1b8c1e78005056a18e42ec85cb09fe2e6c6ff8e248473395c7118de323a63902014c5cb011e008436f86e10d220d542e9868f0ac204642f285e70bb213fc12181f507b60f641ea83c7038e06b40f18025005203cc0c940a18bb2172c27f8e3f173500a60478119048607d436f86e100421a3c34883d9079e02143ed80a10449008608c85e50bce023c2ee85cb07aa0f3c1e380210fde090c0fa81f906b600a411c82f90302308c042881d08d908e62f285e70bb2172c0e38a6f035a141c5028706805300841e783c7011e04643f7824303f20d6c2f285e70bb2172c1ea84ff00520be40c0806b81de2d3c0424029823200843f7808f048607d42f38c3303f20c9c1e783c706b601ac2f285d90b9613fc0da81e507b20f540e38b03035a078c0088025000a0ad45ef8c6900522992035c5e50bce17642e584ff1cb2395c7118de31c82137457f806b057a070c8e0867d233501ae37186e107b20f541e781c7035a078c00282b5177100a635f8aff152600a45ba82cd1a1d00860478781047204642f285e7011e1b8c37083db0bba17642e583d9079e0f1c12181f503f20d3c010846d00d6106c936868105d20a2c28381930c7212bc04291b700be0892340c3d5051e071c955897c80d7177408c85cb0bce023c12181f9069e008423681f50ba6108c035844723920c2e1ec83d5079e0f1c6b342398232023c2e985cb0472158c1a782d383f207141494239823217942f385d90b9613fc36f85dd0472336c6628cd308ea335c66686c70d7e137460e4239823217942f385d90b9613fc04786e30dc2090c0fc8a9918660ba40e1828b1c2618e411c8b6f1cad08e62f285e70bb2172c27f8bb11ca900a636f86d500520204549871b04ba0e4c0cf830504721dac3f4878d0efe0ef4169836f01ba2d1208cc08f0dc21b7c08c869106aa2aa212dc5310616366a0a4cd87064e1b8c3708c5a823304642f1808f0ba6172c1ea83c702920bdc3778b8304b60b5c25784b30bde0fd4340846716061592340c3c707aa0bdc3da45ef8bb2174c1f78751000e00145d042d78bc60f1c1ea82f707e213e43da425b9706178c1e383d505ee1b9437085d30b96096c23384250842158c2f786eb1cbe395c6d48de90d021bcc16b867f16fe18445b2468183021a02375c5e3078e0f5417b86e50be61afc6d68ded05962a348e383f10c8647145b845f38bc60f1c1ea82f70bba174c6d18de305962a3493d8797088d096e5c185e3078e0f5417b85d30b96157c12d85f31cae36a43758b0303020fcc340c087169e03b22f9c25b0bde174c2e5855f0bc60f1c1ea82f7060e36b472c8ded05961bac54683f116050c1e35f83068bdf178c1e383d505ee2b6c54983f116061bca183cda31bc6390471b82cb0be5096e2e985cb0abe178c37183cf078e0d6c12d8e5f1bd2354454785ef06622eac2fc8a9a84b70f3c1e3835b0ba6172c2af85e307aa0bdc12d8dad1aaa391c71e8ded0a6e0b2c408425b8bc60f1c1ea82f7151e1a0439087b68293096c0a48e1284b704642f18e0e8293381c55c85d30b96023c08c825b0aca2b141ec83d50d7e052466791c903b62d1a0a4c25b0bc617642e983d5078e119c679842102920bf427c84af07ea49ec3a883071169052637286e105260a3c54981ef0c122b240a4425b87b20f1c1a7825b155d2b261ed85d907aa13e40799209253e12ba12dc5e307aa0f1c1a781f90526310c17e83f3010603bc12d813e958b178c2e985cb07b20f1c2b1855f069e07e4128846718852ae608c85e3011e0f541e38ac5157212cc1f884f905fa0a4c1478c3b159e36b472f8ac91a492b3e08c84b307e213e456785e307aa0f1c17e83f3011e2b4466b8d2117122a340f792a895a31afc56d4acf8232178c1ea83c705fa368c72b8d1d17062b261688a8c9573023c08c85e3158a1b8c36f8ab9084a0fbc2338cdb19a6335c6668cad0d7e14e40408c2f0bee2f6255cc08f0232178c56283d907aa0f3c1e38ab91cbe35547238e3d170614dc3db872110222b2414581f7036235fa564c6e30dc22df255cc08f0232178c5628ab91cb6468c6bd4ac587b20f1c1a781f917ca094255cca7b0d7e2a3c5c187b6951f2a2c9518d44951714e429a8d4094f739548d18d7690231b943718b7916ee17e454547b78dc61b7c0408c2f0bf22b4a390c6e50dc619243228c1918522b441f885fb17ad1bbe3908cda8dd70f1c1ea82f70de62a4c2e585d90a061b8c3758e5f1c8e34942708ac916e617e45ea8a888dd72a4c37286bf1bd2391471d85350d022ddc193861323711a063708a9316a219fc5bd45f395261b8c370853516f62de433f8643238117be37286e1010230ac33f8ba882931b9437086090bc64aa468d4119811e1b8c37086df02321a44347832706a20d5429886ef196a361c69681490aae366c62d830b8dc61b843b987c90f6e129425a86371b4905266d18d93064e1b9437085dd0b9611b46cb8451008210643d287df0e7604dc0b688110119046604781491c26023c37587ef0bd204641a782930cca0c2c1a782930cca30cc5c181f90dc2) (ReplayFast.packedGroup 6 0x38a238dc6e30dbe395c7208dc91cb2378c19791c1174e19145d146e98b96018c2ec87a28b27008403185cb0bba01c423a85d90bca13fc1ec83c70142093c11c80290e361e040e18a988473179437286e30dbe2fc45fb8bf30b26395c32285f916be070c55940a18bb2172c03185e509fe008403886e50dc21b7c1ed85d301421a4434783550ac2499c227823900c617942ec85cb09fe1b7c37080a10d220d542e9868f0ac20f6c010807124ce113c04785dd08ea108437281f5240a1ba429e8893112a01d450446e98b96008403880630dbe1b84050869106aa174c34785610bca176427f83db24ce113c538808f0dd2070c07a46e98b961774010807108ea1b9437186e88ddb0b0c3b08b0a889f172c2ee802100e211d42108797005b008403881f5005a48143aa8a4500e622e2050c5cb0bba0084038806308ea179437681f903821ed4050808f1866110c56d8611089d1ed603186ed03f207042ec85cb0f47179427f87808e271b943718bf117e617e455946ed8bb2172c03185e509fe1774010807108ea1b9437086ed14e230cc04782390dca1b8c0fa87a303862b6c383853d0c262ed438982c2811f023c72b47a387b20f540e380f3035a00940f146ed8bb2172c03185e509fe1bb43cbc1c10f0330cc0b546fb8dc61b7c5fb8bf316be191472746ed8dda0f3c1e3835b064e17642e580630bca13fc2ee802100e211d40fa86fb005210842129205027a00b43aac07700f221a237dc6e30dc21b7c5fb8bf317ea164c72b8de31c8239643228bb28ddb018c16980e70bb2172c03185e509fe1774010807108ea1b9437085d3069e158c21280290eaa1bec0f786091c7e1bb472946fb8bb2172c27f86e10dbe1bec5918b21163619f405047558b96174c2b185d909fe1b9437186df044e1bec0508a8f17f62fe45ff86430c26395a37dc5930dda3962031c02100c61bac03883c707b209446198b830e0d018e0108071078e0f641288c3317061c1c2f48063170630cc36f86e30df6135433382bd004201c41e383d904a207e4193877f046e378c144876d100a1d5463181ba8df7008403883c707b209440fc80630dc21b7c3c0868f06aa14c49498d931b361bec8ed4781804201c41e383d90bd209440fc8063079e0d6c6198b830f021c1e37187068f03008403883c707b209440fc81f50efe1d74332816a8eff01c41e383d904a2172c2ee84750dca1b8c6d186fb176a2b6c16187618c261c4a3aec5cb0bba00840388475151a06dc161802900ee01e42108425240a04f442d42c38dca1b8c16144c989923732390c6e50dc6200a38dc6e10dbe0f3c1e3835906ae157434746818dc62e2c54f444f88861b8c370844f0cfe144e54b85f9172d028671680a11cbd08e60f78680815b06b40ed4063804208e4375806309aa2e0c05685130df7364c22c8da28a27172c2ee802100e211d401484250a62144c70d86fb103d144e01084591c821bec3b040ad80421bac03883c707b209442e585dd08ea1daa031c0210bd208e43758071078e0f6412885cb0bba11d437286e30dc21b7c1ed85d30cce0af41768197005a02b40de875d0eaa1e1440287e30ebe1c6c3488513028e04fc2af842100c61dfc3908e23112622223bfc6e50dc61b8436f8b1d16462c7c5908afd0cfe38b42fb8ba48a271b7c37086910b961774010807108ea174c2b184250a2600a46e488b31ba11c6e010832722ca1c6a390c459183d1c6e8ff8dca815b2c146c9402d80e21b9437183db0bba0f6458c8b2b165a280c03a889114f217dc056802d161d08e60108071078e0f642f482510b96177423a85d301ce07e41a78563084a00a411c866517061c843b54239804217a42e585dd00e211d42e980e7078e0f6412881f9069e158c21280290dc61b7c33391650e360bb411c8b1b151e397211cc2391c4608dc6c94239960a08dc60f4029847200a4711476b8dca1b8c58e8b1f0bf229d2390c5cb0ba6158c2ee807108ea1b9436f87211b26368c6cd8dad08b22a2c8bc47218b9617740388475046e388c8bd8e371022114c0db8ab48e37172c2ee807108ea1b8c36f866705da1c6c11c85928e370f6c03892671a9245ec68e816f14ad1c1e4658a7d14fe17dc53946ef869e0a4a376c6e10dbe174c2e58bf717ea2f4c33f8563069e2e42375c6eb045e08dc6e446eba5b2360a36ac1cf14e51b1e0fd81b28d03182471f44c99b8a13746de42b787d645fc3af406387b617741ec80630155087637286e107b20f3c10e821b086e181a11cc45508b2385a08cc1b10521039e37086df06a21a42050c4dd1c8d023e71184dd1c8101ae51e8b1300e622b2014c4531c6d008637186e10dbe023c08c85e700421a44347832706a20d542988029198a32f46698cad00d6155c6648451008210643d187f10ede0a1c14a86ec80d7023c01086df0dc21a441a88029197a0d5408c85e519ae179c66283db24ce1a3c29883270bb2172c27f8ccd09ba470415e82cd01ea32a2014c6df0dc2008434781190bce023c1ed85dd07b2090c0fa80290aae30dc3838089000e082405740298232179c619808f04861b7c37080210d1e14c43488351064e179401482bd038601ac8e480a1047101ae340802907aa04642f283c7011e008436f86e10d220d4417c82430bce17642e584ff00d6039c1aa86e307b6174c1e788b10012))))) (q (q (q (ReplayFast.packedGroup 6 0x840388249185a01ac1f786eb0e0d01ae3a480630c820f641e3802d004201c412485d90ba6172c1e7806b140a156428384b1084630cc38380a1029203ac0a080cf00d227820a4c06318662b6c2ac8423005a1b94370828f151a19140a4821d0c12482462b41498dc61b845f0867d17ad01ae1ec83c7005a0084038824907b60f3c933835d18661c1c05082c300d502866e8822f1b5901ae38386e3088601ac2fb85fb029101ae2218adb0dc61b84050806a843b06c410e42c387b617741ec92a6805b00b42f385cb0bba008403884750bca0b0c7148e5708b205ac04042c3805a179c2e585dd004201c423a82c315b602040148749060e388c35f8e2c860f116470342c3805a05ae2f38c32805b008403883d9078e094401640a18d0217e433f8aaa81031b9416180810bfa17e45de40818dca1b8c60085fb177d00b6031802100e21b9437186df07b607d401680a10bc636a472b82370e0e0fbc3b584551c761084056920524ce224c04040a18dd200842ee85d90142100c3bf40a183f207d4031802100e217742e5823702d64a4c2f48475060e19946198a0500520282183d29318661d720b5c1f9004208dc37186e102d60a2c5dc4239839e06ea0b5c3db004201c40fc834f24ce018c11b86e50dc61b7c2f48d490cce13ec68e816f18662a340db89f913ee17dc4f7402d805a1d8416b864107aa0f1c17e82f700c613e40fc802100e20f6c1a79267047205aa16bc71314c908e603186410dc61b842ec85d307aa0f1c1f984af060e2992073c63909a502b62ac8424811f2bc437186df1646191458f402d8c8207e4010807107b60f541e38761005a0bdc0568da30a7a023c390823906aa0fc49338d2d13fe05bc07a8d02811f368c1f7871b011d02b632083c707aa0bdc0318021046e0b5c6f184af059617bc546402d8ec2190401080e7005a368c6d687210d7e0fbc56d402d87b6008403881f9069e499c03187610c8207d41ea83c7015a00b417e84f902d703bc3a883f4805b07d403183db004201c40fc834f24ce08dc05680e70dc6174c2e58781096600b42b28421240a05ac32192e68f03018c1f884f9151a0b4468e402d87b6008403881f9069e499c03180e70ba6172c259802d08421592056c021046e01c437183ef011e2b6c32180ad18c605223b0c6410bd11d2603186e10dbe155c34746f38fbe1fca376c7df10110c1e17e828b0c72134c12dc0c901dd05ae0a481b7143601cc44f414993f201cc43f40ad87b617741ec805f0155018e05680630bce2e0a056c25b0292008403185e7015a1bac03883c707b209442f186e50dc217742ec85d3079e05ac383876b08aa38ec210927b081a111c003874882d7096c0a4802100c6179c05686eb02d601c41e383d904a21b8c36f8307010217ce37286e30c86184459b43078dc61b7c5918643163d02060408b3d0bf22a0a12dc02100c6179c05686eb00e20f1c1ec825107de1c1a0a4c02100c6179c05686eb02d6135403883c707b209442f18e571b463724532803b057a49e2056c02100e2018c2f383c707b209441ea81f5015a008403880630bce0f1c1ec825103f21b8436f85f304b61a3c1aa92930291096e03185e3078e179c1ea85f305ee0c1c376825b004201c41ec825103f20c9c0b584d50e4229946d48de923721bcc0798751804e1d42390c6e30dbe14f411b8da91b5a1afc0408c070bf22af22f9c30704b6008403880630bce0f1c1ec825103f2178c2e985cb01ce0d3c2b184250be608dc3b584551c7a38ec35f8a8f0f6d17ce6d48d9b1b2e36b429a86bf0f6d0c1e031825b004201c42f383c707b209440fc816b09aa178c1ea8e571b4639042708d1d14f60bdc6f1929305960d545498e5901ea17cc09e8421060d096e010807100c6179c1e383d904a207d41ea83ef015a1bb20a4c25b02911bb6010807100c6179c1e383d904a205ac2f186ed0e3608dc383471b87aa0f1c6d48adb0c921afc5468dad242e0bda376c02100e2018c2f383c707b209440fc816b0bc61b8c1ea8e571c822b6c3218649151a0bdc073834f0dda39646a48539182d05ae03185e707b20f545ad802100c6179c0b586eb00e20f1c1ec825109921c4e1f887068b27203434444c9804201c42f383c707b2094453c416b804201c403185e7078e0f6412883d503ea02b40b5802100e2018c2f383c707b2094426483f10b2614f438346ed80c6179c0738ac48b27018c1f885e30bce0f541e38e571b4629ec17b8de305962a32264c16b004201c403185e7078e0f6412886e50dbe132429e8b2b0c222cc2264c16b004201c403185e7078e0f6412885e307aa395c6d18a7900f2132417b8de305961c82264c0631c82008403885e7078e0f6412881f907b6174c2e580e7069e39642b192671a9214e452b416b80c6179c1ec83d516b6008403880630bce0f1c1ec8251011e1c4c1f8816b04732ed437286e30dda2b6a0b5c5e71b46028663182c2811f0fbc1f9816a80c7008403885d90b960f641e380630bca13fc050824f0472132404782350b2611647148a6503861ba661987068b27008403185e50472023c05084c9046a0f641e38071049e172c2ee84750bb2100c585423987b2018c1e3802100e2028412785d90b96179427f85dd08ea1b8436f82390052109429885930d221ba40e182930e361d5629e845914ca) (ReplayFast.packedGroup 6 0x204e31a8694902313fc077480985460cea402c6f30eb1200e15482908fff03b429084fe8fe713741f447f1a49a1b123f7c2a9051d1f7e27087de8fd30af414447df859a1e1a3edc45100591f5e8d886f08fab1a5434883ab0cf10bfe34b868f06fa18fa17dc2ff07820bea3e8c32d1ba91f3e16882cb1e351f3629887cb89aa12ca3e4c5410a9a17823e3c6950c7e0efc2f947c388321ef691184a482bf05040d2815f0bc11d5629b87548f6f018c3b247b5a50a128a3d6c2d103791eae35e869287c711441f147a7a48e03923d1c2cb07b11e5e38583bc8f071c2c3c14793845e06f23c8c327027d17f632785fd03751e3e11781e88f1b0ff41f4478781f21e1607187270de11e0637b877305091dfe3d484148efb0604042433b86760a423b8c3410ee11dd614280b709451dc61a683dc8ed700343b4c58d071227823b0c3a9032d1d76155873c8eab1064911872a8ea309743c540598122463436780588e9f0ba494847498fa6209a39fc2a90e7b0d4c148473b96aa4602397c2890e0e1ea2395c537094d1ca622983ea8e4b188c3f385c2899b06742664723833a484a350c19d0d411c8693092588e37067490d47198a2a2bb2389c6dd13cd1c4636c897e8e1b0c649174157833a055a361c6d70d851b1636b86c48cd71b6c335469f8db21a7a04fc1a1013d04160cf81048203067c0804103833e040a352c6d90d491a7636c869c8d471b6435146238dba188a385c7d50e9d1a063c286808e0f1e143ba46ff8f0a1cfa37dc7850e551be63c2870c8deb1f2439e46eb8f921ca2374c7e90f591b9e3f487688dcb1ffc3e146e38ffe1ef2370c7ff0ef91b7e40987aa8da71f7c39d46d18fbe1c8a367c7f10e211b36402870a8b871f442e146bb8f9e170a35cc7cd0b851ade3e585c2877b1e3c1de46b58f1a0ef2000c6e700011a0637c800082f7066c0bd417d833605f204ec1a1013905fe0cd817e80cf019c57346798dbe2a8233bc6e113c919d6371923e8ce70de44e1409b8342026a322c49119c1190e370922a815f06a405740a9835202a20b3c1a502cd02ae0d480aa82cb06940b24163834a058a0b4c1a502d1065e0d181968327068c0c9462b8dca18aa314c6e50c51189e37286268237069c08d4115834e045208bc1a7022d18fe37086ba8bef1b8c33c45f38dbe1b4a2f7c6e30ced177637186748bb31b8c3394191834606420cac1a30329174e36f86d08b971b7c367453d8dbe1b32289c6e10d71132637086b688ef1b8435a4471870a49421eac28907aa07aa227c3bd0b861f5c3c844438f0e0ef21edc3bd0f261e421ecc28903da0f569128770879f060404343c78f921bd402180008617106491184a685871374161425388ee1724238424d849a0f0c129430780722d0a16bc24301190b0e29a91da843b109409e808c82d711648ee41498d12487c3d34095841e07da047c243184501f6048807c810345fc3b6406b8a721292031c7c90e3100b627183ea805314e4253402187b20f5401680210bce2d6a010c02d00c6008403886e50dc217742e58307038211d403580ad02d600a418581d5035a182462b8bb51c9101ae1e783c700d6020410e83590b9617740108071060e11d401681c3038217941ed85d907b20f54933872f15de2e546e48e59169203b40128be9023502062e585dd004201c41838475005a070403185d307b20f541e781f503f2020405681ad03c6000c21f80948103172c2ee802100e20c1c23a802d038201ac37286e307b60f3c1e3926706b61d24014816b05862c2c16b808080d700b401080710dca1b842ee85cb07b20f541e783070bce17940e081c308ea0a3c0d781e3004a000c227821b0c121f1c210802900d6110c6bb8db9046a023c0a4406b8b961774038847507b6176493380ed0a0e1bec264806b1cad113e1ea802d060e070c14781af07b2078c00180250526172c2ee802100e2179c23a81c10bca0f6c2ec85d303ea0d3c31f9267087e03b46bb8507089e1d54264c3db00e2499c4ff806b1aa205bc69044438dc21b7c1a98690860f2e0c01642d785ae01cc45285f711750b5e52385f7146504e65268073117d02065248073117901ae37186df00d6469c549406b8c8619245b1402d804201c41ec83c7005a01ac127808102d61c1a040c06b0bce172c2ee802100e211d40318139015a05ac0404139879e0f1c09c802d043a0d6403585e70b961774010807108ea179437183db24ce1cbc5ca86ff1cae2a742898079145a17e44f6413980d6179c2e585dd004201c423a816b02721d24040c029010104e6035816b07b200b41e3802100e2093c383806b00c605ac2f385cb0bba008403884750bca00b41ed83cf078e2b6c040802900f204e429e80ad111a395c933835d169a2a7c2fd8a20843b018c37086df079e0f1c348868f0ab60d5a0a4ce3b1cbe1c946e641399b7a11646e440a1857a0c9c149406b80d60f641e3802d004201c412485dd0bb20f3c05085e30dd6395c38383ef0ed649ec22a840d1c76001c210821b0f8d02861ec83c7005a008403882490dd61ba2035c3d9078e00b4010807104920f54320806b05ee1d8437582d680d719041ec83c7005a0084038824900c61b9437085dd0bb2174c1e7806b0dd617a4383876b07e21324257927b081a001400384d3043604e430485f31c9101ae1ec83c7005a)) (q (ReplayFast.packedGroup 6 0x315c631c3d307ae318a62fcc1d186610441e981a903460f5c01c803318de315c5a48c5f18c7318c632c00703b5318e2ed81a90bbe069c201802e98bf00cc63f8c8f0bb60f4c0d181a50bbe0f5c61e81e10816073c1fe896b023e27ba62dc1a90346021a62bc1a90346310e23380869877332c2ac8caa986f156469d4c339b6a00d460f4b4f87a60f341eb83c5103a156463b443d8836021a208cdf7082200dc01e8c6f001632ba208c5cd0352068c2ef841108da021a208c411087a0f4c0d481a3034a0f341eb83c5010a2d3c1138c3b006e01046198c7f103a31dc3818c75027e2d441938c36986706a40d181a500de07bc09f8d368823104421e4c31986630c221ecdf7008636d2208c1a90346021c2248085044e109c2e685df0a622d3c2368c3b188610f43818410887b002c6b844118352002c0d18b4f010e1124213853108221e848b68d570352068c0428227037a002c2e685df0baa10f404a8cfd059235745a883510ac9310e020803707a60f341eb83c518fe207463b870318ea10445a887a1190a45b4620c2c9037930ee11381a3034a38bc6ca87031a2230ec64880331a7e04fc5a8832724e6376a61dc00b1ad91c0e0d181a70e0530de9398c849867010c01a8c909863320c01b8dbe8e8306a40d1808482af055c0bd874b0e81232e2ed85cd0bbe17544654c2f8e621e2a616c28b01d930ae0398cae985311240434a858346069c4f780d91201225e0d481a7150a245c0098896984b0a2c15a4c1f87a60f341eb83c524b630760058d62809306a40d280490096214260cc36106720be260bc243048e0d5a603c181191a301609f8c018b0227825ffcf0502de3e62111c28f06ee0a4a10fc21f0796088a5fdc453230d2fe618785190206142696f809c8a0b14242e385048d7701cc1cc817e8ae7120c2b986ba97e70c4c9314b6f861e19aa0c7cb6f0526063c1d1819509ea2fca5b7c3a916de06545f9c5ab09652fc610a821106c1198e1d585af0cc617ca33bc3830ced2fbe233842097d3137c2514be58b4e11d25f0c20903ed2f2e5e58be108aa116488a4be1a23a114c88b4bdf876216dc0ca4bdb8afe144a5ecc48f015d2f5e2489239088d2f560e9831b03652f4e289863c979f07dc0fc8207040609041b04bcb9ece3d8c2288f649787123459581f50406082c3164bc18416182a5dfc2090416111a5dcc5c5088d2ed62d4868d0b952ece1d783a503f12d5e1d38b5697170ebc5c54bb1841618324bec5b112f91f0e29a87c2974f27e43514ba586aa05125d1c1f703ea0e8413583609743162c4f04b9b8b0e27825ccc51b0a0d1bfe37f87a8972f1084304842f0c552e5610381f6888b14d42534441888a17442204b918a3e17da5c5c5b30be52e260ec81c6861714d41854b838aae12ca5bec1f906f207d25bdc45508312de637987dc96ef083419f81f696eb15f421f4b71841e0254037837b027600240b34b6f875203ac2d8819696c709c41bc836096bf14ec3444b5b838e2d5e1cf81f896ab34ac0a58ce294f7068c0d38a7a96a3068c0d2834f027d2d3e0d481a316912d361a885629693090c0424b4780761a025a2c1c907ee00ba5a1c4df23b52cf61ac813e966f18243058383166716242644b2d96561234315846d04a609ec2da808496571234137862a963f183458ec6091637124c3154b1981ca0fac589c6fb0f3d2c3e28d8b0b8b5a0f72584d17f0d9a45b41f4801d03761354583c0f7057a03ca582c3a30b5604f40c94aff85922bf68c181ba95ef02bc13681f495e3147c2f745038a3612a42814aef89f612ba576c3210bed2b9e1c386050a252b6e296832302352b5613d80ae95a714b408b4ad1800a000c4f04acf8a5a17da564c557084528c60fa83a103ed207e2be858309610086010881e82bf00840af47c980421f223b8c0210ee11c360108a308bc3008438643dd804217821b0c02107b90d7e1af83bf06c1189e315862704de2b1610281f4957314c45e74ab58a621092559c2c9046e46e2557ca7f14c526c609189b0955300c437b4aa18fae0a2254fcb07161219f45804a9d8b460e749324a998b460e742274a9792c6036446e4a9392b6036c4694a8f8ab60502546c35503ed1d1e380874695170ccc0f64a8389fa0bda53fcbad0242277a53ec32f07b129ee17480ec94f314dc2524a758d7e2cca39bc0390e6d29c62ac84228f6f1edc03f4a6f8d7e192a532c2cb15f129260218786948f010c9004a3d88922be2519c355012928860b7807e9437008c0434a0588ce27da3b3c76703d9280e11b81b893ff083c0fa49f9a5421ae23f6c13f00ba02123f5c23124f11f962f5864c8e270d540fc405980620162362c34f03f11a6e032843e84bb097438987e50fd61fb492583db0fa61a6c36246f98df21e7a4fbc437084127b601a81e893cf184c55349e5862e17ba1dbc1a10b861aec3808731013a0edc08249c386f605a24bfc57b0ac925f61d68194919732fc66085e0917f156c25848bda30a0f9a45dc291051e0c9c15e91729173023404388b584da02ba20ac451082922ce18882f88f470cb43d148b181da22b6290811a913f4a8492b4895a3ee07aa444c14b1112016a449d10d1006453a153c2a7052122462ad84b2911b0b3414448898e1e000243fc6f10da604ca434c1930119207e1bf826907b9207664a8c9307b9) (q (ReplayFast.packedGroup 6 0xef492b873325422bb42de8b9d0aee145405a844f02e604022dec62f14fe15e435145b98352228413380fb1751098e04e81a9034606640d28517133a04841b3886b04c616e42e085bd0a2a143c28c8a5114ae29841c683b30dfa17742fc89dd07b517e62ed81a3061a0c244fa8a0d0c662bb22eec5db07a6068c414881b0d8619042ee862f14c50ece2ed83d30caa17ba1c6c1a3034a0e341c88a190cae1bf2131c1a3133a04840d4886b06ce145c0cc81a5076627d43c586fd01f6297c36e848704c60e3450c86570bf22982131c30d04c6004c1de8a2d0e3e2e4a3c5c517061a06a40d1812110d6098c00983670332177c1eb86d7072228b41de814b0e3e027c243862d14bd0ece0d1899d024206a44358517013a06640d283cd0baa2a7c3c583b3060a0c3c1848a1914c2283407d8a5f090e195c37e8b9f0c82197452b859b0d86209c3e985c3185f18c431f4b9f8bb60f4c2f746578bb60f4c32b85ee8f17267409081a3034a1e2c1c6839114321bf451cc5cd078a19842f9478b933a04840d481a310d61e2c4eec26714711e2e4ce8121153e068c1b3809d0bb606641ed881b0f1628344ee8a6115da18c42e18a638d46298a4eec99d0242068c07d85eb14bd1e2e0cc899d02422a7c1b3878b0e62145c05989dd02092e4e0a5809e953f068c36e8a3981f6297a4eec99d0346048428b81a910d6005451c80110bb6177c206499d8a2e06a40d18199034a0f342ea81a712ca215c1c7899d13be18fc4ee86310c5e265406a89cd06c60c2405b8c3901f6276c1339242945b004c1318c2f020927760d289dc933b06944ce89dd93ba06941eb85df0c5a17ac4ed499d8d3202744ce89b18d2639424cec6990b9a0f144ce86950b95267634c81a3034a259428b809d034e195c32a899d01e2036434a8d22813b17341e2867b0ba602724d7c0d91a3123ce0d481a310c2099c51548e9834606945168123135d237e0d181a5136123560d181a5034e235409188e88f2f026c0a581008e9327740908a608b8704842bc8a628a2f068c0d281a711e6048446f409d8baa0f3433d85130352068c0d285df07ae1bf433f867d1142027428b82670c21145e0d289ab0baa0f3433d8513175a15e41ba81a31452168c1ce86d70332177c1eb851707b620a490a86410b8618463168ba88b8706640d38927035222842ed83d3090e113c28c85ef1755145e0d18a290b460e740d389270352228436b85db07a60664182830f06122d2c5d58b4101f62ea424385ef1932190432e8b9d242a2e7c286874881f7177c1eb862c813b17541e6867b0a26068c0d286fd0cfe19f44d58bad0af20dd451485a3073a069c49381a911421b5c2e681990bbe0f5c3168ba90c26099c2438611153e2e4c3cb8cb108da11cc03885170b861adc22787010e96027407d817e8a2f143c28b8b9f07da2e1a3cbc1a7124e06a445081a3145206641eb83c50496093c0388797169606fc54d8013061a027438086b4996317541e6867b0a2619fc33e85df07ae18b45d486110352228413386130d7e068c51481a513562eb42bc83750b460e740d389270dae06641e28cb104a206d465a8a9b037e2d2c06c83050887110c3bd82d4996b099c18683db10361a92658c1a91142177c1eb862d1752099c0d289ab06ea069c49381a3145206640388c5704861e5c5a58e1d1c9a36748dc8af91bbe036c1768d188f2f0364182879702fd19fe0d181a50d0619fc557467d8346069433e89b1936228ba656c2310f452e3618882fc82930104198853b171a1afc0a44ca9875e09442f285f2994f09a41124bff97fe3e1a651c3390521183e20684970922183a3c7c03b0f1d327618d80cb1937149c08d40eb81d616c40c94c99863a18cc2fb4c9784e602ba64ac0390d01324e01f86808eab01043aa4c6d807a31b2648c38704d2086a3dbc7b703d93216211848908493206353869498f313241be82a3052131de246862a98db11548f54c698f521062632c34f03ed30c6154863c961f091411e8360936b0a4418882928e8b171c2e48744900f0c9c0fb47838912207c2598b0f09610cd625288070d0d05f635386950d220ebc33c404b871e0cd43c1817c809317540d281a30b9a012424f804b0ac2157c63289b5186131960d181a5136a002c6da80431ad926d61aa813e9197092c042404b8096232c22480490346069c29891db09aa137c0778d0a9133089c8d0404b8096315c6f8443d89c229d2025c04b0bbe173446585e708e9012e6c58df11196106c5f7804b19a200c464c800b1ae9012e465841b17de0f5c1e2825100920f4c0d481a3034a069c2988c1d136a07e41938c3716a210f46328c6f1506329c17a82c923822a4c025804711312a0e1e981a3078a069c0768a8301dd31960d181a7006208dc8dc8e33057a0b2464f8c7509fa03c261bcc37006200e463b4c3798de00cc65548cb98b630dc46580311911317e632802e986f27dc0059086936b26d4641803b18dd30ce27091c0969f135407749ef89ba137c68f49b5806a00c465b443d990a00c465d4411841607d2024cc1d0822176c0d481a30bbe317c5a780311876315c619840b114626d421e80489203240406d89ee936b31a42ac83fd188d228e61b8e18809306a40d280491146011c4da4c6987fa3182619c1a9034630cc2088c5f183a2d3c0188c3b1692) (ReplayFast.packedGroup 6 0x146437e85a301360dc41b68155029a0dd45718b41175a18d43028b9d171e02642b9409b824e068c14d8a29034a03ec04e8e09190205c437e839d016616440d38927061e06a445083290db6066404d8ae304c20134100c6b50dce080204dc1270536066407d81a3145206a44508329034e249c05985910db60c3c0d2809d1c1232040b886fd073a146404d8ba90b46180430185b9171e15e4352848313f10a6e05981270b220a6c07d4329834a03ec09389ab0166164414dc5df07ae17ac31585f682e317341e285d2824f02747048c8101f617340d181a5078a049c0b886830ba61bf2093c09d1c12320470881a3034a049c4ae85970352213c07d88d5016623a428c86db033214ec299829b134a120c35c86df08590a6e07d853303460694093895d0b2e06a442788d5016623a428c86db013a066414d87fb10024a843e98487135a17fc30188df12ee1a9214dc12701f6235405988e9061e146404e8e09190217340d181a5078a19ac32085eb0b9626b437e85ff0cf905c604e8e0919023842093c1a301f6048c05988e90bbe0f5c2f5862b145502ce04e8e09190203ec0d181a50536049c46a8329024615c42de86fd0656237c33e83750d3a20543bc86e30166289428a81708167068c3198a0b01660c2414e432b8346069407d809d1902049c19481230b7a1bf42ca86d7035221842b888d50332069c317863101aa28945058515016a0c24195432981f6049c46a809d190206a40d18199034a069c427895d0b7a165c37e86d7065218bc31880d5134e264c2b58515061202dc195ccf70a7614e467684bb02a61efc3dd8c710e6a1ae404b81048653068c0d2895d073a165c2ed83d311be19f42b7832b0d39049e04e8c8101f6176c1e981a3034a049c09685bd0dfa1a0c2ca83910652259c1b4869f0657203c92586c30c8217ba194c1a3034e0694466862f0c6203544b08959016e33da14dc5db07a617bc07d85dd0b8217dc36e8517013a382464081a9034606640d2832902420d9c435838d04ce16f437e832b0cfe0cc4317863114a2283405a830905350cae0d181a501f6027464081210b7a1bf41c683670c82145c0cc832b0b72170c352880f1036492c1ed86c3060a166c50c865d14ad0cae0d181a5034e18bc31880d514a202d467b43299c12190407d85dd0b8217dc36e8517013a32041e981a9034606941e683d7078a215c4b285bd04ce0e3c37e85a306561b0c41088291afe4a842fc8365065225ec1058dce8bf306640d2869f07b6277c184863113290cae0d181a501f6027464085bd0dfa25941c7851703320cac33f83310c5e18c44e68995061202dc14d45f7834606944ed812114bd17762ee85c1175117762ed83d30bde17b45c385db0bbe178c20145c18bbe0f5c31545bd8b9a0f1432985ca8b2303ec2c88baa8b7303ec0d181a5155d07ce10581f28b23068c0d28748897b068c0d380ee877b089c04543b383520694443804f12f50dbe11381f884c7082c0fb417989ee12ca0bbc2670c4505d613384870e4905ce35f865082a710dc21141518e8e027a04ec09d01f7068c0d281431a6d02760d181a502a203ec0968127034e23342e683c5013a17cc32f866101e2258c4ad80dd1a31027604e86971ca103ee2ef83d70c5a068c0a9815101f623a42f58a2a81f705d40d1815302a206940bb80fb02e616442ca8a2707661bf20bac1a302a6177c1eb86dd02e903ee0d18153034a25740a888d50bb60f4c28a850f144a289c1d986fd01f623cc0bc85ef0bee326432e862f1416283c46f836f01660c241cb872282f3068c0d48861034a25742ef85d5008a013c2238a2282ef068c0d488610bbe0f5c243817482e705440d181a502a625742b881990fa61ae440c87bb02e505d63168a2a82e705440d181a502a625742b888d5013a068c0d2895d079a17543888a2f0c7e18bc5128171816a12f20a9c3cd0baa054c0b886970a2505c60a9809d1361054e0a88123034a054c4c181a9109e165c46a85cd078a17cc0b8864111d214645b7865f0cc21fe44d489970e96037c35d415382a605442cb812311aa17340d283d7078a17cc320817111d214645b7865f195219843fc89a900e2265c3a580df02fd05c60d2812311aa068c0d386570766265c07889ae82a706940a8812303460e741ca86fd1472265a0a8c2630bbe0f5c30881a704c6249c2dc8bab0a320c3c2de81a5135606a445081a314520f4c0cc83d704ce121c0a9809b06da0dc40a6815116822b8c9708011002648c454d4153834e249c0d488a1034628a40ba817107320e545fc8b01169600440098bf31535026e0b9848704ce113c1de814f02a61c7c399809b02de04020b9c26702f205dc0b983bd0e3e1ccc3cb45b98b7a098c0d38927034a06a445081a3145202742ed85dd0b720c34182830915362d2c5a080fb0cae2ea437e84870b462bb40d38927034a26ac0d18a29033218cc3188b9d14fe15dc28a8ba68b7b098c2ef83d70dba18422dcc2630bf217742dc81a7124e06944d581a91142068c514809d0bb60f4c0cc83bd24ae1ccc95085c11536004c38c8b9d0b7a17da2e0c2630bf217742dc81a91142027407d85c1090e2ea22fcc1a3145206941ce83950dfa195c5a545dd834a098c4d581a314520f342ea836d06ea2d046178a7e8b83069c49381a51356068c51485db0332)))) (q (q (ReplayFast.packedGroup 6 0x97636c825c9a27051c1d682509a2301fc2988d0f864e05b40a34d098a62051a1bcc37906ad337e353868e8f4f073c57f40238046310a097c539250d04ae8c182c913622eb2094c4df0592337c094812f02561e9a66fc2c909be1bc49438cdf17593416353860c9a070b2c3c94cff841633ee353860899e711445f14ced8d3207ec3064ce584162a32671c2d10f25337e393812d01c904a626f8129094d187611881b90bf6187266dd0f5006e3b9a66bc6d70db21a1266ac53508a22d0a53ac4dd14e932c61078cb08b87173c2e14cd3896a2a6e8d886ed050e2a6c343467d8cfa054a619c2cd1865333e16684e115ed16ee01f85ba8bf317e43894ccd8d4e181a660c4e119810836106833d03ed332629b919c998b16bc29e4cc185a2282a65ec6a719021a4458f8679878619e265dc6bf0ecd283e50781f699731fe43444cb586fa18225a5c6a7169532c621b860c995b083c04a8153086e1a2c3064ca9864e375264cc32f1c6531c61d885f2969718f431c8635169531a610784370c1530e601c8c2fa30646f2567c6a7159e3202612c40107e93066353863c97f70b2c8de4bf9866214e453a4a0b8a6a05cc50584a697d303e40714bb5a37e37523f5c0351d6d1ef616487ea8cd714dc3de866a975b0b245504bab846a07b24e6c2c913992ea6021832f15412e9e30b8688939b0cbc4e64b9f8a6a0cbc5234b9d8d3218325c9c7c109cd2e3e021841894a30cbc01d8a50971710cc2a3842296df14d46364b5b8d3218225a5c52509952d064f2863a96171d6c0dd4a8b807e2a2a57bc03902de2bdc3784b01857a03c23a3c03b0e8d286601c816f14321bc257bc72701c9295e2988a56910f45f40fd888695db00dc7654ae7808600f47a34705a42a05fc382882895c70c9c0fc4ad58c760cae195863883e30d84587834903e12b4e16881ba959f1a3c55cc3a50be52abe2c48446953f18f431b8a9d863a2bc254dc699052a18f254cc32d111929fe19682c922e9298e34c8c3094c30b2493c4a2d88aa28b252fc03f23ee45a252bc427084529468fb91fe94730b243c04a2f846e01fa506c209141e2f8237fc9ff141a025221dc0430dfd10e621c843a945b08d41834a2b87ba1f2426084aa80f707ec02681f5044e01ea514d1831405289e235846307b928962ae81528dff46ac37f813692cb25941444a238aba108a2fccb8b0aba17e23c7c0331d6d1d1e37b878e8a8b1d1c2a88545086928663698136941f07d4506c32701a5282e8e787f493eb0cb48b44747884a1d1c21149df859246f24eec75b0ee6237e46f81bc93b70cc487c49cd846246e24d8c36f037926be1668172935b0ff407c81cf003926ae0e781b88cd7010433549a98082114c64a8c68934f0e8c0c949a588a6465a4cec16f1e751e9e3d38288910f00fc443499781be04da479c03f11e526568c2878a882b1ea420a499380723b424c6c5b50325260e0188f2892f71e2c8eb8be891e71bdc19688f282c7058c1bd8385870a07da39ac735103525de01986f692cb04dc37a877292bb138c1668b1892b3116411a816f0b21249e2ae842491e71d940f548e9897e12aa46fc36f05111e3e3b2878e91ab137445048bba1e6414419691128f4f1e9c3b648a1a3c2128a443c32d03d521ae3cf87b90c59213e26f91d90f1520060e7905c82531ec48e09247025203923fdc2cd25851fe6383880c8f7f0d440fb47bb8a6e01042e046438c861a523dbc4df07d51e8e26f91e117d11e5e1d681928f17137c1f447838a36132a21dc43b07b91de62d3897e886b10d41ee845f08411d2621284210b4a15f42b1474788ca10d233ec4370cfa27da399c51b09a519f62d3867d0e4b174423a45b9833616e2391c2ed25211c7e1d380208dcf04ec3734711873e0d8221ac43108691bf623284f30e891b9e1bd81668dbf1a2c1be84c88db710946428b0a8d7717142e384d28d6b17442eb84d28d473cc479a84511e5d1a8678d8f19065a3c5234fc4af096615ec269468388de169c33fc5ad0965086610c821306c119f62d38b71091e11d2335c537082d197e174828e8cbb0bac1474657866645a232ac327052118d62bd8583084518ce02086808c630af4147462f89da12ba316c3eb1572129a311c351052118462ab8ac90c071e0c21246018a6212ca2ffc537008246ba268c34f0521133e26885cf099d17e61aa86968bef010c0f5436f864e0dba21ac43507b917762ab8ac902a610d417f45c38b8e158a2e0d285094916f611888ba8b731b5c54c4175834205d22cbc39f1831165601e8bfa8b2300ec3db457383362a722b8c03f0f450d962c183648ad300fc65644cd86ea13322b3c043131914ce1208b5a8a33325c57b41df8db21a820bbc48702ed07760ef83d103b9140e2d285028a2f0d3c0a344838af21c4204ec3a5013903ae1d480ea885b149464c439186462b3a1c7c49b15a90e361918ad286db0e945da43698b122b9a033c58700cd0d9e10581b3000e07d45f9828e86cb132c2eb844686570e1c194c5850a250abe15781b2861f0cdc58743098ad217142b3429b89c60fa20b8c2ed051d05562bf84c8824f067c184925681f70f441e58c24816706dc08182d50ef61cb204ec68d0b52174a04dc5790d49026607d809d0352068c0cc81a5034e382464080b3024e164436d8329053628a449388a102e2) (ReplayFast.packedGroup 6 0x1d6a3a0c0490a624a1c6cc4683846245c2027c1a90346069402788650d062b7c02689848d0701cc03b8a40882704e42e681a3034a175420985612506157a209cdf70e061d1c09c8a7b009214c40d185df07ae0f140d387411b7628f43418249196e2a845a78412954306a40d28427009e01bc6414a3d878a0f4c1e6813914f60f5c91387031b7626960d181a701da0af407784d50f4306a40d18085147a021a3a0c13914f61e841eb83c504961d023ebc1a901091e8638181390e8e29ec29885df07ae0f143418249197e1e846c883e513491e8638185310352069411787d70f4246ac213804f00de323a3d0c7a10f5245b4408d1f90fbb1e4c05091fe8faf0124298845308322c043d045cb9b2211be6f091fe87cb135425e41398272374a0e1c3cd078a155c04c8b3d06ad04e60e188110e06068c0d38e0701da0bcc15e81a3034a0f943eb8d3b0f220af43eb8d3b00e2389c24f85cd0352068c2ef83c51c1e14c4451855b08de38ac2e58e211b961afc09c87dc8faf00e45508071064e0cc404c8e2b0a62155c6fc8e1487cb09fc0d481a3079a0f146618b491b762cf469d8357065a026414485310ee61bd46b4800b191e47540068cea87c7176c1e985df07ae102c0f08896838706a40d181a71c0e03b40e181c50109070e0d181a7102203b415e81c3097a1354381804907c615641f28de30e750f9600387d71afd0f8e40881c3097a1354024870307ca378c8c283e287cb001c6f28cae87c70f9466383e319a11fa611785708387204438185db0352068c2ef81a708061fa40768a83038600ba3f4c8110e06378c04c84b309aa0c9c1f4879b2362068c0d387e901d90f966e583e49c1f068c0d281408827114c39491950825381e408827f07a6068c1e281a7097a03b427d82f69aff0a2419380990aae0f4c1e683d7078a35fc1988d269bcb372c8c34a8387a606a41eb81a718bd20460d181a701da2a0c0d181a71022199407748118bb617340d181a710212a0e13f85e715053766298895580924a1a442c7d7050d220e15e80ec90bb06a40d280910296212a028c1a3034e3792027c1a903462214027805100a6217403c888280a306a40d181a5109201e4422404f834606940288075009e2552442c885009e3762442c1a9034a2214029885296a7068c0d38b53122e23ac06f892c96a7381c5a980db1421381e06e80d9146d380e22a8235234137fe26f84e31c85378e6f18df09bf3330c6368e209beb1b348c04ded85920b446f34de987a60f5c0f04de585da03b246bc5db07a606a40d285df07ae069c0f0840b18b2214446b801312d5378e1fe8c529b97378c70a8dcb1c41378e22984591c6937868b787929bbf0f145c64ddd8592379a51ec22714792c060d181a722fe45b41f581bd09aa2c026edc1a3034a04fa6ecc1a3034a261c039895e9ba317341e685d5078a374259ec1a3034a0f341e28a8f167937461ae8565013137362ed85df0815372e228845519851d1e0fd874699bb115470247479bee36d40218747135202623a3cdf71b6a010c0d181a50a621d1c69b813f13530c9c44a47479b6a010c0d481a30e8e37c44d4918d197e382c66e80868e8f36d40d481a307ae0f142f38d8b0e8e092c0428cbe9b93112462d4dc78b9a068c0d285d5028204fc1aa855e9b8b137c9434c6b86a231aa6e0c1cf1aad36f604c85db0b9a068c1e685df078a36f26dfc531064e02626dec15f06b936e614f828e9b63070c14741e385260f0c1d084091a92041c0f14d4d855218ea5c8c3a31a992c4e58983e895e316a4259447788ee18fc2a0858509611636290865d085a0aa45c884ae8a4317bc5788525095d132623b8bdb1b1e144a1c4c5210a4e12ba065c527019505a62c683890992002c39e81689b5b09dc0574da99e9a3d442288f4a8a37146c2c283dc9b4b0e9c1d083c1077e0a4c15a4da3875203cc0c84d9f870613226cec0f3032522ce14588b28b13122421f84410b12182222ec3e108b9366e249843e9b2f0e7c17e4b0b95522c2a6cac5570d2d034614584b101a205126c9c38113c12e6e1c08b9a9b1f130425840e9862a03a26c3c03523011c4618887109b0708c40dc471f86221efc38f92169af71a9c64086910b5215ec2b047d18fa200fc3eb47dda3421afc3ee467397e219ca074c52101d1032e06581169aef35dc6bd85370a7244ea6bdd1450a7644c26bbd051208e14d48224d759aea40a48118535204135d6922853b0a72426a6b9c2e505d2064a5c4c2d9171135be1a1824103f135b617281c685bb0a7c16e828e9ad70aa40d94d6789f6357e17680f48fbb1a2437687dc9aa335441844d5985b235641474b8d85262e341484d5b8f421f663ec91a0870b0e1409f4d5985b6355618d80ec9aa3158c2be84209a9b0ea4149498d810a26340444829a5b620a26a4c2e9038d059e06181669a8f0d0c1a885ca9a8b080c11d81f49a8318f431b8529063a17ba69fc4ef1a7b046c07646038c06108a69cc3fd117934d624b86069a63321493584249a5b0c4418b8638864714b419185ee9a5343b411b90b29a4b08bc11a90d89a47089c3624d21806230ba689c2691a253476117823721c501f690c807c8bf317e44934d1b88ce249a2c5cc850b16111a68bcbdb0c79033603480cd1741269601e89a482eb1b740ba45738dae15ca266c6d90999)) (q (ReplayFast.packedGroup 6 0x318402a8099064e0d441aa82f5189e311c16482890e0e03f462e8c5718b2048e26f886a81fb0a243b991cf008214dc395896501b6247a02ac0550aba371a02acc610b9a17542b0804f188a315c62c84df0352068c0248c29230d01460278c45057a0b241498c4e809f04e402884bd09aa048c07e805507ee04e40278b510352068c0d380ed057a04bc6a78c67005e000c0e48125193d04be09780fd029e30f40058c48829f01541fb813914f62a0a097c1a3034e04e407682bd00aa0fdc53d8a83009e048c07e805502722d4462380330dee1d6c3fa85fc824b04bc0dd4123827229ec4c280fd80aa04e453d804f16a203f46958125029e048a092c13914f6049407e8d56829f1c0c1fe8d90824b04e453d804f16a203f400880550016003463f8b5502fa066207ec04f02722d4469b801100aa068c0d380fd0e0603b415e812302fa06640a78015024a238a0ccc1a9034a069c4238015119d05f609c8a7b1bd1053e07e87030246068c0d3813901da0af40088a7b07a606a41eb812503c2216a092c11f15f9048e02a804f02722d442e681a9034606942ea81a7002e0064415882d0246048441f8b4d106903f602a804f02722d442e681a9034606942ea81a701fa005c0e68019039620ac4168123024220fc41a83510ac6359c6a388430b460e740928d690016003447d41258dae01540cc83fb07f204940a6c74119d104960a7814d089d03f6008813914f60f4c1eb81e100aa049407e86f70eb605f41fe8d6882fb17342ea804f02722d440d481a310b60694423812110e60d44091887d0ac6069c417800d03760af407884a910f202d4674412580aa068c0d281a7002a233c471811f024a002c00688fb023e09244d2807318de052c65241259ad209244d28c2a81fb01240d481a5108e049443e405580aa002402a800d07ca03f46b4401b9bea006a07ec0fd027205f40278b5100e230dc02a800d034e068c09c80ef09aa1c0c0278d71250e14c429c809906a235f20bec13900aa00340278b511a4d03f61f2804f02722d4407e8d3b0f2632aa07ec13914f60f940d481a3034e03f404280ed044e0af43c98c8f17fa3642097c9770eb503f602a800d195d015609c804f16a2068c0d38c1d02fa1c0c07784d500aa03f461b8ccb19561a043dc9287005214c466c8351013103f63c9817c80ab068c0d3813902fa03b415e80ef09aa01443818c1d009e2d440388c3700aa350c6a78681250e1ee43fb85310946193c04c84b50cd20a2c31d8d4a80ab3074027813916a201c461b81a7034605f407784d50e06015467792870a6214e404c835119ed015660e804f02722d440388c370346069c0be80ed057a03bc26a870314f60f4c1e683d7078a015440e8c7f0dee4a1c3ad81bd0a72089c90b8ca080ab04bc0d181a7027203b407780510e06013c5a885cd035206942ea8091029621144158851000203f407f83ed0e121c3c429801b00aa015c23d825f084e10842b0809910ae351c145856d10b221741b585b882fb30741f28139009e2d446478d3b19d6052c09c8a7b025e00441f288d6825f04bc0058003189104be09783e51be104be09c804f16a217341e981a3079a17541eb81a70e06014407784d50f2630dc3d08005000e04bc04c81f70ac607e4112829102fa0aea097c139009e0d446fe804f02722d4469b812f1c211e8609c804f16a2311c63092870a6214e463580988f27068c0d380ef07e6316a3a0c00d1ac50f9609c8a7b07ca1d040d181a70f2632cc01c8b4f0e751e4e3a081a3034e316c077844909aa461c209c033183d0f961f283e90f3e104c09c804f16a21e4c657800b186e1a023c9c3e90f3e32543a0c139009e2d4469b45cb8f3e47cc11c44138346069c44187a08493460c0dc404f983e104c04c83cd078a383c1ab8a7b07ae0f1412581a30fae1d0465785cb0f260f5c1e28a7b049217542ef8045087e1d1c2e68473009d1d062098099034606941e683c5147a29ec3a04a3d800e068c0d284130282172c3a383d307ae28f40f081b2947b0f342098099078a0d5c0d181a7185923ee675814b191d21be539886f002a23ea465ca81157601e44fd45cb8826068c21281a701de172c2e685df07e611d23c9c4130132068c0d283cd078a1d060a083568b97104c04c81a9034606941e683d7078a02141258a7b0282305a209c1a903460f5c1e2813914f6232c09c8a7b08261d0424f87030aae15641e283cd06ba0a4c15e85cb07ca01242988793187632dc66c833310c230fc0028003194a35e4637486187fa1cea3c9c741027221841f28a7b0826127c38185570ab20f141e6835d05260af42e58a3d0ab20f141e6855706ba0a4c15e80490352068c0d386f70e76461c3ad81bd03761e4c03c8077189a00644164a3d90c20f9409c874114f6104c24f87030aae15641e283cd06ba0a4c15e85cb07ae01241e98007000631ec0d481a716162d1439d486187ca04e43a08a7b0826127c38185570ab20f141e6835d05260af42e580491966360469588611b55261662580071aad21861998861114747dc54548618352068c451886100f2461a451c077230d172e6dd88a3198638ac19985ca8e83068c0d38b4f0e82002c6ec8d708e8304e453d8741130a012429892871b8526160d181a701da0af41e983cd07ae0f146ec8ccb103a08bc0de88659552) (q (ReplayFast.packedGroup 6 0x4e417a83d701a501460238dfd027234dc02481a903460f341e28dd300a236d41ab81c302fa026470880d308360ef45454051808e37f409c83cd078a07dc193835b00a2034a027c5d50bbe0124022843f027234dc019842700021c3c0fd805b02960532023c0fd0baa177c0248c1f008a10fc1698c571be2137c02785cd093e176c280804712aa1092169c2d3197d011e07e84df03520694224841b230e274c02388c485a7307c01880fd250e138426f8e0d0bc637c20afc15f1a6d066602484371c01012660f83b3009214c4211404985a6374c1f28cbf00920ecc5118d3701fa034c1968db5084211240cc42d387ca32fc02483b3144634dc01c813101a6052c1938ce905a60a421f2c3b3009203f462b8c5b08462b246f884490a622d0c6fe43e380b20014629413181fa1bc4369813080a7014c09a43b3876601247008d051c110ece3a38d63041638021b7ca5f04624604193916d044b464c149419994320dbc183413182de04c46df81cc80df14c450c4049809208940cc85cd0baa36d45a88c1d191201bc21184210a62158c224836b96a234dc01980d318ae37c48c38d7909aa33a425784c31c1101be69b80331c2217340d481a30baa37dc2b2853b0132034c340918d0f521ce420c8417026a1124029808b03de0eca024c225035206940f2836b191201bc6de81fb00910dae0f282250352068c1f28dd11bee0f8c1b58cbe87d3138494343e3844a0f8a1f2c22507ae32fc1f1c03519e208d470243d7806a03f462b8df103ca06a40d183d7078a021c0428449044e092c0f6875f22fe00b42f28e0c87a700d437b436b9c1e021c04285310892089c52340498092225217acd371c220ccc6da42d385563822112c3270132068c0d28199027e0a4c15e80491a6e38441998db503f20b4c11392791b1507360b7887e839711248c34199839a03f46e981991b16072c6ed83271759072e0d181a5009205020ccc1cb1bee07340cc81a903462d2465f8e0508aa00f4112425f889247aa112ce0f0a6247aa0e5c0fd039a108c21085590a6201242248dfd039632fc112825f1b16179c6e28df084bf08dc70242258842073421185590a6201242248dfd039632fc6b1800b000e3224629807d80fa46320e5c0fd18ae072a0e6c19901fa17340d481a3079a17541e2835b013214c42b2842103f211241138dd31a6e38441988737197e2d249398d8a83972d0c6f84199879a0f141ac81a3034a04fc60f83cd078a0d6404c80490a6206646f58daf1a660ccc6bc8ce7001a35720cccdd10132012429880fd0352068c0cc8dcf1a5e0cc450c8cb718ae36ec04386f7089246343b987390512265c8c341999a6e05f404c80490a6238440cc81a71c022e7434341a78dee202a0ccc045079a0f5c0fd821b0b7600343b28ce90dea47520bec32d065e354a0a7c227049104e62ac8e0e824306c415a40d3809e34dc65f8a191a1501461e981a903460f5c0d38b4900a2316c06983ef18bd034e02881a903462d2463140518352068c0698c57169204846ab81a903462d2402880d318ae021c0908dc107a60f5c0f08139029e374c0d481a31692013c1a885e31bbd053e02783d30352068c1e281a704fe0b2417a88fd13d621c406d801515120fb444b4139809e33f2097c75b024b00dc37b41218bbe0f5c3158e010016177c2ea820b087e182a07ec04f1a15034e02881a903462d2402783d3034a0f5c0698dcd01fa34040f083fd039e21d44b58d1919fa002c1058c75009a29b207ecde301fa373406980510352068c5a4804f07a60f5c1e281e102422d4c17a83510f7e049409781191b8104be0d181a7120104960d481a7115224b40098aa48243373402785db0b9a068c0d284d50a022a3c33283d307ae07841f18a851b82002c0e78d2b18fe00cc39d40fd80a2034c0d481a31692013c2ed85cd0a0e03f43ad87730fea0494090812f1bda36141668da6825f06a40d18b4907a60f1402782fd023d048609281a903462d241e983c5009e0bf433d811f0352068c5a483d3078a013c17e807103ca0694097832703f2089c0de8d851b4e36842718651050a285c4cd86c106c60484025412f87a60f1402782fd025e0a246f3412f8352069c271888d113a24746c28013037504960d481a31692013c68f8d01024a06f4113921703f232a46834125809e06a40d18b4907a60f1417e811f024903f60d481a31692014490180fd025e30a41f5412f87a60f1402782fd023e04942718ddd1b4d04960278d1f1a020b2c683411f86a20a4a07ed2030352068c5a483d3078a013c17e80fd0352069c44e891d002a0fa207ed2030352068c5a483d3078a013c17e81a5024a2a3c08f80fd18520f9a092c04f13de37fc68a411f809e33e42718d4e81fb068c0d281a701fa234c473811f0ded03f60d481a3034a005437b884d023e217a069c0510352068c5a4804f07a60f1406982f51bae013c6868d910592378c1f140d38352068c5a48d9106a2485c04c82270092015637b875b135501460d481a3169206946258055151e311c06983510132014407e40d3809e31140d181a500aa2a3c62381a91692312c62782c901a603f6298855718ba06a40d18087010a112411381bd243a4672069c04f188a06a40d18b491896313c1648099064e034c0424055809e31140d481a31692312c1e983c5034e) (ReplayFast.packedGroup 6 0x1a44024c04906ad29ce2bb857513ad0d5e31583c30c4e0d5a024c57d0aba01221b6c36d197929b6353863719be297e64083a50ca617ca216cd050d4e182424986370b8e10b444d8cde885b171468286a70c12124c2aa85a90aa21a4421f862b078609bc4ff8356813b0bb427d828f096612bc216809c9483169428385cf0ac919261a786c50c9207da0adc2e903023564076815b147a0d140d18883047e09dc0424a3d818e0a320adc15b067204fa515c53718d927b615082a50345270e2ad88bf0e7a0d4c40949518b56367206ac2ab05221de4261895101aa00244f6858113851f6665c888c8ebf21fc11a87d90ebd032e18d80ca944f0d2c0d141bf84d60e9c0df824a942f0c7c08949238012002c15a4797859606ea043c0870f2e022247cc92301be23e247fc0db01ba2852461c007211521560d0819d10a9226e36485ef07a218aa439c3990b4520ee74181cf20bd1fc636b87f081b3230c433883b11360e6c06c85a2857306cc00682b8802b2a5447f801510e5040605a810093f31a2c5ed439d873a1b0a066c38101990276149809d0ccd27ce2a5843493df1fbc4f28d4c93db12a409d80d493d713e4130c0fd095d0546130815093a7010429d8419134b18cc3d440fb81f60fba24cc2eb2521122e2458499010d102e2f1840a932f043c0794985a50232341bd89e093070aac14749558556247e148828f064e240615e846e91fb0e7c1d4813e91f71c441d6813e91cf125430548e385fa07440d148d787860b940f045278062149a469c2d91b71233e01e86f6918b00f45bd489d806635e2182c16d09aa03d2080c30501ba04021f7c37707dd225e2d384890349220e11f81c690ff00ec5d5487d88a60f9a43cc35110b70a4442d8292810327fc6348b2b13ed00b60168081111921c625884af0a7e13ac0d245b58b6a02b242fc14702820dec5d0485d846227b242dc31103f207dc5ab802090af0a2c3ea4843859608e237cc6f9003920fe27a81a48db7021436d808c80cf22fc2ad8a8d06aa019c0a2481d83ee07d41a4833d103920d62ae8ba4905f1124493481d8476068a3fdc4c3117d1f5e2d3854708c206923e5c18502811f262ab84b08f7f00cc37847a1805a138c3cd86f3135d16c62d8818f1acd192614889b50041104e948841309a105662cd864882a3056402681508e3b09e431542d5860606dc16a4705833e15dc05a871c8b47168c03c86170e091e4e1ca85a102fd11ce2d384728eff0d6c1af83a103e914263038c910c150eee165878087730df40d143b7876e0ee41dd81058a12041210fcca70e26087a3bcc4c3095d026e1ba809a8e8b06742bc89f9090511ae897832f21c91016202846b0e891dd62d581948ee3066c24080750ecf16843c447518b0612440d2417d892a05f2324c6490d851d1e3a387511206037c47e475181b2036c544474793e6238c06e89ea88bb166422e47418dba1d420abc59d01be055a352c56f0d491cae27991770b5603ba38fcf4f1a4a42da388c3770742068a387c55d06aa1a52386cd4503460d241de470388a208c452346db891e36b2339c0331305193e3fd888c8c2314d419787c3094a1ecc8be82cf174e07b2301c18101d917f60e78f9e8bc30ff488245df85920b2c7cb45db9b46065204fc7af08b5005e00b809e85730f2c1e882b88bab0c6c08945cd8ab64a44068873c8b77169c3a245278296073207ec0ef01ea149c07e45b9830203ba2d8cd6709f6066409e84b28b2f05041bd83588b23010c01a8ee28adb16ac2d884b2870b0cf41c245458eda1ec43ba451b88aa356c20c45018d7e0ccc1188766820f041c077428385960a0a0ecc1d703b2068a25ec4af0ef212ca251c22f0b21011e023851a88f7011c6984439808e1b6a21ac0470c05104e023871e87ef011c33943ef808e1c421f6c047087107c602381f087cb011c51543e3808e289a1eec0470a890f5e0238610879b011c21a4219808e0862187c047061d0f160238596877b011c5e743b3808e2fc21b5c047161d0d860238ba285eb011c5b14021808e0082169c0470f91072e02387708387011c38641a9808e17820d2c04707b9068e023836083330bb4149417d80ca325a0afc1891171053601e8453117904e60c08b03026303bc07ec3150235034e34087a908a6106204cc6f70ee6223203dc32f19e1016e54b899a80a3089c678404f88a22eba024c009087d011e02480470a62068c0d28413028234da024c0490892013c6fb8c5b19ba32fa027c04908922ad402340498baa177c024804f087e3224023853103460694340879f1ac601446fe814101fa016c65f8c570f6e37c202dc05b1a6d01466b185d50bbe0124027843f191204e469b8051197e016e098814b001a33a2028c5d50bbe0124027843f008e14c462b8df10f96461a027c04f033237da027c049084e1dfc02385310bb617340d185df0c66057a023cc1f008e37f42ea85df0092011421f8139009e37c462b805101a60c9c17a8557013101462ea85df0092011421f80fd027234dc62b8cbf02de00cc213918102621c540a5807b07c633a2027c0471bfa17542ef8049008a10fc09c8d3700661bdc3b2804f00a2053402d81f7064e034c6e4836a829b011c6fe85d50bbe0124022843f027234dc0198557170613540e5842480b736d42ea85df0092011421f80471bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbc0d881db0e8e0124017883a80eb022c078832703f609e402d8f0d0ace3c1a039c42f086606942a886c919bd016e045805b039a0dc41b98073016a056403a405b8116016c0ef817b0d4636a40a58ebb1d6e3ad43818eb083bf077c49b925511d9077e46e80b517d501ce1b88373016a257c4298073130d01d64ab8075109105ee1b880b506e505661b8837300f201dc05a884482af17f473940938d4e18dc04986530d2104ee28682548127055c049801704e209a410882130d4e18dc33686410c0e30641bf831d0cf6194c2f1865b0cb2337c02484030a9204ec44b811d06a610fc15a8479016205646068bd1184e29cc288857282b3066c0ef8971137627144cd89cb13aa262c4ec83030a2216841ca861504b9055e049801704261a9c31b866d0c0e19ec32985e30cb2337c02484030a9204f409d8897087e2964522896314ba28dc52d8a4f08f21b742cf85110e89024e35386370c0e135420186531832005c1bf86a70c6e0c741088353056a02c445f811d04e609c4134866d0c82181c33d8cdf012615242aa813b034a225c0e184790cb614b428681570aea05ec1cd839702b2208441292a10dd20ed451f8a07149621b403b861708b915d6286819b0b3a037c12a8b59152217ec5bf41578a1a055c1cd819b0b3a09545b28afb10e62e121cdc39b12b5055e0ab817b072e05642cd850d1042208c95086e509ce0ed451f83e114950ed62ba869c82f729ac0ef896882af14340cd859d072a09540bd82b10e9615dc0ab83b50d6d14b6296859d0b46037c1ca817b0e9a1c2c370882702b22b0c16a8b288b4726640ef8b6a8a5b25840ef8a5484ab1b642ba82548807005c10986a70c6e12bc201865319bd12ee2e785d7087d120634a86910b5215842e8857d0c0e10b613a862a809301242488d34880715f42b085c9087d09e61bf821704320d1c15a42558d724a8434e41018a1a04020a8c3af0041045e35382750396068c34886cb0c56175c2f740938d4e1a4466f857d0b5604f42b0404d8afa16940d240498a52100a00bcd050092337c2be853118321a9c3488377064e005c30484930c6e0c7433d82790bde225c0d286410bca18ac38e85e30cb619642c785550b56154412a826f04f6022c08b82ab18620d44373870101ea01340a881cd06e20dcc0cf84b7097202d415886d90d3a203c40a881924961cc43e98093108a0e7442c409381261204081830d12d90dce06c8373148601cc58b437380ea01dc50040d9916e036444743718e4220e44168079106107367908f251e2e3c7c3818f1882a30dcc25b84b900b602d40e6894b129224dc41e86d702a1073647c86d7039a037c2b98833090224620e6c82d11ee23b40a8c4810e89016e02d8a9301be0374466404d811619ec1b68373009a016c26f8f9d1e163ebc01f81cc809b124c33d857706e216fc28685110a2a0544484883d009a13321b9c85511fe23bc06f891a86e3100c21f84bb008a13345ff8a5a86db3e547c58f891f1e1c0c7c842b1939227a44b3898f133e0e5c2d142798d4e18dc294852d0b8e34140248cdf0afa1a4400b849f0c12306408b82ab18620d4c1a3856113da10dc13c827b005e003a0b3cfd5113a3b1208bc6a70c6e012466f8c190d220ddc18e89231a0a15f435386090926045a024cd050d4e18242498637009215f42d481a50cda0db2024cd050d4e18242498a5f0b8e226a00bc6a70c6e005c34a86910ca60db200bc01718320aac1bb86a70c6e1824682831d02ce124c024401798320ddc19386a70c6e182400b84d51a0a124c18e867b085a15f434686e7056212bc1458c3106a60d441a381a304f209bc13d870112a203c438f808b06e23f7c26a8747118e037c06e85ef11ca17941b9437189aa254425785310d4e18dc60c831d0cf61b8c54988c7034a17bc2c785510bca178c1b888dd11f2246c419891912421b5c240850d0e89237605a88fe918f142c29484ba8e3f15f42d392488e0314b41c680f50b560692371c4af12a2022c0788f231f26404c7fb823512162bcc05a89808563341460c86a70c6e18242168377063a0ac415a44bb8976037c06e88ed11d623341ab88f689772a4c1cd859d01b623e448b891912421b5c23e87448737284c5088a1d06af166423e86d90e890ac62be84930016045e21f855d06ad005e68286a70c12124c31b8c19063a0ac421685310afa005c44b82d3034a15542d485ab0b4a154434883770dce17bc32085e50c561c742f1865b04aa09bc13d835701160c9c33d835101ea045c42a8371097602d44ec898b138a266c4b1839b152e168a25dc911123a240c1b9c1b70e3d0dc67d48fb11f9e3f143818fc8802f30643538637056210b435386370cda147c294852d0a1634142be8609092619ec1b686910dce18ac12a827904de09ec42a8a73002e2f4457589491596231c4eb830d003201341b880b52589005e36c869d102a205c40d86e30e0212ec00b88dd12f225c44c5819f06e60c341ed839b13b1005e05a892d121220f4481804d090a005a42acc0d10aa303c5748abf164a24fc4e586d906e60c341cd889f090510b618e816799be194c2f785c7159d054618e8bd115d6252433a840b02ce00ac00889d702a2231a158cc1905560ac42168a6c8fe30c0c3f84a6d98320aac1588d050d4e1824249863714da15f40d2866d06da) (ReplayFast.packedGroup 6 0x37e2db8c7081b3178c20340b587fa073c37c878c81670ba407940ab859a433a04dc03f008640ba049c24d04da28c41284079875a0e9c07640778936239a02dc05b1ee101ce16582cd1fdd016e1188f56802f2e4c35b4013802e004c13a8c7700b501961d783a10d21016e00b801318320dfc3538637063a09d40d181170c5617442e485d70bde1b2c32c869119be0d1c1a5812106fe0acc257821b13ee1582024c5ab074604f40ca402f8b5e2ae200cc6950b521a4200ac8570faa0e7c17b40138d4e181c60c801706fe18dc18e867b009217bc1918a9d1a82175c2e3850b00b60544032809b00e610dc493847100f2004c00c802f01be024c5678c710be61a3404583c317660eac10d80f10e8e0acc03a801510de1a8411a8f8b1d86052c7e940759cf239840a58e70803306a45d99234802711c40098075033e00642fd80ab01b202cc2cc847d04aa01dc46440b3938e02cc6014077833e166412a89e3167215dc05a8077076d03664ea8c2101671c6439a8482815723044e78c1118162fb424286d9016501d603a84850156236c4a08943127e24d436e80b38b321d12055c485034217ec4a68947016624e2009c471002601d44958931125a24bc49481a101b101e613980ab03460ec40464013833e11c40808c7100262f1c4538bc517762f245868a350dba15e403c40138aee02d400988ab179a2f745de8b1114761b6403cc39901b61dc2009c6dd0026222c452886308fe0e6403c88a9033e166406d878880270994186801313fa121c082410190a226f44db89bb137e03644dc409b98321a9c31b831d00b601242f785c71572026a06cc4870167166409d409b8d4e181c00b8c19186218dc0248a9d063a016c0a885ef0b8e175c2e7837f0d2a036421b81f90cf2086a049c0df013621d45558aa5154e2a8c2bc80928137040405984850db2026c3a288170fce05dc5638599156d040643d887706ae220206fc96d12d6211c4b7897112e6166423e81a104a90366257856125220eac10c843e81672b045658abb15ae15dc049c59902e901d641e882b107220dc1ab884080cb1a9c0248c190c6e2a7418e85ef0c0e005c0328695083601cc25784810faa4a42039cc19002e0dfc3538637063a248c25d406580b61a9c31b8c19063a01242f785c71571016e60c86a70c6e0c7400b860700922a742f785cf0b8e1a4466f8d4100e6016c191806507860844102827104e60de401782ab001d019660c86a70c6e0c7400b860700922a742f785cf0b8e1a4466f807300b60dfc0d1834b00c901ce66f86a70d22306400b8637063a15740e58213097501960d8821a80b710dc257856080931a9c30384271832005c1bf8637063a19042f2866d00e6024c0d186cb0d22337c193834d06960fbc38883a30a6215f444b8471009215841f681a515de178c10d8495056619641c6805b00ea0db450c8f9a809330643538637063a005c2f286070cda01cc04981ab06fe068c3658691069a11c466f857d112e0e8c38883ef06960e2c320867b0b1e169402480d900ca040c05980df01ae040206fc50d056206742bb80df02b229ac59f8c3500f21b7423f876682b31b5c3618823104e1b9438587d309ce113423f817f14cd037e5b28c0916421b0c41482d4816714341da880f24961d2c3bd87c10d860564059819b01be05fc12a84e705aa113459140b38db225a453480b31499056636c8b67134202cc5c0410386fe0c740d1838b0206035c0ac83b5101e492c3a586c317ee2974598807902fd05665978a5b184e21cc5fa410386fe04061c682b318e501961bf831d03460e2c0808065149e30346058b691396066c36c809b04ca0c0c1ba889e8203040418181030d8627445948c1518260dd416a86e1033a1d02081c82110464a8437082d51312120c593410196da2854579887316b901961bf831d03460e2c06b838d01620acc10d804500ca04044cc84cd16d5040606f830310ce258452a8a5304ce1c6a06cc101157e2a1c4f880df01b1040608086c31042209c950870b076a2b2c54889fb11962aec06f879282032b3456e8abd15b225d428686d9016711fc3a2404998321a9c31b801706fe0c74303866d00e6024c0d186cb19be1a441a685a50b1e17242f281ab08e215f444b83a30e220fbc1c586410cf6012405980d902021b0c566890715ba2af456c850f033e0562080c82110464a8439883b515960ac448281011521036656189f114ee21cc55840b38c8219ec0e6819f0166004400c8013081605f445488a5115e22ac0bd80d881670c340ed81df02061cb492586c3143e02cc50441df8a1e145452741db861a076c0ef839d10461cc4081850f0a2a2faa0efc30d17ee2c8c5b3850f0165076e18681db03be01e40bf874d0e621b8408182d50a1e14545b441df93222cfc5948b3b0db2145423f870483b70e7443988230e62040c2878515164907360e688cd11a2236443988e0839b09640e6890f128a21cc47741cd833a15dc0e681df03b614344a58873122109660ce893b127a243448c893906ea184c12c87f083bf11fc4a788731225076e12a857312a507360e688f0809330643538637002e0dfc18e86070cda01cc04981a30d96337c2d285e30b9215f42f2869b0091073647b88f511da05ee23f813a82b311fc12a4049802e30641bf86a70c6e0c740d186910746)) (q (ReplayFast.packedGroup 6 0x426084901e8e9711644e086e28e1f0b2426f8af88607288c3898a8d06061c3a3a0c2c91a411c867fa89df21d91c5e94883530ec2051a380c16d10bd151601d822f0e2d04a601d854482131c04094810920da11be656908682131c04084906d025300fc37b876513ea4222084c70108de04a47ee846f0e423b5c3a0870100661a0437b886b13ba135415e80f501e6062c08490870e8b2ddc0d1836b15891c86007846f0e0204a47ee90870e821c04237871b0e4200cc76b47218d021bdc3dc886b13ba129426a82bd0a6210942118469132e100a237c70108de00fc37b87d10eca27d4390446f8e021d148468ed708de41b23a2c5e32101070e20081c28947116415b830509451d063a087011e7604a464a886b211200e43a28c388e8f1c641d8474589aa0af48c6921908b208dc03f816d01ea3f723a0c7011e764204844873118711cd6690873185961cb62f1908c8e43424c38fc5e321591c7601980391d5d1c06380907c8e33473c90184dd0c591c0638c87008e3712d4009908a8e3300fc37b86e721110896118822519e11c2e04887528e0b05b46af470190f241b237cc68106ad097611786e708b2018c12e436f807e0dba374c32d11391b9e3b2875b046208948b446e58dee1b8e3ad87650fb91b8626e92868dbf00e451446dd807e1bdc3ad8d828db30af411c46438d4e0aea2eec03907b911be01983dd8dee0ec217fcb8305fe13cc2748402874b155c1ee85dd02a6108c2e383a487cb155c2378425190a0fcc23283e488df13a447443a58be60efc1d2864285ff1f245c1855702f213cc17f85850d2a11bc34746d7846e05ea365d0430bce40b2364c53122ed1b0e26180128d7308dc8d046b7806e3b3a351c0430f791a8601b80431d991a7629a91ea8d37461c346c7cd23d519e6358835c814b02940434669859a1e0232cc231008601ea32ac40906b9194e021928524e108961938224882b1a0420a464d8a622e3a161c451058518f637b875b0f59185e8c1879688fb1afc23e46138d7a19a43264611966a1d5a302c2950ca917f6076897d01e517ee46983b31ad5120624081728bdf0a4414781df064e1a6434245db89be0b2495f40b589be02d21bac4e105a22fa49078ad2861f0c3c1a183748ba703dc07945bf85521fbc14881df073e041434586b106ce0d7205ac0f9016916de1f183f48b671aec4bf45af806a1e1a2d4c20b141d05d615487ef03be05d4174817d06fa0a422d1c5411b1d1686228859f846215822cec423190a2aba2cdc4a90f05165e1fe8eec8b1f0cbc442458d8b2e051a2bcc3c307960d621bbc37706b115de07c8faa8aeb13a41f14397872e43122b9c5b30a79159e2ed80ee8ac30ff48f489aa8a8b08d4678452d99be16cc567452b8742092a28ed0731fb645dc83741158712045228dc42d0c190e1e1c38bdb084514561e582508a2321c42a584b086530df4194450f86620a1a13ac46104e9143627a818d01f9142e291851d095d04c609880f48a0327840a244f79d5203e47e6447388e645da18ec4cd0bde0f2418e8bd2899b18ec266863689cf1afc3ec4487890e43844ed9038890f139c24383332235139e820832f20a513361c18512893708dc719448786620cb487c441f83c6069440f841e85eb0bd442d4361834a18d44384337846245bc54542f585e60cdc1a182f506c112166b781a28907404475380f91f9512063fa86eb17d10bfe17f802f0f8d11fe19387aa88fb08c41f64479874a0de221cc087015e22d41e188688867100c158847908410136219842f009a10e223cc45f03c511de88986bf221911c63fa817288df13dc017445d97de15f43a142d3834a0b4c27a84b2870306040768c8d027e0a3451e8381180111368f98810881b156421a440b8a8e1092202cee1039e39920f1c54b03c5100e219842f03490fde45d83f706660cbc81f43f7a47640da1f6c2d107da1eb21f7c2d115a60fb6402865087730b4457b43b783a2074c0d143b585560a421d8c2cb13b90e7626e87288737009c295840c873343044d58e94872f434429a90c6872b08f412280210e2207da1c6c56d134d0e2e020803d1d5908ee11d833703450dfe1488293171a0c441df82ba86eb0cdc56281a286e708c477a433b88ee0e0c19d40cd86a61cf4511855d019a05121b8c4d51605075e0eb888281a312c41498291028a03445cd42b788b20adc43f436d85960cbc237435789ba21aa18cc531113905960b285811b1d0c361d083b886070e1c3028ca6818f0c6c063811a85e70c4c18c828e85ab00ec1178248856b115411a8a4685670cec14782d903450ac664284230866069213cc459117909d623481a484e308644998449064e00b2071c54501c5099e199875e84cb073c6c1425d8072288212cc26f0c51039627082cd01c9095612081a281570b24055421b9766174a10cc42505ae2c144994213839e280a02dc21300b63d22109cd29045e08d486542058efe07da0f1c53f0349077e31c863d0a4a27920edcd3f01e90736071920f037906760ce810283570bcc07a419f878623ea0cec5c90809066e0218610832b35ec009417f85ce078a0bec31311c505ee01e851a82ef00fc280415f8b92057a0bac3c111ad0566469858c82a30e841fb413b808607a2090c39f1165045e19b8b94820b0df44fc41038a461d42080c57f0dbd) (q (ReplayFast.packedGroup 6 0x20e443c8601007a151241cc18f09f245dc07784af001a15042df87c18712134a300c8790a9b1dc47fd4545844a3fe2183c2d9014200f428e8479036a035c2a28663023e15343008455046e0c1c390c225207518063b890fe8a9b11e428e82d91082151208fc623023e0d4414f82fd074e07ca2a2c2d9014211e443c854d007a15122a6c47901420b6443c854c8a8b43c411285448a9b00f44298545919e1b8c87e441189f245dc448854d0ace0e24006869f0d4e1b5c30042d98a8a44442a2847905b2147401e841122a221548054411859229846178227045e104487f46d7802a077a2a2c6d70a8a11e442b8ffc8daf11e416c851d059606d446785a90c231d6c02d81bc8a8b11e416c851d007a0b442a282d1036a29842d4805a8a8b233c3ad883885b311e416c854522a2215480a454588f2233c3ad915113be444216cc0a108f214742a282d90c2213e44488779000e1f02308c8cf0eb63ff45fd900685b311e416880d7007a233c16c875b0ee629844468ce3044e0c9c0fc87208a8b184423c85450596215c1658ffc8c2311e416885448143178c308851d08f2003436b82a9000e0a440508793a2ee01244f540a18fde0aa4148839f036a0bf41e48d2d0142132236bc4790a3a1844006840f08e61e4c050c8592016403480386d7014214ec7fa86491fa9216601e884122a2115411b8225185e0c1c87882bd0dde413a420c2d1007a233c617875b0dc61eb442090ec8f2740242a282d12295151601e854488e713e4257869f0d6a148c23983f48c23178c23c86110f26215e42a910c8f27147430884790f26233c42a875b22a20b2c68185a921d9215601e918d243230bc42b82bd02da47ba3c9c61122ee14c401e91eb08aa451a308c7931ffa1e4c23c90072016184480645898416002c2c48bc08f27178c23c87930a3a233c3ad885510720b44888485588f21e4c42a82d12241215601e8479185e447a41cc1bd044e104468e4793807a11e428e82c9185e2bfc00381cf1d3d1516617914e8a3b3cec8448859107221542e6818f08f2407c24f83df08aa151443c8fdb0a3a47bc29882bd0f25216623c88551072173480f816f007a463490c8857119e1b8c43c90769073178c41c4857807a11545174839a0fa423423c82cb007a20e242ac5e31e7611e401e908d10aa14c48bb908910a63f7242ad0890dae423a429c2d1185d20e661790888c23115411b861117f50b6601e8c2f22190ace16c82e50566068c1c188568f933efc3c38ea08c3b351408b81a2898700dc01e80431d6111e62f3861d08f2130c27c917711223d2481690cb0a6223143d48879192642ca261c61d08f220e426189c31fda1f247a444c39072187423c8ff10cc6130c81948398c3a21e423c46638ab622441a992910cc61a5a19dc33b0b99130e85d8f53145a436a155c4c30ef213a44c182ab1681187630e90d1205a14ec41c461d88f2192457386f70fc23d242f1861d21652146005905e9093003482f4845869e1bbc5ab8b8c88f3179c23c8f488f9340b48658a2d216511e62f1905f108a00f434087a9219a432435390cb118a1f24298842719021f7466f8d051762224423c4845908a417a423c0071d15211646787e12192433c86890cb0c3a11548d090b31083089c208460189f245dc8f7889117be0124348433b8e7e156c1a9833b0d290286050823509aa18040bd461da1a2433c70190ca8aff43440558ba8870f00c430e436986d20e1a0cfc3c1033d05fe006817e848317142bf423b848208ea159d23705650676291819c8b7716942dd46a180821a822cdc57b0b350e2e01b838a802b0c4400a472f86621cbc5d744e78a76139a324c6ef0c920e9c3624839a19631b47a440a188aa20e4050875e8aff15fc02384b0907b3a7c7de8787200d20e60b98b791c0520de2a18d8e906b01048f6414d829a17d416a405380a607aa419c1cf07fa2c22418c1090e36065425283271769038e3cd917f0e4e038a411c55b117e033e0678822905b0ffc1fa482b96124602414c5310a6e407c1a98c8c904f037c3484825830216e41c2810d06d5033e067928090474a042c389849043010c11244fd89fa2c0a40cc555031205022c1c583099508968c182248d1f00fc0198ee8805f1a3c0178694902f00cc777481589ba137c805481183f604ea407c0311df9201601e80311ddd1fc601d91831a051f9e0b68d088fa730140a345f386aa1c4c6898a8c80331a9c1aa871300321a443e985f28fbb32040178cde8fa71a9c03245cd8ab6270c39e929106a6173434a831105761ab419d47c988aa4a3a3e3c4510d351f068bb84f90a9a12bc2b380fd0eeb326c1e087748f57460c5694767a3e61c1c3b34545807215123c9d1bd243a23122a2c22f0a8a33c409691ea8ef711443bd86e68f1f05bc4ae463f8d2215fc31f478985961bfa3bdd19f19910c1615e83048ee3233c3714767859626c46ea4753a306210a3a8c04100721e3a084c3d70212421230ec09107fa073c00d43a58bc60f941d241098c3a042451290868e9b01a4940406d944620d40368a8c8c3b1d443a68109124e3b5c2248035117a1a048c087e322da112430e90888ea31d44084892708ce42023a8c74d0212249c2ae84490ea63abc01d87508ea71d340848f3b006a249c224855d0ea308bc6788d0f0a891d36084830320d9) (ReplayFast.packedGroup 6 0xbfc055806f001a036c300811501ce117c8598c3905a21b7c0e78e9281cf05bc01c80e7046a089447285771d19039e85f83ed220502ae0558f610322179c2f180a100de13e45c1874104420bec0039177001a082c1b486fd036214fc2b38323095e0e240734221814202ac0c885e30bce1d0416c41918bc6064405585711e5906460558f61015601bc0c88f811e4a0bfc7c18331111a1dcc4bb800b1d75064605585e7014201bc0c88f1d066219ec08e822105f63dd435f81030fb213547b985310846321425584c1177d088608e82d8832302ac0c882ff1e4d064605585e700de06447aa8f850f9e29fc7af83b1141a25dc75e419181560f347b941038d7e193a055c0a100de088417f80ab09f21d0419540ab8bce08842f1806f0156432c886915100e628341d88aa91de902ae2f385e300de02ac80590cf22220b240058d211df102ae21985e7014202ac7f681031ff902ae21986bf014208842f381910156430481f82370f5a02b43ab844915e902ae05085e301561044206902c88231afc11b87670fc61fdc20844338bce178c17f806f21a24564806915305a2002c6908efa8323028411085e305fe01bc08e819109f20cae8bb8007001a1bf429f85670bce2b6c1c484af05f6031c219832b09a50bee0fa81f7074214543bf41918bce08840c890cb221a17748a841918bce0bec17f80a108e606448888ffd07da4302232c3f50a96070a0c8c3310322433c559900a83230cc435f819109363fb20c8c331023a05bc05587d90a62109423285730322287a239d0d122b20fb480642218bc61b242f3847305fe028438b8741205a088481f47418ab245da364c5e708e60bfc02d85e3023a0fdc3a08793221a444486f90c122261b240bb47938fca1e4c8ac8a51219d1e4e01c87e921a21e4c86547e5a16638cc87847419fda3fd480587e91ff91c5e2b88fd488e7178c239460785a200ec6174601800e01ba239c57108e643c48a891110b66413a239c2ff0ae211ca2dac60b0c0e08540aa4571881a0282239c3f70ae200e404c84728ae340dc8288601207d11ce38b910c85ff02841e682fe883b00c401d8ede85ff155c5c182ff07e610721e6c3e50143028442b41799122156c3ee40a1814205e41dcc5e3227105e6037817907720034050913522660f34873836705521924239904507da40021e6c06f01420f321dcc0a102f20ee4883913522760b2c11b8bfb0d7e1d5c3ac8c1b0de610463f2861a877305e403780a107720f3443c90e6879b247c1549136877305e432081b500de028488383b92002104489943b9a26a2fec3ac91b1036a223419383b921ce2f842b843b980761ef20bcc0a10bce4312064c1cf0dbd01be79d8839019201bc2ac8179211901be1e68839108203241dc806f01b6218c7f385b50e8241ea431c3cd0b623f722dacfe710c6409a037c06f0b6a409483b8039045d01be42d85e3086a0c9c03790268b6b178c813836f20f50ee60648839108204242f190b0819320e420683cd1072036c42085b5077203247ee43b98212190442a80cb204a00e41dc816f09aa1bdc37884b30eb61b4c29887ad19c604dc1138ae320ed16d641c840d1072210408490af20520fb40648fe887db00e442940db831e2e442da855922ee065a065c2d101ae06d411b86bf237a0fb43ab84d5059e12cc25785310d120c9c148885b0196093448a80db1411218e8f7833312012166199812890ab3314578853c905b216c32485e3086a0c9c037904e8e830f3441c8649019108be11788a288bf08d445143cda0fa0f3442a8f70879b21542f180a1213a42b41e68fe3081a03260648434879b028484e83d7215e1d0420690248193152c29f84f90ace12bc1c480c903c60f34007845f1059215642a8f3a90af02847b548558bc620e41eb8841211e4234081c23705962fec3ab875918361bcc8d08173089213541fa8435084212bc2a581029083179c82f48398142420a3c9c6c919751d0601c833101311c5e86f83f702511806197803b013116ce19681288ae344d477787412189153619781288a3b0b3492944798ba21ad42b284b086db0db41cf82fd07920d721b6c28f04460aec1e0835c860f12cc2d984ae85b33dd47968f5700b615c47a44221a0a2413c1b690368143088401b80a105b21472110c5e3060e1474207800d044211cc15480070f260a42183c4790a3a06d42a6822108220c1a2a6c0a1060e3dd4050851d08f206d47bb8f61059616a402d8a7d1ead0d1e0038e68844302841108f1c860f02847b742218142035c183854d0442010402188791e56156c44884f30e2d088628e83070a9a178c0508479036a08847b987ef0d4e1b5a110c51d060e15342f1880901ae11e40da88790c021fbc154800b05220d1c17e817d07a208846b5460188f215341838879014218022a6c51d060e178c2a68479036a035c41c800b098520e6005884507151536050830708f214742a68611836a035c7b987ef05520af4148839f05fa0bcc6b5820b0dee06d430846019efe08947ae454d88f206d428e830701ae15168a4833b8fde0aa4148839f05fa0f242648d2c860f02847b080a10a3a0c1c23c81b514c204ac02d4307806e0b660058eb2823f00dc75940a18bc60b64050851d08f206d4183833b0822047c2a6803d044a3fd219dc2d901420cec183851d08f2)))) (q (q (ReplayFast.packedGroup 6 0x3e9c07c814b017a02ec25a8295095e0a3c26a82bd045d0e36003822085b3016c43c84b3095e15ec32484bd0aca0fd42b68a1b0b7508860378221074a021e02d8467084210940e6885b0c92152c1c68087011a018424a82d911690e96420806f04420f540da883b0c92407c84183a51fb90f5642081b500b601bc1108879108a0f5425984af097a25fc1fa856d14350f560378221108206d4422901f10f2135484790831fba422431982d10fee05ca1e6c2d1090108861e68841036a0f541f8806f00b6119c08a80ad04410fc6420906d00de4224410908281b70b4456980db0eb61d6437586f317d205cc7e143ed9d32208474f43e586de3a7a1eac84100de026c2e6906d211201cc11243cd80de0aac84543c7844e1e721bfd0f31f5a43b47fa84811d1d0db67419089211e3f742408fa084430db41bf40a580b613a42798575014a0692097c035044901be037911100de08841269107044201bc2f3800b2182001c7fe8eeb1d2a0b4409743a580821eaa17fc6f70eb608e216cc05b08ce2fbc3a1845d0a9602b422380a7010d04be0978238844341f4037c06f04420b6417f900b074a09360e6824c874b0b242d4915d0016001c7818037059246048b682391d550cae1648a0e85ff088484642d98442179c867424d80b6119c5f7874308ba0bfa110c06f04420b2c12682d90b52401217fc54b081a021c0058495088d0b667ee824d84420b2c037824d0dfe0734507820b0256096676b803721050936110806f210e45241269133022b103408a424d80163bcc01b812a8443179c7f68221039a179c12690c4839b016c23380ad0399093603782210bce417c00582631dc20c9c01b80988443179c86440aba1961afc8684073808600fc822406f80de3ff4037910d00de02ac03990df046210348838221222102ae03780ab221d032e118863c815702ac039806f019508863d683c70eb5032e1189111022a1eb48b680cb208a00fc8c040cb80864602055c06f21bd01ce2f390c100df01bc803806f201601cc03780ab01963fd41188fe5200a00340b78c99203105be448855b117e1ccc355802e81970b2c2068ff5046240140bc900101964032055c06f00eb179c7f6407380de402c2f38fed1fea15a47ea406f8bce01bc8a790ed00ea45442068073015644d45d491528157103408e88910ab605bc3ee80aa80eb454487690cb0fa2412a037c5e700ea088412c806f219a27343519161013644e2037c05b059a433411886a3037a46e43ac832723621bcc037824d059f119c056406f813601bc84f422180ea179c12c8221219a29fc4e690568443026c8668a7f0441096603a90ee839b10843a189f7085e152c0f1843909d2309204dc05b08ce155c21240758bce01d404d81cd081a093612689cd0d4644ea126c57f2189073608e88910ab61fec0b783d709aa1f7412690cf059208c435184f70399093616680aa845f43147458a491f4d026e04d822f219e29fc4e69058845f08bc53f89cd20a108be816832d111a1dbc1678115218a43440c8c6bf16bd026e0c8809b219e29fc827409b813629fc08a82218d46411204dc115013640b4166805b065a43241ea86a7002607ec25f84c10c1e0f8c1fa85030fb906460c890cf059229fc11881bd22da361c3518ed3074a41120c8c2cd032229fc1189049037a46e43ab8327022a45f465e881120890646003905e80eb179c03a80e7081a42cc8738e8f039e2bfc01b8ee5001641b20b7c837081a016c00188910ab613a427983f307e21f740d28441014e022412c849c80eb01d408ac05b08ce1d0c22e842107ca152c043849503c613a425f83f5080214a421c89f7099901d62f380e702de045403a416fa17a40ec87d8e9300821e9a08ad03721ce0b3402090eb0d4e42cc5d683bb0c660c9c14a87f70d22184c31c40e7800e41b203ac075206d02ae055908681b744d4021883c8197010c53e40aba266010c8248891001a13547dd87871d3901be448855b028a002c00684d50ed201ba050c3330a76227203ac11d07ee43cc86f84e721cd01be166888d08fe194202dc06f014202ac06d85e300b613e43a0807480b7016c06585712095032e02d857102de3f5c79b806f0142179c07380ab05fe178c005805b0ae2215406d8115205a032c4164115a0b240d476a803110a5039e02d857102de3cdc2f3857102de016c7eb82ff0156178c02d80a110aa036c08a80e7007640ac065903a82df178c05580a100de16fc21a40e7822a21540734115a0b240f4303903481cf40b4065872080b7178c05080ab01b601bc08e805b09f201d68bb80ef095e00342df853f0f81016e2f180ab014201bc03a800d00b63c440738f5b10b610d419385310016227475d40e78156178c03a805b00de0bfc2f38f511e4a00fc308854480b701bc05585e3001a01d4050805b10b610d4193853100162864763889d1f29016e01c82ff0bc6179c03a805b1fde405c1178ffa80b70bfc2f180750bce180401c86f70eb6039c02d90b921fe3a440e78ad281cf457c86e8ce32201016e02d88a280eb0284055806f00ea10d408e85bf1ee501d603780ab0bce003405080e710b610d40038327001614c450c8fed143200e408e918d0dbe1ce409a81cf00e9039e01c82ff0156179c0738601022a21641128ff2822b39ec0648fea81cf02842f3824d0072) (ReplayFast.packedGroup 6 0x145c09f8da50a62030c076825f08b23cea12fcb431fb9018e8368f3b0462116401d874b0dc6135426e84df00c601fc84687051fb909761fe86d48483420c120840d210909068419081210a417c120907c84af25dc373424184ae422412085b10bd1095e843908b086a14fc2a585e9049a13ac25f84ae849b09d420184208483407c7ee8f3b04ba116411b906d10b610d419385310e6d088622c82370ac1005e57f8016839b0b342708480833b095c343418d806e010c7314115867a27840a0410d8086231422a82351a2221fa04dc1810db501d627083ee80b7001c83e80072106026c02d8075022a001c0218027036a42140c6908f065e2eb47ee85e3021a423426a82cb251106368478a511e75045600385e30136000c846906d04b20f72045d06d211a1e24843407580ea026c00385e3004e000c76b90850086423416590872116004c84484b504620f641938c81197a14c40fd84a524fe217203ac05b000e41b400185e30032422a02dc05b000e407a00cc3550e262a3400c8ca7070a1aa4413405b80b6001c841405b800e41f4003805a80df000c76b405b80b6179c2f1905f2116421c8448537023a009c84682cb1062423c19882890ff2064202dc00700574214013c06f09f2016c015802708ce2fbc1fa819d095d009e013802b022a44da015c007004e420c03784f900b6119c3a1846517dd009e03a806f09f2103c25984af004e00ac2dd897e8057009c03784f9095e088402d4027805601bc27c8241096612bc2bd840f00ea178c013901f001a097a013c06f09f2016c2dc810f004e16da015c06f048213e425784b3081e07340da807500b6047425e897f05b20fd40c685bb23de03bc001800705ce00ac322808b049609bc284908684830934120840f022a443a126c1cd036a0904155840f022a4134120840f022a178c8aa81cd0482103c08a908b059645248a785a904990aae02d806f0bc613e40c085b916060c5417b83c3074e0e7c04680850fda118c057424180b601bc2f184f9039a06d40868240849b15a48774241881e0902086c1810b722c0c086801f05ee0e9c042424180de13e403a9177095e12f44bf83f50b920e6c39542218302096c4f541cd8136103c2f390cd022b01d403784f900b645dc3bc84af0b7602964bf818101f9026e003884080eb01bc2f184f9013622442f38075014a411443c9139218a441c841800b000e3bbc74c80330ea50296037807509f212bc04d80a5022a003434f86b50a46189c1fa85892291045684580a580de016c03a887909f212bc25985410bce22442f184bf05a60f8c1fa83ff092e124466690c9210e002c8a583d522160b2c17f8e9c80eb026c03a913700ea01bc27c84b30a622244845800b0d420294006869f0a160fd422491a9171d0296877807580de13e42598541095e12fc169805b07c60fd403a85e3112216fc24b8491199a442c03784f91122016c2598541095e12fc16983e307ea125c2488ccd0bce178c86490eb229641242b4914680eb016c03784f90966150425784bf07c60b4c1fa8491092e3334843406f8bc601bc03a915480df01bc1558115039a088416c824d001e192405285d10982090454f424d80de088443c85e70749088608a806f00ea179c86790f12272010c1129150839b001c03a908c81b7010c01b8ede8143164485a4087892a108203ac07500b601bc11080a1071a036c0068087039a09341679000849b01bc03a80a1071a036c110800b001a021c0e682d1049a12cc2ac8eef21ce04bc89a424d89aa09347778e991f6e16bc873424d89e613a402d8467022a107c2ac822f8d6a12c2043c08705b2400474c913b1f6e44d426a83cc839b0e3403782210016036c0068075036a08bc0e684d5049a40220e6c05b096612bc183853f17de1ad40e68446849b0b441bf8fbf049a00fc826422f85520cec3f7829103be0e7c33c40db871a028403a806f0442002c43c809b21ce3bbc8008e99006a073c3d540a180ea06d403782210016028442283e501b63fd4112900681b701bc110800b001a01d40da80a1108a0f941c680db09aa12cc29885430b7647ac11784490d3e142c1fa43e5808600dc772422f895e12cc02d82a9097e0a441f181a5160a122c1fa40db80ea01bc110822f001a06d40508845071a0f94168840f01b60dfa1f2c06f00ea06d40508845071a103c1f68e8e814301bc110822f001a103c03a81b504be13a427980a1074a11e40d28241103e2ec48a4424d85a21e1c12643d580821ada1d2c2a906ce0cea126cea51cca39fc74f897708e102860378221081e08bc005800d04be135412680a084bf12cc2df8306814340347fa8fd51d8a02847c6424d80de08841c6822f001a103c03a82d106fe093406dc1cf01b508be0378221001621e433186a1001a08bc25985310b7e1a7c285825f07e9093674783e51cfd08be110806f0016198c00688790d420e3403a81b509aa08bc80482d10f9108be037805b0cc621e415487ef0b460a441cf80eb0aea0bf404680bb87a2092a03ac22100ea179c12690c480eb179c03a40ab91a60b9430e407580de01d4110887900163b8401b80aa80eb103c0378221001601d433185e721661644055d0d1044201bc37b880b219a0aa405585ee80eb0f7c3658075044201bc1c6800b0d42179c8598e8b1dc2103c37886d1001a)) (q (ReplayFast.packedGroup 6 0x3bc0cc4257897e18ba0a6cfdd20fa423c3d0908c80c33f7483e908f139a417a017c4b309621f7401785850e65009601280610167010c3e340b189622e64259409d8666324c2c9407b88b21d7a012c061210600948418fdd013a01ec058905f0006097a058c5e50006423476b803507ae423c27186f70e761fd42f88a6e80f7420c7ee809d04fe0f7c1208e831fba179484684e300f6218204ed07d0162027482f40b1939a0b3a04ec09d20fa000c76b80350dee1dcc05883d7211d02c6197888d074d0276058807b807e00d480f8ed70ab2054c843402580f602cc0018ed700c20274846802520be042484782e71e76066412b901e804b0ba4206829307ae0ba4111835d074235b4012840880f702cc0018ed7006a41f403d806107ae018405980030216001483e908f065e06641af8fa11dae407c0a5908f211605942f2908d086a1afc2a5853d136502ce030814d013a4234059803b007e00d41eb8f3b203e3b5c847855902b6028c259905f089213541188b60816701840a680b31d0506662ac80cf819e12c2059d181044a1b3482f82e905260c9c1fe8861025213540598f3a829b02c401f803507ae042c80f8ed701df15643a68a7081633a0c84590871a72218422484d513ee1de40074061a112421483680ef00c211447ee8cd50f460db4847406180c203bc058410d924e020c0d540b1a1063f7400184df016103be842906d029a0664030830b01de407c3bd905e81df01840cc814d061603bc79d82b502190c2e22885e50616407c5f1908c861717941f683ee829b05348364305860a04da0a6c1990616114483e905f04620e3480f8b9f211e421c38d88a109aa0e040a68f3a870308c4021845116060af48b383d90eb60c9c8cf864d19190c2e2f2819908a2010c1f6830b211e421c38d88a08333420c8368061070206621f9c9ed051d0e060018ed7006a0e041f6800301633b5c01a80b087df0ba4845828f05420a941498327068a0adc0ec81a311063cea1f1c459230d06660cc906c86db1c6c8434199833241f20d5ca230aba217a0ccc0612106000c76b8035033201ee82f8109046201ec847419980c2420c0018ed7006a02c42f283ec81631a044354061a11241b403080b10086114484286471fb902c60308451210a02c41e1410da0be0fb43a540b180c202c479d8043119e1a048c087650f521c5408640b19d06010c05885a120bd03be82f908501de1c8c0cc908f064e14d438140efa10a010c22880ef07da20a48cc40b1830211440d5406180c202c484140b385d22c54059818b01ee00740e4865f11060c6c11181a281c7089483340b19d06407c01f86f70eca02c40848657211d02c682f85e507da2182030d08300c2421407180cd04fe0f7c120908f1fba137c74183df0bca141484686bf016200247d0836d01f20af41f185731296175414740b189be3a0c6b08d651dae003c01a80b1132a191c6e287b507f60fe422b856b249d038e842907d1fba137c1f78109124e417c43584490f6e1a042f28035211a3b5c166800901c63e821f7d0851fba137c83e908f065e2734081905f074f1794846418589ba2d82030c061019a06148478f3b08b200ec11a83f107031794112905e844300d422c823500f90616030827f07be056c120414183021ffc58140efa0be423c11883f080d3060404683cf04da092c1a283a70701018603080688183417c74182211e7501a61ef80c101de042c511855d086201a43e5847481df249c08540c187be003c0858927144615742448475030a16b40a080c101dd042e83e908f0a9a3cea030c0610216028c224905f0b3e3a0a051c181011a0f3c02e80a30a5604fa085c10b006a3b5a1f1c9f7210d01861f180351dae0ffc030908508920fcc1f743ff944615743a643f3844e112484785e507e30fb45b0908c87df06042f2808507da01748ed8531250101861e7806108410f8e085818107c611240d5d18709aa06ac1f6d08509ba42321f1c181011a0f3c113805d0f2233c2085c00f0302042c046815f079e22d42e885d7049a421a085c449230e13542dc80c102161f5c94043d58a620f32029c53700861efc37b85ff0da61d9402943cd89f612ca1d2d17d1c16043215ac2ed03321c8c19382b50e06128c29a8f4482b7056c1d242b59e7241a429a82b4878720d480f43a585d206045818d5911610e6e25a845111a90e361968537148d09d613a842481d30cc4074437f89ba05ca19dccd300d50cde22c803b1179099e22c826685cf11343f184590d7102561738094862b3b5c84680330dc10b9e21b8153041e040430640e98a72227206ac0d50ef2260c00280e885b3216c21a832706310b4601d86e485571354430424180c6420a037c459007222f2031d07d21124204031905f02120904155908f203e01bc3b2865685570424847901f1d060cdc1324241a0be018c12082ab059e001483690870102407c7d08ed70a7222742f48033064e37140cc8fdc80df407c4bb806e859f042484742ab821241b484790870102407c7418ed70a720ff40199181109e20cc7ee425d87ce0ff47414063a0be090483e908921021924031825d000641b412fc12f1dad0976203906d046207748438e8307fa09942b0825d0eb61124901842113ee1e2c2178fdd018722d41e7406380c60d3c63286c504d209445ab83ad252e) (q (ReplayFast.packedGroup 6 0x3c42f381031e76018601c83310a72325437b86f10f721dcc369806100d5040e7828f9f02ae1b7a078c04d203d030e83e908f00ba013405c8d75203e0cc4015908300821bc407887ba8173119c3a185bb1aa1022e8ea9221176d018609a80b90a1d013683e806101160174847804d00b6179c8438b8b011e417c76b87351e75030676b8aa91e75013602d846717de179c3a185e30a62154c0e183f520fa135402684a72109013626a87b12582421c846804d135e05cc27782cb1fb1022e83e805d00c2003c2f381e50bc6022a049c865042501e608a814680c3017c030907d211e41b432c905e80df16042af406180c2042c836406180be420c02e846700de018400fcc23079e09b400f8079049501be02e8467001e028c030c06120d9017e2f3805d80924202027c0c31845012684480038006009443c8049211e013c00186490049013e80f89a5009d0126001827f07be0124120404b8782029a024c05d0092420c025802507be10d42ac80930cfa407c01c8f4080930174841804b0006009421a82f510b615642988049064e017c2f2901f00de03040d38bb681833d0c50c8fe680df3d1450c8fe880bf35246ac823a80bb000c012805f2105000e84480250096000c1eb908300ce407c02087c6800701bc228908f0006274c80f400380de012c081804b00de017483e8451081e1a6c12c800302823f742f2905f059203020a0c00309f62bbc0c0800901f9017603784510096423c0a6805d02073cec01e810280bb017483e40c5891e146202ec40f08a242340a4901f009600940f283df018a096402e808b8116417a02ec18105ae2d24247805d08da153c94040c58302461c8f584d50a6216e49408147095a0dec2c38ad1018a03f2081c451081e1a340a0406fa106012c081840d02a63cec80f806f0bca417c2fa86de82a7012c0818025081a179483e908f20be407c19881531fba0b2409591b90066089c76b89ff210d054e0a990868207421c841802507be040c847908d1e761afc22c867d1dae00c437b88bd0fc217b430c4103809641f4847908d02a605347ee8449020602b4198901e82a7422c087c4350a7e152c12b824c81f715640568c850cfe11d2053c3d105b60fca02fcd6f014e090c10c81f50d8a2df44c6846104e6017c0578b890345024e38e86731d91023e0a9820f086e27fc0498b7080c7108c2128c85177211d2025d08900960094842907d00c6420c2288879211e33541618fdd211a0bb437783c280c7012c83e9085004a21e484780631fba097c0478f3b08b22d0c29c85e5203e348c1f8408f8bca090c10c908d0d8a1124903901e80c70094025907d081e0f7c07d8f3b08b2018c43c908f0bca0fc411386c5011d03ee012804b20fa103c1ef80a700c5023e8479085203e14e48469207062a11240018009011d029e6b7824305d207d46a481a9051d01fe29885f280cb137c07d404b80ca012c012908509be01fc841845119aa1d54847901f0e261794113870f20bd01fe26f886b0bca47cc383905f0592237a032c04b00fe42147ee908308a2029c79d810f211e0f0c012908714661794032410f807a114434e9084814f420c2288025014e0f0c1aa8713030232341c2853106d6476c1718370814f420c228908f0a6a476c26a80a7203e0cc40208cc90f861e94078ccd32115029e2f2905f16060af40608003014e420a060ce830b960972053c25923d5019654687130be609a4298825123b60efc1d783ad05e2019426a821f0cce03c435383908103173c2e3855e80ff012c15a908500963f740408f3b08b2029c0018ed700620f8c8c684d52432179482f82371a4201fc15e91e2814f17940604081a11e009402580810006001476b8fa101d2407c0c080a708c211a408781a50a8e076642f8422821f043c27885b8814f109461183cf0816154c41280a709e20692040c04b004a1794040844908c211a410d8e8320be00941ef81dd1076101c313856107fa279c556408188423a0c2f2905f10760ff44159087010210bc76b851900660f3c80f407d806201f2096c5a70e4a158a047c4250e9235442e385ab026101b656d80f280970094047806d03b2012c846908308a204b2025c67b03ca429c84d82cd09c611443ed8b19005a1e643cd83271c1646c437982850ca20d8c35e86c10d2e14c48ce88c5009504b65a1895d005a04b4193901f16861f9c4ae41d984e2137c0ec82cd211e282c8414271a152429c84d84510f4107668588cd5214101b604780d7004a0764084806d0606137c43586fb211a417c80f80e504e22672181c0d7214e418c81182711e7e11643c741d9811e42141f6908d211e03ee4d787190fe9023e012808f210a0fb48468fdd01f6420c2288be3203e0d54389822714ca417c49985951e7503ee036901f01f63cec01c83e281f701b480f80fb1d062184019846f1dad03ee084905f12660d2c193824316fa000c00281d9038e0af416f80fb23821d1484585310b3a077a173c451106905061f1918708a23cf2036c06d0605023e012908507da42347ee908f0586420c3a3905f011e2fe480f408fa11a421416190830d7e0fb41ef87190fc21fd41bf8a6f057a023c79d84590bd61862047c08f08d20502167c4510d390ad608485e520bd040e271810282df05e40b7425f87be06662078062804b4224012906c81df) (ReplayFast.packedGroup 6 0x6c00e81a1012e03dc22d83810f5e0db409340ff84ca44a204fc0350dee1d6c00087090d0220341b18371039e0e1c69c8861108626b411c826507fa135415e801b003a068407b80ff0702166404b836d06fe027a1c0c0f320190dfe340880d0f720cbc1b688850f8a02dc93884e486c71bdc3ad8681101a4494891836308d644bc6f789ab047214d4442819d11290dee873840d206d0db637b8773065e494c6788cd706d90dc601a8681101a1ee40068fb91f6e3f0c222869d07c2049a1b6c885058a0afc114829907b50d8e89291230ca644ba1a7c78301e50d2e25d858286671bdc3b9800d065e494c5d68287112a33c415e829503f608c40d9833309f62bbc079831f19350d260e4829503650a761659252836f0d242104127806a460436686f70ee60cbc9298cd7110a33c444a82c5057e08a40db81ff053a00743bb8126869310bc0274343807e2212199c027201d0c8602180351ddd094e314825309390c56229845522510c1616491ba82eb1d441c5904482bb2cdc3158b1b0ba2367c5d8410786d6041a062c08d018a0212083c1f902ea07d2071cc8d0302069c0ae855f0b4a041c0714303852a0eea16ad0e708a243b208fc40f100a047a139c27305aa3aca17fc2ff007600d475942ff9dca00c47ab42d1a01643c43de915084d344a47ff82311881080e7ab8ee5070e3a3a081c103040508ee31f869682af17142e3815683ab0b240ea4237839e0ff438541c3838608ea107c28f1b2e0a420a4c1490d424112101c4c304d23d620eac9dd09be0c120bac2030692068a05cc0270171036e0ea81748163009c05840a181b602820bfc3c102fd040e01d820e819301240d440c1800e017a00ccf3b05e2421400c80ca807316942af40198092420401c81090032000c84e803d018241dc43c805b20fe3a2437b81cf0eb61e5c38f40c18212000c060805b02063a22060c10900061dc484e40198072042484580c1046e016c8448019203e28ac0648e84803300242f18018846f0d441da40c1a1120424841823702120c0c22a86f723d61f84298861f0d7a337c843403982a6422c16880390bc6002483e908d01820ec201cc153076a260c1a782bd000a00e461c901e80734094744803905fd0b4684582d1211e41b4528907c85a30c5400182d120ed0c564aa906c8617104c1a88194860b473c901862c860700ec01e90708333009c0cc42f180920182171c5c9088d0b6e2a78760826b04d480642d580663cb215ac5ab032d0a1622c90ec84eb48641d24273807200c4767427187ae3bea136c55d124e1794296426980623ba2072c72701c9097e01e84530d39097626f886084970d5c75142418a76475211dcf3300663ae210fc00902a5084e37b88cf101d083e02187ea80530cc429c8029060a0a220eec03103b905e62f2817883bb024400d41d78aba288c2c58144838700c44c941a98006424a0d3c181027d05de0bb910683271a2c2ce4177a21a33cc88841738a6e004c25a866b094a109c3d988871a09057e00984c5098e09340abc55104e9054e0019088829b010440b414980821a3a09ad001200e0b0c8054115806a32ea085c0492125038e2d3815e814f0c8418b81c68147064c16b406f80821bda011cb1317d100860eb81a2803f0d643e9400f8b8a173c27f81308007003c01380032101003e842800f003e21e4010802300de00e479d406f8146407a011c01f01460174007901f0dee202c42d8327211e14e45db872c803f41b400f80cb2106010c037401f803e042406540218146007c02e800f0046032c841908f0042178c8468cc11fb900860108343210e0c3c053908a804307e40fb82930522091416d80208197210402e4023804602e2051c00f0c92007e842906d00be007c82f806f00763cea037c225001d01a60a58132803f007c02f906d00ba178c82f908f00d2407c0bb908c80d314e480f401fa0da01a402e805f003e178c021800f00de14d40518cc101c5028e1f4906680df41a406590b0803f01742f1908f1fba017402f80690086417c1188535081e01bc00f84490832356c846406f846233d40c08c8d027e16ec0374069a0da017402f908f00d2178c82f908d09c211f2034cfdd00ba017c007908308ce028c03440fb8706190a03fc2430d89013629c808a805717940b7400f80ba003c02d804d02122102007c00f00ba013408580fb0bce3cec0158a2b18da01fc80f40fb80ba03ec026410b801e017c836905f1d063cec081c1cf05a903c629b889c801f0174078804d005603ec007901f210e1c6c3dd400fa10e28cc00740fb8bce03ea078c0f100be040c740901d20d6417440086dc8207017c078805d009a00ac081901b20b6042483887bb096a41e400990748207017402f80f1203e178c846856920bd03ee841810920bd03c6026805d00be41b468d90831d06010c82f80c38dee1d6c13240838106217a035c02701f50136024804d00c3009c840404da0fa0174078804d211e017c79d833120be08dc39891b8809b0174030805b009a008e23384250e9235441fa85ab0045018683e80c300ba0134035901f0056040c79d8a2b00c23e8a081cf451456428a035c0c300ba01340358fa521523a1c79f902300720cc42d986f1231a41cc36986cf00ae3b6c2f382fb041e429202bc039029602448ea8a5700ad01ae061805d211e))))) (q (q (q (ReplayFast.packedGroup 6 0x470c0e481fb03662cdc310861b0d7e4552063c5e3018e00347df40c7817e006c0dd80c7010a1a04895829986ae4552063c00d02e20a8c155803f006a0bb40b882ff1d9e2c0c19984f1018d06ee15580351dfe05f673280b51d8902fe00580be81a308c48b38035231502fe05f809b05521fbc1488ef1057a0c9c01a8683227d006e14c90f3001643bc873801b0552026c874853505220c9c34087b9101a0344938409f813e05f40058eee82fb001c3f78e99057a361c8b68238813f027c1548291064e1fbc15e8043230204be44a916d03f6479c6b540d1896a298c343409f8016001c77b8ea1013e453a05fd1410137002c05f80d10c92026a068c3530ab6034204dc0bf081a0b5401382f721ca02fc18382a905220d1400382410016009c48f817d00960ecc0d18d6b04d6026c7bc812f1d6905f615480bf05220d1419382410fde009c0dd817d1ad607ec1829122837702fc1548291068a1fbc15e800b05ba0ecc6b581c9037645b41a1434f806a3bf21a1c0271b0e3bb2199cc07030230b2183c02722550bde05f8241099245243f782a905ee077a16ac2d5081a02fa16ac00b0532001c16a801b1a723a3a182c04311290a66005832105310bde264865b0c710aae112914e84830a8c65140bf817e0aac82682a906ce412205fc2ab10f202fc12042d9896a30c2120c00b004e00347768fb5225644bc15487bf05221b4c19391d5048214c421a9122859309bc38840bf855621e400382ab001a02fc7df82a906ce3eea05fc2f7006609fc16c87bf23021b44369917f017e1354164916b04820c9c449430385523dca17bc00b1dee0aa41b38ef285b30afc16c82d187fa3a62164c8611d490b162cb8e648557001c15590370556009c87282ab0016003416242bf80661efc15f873a858b3b941148fad1d1e1efc43082bf8da2135405f42ab857e0aac00580271dda3a5c4bb875b04720af43f7912a8557003416282ab1f7e0aa42de8fbc855700fc37b86f10eb61b4416482ab017d0b260058ef70db21fba162c03f04d23a8205fc14b095e12cc25a8531017e181444e42bf80163b3c01a826920990a760f082ae853308948a782698dee1d6c3f782a9057a0a440dd832703921b1c44a42658162009c5208306816312c435d80b0845b0fac3c68e69062a3a62114cee5006640da101d1d5247a29e2100c007002d076e1968342839b0d2c6824017802e3a5400b8e8f039a005c0ed80271cca3a5c01a83d71d321f1c74f41db839a005c74d8e65006a00341008e970bc63a7c75182310f7a1fc42b48e7d1cd239fc7328035036a06042f18ea305960f641938c07077e0f2417b81da840300d46c386f722da1d941008e991d3e27d46c185f51cfe20bc45e4201806a1bdc3b28d8722da1a043cf8c5118aa3a7c20a91c322d6459c214842b03fe07f426b84db058a0afc22741cd802e39947478ea5006a0cbc67882311d3d0686190801a824f00fc061c0351d9d006e1f290e6802f006c00b90ee8037005c00d8085806a3bda00dc0170dee1d6c132914e802f005c0da8eeb21be44346c3823122da0e6200bc01b002e021477280c305fe0f9401990e71a3640da061c6f70eb6049a042c085007e00d417f83211a363b3a042c00d004e1bdc3ad81a10bc6030c0da8b4b010a004c3538b4b0c6a327436b834e8343003437b875b004e178c04b80c3a28e08c40de82cb2295005e00d801721be006c00b8eeb013e443200bc0c3002d050e22a807c802f00347d690eb1dca43cc01390e901d240dc1ef801721da049c3ad86f705fe119c0db85e31fea073487841278bc6210c87840179b6e43cc7728db321ce0f9429a869d0d021bdc94385990f721ea43ad9271082e12dc25c8429039e210c00b40c381863bec77a832f046238cc2f18ef8818700d437b87730186178c8a8829d22a503fe34b80df0285006e00d90eb1de600d437b875b04ca451a00dc01b21be3bac01a9105001a3ecc00086f70e121d6c2f081cf10c226b411c801d09aa2c1c7fe409f806a030a00dc01b002612d4006809f1dca3bb407f803f05fe0c84767863507ae15744938ef1130a11243d18ec481ff027c77281b50dee1d6c2028d831de9027e00984b5001a027c87280ff006e00cc17f90e7206e0dec31a8b4b0aba43a414a89850bb63fd207fd0e5001a3eb400086f70e121d6c0e7886107fa08e44d684d5003a0af42e98ff4813f00d40068013013e0f5c31a8b4b0f060a5464e8781110a28e415e8327065a03cc409855d1fa9027e00680350dee1d6c0da80970bd203fc134809f20021f1c80340ff89f60f34448853104ca3ef4374904a813f0b2411c40978d4e004c1a58d05199a06c431c852509961744216408586060b4200dc01b1dca00340da8efb1d7e321c6458eed065e29447598085007e0c847678405060a3b140db844906e61582042ccf1110a2254114822d052e0a64100401b801a006c7d690e521e6080c04290e9012e00dc019837a812f0ff40e78aff10563fd2042c3fd039e02d40748ff5206e060404b803721ce06dc22483e70ac21e5411387092576021204bc1cf1a720f1c124401b806a006c37b875b039e099457f900722a61bdc3ad8843039e025c1fe882a812f0ccc896401b806a1bdc3ad80010e121a04406809f081e03fc0e783871a72218411c826507fa2bfc2cc84d5057a) (ReplayFast.packedGroup 6 0x3406c809f002e015404d81b5003605340c9820b03ea089c003814f01863ed206cc01700aa026c105809f000e06d400d814d001a064c05a80d9065607d41138a0f05963be48968ea3201609142b08387089206dc7ba40d9801a027c00b8055013606d400d814d0326082c0fa81f70742053c128826b03660a5405a8055013606d410581f7064e07d4113800701b20a1c3b6916d0372101401889ab1cd102d6006809f002e015404d81b5003605340c9820b03ee0c9c0fa8227000e02d42f181d483e3082c00381f70e862fbc102813d085e146462141d5a22244348898477040247cc1cc40b5801a027c00b8055013606d400d814d032602d47d94193841607dc0fa8cff169609bc1568710829f0534105800703ea081411e8b8b041a07c4156866f0c7606cc26587830626171c10d8666816b06d400d809f002e015404d814d041607d411380071d2a44148848eeb016a15840a78ffd089206dc102414d8416001c0fb83d7081a1dfc1e5814c8257004c3538557046e130423d8cde817b005c00687471d8239dc1c38f1281270cc429c91cb0675015602a8017013602f4049821d013e003477981d50bf204ac2fc802708ce1d0c5f78007084e0d945eb83f5153e1a2c0fb81fb032641220eacef3002e02f4049821d013e00348a381d522960b2c6908f6e83ab009c5f7845d06ca111c2eb831c817b178c049d127002e026c04981bb07ae087489e8ef320920754019814b0f7e25dc80286810da21b4c4ee886b057a135407a80f302da03dc09984a1017909168a1904f01d2456211cc1b115a9024e04981b50bd104ae13983dd2295024e0958ef3002e026c04f821d227a453407490490472001c049412b802e026c779821d081a453482480330f7e0cc409586d323aa0f548024239847207d40fb8245047a0cf40d182ad0cde18e45ed859c8473081c1248106846f19b425f8636840b07d4102823d0299030e75f8f09046e39d202ac00d1f75005e00b80c30472015416585a880ab006c02a9106818701541dc80c28473015489940178016005a100c7e3101a186c342862116b5005e061801b00b6005a02ac00b00aa00dc100801b0186016c00b820b0bc607dc0fa8327044e3bac7198ef880ab002c100801b0186016c00b820b0bc607d4113823900aa0f7475142398036015474a42018016080401b8ef28403087410086f70eb6030c42185e322950806061801b00b63a72061c00b018504be229879f0f521ca43e68b8e8187030c89182390186006c7768037040204bc89342398186006c882414d87920a72061c0c30472006c10082ab029a41144028f6b2266027c10585a9041a0cac15e81072002180c15680ac8557030c11c801b040204bc89942398036441c061c01b04720aac10080c3003608041058ef508a2001c0fa8e65044e15820e6c20b00260a7c0e642ab803608e488684510136082c0fa8007044e158474a429f841633fc2d18d9b1a0908e611c801b040206d47798037228e114417382cf0c8e47ac824914d200a09a62988355191a17ca124c2ad0cde2b5211cd13d1de600dc112c7c7228d087600d910a818700dc097409f8016027a049d1471ede024c74e409f9dee452404f80c3041607dc00d910f025e00cc10e810106fa108c5998a8d2099087610581f5176218241378b1a829f053c74a41bb86aa075a056c31f0365020e10581f703ea0f5c04181bb040a2f0c65a408380d615645388083015906ee212820b03ea07dc17d8101047a2e5a0c9c0331111053e1c38f60825f082c06c8295036607240a781f481b3082c4038884818744dc005809f0186452410581f703ea0c9c1138ef7006e09241a488848187006c887409f8016026e100801b801a026c00d809f019a030c1a88262819b0aa45a5800b012d030e00590ef00360364066914f06de030c11240d9800e002c87780d902920aaa06cc01b013e2024006809b099e06d4948873d06a61f4c14f81b1035e0ea40d180d9025e040c15540d98e7a4a4415e83530e46036432d86650cc2175429786970a9215540d280770c4a09f411381bd0eb60c8437b412f86a62024603812e813f006c43c809f21d505f60c98638813f006c04f9149019a002c0938268813f006c43c809e825f2024948873d06a61f4c14f83a905f9027e875809f2291021e4d481188037006c04382a9022e031e1b382a90fde0a4405f865b1a9a0ca431c40bf85520a443f781df0652144c2e789ee810f006c8a4820b001607d40fb8227010e02ec0d981c903721d6c63282730ded02ee14f82c9166d021e08b820b03ea0dac14f8366810b399c5548e6e8037001c05f800d01760aa400580850136006c8748ee51f5a3a3c04390e50bc6031c878846708ba1d0c0e785bb06ea158c0db8ff4810f021404d80bb001a3eb415483df21d23a3c0da80b5010e3fd2063d0ed1eae18c469040bf810a43aa05dd0ef010b002c00d80bf010a001c3f782a905220e7c19382bd036a04bc48f8ef31dea3acc2de84670bc63b3c0db821d01760bf205fc0bf010a0aa400687ef05220af41938ebf01a23ef205fc085055202fc00387ef057a031a097c035025e361a063c0c7006a361c112916d04723a7a063c1b51dda05f4043c1710bd102160039157010a031a027c04f010e0f3a063c0c70d021bdc3f1875b0eca45248a782311b06)) (q (ReplayFast.packedGroup 6 0x45542ec84e3059a2dcc27185f10e7502de8458017008a402444890cd001633941e083d1001a074c2f28fbf099e071c8aa84e3059a093c5b4891d000e043405b80f909060634334421783a20ae2050c85120be33940508217216643340098c81064e22540fd8cfb1a0a124c6704217a0be3394050855b060a14c42e090c6808b01142f180450bce212402285e720be011410b8027045e025c493855d0a5908be02285e72199085e02285e710a10706006805e808b430c022826d22550116891840f008a017c8958077801a017c0bc8217012d0116022912502f244aa022c077008a103c24f805f225603ee0098d05001a0d2a03bc0f51dd9005600a8353054e017c3ae841304fe417c0689078808f1834304849316e9005694883530e7a0c4402380fb0d220eac1a9873d25220c44023805f00ee068c1c1801480ef0c441e582bb0d4e0052023c00b0e7e005c0e080470e7e133c404873d25220c441a9822f046a48dc15985e70faa176400383b3076e141435587690baa101c07f852f0aaa06940e2862500ee09f211ac73f037108be39f80170e9e43320e0c4992199011e1a989c30ab6011c34a4015802a1984348419f9a7a141a0b7cffd221a44248838cd52225050e1439104822701045764103846a050a079c145056a04fa06ec0dd21a6115486a40dd88b2114c86b40d78092418200ec05f001a030402f80dd0cba03cc735801d1e1e03e406b88d30226179c7b48f7d09c614141fe8407125903ce2f38f69003a037406080d700be234c00085051ee600340898e6d07fa137c4bd84b50c7619d449680f91e110376181805e803b017c78e829f1ee5000611780c11ee6017c055832b081a07040f282c30016040c0b781c91cd2067c7b483fd00021bdc18f88bd0e761c243b98bcb09aa007492980f701ba3dc40798236833f0304055805f1ee60cac20681c103ca002c0818e6905860af47b58f6901560ff418f88bd17522f2a0b7cf73038207940b780ab00be0cac16d840d0016040c006883702a206cc14a819f038e0af419f419f80be02ac7b9832b001620dc0b7800d0382079416d8151055e27840d9819f049e09bc206810301820b0c73486090cee12bc26a88611ed1054610a83b313c223f40e383ad02a21f4a16dc05f001620dc00683c107a20f240e982ad049e0d644f081b3038e04fc0a2823d05b507067b9805f045e02ac1958f57041607d440e81c1055a06ca161c027045f08bc2f38f68845f0f7c11782c300be002c16482fe8687179406d42c38bca0d0c7b68f771ee23dac1618f7486873db42f286f91ee9036e3f780db05ca17ea19fc7811ec108be7b485e51eda3dd47b88f7309ba017c19f8f6b001609b4139822e867f0e6c00943298156103419541c3834634b41f940ab86523d247b9805f038602ac3f74329802e3cea0e1c16f0386056602f830f0fde0aa40ac82e5052218e431d835d0d620ca219dc0f912490cce37b8773200a22348a5402389c60b34011432b9ec23cb40138f69004e0d1c0088407063e003478483fd1ede0cc40b7800d002e3d2400581651d660b240a5835f13450c7e0b78f76861f1fbc1548ca305d60b9405f80db0bf50a7e17487ee82df009c7b4816f0bca070a0b7c1c300be001c18f816f08a23dc20b7cf7306560c7c1eb81c300be39a41fe8f6f07ce05bc005879f1e5a047c14f8c93061d0cae7b786c31ee50c7e1eb8f6a861f3d6c12ac4511a7108be4308346838702d47a4417780be3514005820b045e2a3417e800d03a607dc0d98327052a0ab42f282ab0bce1a2c017817703862214887417782ee09cc34088852232048c89b4177881e0e2c442911902ee40fa117cd45045e0952135c4e310c109566a281f3172a0952128c3a104d60942182c4b50026433217ec24303e903d6005805e815b03b407a88ad063602b217dcbf30db508f616f823c85ef00d481542ed8622355216ecc2317b21df2019c44700650b566a2811711a612120eec3fd03b90b266a2820b03ea07dc155830d03a606cc156815c8557082c58e8bb0817706cc6b580ba853b3bd40188f708507192405c4259861e07e41ca8290849335141244109802e0422126c00320c909261de822f867e289a023c22f096212cc35d8046847b0bbc1d94237a0023fd473e821f88a2010c69c421d8436083600d8201002e103c106800904b20f7405ec5e30179083600b80030419086e00b906c841b005c08585e3215a0b2c37f83dd006e3b72102c0170091080600b908083ab14c48e841b9802e4332019c42317ca1082014c0330051054e0db81810892226406240959dc200c47a4408f812a281404786af1961036628884bf06c1012e025830e81a3005c83e8079802e087c00b80790186260c1da90891dae0af419380d08187005c0a940bd802e423205ac01700310296111829301ea2c0c0c5835c813f010c1a7409b849a14fc1584085802e41f203cc0172115015657784fb079a1434052401ba10e005e00580170136015410581f7064e02d404f81f500f206d41d0801b001a05340c981f104a209ac0d982950bc60a1c3b6916d0ee6089c00382830372073c0424079836a003400d809f002e015404d820b029a02d406c80070186075403c8a0f05963f1c05e8fd080f305340c9820b000e08140db818117162f0c03c841b178107562ef8a0e8187) (q (ReplayFast.packedGroup 6 0xdc01480330106008c86290cb08a2191c1678be71fda09a486840378046431401b80bc8053010401190cd20be00a4868800b02c640c2020c0330106008c862802921a2433482f800b02c60b9c8a340298046431401480410226002c80f4029806600a486686f12182024c8164029806643340418023218a417c014800b0552044c31190d1059e432a019c033218d024612c83c107a20f244da82a107e6070c19383170d3218ec25a8334810707940bc4033804e430c865802701ae008c862800b1dc200dc3e3402985521342011c023005200cc864406b9dc222747d34033804600a4019905e80c712fc31d851f095d00ce011802900160034019806300d60534041406b841607dc0fa82f50175018e0118029218d00ce011802907ae431a014c05f00520b2402b800f006500a602f80f5227a018c035840d005101ae194914880c7017c038806b006500a602f80071a8a00a2011c0230bce127c02f8d4501ea0254164806302420244053c2fd035a081c29981a280c7017c04a82c90bca018c0e98f6f05fa090c0e381b106d2077c8a4406380be025416480f50bce01c403185310bca029c340914b06ae449a053c07100620a74776816b1df1025602f85e501ea17e401980572292017c2fc803300ae3dbc12482ad048624cc053817c808b2b548a4402985fa090c0d682070a66071c0d182df0432263423080ae8047417c0118879022e433415480c6804743040f28029218605ec0038e8b219a05ec0068fa700163b841ef849f2196008c81680e921a20114864402387fa05ec0058023219e053c7a4809504f1053e0bd800b02aa003413f814f2191008e0bd800b02aa43441fe800d1f4e137438c802310c21f847f6809502a643220bdc1e50052035a0bcc0292185058e00681cc81c700240714155801e06ea0a8c9f7036d037606e8da8820f081410640cd801a033207fc127045103163de80d0811f0ef402f407d802e407a02dc9cd01a1016600b90c4803b02ac00e4029a16600a402d8531084a108c3a18449084e3d2482f80071d1601640fa822700fa023c770405983f6082402c8ee080b7016c047c08f2191016e82f8ee100b640b401385e3219e432c0068fa7219a0314193808b21a2064c864405ba0be016c062c1f70416432202dc6492182417c2f185f921a2433c8658327219a2edc406870721920a1c10581f1052a07d412881b2805342cc01390c7218a178c86590cf005240b4324805b20be002c770803701fe31b41f48f491fda06040068385018a041c3e982ed03de06cc0a3c2fb015903fe86290cb004e431c8678029205a14c41cb835501fe1dac34a412d80be4182090c70d067a0ef2086c00f205903ee013910481ef009c86140d3804e449a025c24703161b6a014c04b20be4324320802880974324069804b1fd9034e29b840f093e034c868843d064e098c82f404b81ee3d2482f90cd0096098a07bc537081e127c46287a50dda034c868819102f60c9c11381f320bd034e18590cc80534304207849f023a00a4193833121a206548664029a19e430401490d1219a103c0b9800d2166002c0e64029805202f60058ee080534304865853718663fb40c8880b101a1bd48e787070051015e10582fd000100ce038800b000e09cc02b802707ae0b24031854b0a7e00cc2eb800d2292449c8a385e5063a11648c3914b0b36138c80285670eea098202bc5e700e2002c02b82c90123018c09684211aa215f41714057801601c413980070bca015c340809104963a6a048c00b00e209cc34085e501220a648a04091801a002c03882730326451c22c8d3880af002c0038249001a058c2f2807104e6351405482d520863a5c88291251dda44b47da80910f7e333c0a5918d0da63ffc89586cf05be0ab402b884d0502212a050c53b011501de33b81550961011606b800d0325005617b8eca801f003c0508d1b00ee005402d8e830142003c68d8077008a034c1ef81cf2106087402186170179034e00a807720f9028605a804480ef005c022c00f07be0112007c00f00ee08048614077801e081403b8ce50142249c51284491dc242cc01a8d39108d01de102905f001f01dc136800e80ef017c005800f02f201dc07d40b7832e17144f0402d849e071a007d08b002e43342f2908b001a422c00b8015008a4334016818d07be003c07b8f7319ca43bc01d80b7021a14c42ae80d3226d04368458017219a00540c6804507be00b40078144816f422c00b90cd002a063402283df005a003c0058769016e1a4c06f8146816f1da42ae80b7180103de0058c8d030215740d3800d0fa61da405bc215008d00ae6c981510365003e0058ce503960d341a0800d05be074c01581c7049e001c58186030302044400784ff13c22062016c0f720120054887908b002e0114866818d19ca43bc05b82bd0bca45540d5810d064e0f140908289005a0c4c0d9876f089207ec8be89270bee44da0d5d00922aa138c298855d226e010c8cc914e821b422c00586950d561ab4006850081ef422c00b804507be43342f28505001a00aa05bd0092116005c866800b008a02dc89b89270bca1124006915512ba05b40d540b7a116005c0229009219a33948778043016e03dc08685e522a9043627182cd0f0902de80480b7021906361088216821b422c67290ef0086005c02290cd0bca) (ReplayFast.packedGroup 6 0x1a4000800b05fe001c74782851a7101a601b80b300d6017c0038e8f001a43b403480a68097002c2f281d3009614841db86b10c7101ae059806b0032005c0058f49002e00dc20e802f21a242cc770832f07a61d943b981eb050e07ec14a81b30392001c0ee8e8a8177095c04940b3a21a00dc012802f0166002c0038e951dd600dc0138407221e1784006840d1f660d7c1fb8165207e052c4d140b3a20e00dc01280070166087c74a40b3806e437a052c037004e027c66d4095806e009c87b402f85e2003c01b80950bca029405d86c300261a9c06d800b005e12a42ab80470166098406f869107460de2059c037004e00f486f9105221a02cc88340bb814a0bc400783d70016009c8958037029202a68a7913704aa3a82053c03721dd029600382f0812b0bc400b800f006e009c81690c32166432c01f85e9014a04ac8628451000e0252052c1b905e1025600b8027218634e47454093a11614c42a5809b012613b407783d7006e06e48878b151ae60292049c30707ae00dc0778055004a002c13f803701fe0fdc37b880b22aa453c5db9156810b00dc0d08255226d01a601e800b006e095c03484b1019e12cc28680ff09aa0ac43e382d10e7501a601e8257006e14c404d81a10f8e00dc0d0918d0e7200f412b8eef1f6e218426a84af01fa04e40b68069208901ae02a80270bd10156102803d0bca0f34298803721660154816806b00160122035c32d20be00340354055807a13ec577814101de0604411825b00aa001c042403b8076163a02cd13522761534873403d80b2017c005803c80b746048bf86f70fea016a01ec0590bca025405380a9017600f202dc4e3059a1ff414d403d80b6024c37b8773006e02bc05e87c7007a147487640bda1ce147489c40bb8152024c37b8773006e003c05d90e722722a6482240bb80b6024c37b8773006e1f1c01e90ed1532412a057d13b0f8e454a054c05904fe016c02f85e501261bdc3fa8773006e009c20680a921e2413c19688f303b607ec003800d07ae0a540d984071d46285c7e0835f07fa0cea054c05b012609fc01b84e3059a2234328832707ee1af46ca40a7812a029c899803721d601641eb914d065e179419940a7812a089402d40a1806e43aa04ac03701fe10340d0405b80b6009c776800b00b6009c76c80638012032202dc05b00b2018c049802700c20c1c2f2912d012a001c74b4095859a00d401386f123622234196904311221fec26a87871f69018e01b806280b700dc02d8063804e439202dc05b004e44ba02dc0590bca00d4049832f0132009c89640598126016403180950212005c01b802720de426402d810a812b018c00b808480c700dc85980a1012603dc02c90c9081a3b8404a90cb205a0cbc01a89591e9222148668295086a018c04dc54b0135028e1e98ee08143002c04280f680b3016407b801700c2016602c80a1008608143e390ca814300dc10d80372165016602c90828127024c80080371fea028402f800b001a0f5c8068f8d065e103421a853102cd02867f680171fb902561eb90d081273f740478007081e401c01b8236811f009c7ff4085806e0092041cb47025d01fe44a90b280e315b427a826080db03448604067802e430a02bc07920dd010682f803700f241b201ec027225a1f1c8a840378046005c0248023002e0182019c0c3004500c6042802280530b7c17781a28047020c02080330052008c12480571a8a023c2f28521047207d418687110c71008e02b8041004e00a40198007001600f46a2803100460f242f280710362020c03180670486071401b807f01260b4c0d28ad509ea01b2049cd8f0b46130468b407f804e1a043cf80d3045a4014271914a80cf010401980710362020c0318029004e015c2f2800703a601fc0188023038e07e415e82df062e34b456a810500ce12cc26a850701d616b416b832b0d021e7c1168fff15ee410a041c057229101c6014803300ae074c0d982ad2291015e0208029006600f46a2820b055607d40fb830d03a617940d982ad020200bc041404180fe00a40198d450082015c10582ab00e207d40fb830d03a62f540d981c5055a020c0bb800f0bfa4022041c033041600a46a2815c80ff00a416a8032808300cc0188029012601042f2824903a601fc12181f9038e0c9c16f8333221501fe01485e500621a043cf913d22963dbc1ce85e7224d0106049808300fe010489e910b012a00a401890050fbe17948a540958052090c04980331a8a0104003800b0bca0b748859049229a452c779914706620282049c0232265020e7b7913d229a2dbc8a3407f806601160038e9c80833eec01ec00d006500de22080a9080e094a019c05f005100c6014805f001600a401980311a8a008c0538174806700cc018802900460f041e488d300160d6c4998174806700c4014802304920f040e9800b000e05d417e8243038e0b7c4c68c970b92123c0514031805200c41aa80c117c209241e4800f001a1f4c2f280df047600a41e0835517c2179406f89331a8a02a400781d30e26008c15685e70d2e11040e284070aaa15241298197034a04443388324806300a401882fd004620740e981b3055a44dc01e8f72806300a46a2820b0412001c018807f04860b742f281b1035a071c29982f9062e0112018c2090416008c08f8f7b00623c02014c17b017a)))) (q (q (ReplayFast.packedGroup 6 0x68417f80ff21da003c02285e521e6437c87884dd0e321afc03287e10fea192c7fa85eb02a2112430c403da0da005c2f390b2806f0ba4151828c805f119c0274021804240b2015c201025a005c861802b220a0104895402b805e448c02a827f220a449c01f802b001e44ac0b99042805744ac882803f225e14d4015819b225100ae015910508d600fc017800b013e33c48979105007e2ea425a912f00564414235803f006e17dc54d8762806f00ac882846b007e00bc005809f0de244bc6f791b10dda0674015910508d6050a017c02b21ca00bc8958067008a4412017d127007a00bc0079042805f44bc1978017005e00da02ac0152249011e17283450519011615482910fde002c2f2834303be04142ce403da256019c01e910500830d0c893403f8056439201ec02b21ca005c017832d006f3da40949128805f04b4005802f0056430c897846b1dda37bc6f985e5006a44b400691290d0233c444a88851f6a1afc4068233045607fc14b86890d0a0f6c40d86a4805f0054893800f2256057c5a5829503b6410a015c201004500160028032804f14c40c081d8804b005c8574021801e075a00ec05f0fde0aa41a1873f05d6328c05f4015803a0054069401d804e017c00a8045004a00540108f6f003a009c02f822100163bca010c01d004e0084012805f001600bc00a914d07ae44cc2288d3900890086013802100be002c012801d002a442c7798055065e00d48a580071d3a34e437b844908a2202c8998ab5176d0086013801d05e2002c003800d0bca00547798e9d00563eec1fe829f00420afc82a402f806e00d413881a08057452c74e8ef3200a00d41354027802a006e00d90c8804b00548a3401d81420056015801d004a009c00a85e501b60122013c02501aa00aa00ac02b007a00ac01287ef006e00540178d6b037e0bcc003804100f2009c0f08277007e112404480dc807f00ac00a801d008201e486280430d3500be020802b00f20054862804303f6021c020802b00f2093200ac047005e07ec01b8041005601e4206801504fe22540cc8327023100be017842f0c161234210402f805609fc0cc803f006e00bc015840d00c60094154820f13e6036201fc02504ae078c2598d8f107d005601f8014808f00ac005803d808201e482f4025805600942f28056804b230c01e8025008200ac03c8059008e433202cc025008200ac03c90cd00b20184006908a80c70f041e4835d13690166015802f006e0ba432f805904460a4c1c4831b06ba05fc08d4059805600bc01b82e904461954149403d81ea0162012c01d006e00f40058024807b1034015804100f2007401790cd0092453c01e915522ae413413380aa80b300ac02bc04100f24332020c057006e01048594057803a012401585e5006e036c8774041802e06d4020802a80a3335c35f8bb70d0a18642b78457089d007600e8017004e00dc02b802a803b0074005802700c6007607b805903820074207805100560a3c148802f006e0b941ae837d0cbe17940ef806080b300ac0138059054a0a8c84a405981ee00ac2f2802700b2036c0e081a880b3016402f8037246a00ac46983b318fa0e846b64059803a103c02c4061805e099202cc02f00ee2c7c59b860d0c4a207c21f4051803a103c023c04700bd0086025865f05d2056c0c082ed04460082023c02b009600bc4698241061e0ecc1db81a3008e06cc6a4807704de1822025c34518f9011e017802b061e090400688d30bca0ecc1db81b300ee011c058401d805600bc013801d081a4244187802722b5007600e80272085007600e80270056179484880db22b5007600e802b005e00dc0ac8094803b00ac013804b0032063c469800d0bca001c00e82e900e22c54276819e803b009c0158019001a00bc01b8159003a02c4298808f1f7e149c77f404b805e009c2f284350a6200f484c909702161afc04e403d805610d404d803d0bae14fc2a585e5005e036c0038c790872106c28d85b4807b02ec21a402b8056012c013806700960182015c05f006e009c02590e50056012c07d402b809600bc013912f004e012c0159043004e012c02c9123004e012c0178059005600dc243800b00e614ec028803d02da10ec09b84270da61bd43b1880b03d633b4343403d8a760034003803d0bca009c05680ed03f606c419185f70ec61bb434386990c7244aa028c53b057a07143978965010a11240b6808d000100ae0038059009600f400580a5004e0034034802b0002021402882bd03a206b40568183076e022e0948b1f0d62453a028c085057a01440e340858512084c3b9402b801a00f4005802f006e0604035801f047a0b7c17781b30b1a0ddc2a1802b034d007e0c0800d038e02b41238215003d01ae00681ad028d01a60258027005e00dc2354059881a012c017800b001a009c01b84870bca44bc894912d1dda3ed4821808b0a6210d2025c02f016600f4035805f00d2001c02c80010016012c7528efb006a218426a915704ae12cc04d80ae809700f4025810f007a024c21a404b8016001c0258ea1010a453a025c00700160c8437b832f007a1d943b981ed24a60a1c11382bd052a012c0e34059816601a401780a700b1020e75283fd10f9016601b808300b1029e035805f001601a40178037001a10341fb812920963bd47de8319086901a6035805f006e) (ReplayFast.packedGroup 6 0x17940078fc122723be482784250842052c298842f026605b445c401d8bce0082004c5e70056006c1fe80050012002c00680110056101c00e8035024e0c8475f800f1df6008c762815b0302007c775806b015a0cbc0d982ef06ee2b82011c0f909be048c42786fb0a6203843808422803f00240d682150422003c005815b0052007a00ec0050016004437b876503d2089c00e8211042a06b40e385e500522054430402187fa00aa00ec227117a112430a8089071e2b92009c003000e000c00b8013003a3a52009c0050006006474c800b1cca00d400b85e70056006c0108001001a3a7c73a80131d4a0cbc2f28ea3009a016c53a8e7f004e39f2009c005002a179400781571cfe0cb47508b4b002607545674021800a00ac0108ea50bca003c7518e7f09ba0cb415b8e9e804300141978e9f000a01ec2f28ea2803b0d0c750401b802a44c400d85e70bca001400a80071d3600340058ef12212450c00e9145001e411c0ed82951696450200ec005002a00d401586f710161f843b987651bf60cbc92981eb03da0b0416381fd03fe34e4430913f0896185426c8050803700548988045228100660018017002a103c003800d0016006404b80050086103c054802e8033005400c801b068645048ab904d002a00142078d7700de1d945458227003a06bc6d8401d800a1794021840f0bce35240158dc50269006e0038019001a002c004801507ee103c6bb801b208e3ee444e8ef080370054004835f07ee103c1848d770bce00ac2038b87058a0ff473a80f11cfd006600280150086003c0058007001a007401080230bce0e7c1d183a10056071c36d81ad00020c54056801b00321a742a6913e80470024002800f003a00842bc832700160ddc1ac8215036600b404580008043003400e800f000e002c2078023004a0a540108001006600540028295000e010c01b80310b1e4422019c181006500de002800700863a948a985e704aa00aa012c005003a003c003800b004a08540d9802d000200dc01c8ea51df6040c8a9403984be00ba01bc015000a08541e59109228a0cbc0454033801200542c6813f0102160401c8130805b001c016818100d500b60028015008600b4884914520060cbc04c85e5228500b60028007008600c4016802e806300242078031200e179c11b802a8063001429a80431b8a00be2f3802a805b00548a28ea504ba4032012c005002a002c006801d0046003c021840f076e1f4c0d9816d03f608441d98025180e00b415e82e10bce00ac0b78ba90de245148ac80e5201900b60028043038e089c8fb813a804b002401280290059008e002801500860efc3e981870306179c2f28001005646342ca8275102a44fa00ec00b081e008c023840f0016008c469800d076606cc1db8339006e0074079876902c218346cd8608803b0054207800b0046234c1d981b3000e0edc19c828d17e60744007801d0db60624017860902d21acc2af8144805f0e3c63b808880470074469800d001e06c40d782a30096068c01182e90516009411f85e7166e09ec5968088804b1f4c05b80f28047071c1378b368043001400a85e700562d1c3cf808304be00ec884401b802a44243238ffc803334e475240178006006c0058005002e0064193802100da200c8664021800a0cbc196810d21a100660028015002e00347d38019218a3b84863802100da008c0078305205a14dc1014023802a001400b90c51dc200d486390d1072e008c40586870d324a1400b927105b24332011c0a3000900860028009002e3b8401a807f002e3b8400c8015000a431401a8d89218e04940298773101640b467888850512003c8688397033a194a00cc015000a005c77080351b1a3624863802121820064011802b0dee1a046788895110a1dcc09181ff03fa0a241ab83930602110a011c007000a005400b90c70042430400c90cb02523d242338bef0e8611742f1842f0a6216ec0d290cf18663fb486684ef02a20fd42e185230025008600b90cd000a005400b8ee1006a033400382a91d160a4419390cb02523d24010846717de1d0c22e842f0b7622e409e856280430054863802b0bd209740b88fec80330014193832f065a008486840038196001406880190006420c084908f065e421c02e8a050bc61d0c8448ed7211a14c41188114800700140688023065e0cb403e8003004a003c8554003800a103c0688023065a01f41978327009200ac02180c5000600c40078005018a08c4068918122da06f415e82cb005d00c600a801901c63fa2017c0191fc213f48464023800a010c01182312111008e678800480130794002c03d0046005c0188005020e420a002c03d0046005c00c8009023a042400280b900b90026004803f0bc600aa004c03d0046005c019901f001200f40118017008242340179083020e41f2017c015008200f4011801720fa421400c81b502121d1c002908f0056422401786bf107601d47ee4031808200c401e4033806600f2020c015007a008c00b9085007a010402a8879000a0a0c0274055807a008c00b9083009e015429a803d0046005c8458091210d015601e802310f2005c847404f807a02d40114041805600fe01e8205004500f600a90e9007a00ac8368017216600fc0738e8f07fa1cec26e85e521e100fe836800720da002c87790eb007a00ac83680172166)) (q (ReplayFast.packedGroup 2 0x24005801f000a00d477a4009800a179c00d8009003e00d40f3800b024e0c84005800f1df6003475f802b00220b140118ec502a211242f281851df1007e00585e70056463439c86810f3e0034008801b003a22f439d87f30892007c2f280150bce00ac00d8fc1102a44e477c915502a20d0c1229110803f) (q (ReplayFast.packedGroup 1 0xac7798e9d000a005401a8861227a13748a540018006005c00c8013000a002400085e70056006c006801d066d00360029135168e0d5c2f291508013) (ReplayFast.packedGroup 0 0x180170002179400585e7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35096 : (runProg 6 (evenMask 217) (s35096,get4 s35096 0) p35096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116 h117 h119 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u115 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117) u121 121)
  have good : Claims4 f s35096 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3863,(R (R Z7354 u34 34) u98 98),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5228,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1853,Z5832,Z1853,Z1853⟩,⟨Z2775,(R (R (R Z6550 u34 34) u54 54) u98 98),Z2775,Z2775⟩⟩,⟨⟨Z335,Z4797,(R (R (R Z7522 u18 18) u34 34) u98 98),Z335⟩,⟨Z1255,Z5338,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z6052,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R Z6795 u18 18),Z3115,Z3115⟩⟩,⟨⟨Z588,Z4942,(R Z7684 u119 119),Z588⟩,⟨(R u32 Z1414 32),Z5537,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨Z3335,(R Z7011 u54 54),Z3335,Z3335⟩⟩,⟨⟨Z761,Z5103,Z761,Z761⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),Z6402,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3579,(R Z7168 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3882,(R Z7403 u18 18),(R u66 Z179 66)⟩,⟨Z1145,Z5258,Z1145,Z1145⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5858,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2840,(R Z6586 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4854,(R Z7544 u18 18),Z380⟩,⟨Z1337,Z5372,Z1337,Z1337⟩,⟨Z2084,Z6098,Z2084,Z2084⟩,⟨(R Z3181 u58 58),(R (R (R Z6845 u34 34) u58 58) u98 98),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z621,Z5000,(R Z7725 u54 54),Z621⟩,⟨(R u96 Z1457 96),Z5564,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z6288,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3412,Z7060,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5137,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5739,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),(R Z6434 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3663,(R (R (R Z7205 u18 18) u34 34) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4749,Z7435,(R u1 Z212 1)⟩,⟨Z1185,Z5277,Z1185,Z1185⟩,⟨(R Z1973 u98 98),Z5960,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2999,(R Z6640 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u66 Z496 66),Z4885,(R (R Z7578 u34 34) u98 98),(R u66 Z496 66)⟩,⟨Z1364,Z5401,Z1364,Z1364⟩,⟨Z2168,(R (R Z6132 u34 34) u98 98),Z2168,Z2168⟩,⟨Z3228,Z6915,Z3228,Z3228⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5038,(R (R (R Z7751 u34 34) u58 58) u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1502,Z5603,Z1502,Z1502⟩,⟨Z2327,Z6320,Z2327,Z2327⟩,⟨Z3451,(R (R Z7090 u18 18) u54 54),Z3451,Z3451⟩⟩,⟨⟨(R u115 Z969 115),Z5156,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1644 96),Z5766,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z6464,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3716,(R (R Z7255 u34 34) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4773,(R Z7492 u18 18),(R u66 Z286 66)⟩,⟨(R u32 Z1215 32),Z5304,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,Z6002,Z2007,Z2007⟩,⟨(R u115 Z3043 115),Z6715,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4920,Z7634,(R (R Z534 u3 3) u9 9)⟩,⟨Z1395,Z5454,Z1395,Z1395⟩,⟨Z2205,(R Z6180 u18 18),Z2205,Z2205⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6961 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z707,Z5066,(R Z7852 u58 58),Z707⟩,⟨Z1518,Z5683,Z1518,Z1518⟩,⟨Z2343,(R (R (R Z6361 u18 18) u34 34) u98 98),Z2343,Z2343⟩,⟨Z3521,(R (R Z7118 u34 34) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R Z1040 u116 116),Z5186,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1770,Z5786,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R Z6516 u54 54),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3824,(R (R Z7315 u18 18) u54 54),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3870,(R (R (R Z7359 u34 34) u58 58) u98 98),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1127,Z5234,Z1127,Z1127⟩,⟨(R (R Z1868 u98 98) u116 116),Z5837,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6558 u34 34) u58 58) u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4812,(R (R (R (R Z7527 u18 18) u34 34) u98 98) u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5357,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R (R Z6062 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6802 u18 18) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z594,Z4960,(R (R Z7690 u34 34) u98 98),Z594⟩,⟨(R u32 Z1425 32),Z5541,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z6252,Z2241,Z2241⟩,⟨Z3351,(R (R Z7043 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z765,Z5108,Z765,Z765⟩,⟨(R u96 Z1561 96),Z5713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R (R Z6409 u34 34) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3615,Z7175,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3886,(R Z7410 u18 18),(R u66 Z183 66)⟩,⟨Z1149,Z5263,Z1149,Z1149⟩,⟨Z1928,Z5863,Z1928,Z1928⟩,⟨(R (R Z2888 u116 116) u119 119),Z6596,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z400,Z4862,(R Z7551 u18 18),Z400⟩,⟨Z1342,Z5379,Z1342,Z1342⟩,⟨Z2110,Z6108,Z2110,Z2110⟩,⟨Z3191,Z6861,Z3191,Z3191⟩⟩,⟨⟨Z632,Z5013,(R (R (R Z7737 u34 34) u98 98) u119 119),Z632⟩,⟨Z1474,Z5571,Z1474,Z1474⟩,⟨(R u112 Z2285 112),(R Z6296 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,(R Z7068 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5142,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5743,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z6444,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3670,Z7220,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z251,Z4754,(R (R (R Z7448 u34 34) u54 54) u98 98),Z251⟩,⟨Z1195,Z5289,Z1195,Z1195⟩,⟨Z1977,(R Z5974 u18 18),Z1977,Z1977⟩,⟨Z3018,(R (R Z6676 u54 54) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u66 Z500 66),Z4899,(R (R (R Z7592 u34 34) u54 54) u98 98),(R u66 Z500 66)⟩,⟨Z1374,Z5405,Z1374,Z1374⟩,⟨(R Z2183 u98 98),Z6140,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3249,(R Z6932 u18 18),Z3249,Z3249⟩⟩,⟨⟨Z671,Z5045,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z671⟩,⟨Z1506,Z5657,Z1506,Z1506⟩,⟨Z2331,(R Z6336 u119 119),Z2331,Z2331⟩,⟨Z3456,(R (R Z7097 u34 34) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z989,Z5170,Z989,Z989⟩,⟨(R u96 Z1648 96),Z5772,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z6480 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3756,Z7265,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4778,(R Z7500 u18 18),(R u66 Z291 66)⟩,⟨(R u96 Z1229 96),Z5309,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z6024,Z2018,Z2018⟩,⟨Z3052,(R (R Z6738 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z548,Z4926,(R (R Z7645 u34 34) u98 98),Z548⟩,⟨Z1400,Z5488,Z1400,Z1400⟩,⟨Z2217,(R (R Z6194 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R u32 Z1523 32),Z5687,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,(R Z6366 u18 18),Z2347,Z2347⟩,⟨Z3531,(R (R Z7128 u34 34) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5192,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5815,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u115 Z2626 115) u116 116) u119 119),Z6528,(R (R (R u115 Z2626 115) u116 116) u119 119),(R (R (R u115 Z2626 115) u116 116) u119 119)⟩,⟨Z3830,(R Z7319 u18 18),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3874,(R Z7374 u58 58),Z141⟩,⟨Z1134,Z5248,Z1134,Z1134⟩,⟨(R (R Z1892 u33 33) u53 53),Z5848,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2795,(R (R Z6566 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z354,Z4820,(R Z7531 u18 18),Z354⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5361,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),Z6070,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6825 u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z601,Z4973,(R (R Z7695 u34 34) u98 98),Z601⟩,⟨(R u96 Z1440 96),Z5547,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z6262,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,(R Z7049 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z772,Z5114,Z772,Z772⟩,⟨(R u32 Z1576 32),Z5726,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z6414,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3619,Z7180,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4737,(R Z7418 u54 54),(R u1 Z195 1)⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨Z1954,Z5869,Z1954,Z1954⟩,⟨Z2985,Z6604,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4867,(R Z7566 u18 18),Z459⟩,⟨Z1352,Z5390,Z1352,Z1352⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6116 u18 18),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3202,Z6889,Z3202,Z3202⟩⟩,⟨⟨(R Z639 u9 9),Z5019,(R (R Z7741 u34 34) u98 98),(R Z639 u9 9)⟩,⟨Z1485,Z5576,Z1485,Z1485⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3434,Z7074,Z3434,Z3434⟩⟩,⟨⟨(R u66 Z926 66),Z5146,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1608 96),Z5747,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z6452,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3699,Z7231,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z263,Z4758,(R (R Z7452 u34 34) u98 98),Z263⟩,⟨(R Z1199 u119 119),Z5293,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1989,(R (R Z5989 u34 34) u98 98),Z1989,Z1989⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6686 u54 54),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z504,Z4907,(R (R Z7596 u34 34) u98 98),Z504⟩,⟨Z1380,Z5409,Z1380,Z1380⟩,⟨(R Z2187 u98 98),(R Z6154 u119 119),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3261 u119 119),Z6939,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z679,Z5055,(R (R (R Z7764 u34 34) u98 98) u119 119),Z679⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨Z2335,Z6344,Z2335,Z2335⟩,⟨Z3467,(R Z7103 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z1016,Z5177,Z1016,Z1016⟩,⟨(R u96 Z1652 96),Z5777,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z6492,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3761,Z7276,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z300,Z4787,(R Z7504 u18 18),Z300⟩,⟨(R u96 Z1238 96),Z5329,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u119 119),Z6034,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3094,Z6748,Z3094,Z3094⟩⟩,⟨⟨(R Z561 u73 73),Z4931,(R (R Z7650 u34 34) u98 98),(R Z561 u73 73)⟩,⟨Z1405,Z5524,Z1405,Z1405⟩,⟨Z2225,(R Z6216 u54 54),Z2225,Z2225⟩,⟨Z3323,(R (R Z6994 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z736,Z5082,Z736,Z736⟩,⟨(R u32 Z1533 32),Z5694,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z6374 u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3559,(R (R (R Z7133 u34 34) u98 98) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5201,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u115 Z1799 115),Z5824,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R Z6534 u34 34) u98 98),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3854,(R Z7329 u58 58),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3878,(R Z7396 u58 58),Z161⟩,⟨Z1141,Z5253,Z1141,Z1141⟩,⟨(R (R Z1897 u33 33) u53 53),Z5854,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6574,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z372,Z4840,(R Z7538 u18 18),Z372⟩,⟨Z1313,Z5367,Z1313,Z1313⟩,⟨(R u112 Z2074 112),(R Z6086 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3158,(R (R Z6840 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z616,Z4994,(R Z7702 u58 58),Z616⟩,⟨(R u96 Z1450 96),Z5560,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6274 u54 54),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩,⟨⟨Z777,Z5131,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5730,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),Z6422,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3645,(R Z7188 u18 18),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4743,Z7425,(R u1 Z205 1)⟩,⟨Z1169,Z5272,Z1169,Z1169⟩,⟨Z1966,Z5887,Z1966,Z1966⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6620 u58 58),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4877,(R Z7574 u119 119),Z478⟩,⟨Z1356,Z5394,Z1356,Z1356⟩,⟨Z2143,Z6124,Z2143,Z2143⟩,⟨Z3208,Z6894,Z3208,Z3208⟩⟩,⟨⟨Z648,Z5032,(R (R Z7746 u34 34) u98 98),Z648⟩,⟨Z1498,Z5582,Z1498,Z1498⟩,⟨Z2314,(R (R Z6312 u34 34) u98 98),Z2314,Z2314⟩,⟨Z3445,(R Z7082 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5150,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1638 32),Z5760,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2457 48),(R (R Z6456 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3706,(R (R Z7250 u34 34) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4767,Z7488,(R Z270 u2 2)⟩,⟨(R u32 Z1206 32),Z5299,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1996,Z5994,Z1996,Z1996⟩,⟨(R u115 Z3033 115),(R Z6700 u119 119),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z518,Z4913,(R Z7614 u119 119),Z518⟩,⟨Z1388,Z5414,Z1388,Z1388⟩,⟨Z2197,Z6166,Z2197,Z2197⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6950 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z697,Z5060,(R (R Z7768 u34 34) u98 98),Z697⟩,⟨Z1514,Z5670,Z1514,Z1514⟩,⟨Z2339,(R Z6352 u18 18),Z2339,Z2339⟩,⟨Z3503,Z7110,Z3503,Z3503⟩⟩,⟨⟨Z1023,Z5182,Z1023,Z1023⟩,⟨(R u96 Z1656 96),Z5782,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z6500,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3820,(R Z7307 u18 18),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z320,Z4792,(R (R Z7509 u18 18) u58 58),Z320⟩,⟨(R u96 Z1245 96),Z5334,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6044,Z2030,Z2030⟩,⟨(R Z3104 u116 116),Z6764,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z567,Z4936,Z7659,Z567⟩,⟨Z1409,Z5529,Z1409,Z1409⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨Z3327,(R (R Z6999 u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z740,Z5096,Z740,Z740⟩,⟨(R u96 Z1547 96),Z5699,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R (R Z6392 u18 18) u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3566,(R Z7141 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5205,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1825,Z5828,Z1825,Z1825⟩,⟨(R u52 Z2646 52),(R (R Z6540 u34 34) u98 98),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3858,(R Z7338 u54 54),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3866,(R (R Z7355 u34 34) u98 98),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1122,Z5229,Z1122,Z1122⟩,⟨(R (R Z1865 u98 98) u116 116),Z5833,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2776,(R (R (R Z6552 u34 34) u54 54) u98 98),Z2776,Z2776⟩⟩,⟨⟨Z346,Z4799,(R (R (R Z7523 u18 18) u34 34) u98 98),Z346⟩,⟨(R (R Z1275 u9 9) u17 17),Z5339,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2045 48),Z6054,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R (R (R Z6796 u18 18) u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z590,Z4946,Z7687,Z590⟩,⟨(R u32 Z1418 32),Z5538,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨Z3337,(R Z7029 u54 54),Z3337,Z3337⟩⟩,⟨⟨Z762,Z5104,Z762,Z762⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6404,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3595,(R Z7169 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3883,(R Z7404 u18 18),(R u66 Z180 66)⟩,⟨Z1146,Z5259,Z1146,Z1146⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5859,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2864 u54 54),(R Z6588 u119 119),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z382,Z4859,(R Z7545 u18 18),Z382⟩,⟨Z1338,Z5374,Z1338,Z1338⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6100,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3182 u54 54),(R (R Z6846 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z622,Z5001,(R (R Z7733 u34 34) u98 98),Z622⟩,⟨(R u96 Z1458 96),Z5565,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z6290,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3417,Z7061,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5138,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5740,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R Z6436 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3665,(R Z7207 u18 18),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4750,(R (R Z7444 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1186,Z5285,Z1186,Z1186⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨Z3005,Z6646,Z3005,Z3005⟩⟩,⟨⟨Z497,Z4888,(R (R Z7588 u34 34) u98 98),Z497⟩,⟨Z1368,Z5402,Z1368,Z1368⟩,⟨Z2172,Z6134,Z2172,Z2172⟩,⟨Z3234,Z6920,Z3234,Z3234⟩⟩,⟨⟨(R Z668 u69 69),Z5040,(R (R Z7752 u34 34) u98 98),(R Z668 u69 69)⟩,⟨Z1503,Z5616,Z1503,Z1503⟩,⟨Z2328,Z6322,Z2328,Z2328⟩,⟨Z3452,(R Z7093 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R u115 Z971 115),Z5164,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1645 96),Z5767,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z6466,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3719,(R (R Z7256 u34 34) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z288,Z4774,(R Z7494 u18 18),Z288⟩,⟨(R u32 Z1218 32),Z5305,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,(R Z6016 u119 119),Z2010,Z2010⟩,⟨Z3044,Z6719,Z3044,Z3044⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4921,(R Z7639 u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1396,Z5459,Z1396,Z1396⟩,⟨Z2209,Z6182,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6963,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z718,Z5067,Z718,Z718⟩,⟨(R u32 Z1520 32),Z5684,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2344,(R (R (R Z6362 u18 18) u34 34) u98 98),Z2344,Z2344⟩,⟨Z3522,Z7119,Z3522,Z3522⟩⟩,⟨⟨(R Z1041 u116 116),Z5188,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5787,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z6520 u119 119),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3825,(R (R Z7316 u18 18) u119 119),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3871,(R (R Z7360 u34 34) u98 98),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1128,Z5236,Z1128,Z1128⟩,⟨(R Z1869 u116 116),Z5839,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z6560 u34 34) u58 58) u98 98),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z350 u69 69),Z4816,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),(R Z350 u69 69)⟩,⟨Z1281,Z5358,Z1281,Z1281⟩,⟨(R u112 Z2061 112),(R (R Z6063 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3141,(R (R Z6808 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z595,Z4967,(R (R (R Z7692 u34 34) u54 54) u98 98),Z595⟩,⟨(R u32 Z1426 32),Z5543,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R (R Z6254 u34 34) u98 98),Z2242,Z2242⟩,⟨Z3352,Z7044,Z3352,Z3352⟩⟩,⟨⟨Z767,Z5109,Z767,Z767⟩,⟨Z1572,Z5714,Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3616,Z7176,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z4733,Z7411,Z185⟩,⟨Z1152,Z5264,Z1152,Z1152⟩,⟨Z1933,Z5864,Z1933,Z1933⟩,⟨(R (R Z2891 u116 116) u119 119),Z6598,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z403,Z4864,(R (R (R Z7557 u18 18) u54 54) u119 119),Z403⟩,⟨Z1343,Z5380,Z1343,Z1343⟩,⟨(R (R Z2130 u97 97) u121 121),Z6110,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3192,(R Z6876 u54 54),Z3192,Z3192⟩⟩,⟨⟨Z633,Z5014,(R (R (R Z7738 u34 34) u58 58) u98 98),Z633⟩,⟨Z1476,Z5573,Z1476,Z1476⟩,⟨(R u112 Z2286 112),Z6298,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩,⟨⟨Z920,Z5143,Z920,Z920⟩,⟨(R u96 Z1605 96),Z5744,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z6446,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3672,Z7226,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z256,Z4755,(R (R (R Z7449 u34 34) u98 98) u119 119),Z256⟩,⟨(R Z1196 u119 119),Z5290,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6680 u54 54) u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z501,Z4900,(R (R (R Z7593 u34 34) u98 98) u119 119),Z501⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨(R Z2184 u98 98),Z6142,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3250,Z6933,Z3250,Z3250⟩⟩,⟨⟨Z676,Z5046,(R (R (R Z7761 u34 34) u54 54) u98 98),Z676⟩,⟨Z1507,Z5658,Z1507,Z1507⟩,⟨Z2332,(R Z6338 u58 58),Z2332,Z2332⟩,⟨Z3460,Z7098,Z3460,Z3460⟩⟩,⟨⟨Z995,Z5172,Z995,Z995⟩,⟨(R u96 Z1649 96),Z5774,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z6484 u58 58),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3758,(R Z7269 u58 58),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4779,(R Z7501 u18 18),(R u66 Z292 66)⟩,⟨(R u96 Z1232 96),Z5312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z6026,Z2021,Z2021⟩,⟨(R Z3075 u58 58),Z6741,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z557,Z4927,(R (R (R Z7647 u34 34) u54 54) u98 98),Z557⟩,⟨Z1401,Z5497,Z1401,Z1401⟩,⟨Z2218,Z6198,Z2218,Z2218⟩,⟨Z3320,(R (R Z6982 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z723,Z5078,Z723,Z723⟩,⟨(R u32 Z1530 32),Z5691,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z6368 u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3540,(R (R Z7129 u34 34) u98 98),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5196,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5817,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6530,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3831,Z7320,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3875,(R Z7379 u119 119),Z158⟩,⟨Z1137,Z5250,Z1137,Z1137⟩,⟨(R Z1893 u33 33),Z5849,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2796,(R (R Z6568 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z360,Z4822,(R (R Z7535 u18 18) u119 119),Z360⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5362,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2070 112),Z6074,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3155 u117 117),Z6827,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z612,Z4975,(R (R Z7696 u34 34) u98 98),Z612⟩,⟨(R u96 Z1444 96),Z5548,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6264,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3376,Z7051,Z3376,Z3376⟩⟩,⟨⟨Z773,Z5116,Z773,Z773⟩,⟨(R u32 Z1577 32),Z5727,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),Z6416,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4739,(R Z7420 u58 58),(R u1 Z199 1)⟩,⟨Z1163,Z5269,Z1163,Z1163⟩,⟨Z1958,Z5870,Z1958,Z1958⟩,⟨Z2988,(R Z6612 u54 54),Z2988,Z2988⟩⟩,⟨⟨Z471,Z4868,(R (R Z7568 u34 34) u98 98),Z471⟩,⟨Z1353,Z5391,Z1353,Z1353⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6118,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3204,(R (R Z6891 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨(R Z640 u9 9),Z5020,(R (R (R Z7743 u34 34) u54 54) u98 98),(R Z640 u9 9)⟩,⟨Z1486,Z5579,Z1486,Z1486⟩,⟨Z2305,Z6306,Z2305,Z2305⟩,⟨Z3437,Z7075,Z3437,Z3437⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5147,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5748,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2435 112),(R (R Z6453 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3701,(R (R Z7238 u34 34) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z267,Z4760,Z7460,Z267⟩,⟨(R Z1200 u119 119),Z5294,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1990,(R (R Z5990 u34 34) u98 98),Z1990,Z1990⟩,⟨(R u115 Z3030 115),(R Z6688 u54 54),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R u66 Z505 66),Z4909,Z7597,(R u66 Z505 66)⟩,⟨Z1381,Z5411,Z1381,Z1381⟩,⟨(R Z2188 u98 98),(R Z6156 u119 119),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3262 u119 119),Z6944,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z680,Z5056,(R (R (R Z7765 u34 34) u98 98) u119 119),Z680⟩,⟨Z1511,Z5666,Z1511,Z1511⟩,⟨Z2336,Z6346,Z2336,Z2336⟩,⟨Z3498,(R Z7104 u58 58),Z3498,Z3498⟩⟩,⟨⟨Z1017,Z5178,Z1017,Z1017⟩,⟨(R u96 Z1653 96),Z5778,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R (R Z6494 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3762,Z7295,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z308,Z4788,(R Z7505 u18 18),Z308⟩,⟨(R u96 Z1241 96),Z5330,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),Z6036,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3100 u116 116),(R Z6750 u18 18),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4932,(R (R Z7651 u34 34) u98 98),(R (R Z562 u67 67) u73 73)⟩,⟨Z1406,Z5525,Z1406,Z1406⟩,⟨Z2226,(R Z6220 u119 119),Z2226,Z2226⟩,⟨Z3324,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z737,Z5086,Z737,Z737⟩,⟨(R u32 Z1534 32),Z5695,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z6384 u18 18) u54 54),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3560,(R (R (R Z7134 u34 34) u58 58) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5202,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u115 Z1808 115),Z5825,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u52 (R u50 Z2643 50) 52),(R (R Z6535 u34 34) u98 98),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,⟨Z3855,Z7331,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3879,(R Z7399 u18 18),(R (R Z164 u2 2) u3 3)⟩,⟨Z1142,Z5255,Z1142,Z1142⟩,⟨Z1899,Z5855,Z1899,Z1899⟩,⟨(R (R Z2809 u51 51) u53 53),Z6576,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4842,(R Z7539 u18 18),Z377⟩,⟨(R Z1328 u18 18),Z5368,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2076 112),(R Z6088 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3168,(R (R Z6841 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨Z617,Z4995,Z7704,Z617⟩,⟨(R u96 Z1451 96),Z5561,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6276 u54 54),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3394,Z7057,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5132,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5731,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z6424,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3647,(R (R Z7192 u34 34) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4744,Z7432,(R u1 Z206 1)⟩,⟨Z1175,Z5273,Z1175,Z1175⟩,⟨Z1970,(R Z5938 u119 119),Z1970,Z1970⟩,⟨(R (R Z2996 u114 114) u121 121),Z6624,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4879,(R Z7575 u58 58),(R (R Z480 u2 2) u9 9)⟩,⟨Z1359,Z5395,Z1359,Z1359⟩,⟨(R Z2159 u58 58),Z6126,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3210,(R Z6897 u119 119),Z3210,Z3210⟩⟩,⟨⟨Z654,Z5034,(R (R Z7747 u34 34) u98 98),Z654⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨Z2315,Z6314,Z2315,Z2315⟩,⟨Z3446,(R (R (R Z7085 u18 18) u34 34) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5151,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1640 32),Z5761,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2458 48),Z6458,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3708,(R (R (R Z7252 u34 34) u54 54) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4768,(R Z7489 u18 18),(R Z272 u2 2)⟩,⟨(R u32 Z1209 32),Z5301,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨(R u115 Z3034 115),(R Z6704 u58 58),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z519,Z4914,(R (R Z7627 u58 58) u119 119),Z519⟩,⟨Z1389,Z5416,Z1389,Z1389⟩,⟨Z2200,Z6168,Z2200,Z2200⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6952 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z703,Z5061,(R Z7773 u58 58),Z703⟩,⟨Z1515,Z5671,Z1515,Z1515⟩,⟨Z2340,(R Z6356 u18 18),Z2340,Z2340⟩,⟨Z3505,(R Z7114 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R Z1037 u116 116),Z5183,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1657 96),Z5783,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),Z6502,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3821,(R Z7308 u18 18),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4793,(R Z7510 u18 18),(R Z321 u3 3)⟩,⟨(R u96 Z1247 96),Z5335,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z6046 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3105,Z6767,Z3105,Z3105⟩⟩,⟨⟨Z573,Z4938,Z7665,Z573⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨Z2231,Z6236,Z2231,Z2231⟩,⟨Z3328,(R (R Z7000 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z747,Z5097,Z747,Z747⟩,⟨(R u96 Z1548 96),Z5700,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R Z6396 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3572,(R Z7147 u54 54),Z3572,Z3572⟩⟩,⟨⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1827,Z5829,Z1827,Z1827⟩,⟨(R u52 Z2647 52),(R (R Z6541 u34 34) u98 98),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3859,(R Z7339 u119 119),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3868,(R (R (R Z7357 u34 34) u54 54) u98 98),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1125,Z5231,Z1125,Z1125⟩,⟨(R Z1866 u98 98),Z5834,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2780,(R (R (R Z6554 u34 34) u98 98) u119 119),Z2780,Z2780⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4805,(R (R (R Z7524 u18 18) u34 34) u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5353,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6058,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6798 u18 18),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4950,(R (R Z7688 u34 34) u98 98),Z591⟩,⟨(R u32 Z1419 32),Z5539,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2239,Z6248,Z2239,Z2239⟩,⟨Z3339,(R Z7039 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z763,Z5106,Z763,Z763⟩,⟨(R u96 Z1559 96),Z5707,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z6406,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3884,(R (R Z7407 u18 18) u119 119),(R u66 Z181 66)⟩,⟨Z1147,Z5261,Z1147,Z1147⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5861,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2882,(R Z6592 u58 58),Z2882,Z2882⟩⟩,⟨⟨Z383,Z4860,(R (R Z7547 u18 18) u54 54),Z383⟩,⟨Z1340,Z5376,Z1340,Z1340⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6102,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z6847 u34 34) u98 98),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z627,Z5002,(R (R Z7734 u34 34) u98 98),Z627⟩,⟨Z1463,Z5566,Z1463,Z1463⟩,⟨(R u112 Z2280 112),Z6292,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3424,(R Z7064 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5139,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5741,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),(R Z6440 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3666,(R Z7208 u18 18),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z247,Z4751,(R (R Z7445 u34 34) u98 98),Z247⟩,⟨Z1188,Z5286,Z1188,Z1188⟩,⟨(R Z1975 u98 98),Z5966,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3006,Z6648,Z3006,Z3006⟩⟩,⟨⟨Z498,Z4889,(R (R Z7589 u34 34) u98 98),Z498⟩,⟨Z1371,Z5403,Z1371,Z1371⟩,⟨Z2178,Z6136,Z2178,Z2178⟩,⟨Z3235,(R (R Z6922 u34 34) u98 98),Z3235,Z3235⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5041,(R (R Z7753 u34 34) u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1504,Z5642,Z1504,Z1504⟩,⟨Z2329,Z6324,Z2329,Z2329⟩,⟨Z3454,(R Z7094 u18 18),Z3454,Z3454⟩⟩,⟨⟨(R u115 Z980 115),Z5166,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1646 96),Z5768,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z6468,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3724,Z7258,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z289,Z4775,(R (R Z7497 u18 18) u119 119),Z289⟩,⟨(R u32 Z1219 32),Z5306,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,(R Z6020 u58 58),Z2014,Z2014⟩,⟨(R u115 Z3045 115),(R (R Z6721 u34 34) u98 98),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4923,(R (R Z7643 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1397,Z5469,Z1397,Z1397⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6972 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z719,Z5068,Z719,Z719⟩,⟨(R u32 Z1521 32),Z5685,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2345,(R (R (R Z6363 u18 18) u34 34) u98 98),Z2345,Z2345⟩,⟨Z3524,Z7120,Z3524,Z3524⟩⟩,⟨⟨Z1042,Z5189,Z1042,Z1042⟩,⟨(R (R Z1787 u3 3) u33 33),Z5788,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6524 u58 58),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3826,(R (R Z7317 u18 18) u58 58),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3872,(R (R Z7361 u34 34) u98 98),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1130,Z5242,Z1130,Z1130⟩,⟨(R (R Z1870 u98 98) u116 116),Z5841,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6562 u34 34) u98 98),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4817,(R (R (R Z7529 u18 18) u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5359,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z6064 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3147,Z6817,Z3147,Z3147⟩⟩,⟨⟨Z599,Z4971,(R (R (R Z7693 u34 34) u98 98) u119 119),Z599⟩,⟨(R u32 Z1430 32),Z5544,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6258,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩,⟨⟨Z768,Z5111,Z768,Z768⟩,⟨(R u32 Z1573 32),Z5716,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),(R (R Z6411 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3617,(R (R Z7178 u34 34) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z4734,(R (R Z7413 u34 34) u98 98),Z186⟩,⟨Z1159,Z5265,Z1159,Z1159⟩,⟨(R (R Z1945 u34 34) u54 54),Z5865,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R Z2892 u116 116),Z6600,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z404,Z4865,(R (R Z7562 u18 18) u119 119),Z404⟩,⟨Z1348,Z5381,Z1348,Z1348⟩,⟨(R (R Z2131 u73 73) u97 97),Z6112,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3193,Z6886,Z3193,Z3193⟩⟩,⟨⟨Z634,Z5015,(R (R Z7739 u34 34) u98 98),Z634⟩,⟨Z1483,Z5574,Z1483,Z1483⟩,⟨(R u112 Z2287 112),Z6300,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3432,(R (R Z7072 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u66 Z921 66),Z5144,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1606 96),Z5745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),Z6448,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3684,(R (R Z7228 u34 34) u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z261,Z4756,(R (R (R Z7450 u34 34) u58 58) u98 98),Z261⟩,⟨(R Z1197 u119 119),Z5291,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6682 u54 54),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u66 Z502 66),Z4904,(R (R (R Z7594 u34 34) u58 58) u98 98),(R u66 Z502 66)⟩,⟨Z1376,Z5407,Z1376,Z1376⟩,⟨Z2185,Z6144,Z2185,Z2185⟩,⟨(R Z3258 u119 119),Z6934,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z677,Z5052,(R (R (R Z7762 u34 34) u54 54) u98 98),Z677⟩,⟨Z1508,Z5659,Z1508,Z1508⟩,⟨Z2333,(R Z6340 u58 58),Z2333,Z2333⟩,⟨Z3463,Z7099,Z3463,Z3463⟩⟩,⟨⟨Z997,Z5173,Z997,Z997⟩,⟨(R u96 Z1650 96),Z5775,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z6488,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3759,Z7270,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z293,Z4782,(R (R (R Z7502 u18 18) u34 34) u98 98),Z293⟩,⟨(R u96 Z1235 96),Z5317,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u119 119),Z6028,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3081,(R Z6743 u54 54),Z3081,Z3081⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4929,(R (R (R Z7648 u34 34) u98 98) u119 119),(R (R Z559 u67 67) u73 73)⟩,⟨Z1402,Z5505,Z1402,Z1402⟩,⟨Z2219,Z6202,Z2219,Z2219⟩,⟨Z3321,(R (R Z6992 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z724,Z5080,Z724,Z724⟩,⟨(R u32 Z1531 32),Z5692,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6370 u18 18),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3555,(R (R Z7130 u34 34) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5197,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1796,Z5819,Z1796,Z1796⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6532,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3832,(R (R Z7322 u34 34) u98 98),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3876,(R Z7390 u54 54),Z159⟩,⟨Z1139,Z5251,Z1139,Z1139⟩,⟨(R (R Z1894 u33 33) u53 53),Z5852,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2797,Z6570,Z2797,Z2797⟩⟩,⟨⟨Z365,Z4825,(R (R Z7536 u18 18) u58 58),Z365⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6076,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6829 u34 34) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z613,Z4978,Z7697,Z613⟩,⟨(R u96 Z1445 96),Z5550,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z6266,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3384,Z7053,Z3384,Z3384⟩⟩,⟨⟨Z774,Z5122,Z774,Z774⟩,⟨(R u32 Z1578 32),Z5728,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z6418,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3642,(R Z7184 u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4740,Z7422,(R u1 Z200 1)⟩,⟨Z1164,Z5270,Z1164,Z1164⟩,⟨Z1959,Z5871,Z1959,Z1959⟩,⟨Z2991,(R Z6614 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z472,Z4875,Z7570,Z472⟩,⟨Z1354,Z5392,Z1354,Z1354⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3206,Z6892,Z3206,Z3206⟩⟩,⟨⟨(R Z643 u9 9),Z5029,(R (R (R Z7744 u34 34) u98 98) u119 119),(R Z643 u9 9)⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨Z2312,Z6308,Z2312,Z2312⟩,⟨Z3439,(R Z7078 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z936,Z5148,Z936,Z936⟩,⟨(R u32 Z1635 32),Z5749,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2436 112),(R (R Z6454 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3703,(R (R Z7248 u34 34) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4761,(R (R Z7480 u54 54) u58 58),(R Z268 u2 2)⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨Z1993,(R (R Z5991 u34 34) u98 98),Z1993,Z1993⟩,⟨Z3031,(R (R Z6692 u58 58) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R Z508 u73 73),Z4910,(R Z7601 u119 119),(R Z508 u73 73)⟩,⟨Z1385,Z5412,Z1385,Z1385⟩,⟨Z2189,(R Z6160 u58 58),Z2189,Z2189⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨Z681,Z5058,(R (R (R Z7766 u34 34) u58 58) u98 98),Z681⟩,⟨Z1512,Z5668,Z1512,Z1512⟩,⟨Z2337,Z6348,Z2337,Z2337⟩,⟨Z3500,Z7106,Z3500,Z3500⟩⟩,⟨⟨Z1018,Z5179,Z1018,Z1018⟩,⟨(R u96 Z1654 96),Z5779,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R (R Z6496 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3763,(R (R Z7297 u34 34) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z309,Z4789,(R (R Z7507 u18 18) u54 54),Z309⟩,⟨(R u96 Z1242 96),Z5332,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u119 119),Z6038,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3101,(R (R Z6754 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4933,Z7652,(R (R Z564 u67 67) u73 73)⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨Z2228,(R Z6224 u58 58),Z2228,Z2228⟩,⟨Z3325,(R (R (R Z6997 u34 34) u98 98) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z738,Z5087,Z738,Z738⟩,⟨(R u32 Z1535 32),Z5696,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z6386 u18 18) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3561,(R (R Z7135 u34 34) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5203,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5826,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z6536 u34 34) u98 98),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3856,(R (R Z7333 u34 34) u98 98),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3880,(R Z7400 u18 18),(R (R Z165 u2 2) u3 3)⟩,⟨Z1143,Z5256,Z1143,Z1143⟩,⟨(R (R Z1918 u97 97) u117 117),Z5856,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6582 u54 54),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z378,Z4843,(R (R Z7542 u18 18) u119 119),Z378⟩,⟨(R (R Z1333 u18 18) u58 58),Z5369,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2079,(R Z6092 u58 58),Z2079,Z2079⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R (R Z6843 u34 34) u54 54) u98 98),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z618,Z4996,(R Z7708 u119 119),Z618⟩,⟨(R u96 Z1452 96),Z5562,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6280 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3395,(R (R Z7058 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5133,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),(R Z6430 u54 54),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3649,Z7193,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4745,Z7433,(R u1 Z207 1)⟩,⟨Z1177,Z5274,Z1177,Z1177⟩,⟨(R Z1971 u98 98),Z5954,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6628,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4880,Z7576,(R (R Z481 u2 2) u9 9)⟩,⟨Z1360,Z5396,Z1360,Z1360⟩,⟨(R (R Z2162 u34 34) u58 58),Z6128,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨Z660,Z5035,(R (R (R Z7749 u34 34) u54 54) u98 98),Z660⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3447,(R Z7087 u18 18),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5153,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z5764,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6460,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3710,(R (R (R Z7253 u34 34) u98 98) u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4769,(R Z7490 u18 18),(R u66 Z284 66)⟩,⟨(R u32 Z1210 32),Z5302,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨Z3035,(R Z6708 u58 58),Z3035,Z3035⟩⟩,⟨⟨Z522,Z4915,(R Z7629 u119 119),Z522⟩,⟨Z1390,Z5417,Z1390,Z1390⟩,⟨Z2203,Z6176,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6955 u18 18) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z704,Z5062,(R Z7810 u54 54),Z704⟩,⟨Z1516,Z5680,Z1516,Z1516⟩,⟨Z2341,(R Z6358 u18 18),Z2341,Z2341⟩,⟨Z3506,(R Z7115 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R Z1038 u116 116),Z5184,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u96 Z1658 96),Z5784,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z6508,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3822,(R (R (R Z7310 u18 18) u34 34) u98 98),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4794,(R (R (R Z7512 u18 18) u34 34) u98 98),(R Z323 u3 3)⟩,⟨Z1250,Z5336,Z1250,Z1250⟩,⟨(R u48 Z2035 48),(R Z6048 u18 18),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3108,(R (R Z6769 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z579,Z4940,(R (R Z7678 u54 54) u119 119),Z579⟩,⟨Z1411,Z5534,Z1411,Z1411⟩,⟨Z2235,(R Z6238 u18 18),Z2235,Z2235⟩,⟨Z3331,Z7001,Z3331,Z3331⟩⟩,⟨⟨Z748,Z5100,Z748,Z748⟩,⟨(R u96 Z1549 96),Z5702,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z6398 u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3575,Z7156,Z3575,Z3575⟩⟩,⟨⟨Z1098,Z5225,Z1098,Z1098⟩,⟨(R u52 Z1828 52),Z5830,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2648 52),(R (R Z6542 u34 34) u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3860,(R (R Z7343 u34 34) u98 98),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3869,(R (R (R Z7358 u34 34) u98 98) u119 119),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1126,Z5233,Z1126,Z1126⟩,⟨(R (R Z1867 u98 98) u116 116),Z5836,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z6556 u34 34) u98 98) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4808,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5356,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6061 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6799 u18 18),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z593,Z4951,(R (R Z7689 u34 34) u98 98),Z593⟩,⟨(R u32 Z1420 32),Z5540,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,Z6250,Z2240,Z2240⟩,⟨Z3341,Z7041,Z3341,Z3341⟩⟩,⟨⟨Z764,Z5107,Z764,Z764⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),Z6408,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3614,(R Z7174 u18 18),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3885,(R Z7409 u18 18),(R u66 Z182 66)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨(R (R Z2887 u116 116) u119 119),Z6594,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z386,Z4861,(R Z7550 u18 18),Z386⟩,⟨Z1341,Z5378,Z1341,Z1341⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6106,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3189,(R Z6860 u58 58),Z3189,Z3189⟩⟩,⟨⟨Z628,Z5007,(R (R (R Z7736 u34 34) u54 54) u98 98),Z628⟩,⟨Z1466,Z5570,Z1466,Z1466⟩,⟨(R u112 Z2281 112),(R Z6294 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3427,Z7067,Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5141,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5742,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z6442,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3668,(R (R Z7217 u34 34) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z249,Z4752,(R (R Z7446 u34 34) u98 98),Z249⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨(R Z1976 u98 98),Z5970,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3009,Z6652,Z3009,Z3009⟩⟩,⟨⟨(R u66 Z499 66),Z4892,(R (R Z7590 u34 34) u98 98),(R u66 Z499 66)⟩,⟨Z1373,Z5404,Z1373,Z1373⟩,⟨Z2181,Z6138,Z2181,Z2181⟩,⟨Z3236,(R Z6928 u119 119),Z3236,Z3236⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5043,(R (R (R (R Z7759 u34 34) u54 54) u98 98) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨Z1505,Z5649,Z1505,Z1505⟩,⟨Z2330,(R Z6332 u54 54),Z2330,Z2330⟩,⟨Z3455,Z7095,Z3455,Z3455⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5168,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1647 96),Z5770,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R Z6476 u54 54),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3733,Z7263,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4777,(R Z7499 u18 18),(R u66 Z290 66)⟩,⟨(R u32 Z1221 32),Z5308,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z6022,Z2016,Z2016⟩,⟨(R Z3048 u121 121),Z6729,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z544,Z4925,(R (R Z7644 u34 34) u98 98),Z544⟩,⟨Z1398,Z5480,Z1398,Z1398⟩,⟨Z2214,Z6190,Z2214,Z2214⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨Z720,Z5071,Z720,Z720⟩,⟨(R u32 Z1522 32),Z5686,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2346,(R (R (R Z6364 u18 18) u34 34) u98 98),Z2346,Z2346⟩,⟨Z3525,(R Z7124 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z1045,Z5191,Z1045,Z1045⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5813,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6526,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3829,(R Z7318 u18 18),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3873,(R Z7366 u119 119),(R (R u66 Z87 66) u98 98)⟩,⟨Z1131,Z5247,Z1131,Z1131⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R Z2786 u114 114),(R (R Z6564 u34 34) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z353,Z4819,(R (R (R Z7530 u18 18) u34 34) u98 98),Z353⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5360,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z6066,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6819 u34 34) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z600,Z4972,(R (R (R Z7694 u34 34) u58 58) u98 98),Z600⟩,⟨(R u32 Z1432 32),Z5545,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z6260,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨Z771,Z5113,Z771,Z771⟩,⟨(R u32 Z1575 32),Z5720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R (R Z6412 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3618,Z7179,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4735,Z7415,(R Z192 u67 67)⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨Z1953,Z5867,Z1953,Z1953⟩,⟨Z2984,Z6602,Z2984,Z2984⟩⟩,⟨⟨Z405,Z4866,(R (R Z7563 u18 18) u119 119),Z405⟩,⟨Z1351,Z5389,Z1351,Z1351⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6114 u18 18),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3201,(R Z6887 u18 18),Z3201,Z3201⟩⟩,⟨⟨Z638,Z5017,(R (R Z7740 u34 34) u98 98),Z638⟩,⟨Z1484,Z5575,Z1484,Z1484⟩,⟨Z2292,Z6302,Z2292,Z2292⟩,⟨Z3433,Z7073,Z3433,Z3433⟩⟩,⟨⟨(R u66 Z923 66),Z5145,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1607 96),Z5746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z6450,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3688,Z7229,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z262,Z4757,(R (R Z7451 u34 34) u98 98),Z262⟩,⟨(R Z1198 u119 119),Z5292,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1988,Z5986,Z1988,Z1988⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6684 u54 54),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u66 Z503 66),Z4905,(R (R Z7595 u34 34) u98 98),(R u66 Z503 66)⟩,⟨Z1377,Z5408,Z1377,Z1377⟩,⟨(R Z2186 u98 98),(R Z6152 u54 54),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3260,(R (R Z6936 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z678,Z5053,(R (R (R (R Z7763 u34 34) u58 58) u98 98) u119 119),Z678⟩,⟨Z1509,Z5660,Z1509,Z1509⟩,⟨Z2334,Z6342,Z2334,Z2334⟩,⟨Z3465,Z7100,Z3465,Z3465⟩⟩,⟨⟨(R u52 Z999 52),Z5174,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u96 Z1651 96),Z5776,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z6490,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3760,(R Z7274 u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4785,(R Z7503 u18 18),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z5328,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6030,Z2025,Z2025⟩,⟨Z3082,Z6746,Z3082,Z3082⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4930,(R (R (R Z7649 u34 34) u58 58) u98 98),(R (R Z560 u67 67) u73 73)⟩,⟨Z1403,Z5521,Z1403,Z1403⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨Z3322,(R (R Z6993 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z735,Z5081,Z735,Z735⟩,⟨(R u32 Z1532 32),Z5693,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6372 u18 18),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3557,(R (R (R Z7132 u34 34) u54 54) u98 98),Z3557,Z3557⟩⟩,⟨⟨Z1070,Z5198,Z1070,Z1070⟩,⟨(R u115 Z1797 115),Z5823,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R Z6533 u34 34) u98 98),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3852,(R Z7328 u119 119),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3877,(R Z7394 u119 119),Z160⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨(R (R Z1896 u33 33) u53 53),Z5853,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2807,Z6572,Z2807,Z2807⟩⟩,⟨⟨Z366,Z4839,(R Z7537 u18 18),Z366⟩,⟨Z1310,Z5365,Z1310,Z1310⟩,⟨(R u112 Z2073 112),(R Z6084 u54 54),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6839 u34 34) u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z614,Z4992,(R Z7701 u119 119),Z614⟩,⟨(R u96 Z1446 96),Z5559,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6268,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z775,Z5127,Z775,Z775⟩,⟨(R u32 Z1579 32),Z5729,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z6420,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3644,Z7186,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4741,(R (R Z7424 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1167,Z5271,Z1167,Z1167⟩,⟨Z1960,Z5872,Z1960,Z1960⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6616 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4876,Z7571,Z475⟩,⟨Z1355,Z5393,Z1355,Z1355⟩,⟨Z2140,Z6122,Z2140,Z2140⟩,⟨Z3207,Z6893,Z3207,Z3207⟩⟩,⟨⟨(R Z644 u9 9),Z5030,(R (R (R Z7745 u34 34) u58 58) u98 98),(R Z644 u9 9)⟩,⟨Z1497,Z5581,Z1497,Z1497⟩,⟨Z2313,(R (R Z6310 u34 34) u98 98),Z2313,Z2313⟩,⟨Z3443,(R Z7079 u58 58),Z3443,Z3443⟩⟩,⟨⟨Z941,Z5149,Z941,Z941⟩,⟨(R u32 Z1636 32),Z5751,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R (R Z6455 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3704,(R (R Z7249 u34 34) u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4763,(R Z7487 u58 58),(R Z269 u2 2)⟩,⟨(R u32 Z1203 32),Z5298,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1994,(R (R Z5992 u34 34) u98 98),Z1994,Z1994⟩,⟨Z3032,(R Z6696 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z512,Z4911,(R Z7608 u119 119),Z512⟩,⟨Z1386,Z5413,Z1386,Z1386⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6949 u18 18) u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z694,Z5059,(R (R (R Z7767 u34 34) u58 58) u98 98),Z694⟩,⟨Z1513,Z5669,Z1513,Z1513⟩,⟨Z2338,(R Z6350 u18 18),Z2338,Z2338⟩,⟨Z3501,(R (R Z7108 u34 34) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z1021,Z5181,Z1021,Z1021⟩,⟨(R u96 Z1655 96),Z5780,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z6498,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3764,(R Z7304 u58 58),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z310,Z4791,(R (R Z7508 u18 18) u119 119),Z310⟩,⟨(R u96 Z1244 96),Z5333,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u119 119),Z6042,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3103 u116 116),Z6762,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z565,Z4935,(R Z7657 u58 58),Z565⟩,⟨Z1408,Z5528,Z1408,Z1408⟩,⟨Z2229,Z6230,Z2229,Z2229⟩,⟨Z3326,(R (R (R Z6998 u34 34) u58 58) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z739,Z5091,Z739,Z739⟩,⟨(R u96 Z1546 96),Z5698,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z6388 u18 18) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3564,(R (R Z7136 u34 34) u98 98),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5204,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨(R u52 Z2645 52),(R (R Z6538 u34 34) u98 98),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3857,Z7336,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3881,(R (R (R Z7401 u18 18) u34 34) u98 98),(R u66 Z178 66)⟩,⟨Z1144,Z5257,Z1144,Z1144⟩,⟨(R (R Z1919 u69 69) u97 97),Z5857,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6584 u54 54),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z379,Z4846,(R (R Z7543 u18 18) u58 58),Z379⟩,⟨Z1335,Z5370,Z1335,Z1335⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R Z6844 u34 34) u98 98) u119 119),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z620,Z4997,(R (R Z7723 u54 54) u119 119),Z620⟩,⟨(R u96 Z1456 96),Z5563,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z6286,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3397,Z7059,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5136,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5738,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),(R Z6432 u54 54),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3651,(R Z7202 u18 18),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4746,(R (R Z7434 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z1180,Z5275,Z1180,Z1180⟩,⟨(R Z1972 u98 98),Z5958,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2998 u114 114),(R Z6636 u54 54),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4882,Z7577,(R (R Z484 u2 2) u9 9)⟩,⟨Z1362,Z5397,Z1362,Z1362⟩,⟨Z2165,(R (R Z6130 u34 34) u98 98),Z2165,Z2165⟩,⟨Z3222,(R (R Z6907 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5036,(R (R (R Z7750 u34 34) u98 98) u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨Z1501,Z5586,Z1501,Z1501⟩,⟨Z2326,Z6318,Z2326,Z2326⟩,⟨Z3449,(R Z7088 u18 18),Z3449,Z3449⟩⟩,⟨⟨Z967,Z5155,Z967,Z967⟩,⟨(R u96 Z1643 96),Z5765,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z6462,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3715,(R (R (R Z7254 u34 34) u58 58) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4772,(R (R (R Z7491 u18 18) u34 34) u98 98),(R u66 Z285 66)⟩,⟨(R u32 Z1212 32),Z5303,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,Z6000,Z2004,Z2004⟩,⟨(R u115 Z3042 115),Z6712,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z531,Z4916,(R (R Z7633 u34 34) u98 98),Z531⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨Z2204,(R Z6178 u18 18),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6959,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z706,Z5065,(R Z7851 u119 119),Z706⟩,⟨Z1517,Z5681,Z1517,Z1517⟩,⟨Z2342,(R Z6360 u18 18),Z2342,Z2342⟩,⟨Z3519,Z7117,Z3519,Z3519⟩⟩,⟨⟨(R Z1039 u116 116),Z5185,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z6514 u54 54),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3823,(R Z7313 u18 18),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4796,(R (R Z7518 u18 18) u119 119),(R Z326 u3 3)⟩,⟨Z1254,Z5337,Z1254,Z1254⟩,⟨(R u48 Z2038 48),Z6050,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3109,(R (R Z6783 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z580,Z4941,(R Z7683 u119 119),Z580⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨Z2236,(R Z6240 u18 18),Z2236,Z2236⟩,⟨Z3333,(R Z7006 u58 58),Z3333,Z3333⟩⟩,⟨⟨Z749,Z5101,Z749,Z749⟩,⟨(R u96 Z1556 96),Z5703,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),(R Z6400 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3577,(R (R Z7167 u58 58) u119 119),Z3577,Z3577⟩⟩,⟨⟨Z1103,Z5227,Z1103,Z1103⟩,⟨Z1851,Z5831,Z1851,Z1851⟩,⟨Z2774,(R (R Z6544 u34 34) u98 98),Z2774,Z2774⟩,⟨Z3861,(R (R Z7353 u34 34) u98 98),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35096 ok35096)
