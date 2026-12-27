import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s19713 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749693805658128) (lf 90117) (lf 90117)) (node (lf 93696104730989123407757334) (lf 882780300131205128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986798663) (lf 8707908129171172032550) (lf 7986798663) (lf 7986798663)) (lf 3309867)) (node (node (lf 1224996691971784712) (lf 963870381587218460) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 96718788228421268288241696) (lf 15570821224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 129756868477016) (lf 7449731119) (lf 7449731119)) (lf 3162467)) (node (node (lf 1351717) (lf 9297942734051098345516) (lf 1351717) (lf 1351717)) (node (lf 15906611341) (lf 107761266884616) (lf 15906611341) (lf 15906611341)) (node (lf 113643491687329514818043960) (lf 9002956971651933814852) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 10939383836)) (node (node (lf 8633913991695749628042) (lf 837769591886659638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020867820241098) (lf 91270471270436) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 909407) (lf 1135009371618508858))) (node (node (node (lf 2617319431) (lf 864793387331960848) (lf 2617319431) (lf 2617319431)) (node (lf 67623924949035) (lf 891789698409218060) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642281) (lf 118759201898546) (lf 66528037642281) (lf 66528037642281)) (lf 3326269)) (node (node (lf 1237129) (lf 1117010363385823260) (lf 1237129) (lf 1237129)) (node (lf 6778691653) (lf 882808887433527356) (lf 6778691653) (lf 6778691653)) (node (lf 16577880275) (lf 9002902918560800620594) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 127005338443943) (lf 9150449846254446313516) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970954113218) (lf 7305793433487435923464) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 8560262138778398425162) (lf 8389615707) (lf 8389615707)) (lf 864783498371137576)) (node (node (lf 103915460010125) (lf 1116992771199991862) (lf 103915460010125) (lf 103915460010125)) (node (lf 778327) (lf 127554355527716) (lf 778327) (lf 778327)) (lf 8658067521) (lf 117658683621454))) (node (node (node (lf 1138699) (lf 138546787287056) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 972867685841567780) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 108864268189756) (lf 7181262891) (lf 7181262891)) (lf 3227975)) (node (node (lf 10478164982626875817996) (lf 6863008542915004121128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5973270537) (lf 945866978798223434) (lf 5973270537) (lf 5973270537)) (node (lf 13724936103172250566740) (lf 1044956066809086008) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3359103)) (node (node (lf 57727112241161) (lf 6863008546213539004462) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426780905495) (lf 93467883945996) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 9003074076237361938520) (lf 68727329235005) (lf 68727329235005)) (lf 1135001675037114412)) (node (node (lf 855780147877691534) (lf 105560633147456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925351) (lf 8560181053094384680996) (lf 1925351) (lf 1925351)) (lf 3318163) (lf 136352529055828))) (node (node (node (lf 15944059559941) (lf 94563637493788) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953559213) (lf 12819251250) (lf 12953559213) (lf 12953559213)) (node (lf 16980484331) (lf 120959567364166) (lf 16980484331) (lf 16980484331)) (lf 3490133)) (node (node (lf 1269903) (lf 92364614516776) (lf 1269903) (lf 1269903)) (node (lf 1663173) (lf 1062977062656868447) (lf 1663173) (lf 1663173)) (node (lf 16712130743) (lf 8117513251714218213436) (lf 16712130743) (lf 16712130743)) (lf 10939383824)) (node (node (lf 32438747504683) (lf 95663149400110) (lf 32438747504683) (lf 32438747504683)) (node (lf 8120901717) (lf 7305712370893166362636) (lf 8120901717) (lf 8120901717)) (lf 139104664527037) (lf 107214598209590)) (node (node (lf 1466533) (lf 1117012562409111630) (lf 1466533) (lf 1466533)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 3522845) (lf 138549404860528)))) (node (node (node (node (lf 1138823) (lf 94565516541968) (lf 1138823) (lf 1138823)) (node (lf 1107989974220062870) (lf 972852292678778888) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638257863) (lf 111062083518506) (lf 15638257863) (lf 15638257863)) (lf 3506479)) (node (node (lf 5570453523) (lf 102262098051100) (lf 5570453523) (lf 5570453523)) (node (lf 140750441922748) (lf 16375513183) (lf 140750441922748) (lf 140750441922748)) (node (lf 1657386792662171752) (lf 134155183489116) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244397)) (node (node (lf 10773348921001831055364) (lf 819749695819005996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 120955406614536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775456473) (lf 9002983993249698086980) (lf 136905775456473) (lf 136905775456473)) (lf 117658683621404)) (node (node (lf 59926403964965) (lf 864791189650931766) (lf 59926403964965) (lf 59926403964965)) (node (lf 1126020317460381850) (lf 8707610890496253411364) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105583) (lf 105558753935395))) (node (node (node (lf 11208302727) (lf 105558753935376) (lf 11208302727) (lf 11208302727)) (node (lf 103916399648923) (lf 972854491702034444) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904835915945) (lf 134152364916786) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)) (node (node (lf 14496743560) (lf 6420241649148895789096) (lf 14496743560) (lf 14496743560)) (node (lf 1630279) (lf 891820484734795844) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 1044938474622779448) (lf 16309182643) (lf 16309182643)) (lf 3408249)) (node (node (lf 127005338427527) (lf 94565516820524) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132995625029) (lf 7969885227341442498568) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 8117540285406610391122) (lf 16980599019) (lf 16980599019)) (lf 819749701120606252)) (node (node (lf 1062944631225090188) (lf 9150449853951027707962) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 17181671640) (lf 846766893926121508) (lf 17181671640) (lf 17181671640)) (lf 17249050873) (lf 10939662414))) (node (node (node (lf 9597722763) (lf 774711497837576220) (lf 9597722763) (lf 9597722763)) (node (lf 68723570860061) (lf 1062939679261450276) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 127555966140476) (lf 16040943787) (lf 16040943787)) (lf 3195211)) (node (node (lf 10478164998020239958028) (lf 9150404808059149271080) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7046995977) (lf 972892981051457618) (lf 7046995977) (lf 7046995977)) (node (lf 139104933028069) (lf 7305793462074738245692) (lf 139104933028069) (lf 139104933028069)) (lf 3473791)) (node (node (lf 57728185999369) (lf 9297978763947629002798) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748167) (lf 9395699724) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 9003074085033454960744) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 95668451000366)) (node (node (lf 8781505959233624260750) (lf 9150548936441364922432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990891) (lf 9002983975657512042532) (lf 1990891) (lf 1990891)) (lf 3326221) (lf 117658683834454))) (node (node (node (lf 11610988683) (lf 1116987273641295900) (lf 11610988683) (lf 11610988683)) (node (lf 1135012671898730668) (lf 13153894463) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 139104127590573) (lf 118760812511306) (lf 139104127590573) (lf 139104127590573)) (lf 3473751)) (node (node (lf 104463940632718) (lf 92366493614120) (lf 104463940632718) (lf 104463940632718)) (node (lf 13624713357) (lf 7305541231908302716936) (lf 13624713357) (lf 13624713357)) (node (lf 16577781943) (lf 8560280145480326545468) (lf 16577781943) (lf 16577781943)) (lf 119857706909712)) (node (node (lf 102816082665643) (lf 1116988373153202222) (lf 102816082665643) (lf 102816082665643)) (node (lf 2040025) (lf 8117414146134136815628) (lf 2040025) (lf 2040025)) (lf 9445872513900345000124) (lf 100066497790006)) (node (node (lf 2007229) (lf 136347495825492) (lf 2007229) (lf 2007229)) (node (lf 15906709733) (lf 1062940778772758566) (lf 15906709733) (lf 15906709733)) (lf 3473695) (lf 95660598853648)))) (node (node (node (node (lf 1597579) (lf 95662746484752) (lf 1597579) (lf 1597579)) (node (lf 66524279136297) (lf 738667311078342668) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781959) (lf 127554758180906) (lf 16577781959) (lf 16577781959)) (lf 3326259)) (node (node (lf 5838659591) (lf 105560632983580) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 107758515421240) (lf 581699) (lf 581699)) (node (lf 1990771) (lf 7231970451485188653106) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 15369347237) (lf 7084387488397454164012) (lf 15369347237) (lf 15369347237)) (node (lf 102158438020456222141603906) (lf 882780298319167496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9445854497302812360920) (lf 7969939304621831503942) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 10939662364)) (node (node (lf 33538124849165) (lf 100061195911222) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718605853) (lf 97867541135396) (lf 68725718605853) (lf 68725718605853)) (lf 2056383) (lf 981890282822516800))) (node (node (node (lf 11208417415) (lf 1116998268757737488) (lf 11208417415) (lf 11208417415)) (node (lf 138001260044443) (lf 1098983321835044876) (lf 138001260044443) (lf 138001260044443)) (node (lf 128108541542568) (lf 13556596792) (lf 128108541542568) (lf 128108541542568)) (lf 3547567)) (node (node (lf 6107144219) (lf 774711500119310376) (lf 6107144219) (lf 6107144219)) (node (lf 126458200121538) (lf 990899676537126980) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727329415253) (lf 972885277557686328) (lf 68727329415253) (lf 68727329415253)) (lf 3506553)) (node (node (lf 8486322021408760414342) (lf 1116987273641623596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672078421) (lf 8560262102494514708488) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846250171) (lf 8560280157574954451026) (lf 16846250171) (lf 16846250171)) (lf 94568939421740)) (node (node (lf 1433647) (lf 1116994970223018042) (lf 1433647) (lf 1433647)) (node (lf 942183) (lf 1062939679261130788) (lf 942183) (lf 942183)) (lf 17249018049) (lf 138551552344142))) (node (node (node (lf 11476787339) (lf 864783491727163420) (lf 11476787339) (lf 11476787339)) (node (lf 68723570745373) (lf 990883183862710310) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224444023324234301610) (lf 111063828348996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342667)) (node (node (lf 778273) (lf 9150422822457658785832) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 990910671653404760) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135043461982863588) (lf 8560172059089269456956) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10938974224)) (node (node (lf 128104447385737) (lf 9297996778346138517550) (lf 128104447385737) (lf 128104447385737)) (node (lf 972895731106496662) (lf 111060070252556) (lf 972895731106496662) (lf 972895731106496662)) (lf 139105067180253) (lf 1116988376039227438)) (node (node (lf 11289920815357025861650) (lf 1135012667536048192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990819) (lf 6936741474914936373286) (lf 1990819) (lf 1990819)) (lf 3457297) (lf 1135024766928781398))) (node (node (node (lf 5301739535) (lf 864786790262095900) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 13288333382) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 134153975529546) (lf 1957999) (lf 1957999)) (lf 3391835)) (node (node (lf 303139) (lf 9150548923247225389096) (lf 303139) (lf 303139)) (node (lf 1941701) (lf 7305649318299359805448) (lf 1941701) (lf 1941701)) (node (lf 66528440393785) (lf 7969885260326791331908) (lf 66528440393785) (lf 66528440393785)) (lf 92369915805724)) (node (node (lf 129204227498123) (lf 1116988373153251374) (lf 129204227498123) (lf 129204227498123)) (node (lf 104576584825608357357961242) (lf 8560172032700990390284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056891) (lf 102265520767034)) (node (node (lf 31339772796967) (lf 1117010363386036310) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443613413) (lf 8707709970787567370278) (lf 16443613413) (lf 16443613413)) (lf 3227941) (lf 136347495137296)))) (node (node (node (node (lf 4630585349) (lf 1135002771930857488) (lf 4630585349) (lf 4630585349)) (node (lf 33539064487979) (lf 12818939916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 7969876238833885413418) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1761431) (lf 136347495546908) (lf 1761431) (lf 1761431)) (node (lf 1630403) (lf 127556167467064) (lf 1630403) (lf 1630403)) (node (lf 7718199347) (lf 7748515314347014651954) (lf 7718199347) (lf 7718199347)) (lf 3482023)) (node (node (lf 56628540203047) (lf 864785691690139692) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 7305757404690416893960) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315186392) (lf 8560262136579375169606) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 138551552344092)) (node (node (lf 95119232770189) (lf 1116992771199762486) (lf 95119232770189) (lf 95119232770189)) (node (lf 16980353243) (lf 108862657576996) (lf 16980353243) (lf 16980353243)) (lf 1153058960071049406) (lf 1135012670153392192))) (node (node (node (lf 1122313) (lf 138546787237904) (lf 1122313) (lf 1122313)) (node (lf 9224227824150619963546) (lf 882795693293994020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449976939) (lf 15570108472) (lf 7449976939) (lf 7449976939)) (lf 3293509)) (node (node (lf 14698373275) (lf 9150359772062875484200) (lf 14698373275) (lf 14698373275)) (node (lf 5973270597) (lf 909835982755938374) (lf 5973270597) (lf 5973270597)) (node (lf 13724936103172250681444) (lf 1044946171204288568) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)) (node (node (lf 22542605918217) (lf 981879284283686956) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106587207) (lf 90169349013516) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019293) (lf 8560280160873489334360) (lf 68727732019293) (lf 68727732019293)) (lf 981879287706239020)) (node (node (lf 11142328850567594852366) (lf 9298276008120105762874) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3219847) (lf 7516880931))) (node (node (node (lf 13624500363) (lf 1134999473395925020) (lf 13624500363) (lf 13624500363)) (node (lf 139101174472891) (lf 105014769418282) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490127)) (node (node (lf 188431) (lf 7896071247040891846696) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1098997069152944216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 8117459208518689669180) (lf 7986667575) (lf 7986667575)) (lf 100066497314832)) (node (node (lf 1044928033423917192) (lf 8043645202929371578414) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 141304224719037) (lf 837769597188259894)) (node (node (lf 1089973376620322978) (lf 136347495596110) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852597349) (lf 103365233573926) (lf 7852597349) (lf 7852597349)) (lf 3391773) (lf 1117012567442522202))) (node (node (node (lf 10035172900632860393480) (lf 1116988373152940060) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564847) (lf 14497079384) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 129756465823826) (lf 7584210991) (lf 7584210991)) (lf 3277149)) (node (node (lf 1351843) (lf 9298275998224501112872) (lf 1351843) (lf 1351843)) (node (lf 1941645) (lf 8117315064743311228936) (lf 1941645) (lf 1941645)) (node (lf 66528305946681) (lf 7969903274725300846660) (lf 66528305946681) (lf 66528305946681)) (lf 102265520603164)) (node (node (lf 6862972516324592599178) (lf 1116988373153480750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003542139035) (lf 8560262104693537964044) (lf 138003542139035) (lf 138003542139035)) (lf 1007735) (lf 963872585778118714)) (node (node (lf 65424633258023) (lf 747672311309844488) (lf 65424633258023) (lf 65424633258023)) (node (lf 15369543845) (lf 8560199068592405823526) (lf 15369543845) (lf 15369543845)) (lf 3162407) (lf 92364614205456))))) (node (node (node (node (node (lf 155653) (lf 864785690750451728) (lf 155653) (lf 155653)) (node (lf 855784546461073558) (lf 891787499385962504) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6912794663) (lf 11408965674) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 1224996691971768328) (lf 1116992771199516700) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11806492703664705601568) (lf 15839256684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943791) (lf 134154915053656) (lf 16040943791) (lf 16040943791)) (lf 3342691)) (node (node (lf 10773096719422698307588) (lf 6863008545114027376684) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1062970471896088716) (lf 108860778528776) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 113643749955258445145505848) (lf 8117540277710028996676) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13086867484)) (node (node (lf 1417261) (lf 7896044233139708969014) (lf 1417261) (lf 1417261)) (node (lf 990912328639266970) (lf 6936723459416915230756) (lf 990912328639266970) (lf 990912328639266970)) (lf 115457138689183988937637950) (lf 1135014320964337722))) (node (node (node (lf 4765048839) (lf 1116994970222805008) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550665754) (lf 909804096918732812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584161833) (lf 120958225186866) (lf 7584161833) (lf 7584161833)) (lf 3350935)) (node (node (lf 1777815) (lf 136347495825436) (lf 1777815) (lf 1777815)) (node (lf 5704818693) (lf 909830485197799484) (lf 5704818693) (lf 5704818693)) (node (lf 16577880243) (lf 7969939293626715226162) (lf 16577880243) (lf 16577880243)) (lf 3342709)) (node (node (lf 100616656707719) (lf 9298023798844391161900) (lf 100616656707719) (lf 100616656707719)) (node (lf 51133264076883) (lf 7969876220142187741192) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615675) (lf 9002983996548232970314) (lf 8389615675) (lf 8389615675)) (lf 981877088682983464)) (node (node (lf 130303739076749) (lf 9298276005921082507318) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 129753378816036) (lf 778319) (lf 778319)) (lf 8658034801) (lf 117660831105102))) (node (node (node (lf 2885787659) (lf 1135024762163740688) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 990882084351082532) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040960235) (lf 115461338054716) (lf 16040960235) (lf 16040960235)) (lf 3424585)) (node (node (lf 10478164998020239958042) (lf 7084369471799921393704) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047012361) (lf 972888576562495562) (lf 7047012361) (lf 7047012361)) (node (lf 139104933028083) (lf 1098999263142838328) (lf 139104933028083) (lf 139104933028083)) (lf 3383707)) (node (node (lf 31338833158153) (lf 7084369475098456277038) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215151126) (lf 6936741460621285212172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68726792364093) (lf 8707908158857985982556) (lf 68726792364093) (lf 68726792364093)) (lf 819750800632234030)) (node (node (lf 1071961176664260774) (lf 1116998268757901376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990887) (lf 7969903257133114802212) (lf 1990887) (lf 1990887)) (lf 3178765) (lf 138551552344148))) (node (node (node (lf 24740957921293) (lf 963864884028997660) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980123837) (lf 1564728) (lf 16980123837) (lf 16980123837)) (node (lf 139104127639725) (lf 127556637229126) (lf 139104127639725) (lf 139104127639725)) (lf 3359063)) (node (node (lf 1564827) (lf 92366493564968) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1099005860212703295) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 9002956967253887303740) (lf 16577880279) (lf 16577880279)) (lf 13086916624)) (node (node (lf 32438747488267) (lf 963865983540903982) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711885015) (lf 972854491232010252) (lf 16711885015) (lf 16711885015)) (lf 139104127525053) (lf 963877534855512118)) (node (node (lf 2007219) (lf 117655261069396) (lf 2007219) (lf 2007219)) (node (lf 7852564549) (lf 129753513033766) (lf 7852564549) (lf 7852564549)) (lf 3359007) (lf 138551552344176)))) (node (node (node (node (lf 1335431) (lf 1116987273641295888) (lf 1335431) (lf 1335431)) (node (lf 9076653868811560468630) (lf 990866691188293640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 115460130095146) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 1237015) (lf 1116994970222805020) (lf 1237015) (lf 1237015)) (node (lf 17181450430) (lf 105015306289202) (lf 17181450430) (lf 17181450430)) (node (lf 1657395039200723052) (lf 129757942218856) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260781)) (node (node (lf 10773348923200854310916) (lf 7896026213243641315372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339913230) (lf 127552476479496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956283625) (lf 8560280149878373056580) (lf 141303956283625) (lf 141303956283625)) (lf 117660831105052)) (node (node (lf 33538124898317) (lf 7896071254737473241142) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810525) (lf 93469494558756) (lf 1810525) (lf 1810525)) (lf 2105535) (lf 105558753960000))) (node (node (node (lf 13355786375) (lf 963875879145439248) (lf 13355786375) (lf 13355786375)) (node (lf 103916399583387) (lf 990868890211549196) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904835899561) (lf 12616958008) (lf 136904835899561) (lf 136904835899561)) (lf 3473729)) (node (node (lf 1269787) (lf 6715389554328785485864) (lf 1269787) (lf 1269787)) (node (lf 5839118407) (lf 909834883244310596) (lf 5839118407) (lf 5839118407)) (node (lf 9224480056519836713138) (lf 1098981670956531768) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633)) (node (node (lf 6715398561535624495238) (lf 1116987273641574444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045651) (lf 8560181037701221892104) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599003) (lf 8560262143176444936274) (lf 16980599003) (lf 16980599003)) (lf 837764099630121004)) (node (node (lf 1062952877763674252) (lf 9298023806540972556346) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 876645) (lf 882795691481956388) (lf 876645) (lf 876645)) (lf 2105597) (lf 13087146062))) (node (node (node (lf 10403029131) (lf 783718697226534940) (lf 10403029131) (lf 10403029131)) (node (lf 35738221912093) (lf 12819152934) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250187) (lf 129754989428796) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 270363) (lf 9297978760649094119464) (lf 270363) (lf 270363)) (node (lf 7047159817) (lf 990907373118521426) (lf 7047159817) (lf 7047159817)) (node (lf 16980582645) (lf 7748515319844572790844) (lf 16980582645) (lf 16980582645)) (lf 3506559)) (node (node (lf 92919941079177) (lf 7084387489496965791790) (lf 92919941079177) (lf 92919941079177)) (node (lf 135804250415315) (lf 103363488743436) (lf 135804250415315) (lf 135804250415315)) (lf 139105067245805) (lf 95668451049518)) (node (node (lf 1466419) (lf 981890279399964736) (lf 1466419) (lf 1466419)) (node (lf 1925315) (lf 8707908128071660404772) (lf 1925315) (lf 1925315)) (lf 3375377) (lf 117660831318102))) (node (node (node (lf 11543879818) (lf 1135001672419213340) (lf 11543879818) (lf 11543879818)) (node (lf 532543) (lf 13154902084) (lf 532543) (lf 532543)) (node (lf 15906676909) (lf 120959835799626) (lf 15906676909) (lf 15906676909)) (lf 3490135)) (node (node (lf 2214830097) (lf 1116985074618368040) (lf 2214830097) (lf 2214830097)) (node (lf 15906611403) (lf 8559919828922833928200) (lf 15906611403) (lf 15906611403)) (node (lf 16577650871) (lf 8707854098070271393852) (lf 16577650871) (lf 16577650871)) (lf 10939662352)) (node (node (lf 129204361732267) (lf 1135002771931119662) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794139) (lf 8707709956493916209164) (lf 1794139) (lf 1794139)) (lf 9445872513899808129212) (lf 1135007172595253302)) (node (node (lf 2007205) (lf 138546787516500) (lf 2007205) (lf 2007205)) (node (lf 16443580645) (lf 7231970444888118886438) (lf 16443580645) (lf 16443580645)) (lf 3490079) (lf 102258473926672)))) (node (node (node (node (lf 106663500660870) (lf 95663149137936) (lf 106663500660870) (lf 106663500660870)) (node (lf 66524816023593) (lf 747674510333100044) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781927) (lf 129753781469226) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 5838921751) (lf 1116998268757737500) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 115461539381304) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 7748479285549995622450) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 1026915284316102818) (lf 837764096207568940) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 102157552558725185994768402) (lf 891787497708126216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284712) (lf 8117513257211776352326) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13087146012)) (node (node (lf 59927477723173) (lf 963870381587415094) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725718556701) (lf 11006312484) (lf 68725718556701) (lf 68725718556701)) (lf 2023663) (lf 105564055928896))) (node (node (node (lf 13355901063) (lf 1135012667535654928) (lf 13355901063) (lf 13355901063)) (node (lf 7010609527555859234970) (lf 12819136548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117020816129425576) (lf 14093533240) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178821)) (node (node (lf 6107389979) (lf 774711500521963560) (lf 6107389979) (lf 6107389979)) (node (lf 117661100425350) (lf 1044942872669577284) (lf 117661100425350) (lf 117661100425350)) (node (lf 68727597867093) (lf 1044942872669356088) (lf 68727597867093) (lf 68727597867093)) (lf 3539321)) (node (node (lf 8486322024707295297670) (lf 1135001672419541036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610181) (lf 8560280116893024223240) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846119099) (lf 9003002015344788996178) (lf 16846119099) (lf 16846119099)) (lf 107213927120940)) (node (node (lf 25841409253391) (lf 1135009369000935482) (lf 25841409253391) (lf 25841409253391)) (node (lf 942187) (lf 1098968476816965668) (lf 942187) (lf 942187)) (lf 2105537) (lf 117658683621460))) (node (node (node (lf 13624270987) (lf 92364614205468) (lf 13624270987) (lf 13624270987)) (node (lf 11658900736126696767532) (lf 1062940778773078054) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1941613) (lf 115461874925636) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 221207) (lf 9297996775047603634216) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 1044953867785855064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 9002893916859104002108) (lf 2023543) (lf 2023543)) (lf 92369915805712)) (node (node (lf 92919873962120) (lf 864786791201767470) (lf 92919873962120) (lf 92919873962120)) (node (lf 1108004270019068054) (lf 115458116829196) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139105067180221) (lf 1135002771930857507)) (node (node (lf 12550856883) (lf 9298276011418640646208) (lf 12550856883) (lf 12550856883)) (node (lf 8929278100447367282850) (lf 8707628905994274553894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065) (lf 119857707090010))) (node (node (node (lf 5301985295) (lf 95662746484764) (lf 5301985295) (lf 5301985295)) (node (lf 1581247) (lf 13557555274) (lf 1581247) (lf 1581247)) (node (lf 7584211051) (lf 118761349382226) (lf 7584211051) (lf 7584211051)) (lf 3490139)) (node (node (lf 319523) (lf 981877085260431400) (lf 319523) (lf 319523)) (node (lf 1613965) (lf 8117306057544056471560) (lf 1613965) (lf 1613965)) (node (lf 70926621122617) (lf 8117459212916736180292) (lf 70926621122617) (lf 70926621122617)) (lf 94568939094044)) (node (node (lf 102816082649227) (lf 1135002771931168814) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357895706) (lf 8560181039900245147660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056887) (lf 107214866595898)) (node (node (lf 31339772796951) (lf 1117012562409291866) (lf 31339772796951) (lf 31339772796951)) (node (lf 15906676933) (lf 7969876236634862157862) (lf 15906676933) (lf 15906676933)) (lf 3260709) (lf 138546786828304)))) (node (node (node (node (lf 2483134469) (lf 837769590141796368) (lf 2483134469) (lf 2483134469)) (node (lf 33539064487963) (lf 9396019212) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584161895) (lf 11945836594) (lf 7584161895) (lf 7584161895)) (lf 3391803)) (node (node (lf 12282159239) (lf 7516880924) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 127550328922168) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 7969876243231931924530) (lf 16577896691) (lf 16577896691)) (lf 3506545)) (node (node (lf 88859811120682653817520134) (lf 864785692092792876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119861130453186) (lf 8117414143935113560072) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153058410180968664) (lf 9002983994349209714758) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 774711505823563816)) (node (node (lf 130303739125925) (lf 1135007169977679926) (lf 130303739125925) (lf 130303739125925)) (node (lf 16980353243) (lf 115459727441956) (lf 16980353243) (lf 16980353243)) (lf 2105473) (lf 1135014321366990912))) (node (node (node (lf 2751602697) (lf 117653516222480) (lf 2751602697) (lf 2751602697)) (node (lf 9224227823600260169882) (lf 891802892548751396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255283307) (lf 15838576696) (lf 8255283307) (lf 8255283307)) (lf 3342661)) (node (node (lf 119859250946186) (lf 9297933724652820332584) (lf 119859250946186) (lf 119859250946186)) (node (lf 7047012421) (lf 945864779774967878) (lf 7047012421) (lf 7047012421)) (node (lf 13724936103172250681428) (lf 1098989367538040888) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3416479)) (node (node (lf 57727112241189) (lf 1116987273641852972) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426915254355) (lf 6936714439023520940044) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732019261) (lf 9003002018643323879512) (lf 68727732019261) (lf 68727732019261)) (lf 94568939651116)) (node (node (lf 11142328850567594819598) (lf 105558754050112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990885) (lf 7748515306650433257508) (lf 1990885) (lf 1990885)) (lf 3260675) (lf 10939662420))) (node (node (node (lf 7453250302387237781643) (lf 819749693805658140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685107373) (lf 882798991828877354) (lf 12685107373) (lf 12685107373)) (node (lf 13429788193594314407980) (lf 129755526299716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162451)) (node (node (lf 778255) (lf 864783494948585512) (lf 778255) (lf 778255)) (node (lf 15772377291) (lf 1044956066809110620) (lf 15772377291) (lf 15772377291)) (node (lf 16712130803) (lf 8560181066288524214332) (lf 16712130803) (lf 16712130803)) (lf 102265520603152)) (node (node (lf 127554691580040) (lf 864786793483468846) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973401685) (lf 129751768203276) (lf 5973401685) (lf 5973401685)) (lf 141304224653533) (lf 864791194952532022)) (node (node (lf 12685041829) (lf 138546787287118) (lf 12685041829) (lf 12685041829)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3440925) (lf 1135026963804553306))) (node (node (node (lf 10035172900632860393480) (lf 1135002771930857500) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1581121) (lf 14496292952) (lf 1581121) (lf 1581121)) (node (lf 7449960527) (lf 134154512400466) (lf 7449960527) (lf 7449960527)) (lf 3293533)) (node (node (lf 1368227) (lf 783720898397323308) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 93467615510536) (lf 15906611397) (lf 15906611397)) (node (lf 66527500640313) (lf 7969939303522319876164) (lf 66527500640313) (lf 66527500640313)) (lf 107214866432028)) (node (node (lf 8633913991695816810658) (lf 1135002771931398190) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003407855819) (lf 9002983962463372509196) (lf 138003407855819) (lf 138003407855819)) (lf 1007727) (lf 963877535123947578)) (node (node (lf 65424633258007) (lf 12818907144) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892455) (lf 8707773021182350671910) (lf 1892455) (lf 1892455)) (lf 3260711) (lf 92366493253648))))) (node (node (node (node (node (lf 155659) (lf 94563234840592) (lf 155659) (lf 155659)) (node (lf 1107989974220161190) (lf 909801897895477256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040927463) (lf 103365502009386) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 3422740499) (lf 864793387331960860) (lf 3422740499) (lf 3422740499)) (node (lf 11806492703664705568800) (lf 15838576735) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911023) (lf 127558113624156) (lf 16040911023) (lf 16040911023)) (lf 3211625)) (node (node (lf 10773348923201055662114) (lf 7084369473998944649260) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028197556295) (lf 115457848393736) (lf 61028197556295) (lf 61028197556295)) (node (lf 113643749955257345633878072) (lf 8560262135479863541828) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 10939432988)) (node (node (lf 33538124898341) (lf 837769593765707830) (lf 33538124898341) (lf 33538124898341)) (node (lf 1126020867820241050) (lf 7231871364596804927524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105595) (lf 105564055650368))) (node (node (node (lf 9597689991) (lf 1135009369000722448) (lf 9597689991) (lf 9597689991)) (node (lf 94905178124558541550600218) (lf 945860934504169484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121032745) (lf 127555295051826) (lf 8121032745) (lf 8121032745)) (lf 3375425)) (node (node (lf 14563860617) (lf 138546787516444) (lf 14563860617) (lf 14563860617)) (node (lf 11953940565910645915652) (lf 972882535489667132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315731) (lf 9002956961756329164850) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 127005875314855) (lf 94563637772332) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933972369477) (lf 8117450172732132589576) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255135803) (lf 9003002010946742485066) (lf 8255135803) (lf 8255135803)) (lf 1134999476013858856)) (node (node (lf 846771849111306380) (lf 864793388674187322) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810649) (lf 134151425392676) (lf 1810649) (lf 1810649)) (lf 8658034753) (lf 119857706909774))) (node (node (node (lf 5033271307) (lf 136347495825424) (lf 5033271307) (lf 5033271307)) (node (lf 33539064438813) (lf 1044940127917113380) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846266603) (lf 118759872987196) (lf 16846266603) (lf 16846266603)) (lf 3490121)) (node (node (lf 85837127663781805736280076) (lf 819747496795750440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047159877) (lf 990902975072010314) (lf 7047159877) (lf 7047159877)) (node (lf 16712114419) (lf 1062977062656868408) (lf 16712114419) (lf 16712114419)) (lf 3408255)) (node (node (lf 57728185999397) (lf 819750794927980590) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215052822) (lf 8707628891700623392780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 9003056064037875679324) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 837765199141748782)) (node (node (lf 1071961176664260750) (lf 1135012667535818816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1892547) (lf 7969939285930133831716) (lf 1892547) (lf 1892547)) (lf 3244301) (lf 981902377450422358))) (node (node (node (lf 9887652990688889487364) (lf 981879282806915100) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 139101174472877) (lf 12819333180) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726061) (lf 129755660517446) (lf 15906726061) (lf 15906726061)) (lf 3408215)) (node (node (lf 1237135) (lf 1116985074618318888) (lf 1237135) (lf 1237135)) (node (lf 1941707) (lf 76974940848136) (lf 1941707) (lf 1941707)) (node (lf 16577880247) (lf 8560262131081817030716) (lf 16577880247) (lf 16577880247)) (lf 117658683621392)) (node (node (lf 90068884478223274941366282) (lf 981880382318821422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777879) (lf 1044912086343680012) (lf 1777879) (lf 1777879)) (lf 9445872513900345131228) (lf 981884785264377910)) (node (node (lf 1548453) (lf 1117010363385823316) (lf 1548453) (lf 1548453)) (node (lf 7852564517) (lf 846767993437749286) (lf 7852564517) (lf 7852564517)) (lf 3408159) (lf 1135043458626453624)))) (node (node (node (node (lf 1597575) (lf 837765192095219728) (lf 1597575) (lf 1597575)) (node (lf 35737953558569) (lf 1044909887320743944) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040911047) (lf 118758665027626) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 3691175955) (lf 1135009369000722460) (lf 3691175955) (lf 3691175955)) (node (lf 1597507) (lf 882803389875388466) (lf 1597507) (lf 1597507)) (node (lf 1657395039200723048) (lf 134155988795496) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342701)) (node (node (lf 11611218085) (lf 819749697698054188) (lf 11611218085) (lf 11611218085)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (node (lf 136905641238745) (lf 9003002007648207601732) (lf 136905641238745) (lf 136905641238745)) (lf 119857706909724)) (node (node (lf 59927477723179) (lf 864791191529979958) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605909) (lf 6936741473815424745508) (lf 68725718605909) (lf 68725718605909)) (lf 2056439) (lf 963875884313002048))) (node (node (node (lf 11208351879) (lf 981890277923356688) (lf 11208351879) (lf 11208351879)) (node (lf 138001394393259) (lf 1044912086343999500) (lf 138001394393259) (lf 138001394393259)) (node (lf 136355080093924) (lf 13153894456) (lf 136355080093924) (lf 136355080093924)) (lf 3506497)) (node (node (lf 1946378259) (lf 6862963506918730334248) (lf 1946378259) (lf 1946378259)) (node (lf 5839052807) (lf 945863680263340100) (lf 5839052807) (lf 5839052807)) (node (lf 2007157) (lf 891820483057057848) (lf 2007157) (lf 2007157)) (lf 3449251)) (node (node (lf 8486322024707362447522) (lf 963864884029325356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158341) (lf 9002902895471056437256) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 8707836095766389784658) (lf 16980598971) (lf 16980598971)) (lf 864785697394393132)) (node (node (lf 8707709974640019669132) (lf 963872580610670650) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 942181) (lf 972867685371543588) (lf 942181) (lf 942181)) (lf 17249050817) (lf 136352529055822))) (node (node (node (lf 11476770955) (lf 819747494782369820) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311917) (lf 882796792805621798) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 134153036005436) (lf 16846250155) (lf 16846250155)) (lf 3260747)) (node (node (lf 270359) (lf 7084387486198430908456) (lf 270359) (lf 270359)) (node (lf 1477237858288320520) (lf 1044950569250971730) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16712114405) (lf 7969876248729490063420) (lf 16712114405) (lf 16712114405)) (lf 3539327)) (node (node (lf 128104447402149) (lf 837765193437495342) (lf 128104447402149) (lf 128104447402149)) (node (lf 135804116164807) (lf 107761535320076) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245789) (lf 981880387217866798)) (node (node (lf 32439284424723) (lf 9150566950839874437184) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925283) (lf 9003056033251550101540) (lf 1925283) (lf 1925283)) (lf 3408145) (lf 1117010368419266646))) (node (node (node (lf 1171471) (lf 819750793317302300) (lf 1171471) (lf 1171471)) (node (lf 516155) (lf 13154115652) (lf 516155) (lf 516155)) (node (lf 16980484269) (lf 127556905664586) (lf 16980484269) (lf 16980484269)) (lf 3539287)) (node (node (lf 4362346525) (lf 1134999473396285480) (lf 4362346525) (lf 4362346525)) (node (lf 14832722061) (lf 90169080578056) (lf 14832722061) (lf 14832722061)) (node (lf 9150697582724241866934) (lf 9003002003250161090620) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138549404860432)) (node (node (lf 102815948431499) (lf 963865983540953134) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133398278219) (lf 7305793435686459179020) (lf 51133398278219) (lf 51133398278219)) (lf 9335178535360133824700) (lf 1135014320695902262)) (node (node (lf 134153036513444) (lf 1135043453861691476) (lf 134153036513444) (lf 134153036513444)) (node (lf 15638241477) (lf 7453331373773036159014) (lf 15638241477) (lf 15638241477)) (lf 3178789) (lf 105557411463184)))) (node (node (node (node (lf 872488965) (lf 95665028186128) (lf 872488965) (lf 872488965)) (node (lf 1405189058262908968) (lf 860280996711710732) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15503777959) (lf 134151828045866) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 1237127) (lf 1135012667535654940) (lf 1237127) (lf 1237127)) (node (lf 680003) (lf 118753631862840) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 8117414167024857743410) (lf 7852679219) (lf 7852679219)) (lf 3441009)) (node (node (lf 1368103) (lf 9150422824656682041388) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 972852292208754696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284696) (lf 8560235114981610897478) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 136352529055772)) (node (node (lf 59926403915789) (lf 100063074959414) (lf 59926403915789) (lf 59926403915789)) (node (lf 1567320846287716436) (lf 103365099356196) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2023615) (lf 107215269527616))) (node (node (node (lf 13356032135) (lf 5637783568) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150620029098) (lf 11006631972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136355080093864) (lf 14496235576) (lf 136355080093864) (lf 136355080093864)) (lf 3227973)) (node (node (lf 12550627467) (lf 7895981175048344272936) (lf 12550627467) (lf 12550627467)) (node (lf 126457193447558) (lf 1062957271447494724) (lf 126457193447558) (lf 126457193447558)) (node (lf 66528306045013) (lf 972886377069330488) (lf 66528306045013) (lf 66528306045013)) (lf 3187075)) (node (node (lf 1384489) (lf 963864885774172204) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 9003001974662858768392) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 9003056058540317540434) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963864889196724268)) (node (node (lf 61026049810471) (lf 9150566947541339553850) (lf 61026049810471) (lf 61026049810471)) (node (lf 106994141370981130044981282) (lf 8117414159328276348964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371) (lf 117660831105108))) (node (node (node (lf 11476885643) (lf 92366493253660) (lf 11476885643) (lf 11476885643)) (node (lf 12953559227) (lf 12819185706) (lf 12953559227) (lf 12953559227)) (node (lf 68727060930661) (lf 118760409858116) (lf 68727060930661) (lf 68727060930661)) (lf 3440975)) (node (node (lf 221199) (lf 864783492666884136) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 1062968266563772504) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 7748524327043827548220) (lf 8121147479) (lf 8121147479)) (lf 94568939094032)) (node (node (lf 127554691580068) (lf 864786791604420654) (lf 127554691580068) (lf 127554691580068)) (node (lf 1108004270018969750) (lf 118756651761676) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224719085) (lf 1135002774548742190)) (node (node (lf 16308953267) (lf 117653516222542) (lf 16308953267) (lf 16308953267)) (node (lf 1876069) (lf 97867675353126) (lf 1876069) (lf 1876069)) (lf 3522833) (lf 119859854573658))) (node (node (node (lf 11745222795) (lf 95663149137948) (lf 11745222795) (lf 11745222795)) (node (lf 1564859) (lf 13556768842) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 120960372670546) (lf 7584211047) (lf 7584211047)) (lf 3178845)) (node (node (lf 352291) (lf 1116985074618597416) (lf 352291) (lf 352291)) (node (lf 1941725) (lf 8560027915313891016712) (lf 1941725) (lf 1941725)) (node (lf 66528306077785) (lf 8560181070686570725444) (lf 66528306077785) (lf 66528306077785)) (lf 95668450738204)) (node (node (lf 129204361715851) (lf 981880383795314734) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003542139091) (lf 7969939272735994298380) (lf 138003542139091) (lf 138003542139091)) (lf 1056879) (lf 102265520816186)) (node (node (lf 31339772698647) (lf 630578720997998600) (lf 31339772698647) (lf 31339772698647)) (node (lf 15906676901) (lf 8560172046994641551398) (lf 15906676901) (lf 15906676901)) (lf 3309861) (lf 783718697226534928)))) (node (node (node (node (lf 4630618117) (lf 864791188308672528) (lf 4630618117) (lf 4630618117)) (node (lf 67624059232299) (lf 105012756152332) (lf 67624059232299) (lf 67624059232299)) (node (lf 8121032805) (lf 103366038880306) (lf 8121032805) (lf 8121032805)) (lf 3473723)) (node (node (lf 14429642887) (lf 136347495596060) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 129749620613176) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 9002893911361545863218) (lf 16846332147) (lf 16846332147)) (lf 3539313)) (node (node (lf 100617059377319) (lf 7896071249239915102252) (lf 100617059377319) (lf 100617059377319)) (node (lf 133055269986498) (lf 8560136001704948105224) (lf 133055269986498) (lf 133055269986498)) (node (lf 2056315) (lf 8560280150977884684358) (lf 2056315) (lf 2056315)) (lf 819747502097350696)) (node (node (lf 103915460059277) (lf 963870383332311094) (lf 103915460059277) (lf 103915460059277)) (node (lf 2072797) (lf 118758262374436) (lf 2072797) (lf 2072797)) (lf 8658067577) (lf 10939433038))) (node (node (node (lf 11342520455) (lf 7516880912) (lf 11342520455) (lf 11342520455)) (node (lf 1548349) (lf 909817291058266148) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 16375513144) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 51131384569869) (lf 783718699374067752) (lf 51131384569869) (lf 51131384569869)) (node (lf 4765294601) (lf 990900776048754758) (lf 4765294601) (lf 4765294601)) (node (lf 13724918087124272316500) (lf 972892974139195448) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506557)) (node (node (lf 31338833174537) (lf 1135001672419770412) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106587159) (lf 8707601870102859120652) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366109) (lf 8707908156658962727000) (lf 68727329366109) (lf 68727329366109)) (lf 94565516730412)) (node (node (lf 96218744414351) (lf 105560633098304) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876163) (lf 7969876235535350530084) (lf 1876163) (lf 1876163)) (lf 3285391) (lf 7516880963))) (node (node (node (lf 1155085) (lf 864785690750451740) (lf 1155085) (lf 1155085)) (node (lf 16980091067) (lf 909820589593149482) (lf 16980091067) (lf 16980091067)) (node (lf 13429788191944845590572) (lf 134153572876356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 9150449844055423057960) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 1062970465587028060) (lf 14698504331) (lf 14698504331)) (node (lf 16712130791) (lf 9002902924058358759484) (lf 16712130791) (lf 16712130791)) (lf 105564055535632)) (node (node (lf 127554691563656) (lf 9150449847353957941294) (lf 127554691563656) (lf 127554691563656)) (node (lf 66526426882133) (lf 134149814779916) (lf 66526426882133) (lf 66526426882133)) (lf 141304224653501) (lf 100066497511478)) (node (node (lf 1548467) (lf 981902372551442510) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 118758396592166) (lf 7852630117) (lf 7852630117)) (lf 3473693) (lf 1135026965952036954))) (node (node (node (lf 1224988445433233416) (lf 864791188308672540) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806208975238779568160) (lf 14765514844) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960495) (lf 120960775323736) (lf 7449960495) (lf 7449960495)) (lf 3318163)) (node (node (lf 1400995) (lf 783720898799976492) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 9127264264) (lf 14832672909) (lf 14832672909)) (node (lf 113643749955258445950943320) (lf 8117513256112264724548) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 105564055535644)) (node (node (lf 8633859947400709554314) (lf 9298276001523035996206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410684874907) (lf 8560280119092047478796) (lf 120410684874907) (lf 120410684874907)) (lf 1007711) (lf 981886984287633466)) (node (node (lf 65424633159703) (lf 105012487716872) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047274567) (lf 7969939287029645459494) (lf 7047274567) (lf 7047274567)) (lf 3162411) (lf 1116985074618007568))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94563637493776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220161174) (lf 945830694914506760) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577798375) (lf 107763548586026) (lf 16577798375) (lf 16577798375)) (lf 3408175)) (node (node (lf 3422773267) (lf 102260219002908) (lf 3422773267) (lf 3422773267)) (node (lf 140750441922748) (lf 16376127604) (lf 140750441922748) (lf 140750441922748)) (node (lf 131407344877742) (lf 129757136912476) (lf 131407344877742) (lf 131407344877742)) (lf 3178861)) (node (node (lf 88255274378863047984037892) (lf 819749695416352812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322848423038629232654) (lf 118756383326216) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905775554793) (lf 8707836088069808390212) (lf 136905775554793) (lf 136905775554793)) (lf 13086916636)) (node (node (lf 24741897609229) (lf 9297996782744185028662) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126020867820175514) (lf 8117315080136474017828) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105591) (lf 107215269249088))) (node (node (node (lf 10134560903) (lf 105558351282192) (lf 10134560903) (lf 10134560903)) (node (lf 103916399648939) (lf 945832893937762316) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487820840) (lf 129754318340146) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)) (node (node (lf 1777801) (lf 1135043453861691420) (lf 1777801) (lf 1777801)) (node (lf 15302435010) (lf 972880879981101116) (lf 15302435010) (lf 15302435010)) (node (lf 16846315699) (lf 972880879511109688) (lf 16846315699) (lf 16846315699)) (lf 3375481)) (node (node (lf 127005875364007) (lf 981879282807193644) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610195) (lf 8560172030501967134728) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599027) (lf 9003056054142271029322) (lf 16980599027) (lf 16980599027)) (lf 783720904101576748)) (node (node (lf 1062952877763674276) (lf 864793390553235514) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2105561) (lf 7305712384087305895972) (lf 2105561) (lf 2105561)) (lf 8657969217) (lf 119859854393422))) (node (node (node (lf 5033517067) (lf 138546787516432) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860077) (lf 1044925280483532836) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726059) (lf 120958896275516) (lf 15906726059) (lf 15906726059)) (lf 3162443)) (node (node (lf 10478164998020038606860) (lf 819747498674798632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5973254153) (lf 1044946171204460618) (lf 5973254153) (lf 5973254153)) (node (lf 16980549875) (lf 1099008059235991608) (lf 16980549875) (lf 16980549875)) (lf 3441023)) (node (node (lf 57727112224777) (lf 819750797209681966) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038389123694614) (lf 97865930522636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 9003074078436385194076) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 864786796906020910)) (node (node (lf 1071961176664227982) (lf 963875880890449984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892515) (lf 8560262117887677497380) (lf 1892515) (lf 1892515)) (lf 3293453) (lf 981902379597906006))) (node (node (node (lf 9887652997285959254020) (lf 94565516541980) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16980091053) (lf 12617244732) (lf 16980091053) (lf 16980091053)) (node (lf 16980484325) (lf 134153707094086) (lf 16980484325) (lf 16980484325)) (lf 3424599)) (node (node (lf 1564823) (lf 963862685006069800) (lf 1564823) (lf 1564823)) (node (lf 1663117) (lf 7231754255613330292744) (lf 1663117) (lf 1663117)) (node (lf 16577781975) (lf 9002983988851651575868) (lf 16577781975) (lf 16577781975)) (lf 117660831105040)) (node (node (lf 90068884532266470469812234) (lf 95665028448302) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711885015) (lf 1098955282677432332) (lf 16711885015) (lf 16711885015)) (lf 9445872513900345131196) (lf 981891933365026870)) (node (node (lf 16443220133) (lf 119854284357716) (lf 16443220133) (lf 16443220133)) (node (lf 6778560549) (lf 882796790993584166) (lf 6778560549) (lf 6778560549)) (lf 3440927) (lf 94560953008144)))) (node (node (node (node (lf 1335435) (lf 864786790262095888) (lf 1335435) (lf 1335435)) (node (lf 66524816023607) (lf 1062924286098661384) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 120957688315946) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 3691175943) (lf 105558753935388) (lf 3691175943) (lf 3691175943)) (node (lf 565315) (lf 105015977410616) (lf 565315) (lf 565315)) (node (lf 1657395039200706664) (lf 134156257230956) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3285391)) (node (node (lf 15369314469) (lf 9150404810258172526636) (lf 15369314469) (lf 15369314469)) (node (lf 50033618231379) (lf 134149546344456) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956185305) (lf 9003074065242245660740) (lf 141303956185305) (lf 141303956185305)) (lf 119859854393372)) (node (node (lf 59926403964941) (lf 9298023804341949300790) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 8707628904894762926116) (lf 51133398294557) (lf 51133398294557)) (lf 2056431) (lf 963877535526600768))) (node (node (node (lf 13355835527) (lf 105560632983568) (lf 13355835527) (lf 13355835527)) (node (lf 102816351084699) (lf 1062926485121916940) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117020816129425576) (lf 13288128568) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522881)) (node (node (lf 3959660571) (lf 7084324435803647606824) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 972885278027612228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528306159701) (lf 945863679390810168) (lf 66528306159701) (lf 66528306159701)) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 94565516869676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51133264076869) (lf 8117513223126915891208) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315707) (lf 9002984000946279481426) (lf 16846315707) (lf 16846315707)) (lf 94568939372588)) (node (node (lf 1062952877763625100) (lf 102262098264122) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876647) (lf 1044925280483213348) (lf 876647) (lf 876647)) (lf 2105593) (lf 138549404860494))) (node (node (node (lf 13624254603) (lf 837761893560287260) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311901) (lf 972868785353195558) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 108864805060676) (lf 15772246187) (lf 15772246187)) (lf 3293515)) (node (node (lf 270351) (lf 837761897184313384) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 1098993770618060882) (lf 1663051) (lf 1663051)) (node (lf 16980549861) (lf 8117450201319434911804) (lf 16980549861) (lf 16980549861)) (lf 117658683621443)) (node (node (lf 128104447402121) (lf 837765195719196718) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108004270019068102) (lf 108861046964236) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 139105067245757) (lf 95668451278894)) (node (node (lf 11289920813158002606098) (lf 1116998268758130752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851)) (lf 3440913) (lf 1135024764781297750))) (node (node (node (lf 3154255887) (lf 837765192095219740) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 13289119814) (lf 516151) (lf 516151)) (node (lf 1135037413930598572) (lf 129755928952906) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359067)) (node (node (lf 4362346513) (lf 963862686750916648) (lf 4362346513) (lf 4362346513)) (node (lf 1810629) (lf 7231862342004387381256) (lf 1810629) (lf 1810629)) (node (lf 2039929) (lf 9003056046445689634876) (lf 2039929) (lf 2039929)) (lf 138551552344080)) (node (node (lf 129205167038635) (lf 95665028497454) (lf 129205167038635) (lf 129205167038635)) (node (lf 67626206978131) (lf 7969876222341210996748) (lf 67626206978131) (lf 67626206978131)) (lf 9445872510601273245884) (lf 864793393975787578)) (node (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 15638241445) (lf 8117414160427787976742) (lf 15638241445) (lf 15638241445)) (lf 3195173) (lf 7516422160)))) (node (node (node (node (lf 2483101701) (lf 1116988373152940048) (lf 2483101701) (lf 2483101701)) (node (lf 1531963) (lf 765688908842614796) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 8707709972986590625834) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178809)) (node (node (lf 1499287) (lf 117653516173340) (lf 1499287) (lf 1499287)) (node (lf 1614019) (lf 120952655151160) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 7305793456577180106802) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 30239724216359) (lf 9297996777246626889772) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 7231970428395444469768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1121531563521933528) (lf 9002956972751445442630) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 138549404860444)) (node (node (lf 59927477723149) (lf 100063075008566) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810651) (lf 107763145932836) (lf 1810651) (lf 1810651)) (lf 1958079) (lf 1116999922857476160))) (node (node (node (lf 7305658333200028598407) (lf 7516831760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224227824150620029082) (lf 105014366765092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136355080077480) (lf 14764703800) (lf 136355080077480) (lf 136355080077480)) (lf 3260741)) (node (node (lf 14698111115) (lf 774711502401011752) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 1098986074036666436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676557187077582389332) (lf 972888576092618808) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375485)) (node (node (lf 31338833174565) (lf 9150548925446248644652) (lf 31338833174565) (lf 31338833174565)) (node (lf 12544308438262711230546) (lf 6272631652368769122316) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2072701) (lf 9003074072938827055186) (lf 2072701) (lf 2072701)) (lf 963877534184423468)) (node (node (lf 11142112669538808283150) (lf 1135009369001164858) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1892581) (lf 8707709969688055742500) (lf 1892581) (lf 1892581)) (lf 3187075) (lf 119859854393428))) (node (node (node (lf 13624369291) (lf 1116985074618007580) (lf 13624369291) (lf 13624369291)) (node (lf 106115557187757) (lf 11409285162) (lf 106115557187757) (lf 106115557187757)) (node (lf 68727060930605) (lf 120959433146436) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 778267) (lf 864783493069537320) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 1098997064119550015) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 7969885255928744820796) (lf 8121147447) (lf 8121147447)) (lf 95662008287248)) (node (node (lf 1044928033423917192) (lf 7896071250339426730030) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108003719927611542) (lf 120955675049996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224719069) (lf 1135002771931029550)) (node (node (lf 16308986035) (lf 7516880974) (lf 16308986035) (lf 16308986035)) (node (lf 7315726437) (lf 11140530214) (lf 7315726437) (lf 7315726437)) (lf 3375389) (lf 1117012565295038554))) (node (node (node (lf 11745222791) (lf 95665028186140) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 14094426194) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 127557442535506) (lf 7584211023) (lf 7584211023)) (lf 3244381)) (node (node (lf 417827) (lf 1134999473396514856) (lf 417827) (lf 417827)) (node (lf 1810573) (lf 91268592222216) (lf 1810573) (lf 1810573)) (node (lf 66528306077753) (lf 9002902928456405270596) (lf 66528306077753) (lf 66528306077753)) (lf 100066497314844)) (node (node (lf 129205167022219) (lf 9150566940944269787182) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510733439131) (lf 9002956940865608237068) (lf 121510733439131) (lf 121510733439131)) (lf 1056863) (lf 107214866645050)) (node (node (lf 30239992635415) (lf 738665112055087112) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547845) (lf 8707745999584586399782) (lf 16443547845) (lf 16443547845)) (lf 3326245) (lf 864783491727163408)))) (node (node (node (node (lf 4630814725) (lf 100061195714576) (lf 4630814725) (lf 4630814725)) (node (lf 32439015923739) (lf 882782499154460684) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121098345) (lf 107764085456946) (lf 8121098345) (lf 8121098345)) (lf 3506491)) (node (node (lf 14429905047) (lf 138546787287068) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 134153237332024) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 7748524321546269409330) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 96218610196615) (lf 864785693971841068) (lf 96218610196615) (lf 96218610196615)) (node (lf 133055538421954) (lf 9002857859474782650376) (lf 133055538421954) (lf 133055538421954)) (node (lf 8389615723) (lf 9003002008747719229510) (lf 8389615723) (lf 8389615723)) (lf 837761900606865448)) (node (node (lf 130303739125901) (lf 9150566945342316298294) (lf 130303739125901) (lf 130303739125901)) (node (lf 778331) (lf 120957285662756) (lf 778331) (lf 778331)) (lf 8658067569) (lf 13086916686))) (node (node (node (lf 11275411590) (lf 136347495596048) (lf 11275411590) (lf 11275411590)) (node (lf 35738222026797) (lf 945846088077295652) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 107764756545596) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 10478020867438799962124) (lf 9297942731852075089960) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047159879) (lf 1044943972181205062) (lf 7047159879) (lf 7047159879)) (node (lf 13724936101522781798484) (lf 990910671452045368) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539325)) (node (node (lf 57728185999399) (lf 9298276000423524368428) (lf 57728185999399) (lf 57728185999399)) (node (lf 48934106488855) (lf 6936723446222775697420) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366077) (lf 9003056061838852423768) (lf 68727329366077) (lf 68727329366077)) (lf 1116987273641295907)) (node (node (lf 131403384971407) (lf 963875879145603136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1876131) (lf 8560172045895129923620) (lf 1876131) (lf 1876131)) (lf 3293443) (lf 13087146068))) (node (node (node (lf 15944059559947) (lf 94563234840604) (lf 15944059559947) (lf 15944059559947)) (node (lf 139100906021037) (lf 972882534281707562) (lf 139100906021037) (lf 139100906021037)) (node (lf 13429788193594314358828) (lf 118760544075846) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277139)) (node (node (lf 1269911) (lf 9298023796645367906344) (lf 1269911) (lf 1269911)) (node (lf 1053962173196812426) (lf 1098999263142838335) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 8117477222917199183932) (lf 16712130775) (lf 16712130775)) (lf 107215269134352)) (node (node (lf 1400875) (lf 9298023799943902789678) (lf 1400875) (lf 1400875)) (node (lf 8120901719) (lf 6936777489418304241676) (lf 8120901719) (lf 8120901719)) (lf 139104664527069) (lf 100066497560630)) (node (node (lf 16443220147) (lf 1135024762163740750) (lf 16443220147) (lf 16443220147)) (node (lf 7315693637) (lf 120957419880486) (lf 7315693637) (lf 7315693637)) (lf 3490077) (lf 136350381572208))) (node (node (node (lf 1224996691971784716) (lf 100061195714588) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705601592) (lf 14764728412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927759) (lf 127557845188696) (lf 7449927759) (lf 7449927759)) (lf 3514795)) (node (node (lf 1466531) (lf 9150368781461153497132) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 103363220307976) (lf 15906414733) (lf 15906414733)) (node (lf 113643749955258445950812216) (lf 8707809066472044118084) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107215269134364)) (node (node (lf 8633913990596238000266) (lf 7084387493895012302902) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407790235) (lf 9003056020057410568204) (lf 138003407790235) (lf 138003407790235)) (lf 974959) (lf 102265521045562)) (node (node (lf 93696104730989123407855638) (lf 74773166489608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 8707854085975643488294) (lf 7047274535) (lf 7047274535)) (lf 3244331) (lf 783720896249823248))))))
set_option maxRecDepth 524288 in
private def p19713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd606e86828d9b01fc24585d58baa1a72365c07101011b265cb83e3174903361c780cc8d8f03d46e446c384ee36f235dc2791b691ae607d8dc68d6b167c6d146ad87ba3612352c39f1bad170602385c08d33064c6e0467f84e236ea33ec26b1b4119ce1478b348c6311046ce451b87ca35f218ac0f10a35040e0788102850b09ac14241b984e206e20b3c0f502cd059607a816485b30a4c16c420181de355a08dc26f040103ce079811a837709c40dd41b784e206da16ac29305a904260788108820b03c4082410b81e2042a0e8c0f703a10a06135828084ff09ac13f427d84d609f2152c28f05490abe14a831485230a441574311852a0c4218cc29506310c4e14a831286e70e7c1b9430987460c22317c6310c5d185631886148bab18c42ea40dd8cfe0372330c67f0cc1177e33f85de8cb319fc32c46458cfe19ca2e9c67f0ba5188e33f86448c43188c31045f78c4617da2e4c6230b9118463118610800f19f4003467b8cfa19ea2e3c67d0b8d1a5e34c86968caf1a6432b46678d5a199a321c6ad0c851a7e35d86b88ce31aec338461b8d76186a2f5c6c30bd516fe36185be8cdf1b0c33746638d86198a329c6c30ca5186636186188d1f1a3c34f46798d1e19e233bc6a50ced192e352864a8b8b1a942e243b58d6a0ed22dac6b50b69196e35a865a8b071b242c146c58d9a160a360c6c50b051a0e36585828d031b1c2c145eb8d82160a1dac681076917a634183b481bb17ac06e45e78bd203722f1c5e701b916fe2f180dc800f16fc00345bb8b76001a2dac5b5000d088e1368222844b09b41124371873e0dc21a1c3a106850d1e1d08346868b0e841a2430787460c1a185c3a306150b4e14982d285af0a4c16b42d185260b4218bc295062d375613a8dd49b8b03ec6e24dbf84ea36fa6d5c4411b5504a603b81289af30f846bc4d838056360a6c4c26d1b11379e1f682a68adf09d42b741c384f2070a0bcc0fd02f105f607e817c82f703f40bd42df85360b7a102c2770409082613b8208841709dc105423b84ea08ea11ac275046908ce13a8232826303ec098412d81f604b2099c0fb026505fe07e817e86430a74190431b853a0c6a095c0fb0255080e13b8202840f09dc10341d981fe07620c0c0fd03010ade14c82b6856b0a6415a42b185320ac2159c29905650c7e14e831e9b970fd46e54db981fa36e26bbc2771aed3796016812e8bcb179406e466b8cfe19aa309c6ad0c25378e25e86390d413786209840b0a25377e03b80750025377613b84e1012e081a6edc0ed0482376605780c2819b02bc1d08dd7061e19bc33886c30d76175c33280c3019a0d0a2f0c6310bc1375e0598525061e0dc26eac52d0469374e20584329ba309dc04b82028d571ab43554dcf9382271c18789ca9b9b0fe40894dc38b0e16342b24915922a224c445823f10d124566e18921048224526e5c1a3022508de13a82369b9310fc02183b502ca1a0c301c6230c05371e2078dc497772eec194832317792eee5e2832f177537160148130881f104c2078598839f03dc0e74dc3848a092c4d449b1913a26c412089c29b83065c59c4dbf8a5a08da18ec29d063936f604b82089acf0a6420482b4850f03ec205812c84c709cc13182868c0b359c3024dbb80de06ea11cc275047136e6227805902fd071e13c81c69b6f2d045a5818d16b536d60e18485890a120c1e94db381ea010c0b34d199a3234141618cf09a330b2415e8d18851716cc1454db18b1a161428c4daf81320d4a2e0c293088217046d54dad803a2cd26d5c0f5008e059a59ac3df054918e633e8638965f037c05441c9965e2cd41968b24825316442c78129039136a62d6856a9b4f16cc1444da588f209c403781b88d271ae435d86929b4711e422b848a9b431684140465f87ba197a6cfc6850bd9367602381648c171ad430541ff84de07fa6cdc3ef0225366636186048bb31aec2ec4d97813202a26cac48d1b27359c3294d918a52149c1e9411381f2044a097c0fb025d363e139828a9b1b035403f4d8b88f212326c4c5250166088a6c0c3b51b02117228dc3db0211145e28d85870a2d361e34485f09b0b14f422e4d83877a0edc15a4d818d0e1ad43404d7981e2006c6bc4d7f887a11626bec0f1030a042a6bdc43f031e1162344c6a50d1135e60ca810a9aef13ac04f82069ae7012c6b946478c8e1ad43194d758c8e1ad42f64107803a03d40c383e7020d35ce0248d71814203a26b7c4eb013e0d4a2e1c6470d6a170a6b6c5070a1616626b5c04d00d5117e216845b8a12143c2cc43ab88be0eac22d4d5f887a11722b7c5310469071613c81c48adb15b42c2856e8bfb357c2fe4d698b0612343608d678d861a4231ec6b50c8d16de2db863c8d0b1ad42fe465f8a7e117230bc09901d1085630b82148b7b16f432f45b98b721a12307c5bd0c1d18fe2dc863e9acb192c352865c8b830b542e086009ac711746b0c6471abf1ad4343464f8b3e12320e0c279038117062e0864e8bf31ad42fc42a7852e0a9a306c60d0bff1a942ff45d18d3217426aec09d0025356e04d80129ab30254009428984e60a226abc06f01010a0e13582829aab2d040ca8c129aa72ce45d1818f171535460ca8b5c995f3544191832f195d3546658832919792ca615d82c9058a2ca26a7c0f1020d35360cb818d1681352e0c681931715) (ReplayFast.packedGroup 6 0xf9c00f810a94ef0f9c00f8a76951700140e84a779cc6042a52fc43f08b9184631786b28bd3074430885e894b3169427f86b30c5e0a12518c5a50509245e1278916944b114c0d34a1d87720f2426843b18762073a248c49103c228ca351c1991d35124624883e707ca078c55b451b9cc6353a25ec3e9085912465358179003e124435185f7021204dc5314491803e078c7528179092228945188a1d065a12f2248c1dd1d820f240f18ea514ee2a2c2488a93150e146c52c84f9014e297a28dc51b151e13e40538aa48a37007c731851a952709d413c8ebc89233a940f18a8b003e05e424884bd826e12f2545ca8b159e0c940538ad895170ccc19680a7159129de0f18ea515162a1c1968a769517007c4fe84bd9cc60422248cec10922072c5458a93097927f60bc8137027227f2754c179022a054a549cea503962a2c1968a929cc73aa42fa4a4b832a353a50ac43f0d59165e022836d05ad0ba62fb8104850f361c22c4179942a0bcc0bc82871d8a292c09a81471d6105e614381791d9e3b141ed8d4f0bda17d42f8863d0b8e1a241748179142a3b3c762828707b6286417082ef14e629f46af843d1cc50ba654182f1142905e650a829f1d8a292c0bc82e90b2d05e6525818302f23b140c38a549d633a344fd4a1594d60a1c5258eb5057629ba2cbca4b030605e47628a1503123ac2174c2ff05d2165c7584ecf9d8a006c00f8a1905e629aa001c21900050a1e1438a809d8b0a1c5198a8114963b1475a8a6f058627ea758ca4b030605e45358a8314aa0bfc0c38a18850f09dc5258279050e053c4fd8de714963ad47588a6a953f053c0544a8b953e078c5454ecd8a1a10b2765c4ef09793b260d781a5088e0602758c2bd14dd05e613a827704f205ec75881789d8f066c7504ec582963a32761c5b9084d3b0613a827703b1266610689989d7f127c18e4ebd809a060275dc04300c9165e2c882750b2e09dc13c81831d760f042288133001205e275dc27504f2060c0c4817b14a93ae6227805903010c5600b83149d6f0e8c03980dc9d6b09dc13c8eb3882a00d40994eb1878200240994eaf87c2042c6c38d5e9cc7011473180669c6f38dc06145f3808a17ca756c3491d5700ac15b4ea98c720a922f9c5f50b8e019a25cc5f30d1e12e2753c49f09a13a9613a827709520762001c0010006059c30681d09d3709d413c8e9a9d470fe41534ea184ea09e470d4e9f8086019a74ec5c50be13a6e02681789d33029c0a94e9786920c7274ac409056d0abe24c8089055d3a4e34785f29d23125425e4e8f893e0c7a746c27704f200a40954e8b88f2122a744c26d0a4617aa743c5a71bfb03bc6fe44a781fa03ec0e144a3894e128a742c5230a9105ae0e281c702d604841e94e8381320ea42c383549d0313541af84fc861301cc1844e7f817214cc1c24e7d8b5e14526f4cde9050939ee0578523044539e61ce85ab08da097c2b5411b89b2024c08d4e7798c60af462c4e7582862e82738ce711cdd39ce2d88d8e9bef09246fb4e71974605146454e6f95fa30e40a38b928bbb1a5c2ee4e6d809a03f40094d4996b206545d04cd7969206545c94cc7998e331427c8d48998f13d427d8cc6999b335c66682bb19c939ae5ce8c81032a2d52734c09f06ad35465d28d51191d399e26a84fe9ccb2c3415e8c649cc70e4416b4e61830e28ca72fcb951696061c6024e478126391a6f9c23f02c237ca72ec2251cb7186c3134e3f888e05f221bc5251c7d10d621a83b7086d363607585d30bbe363272cc02101e5395e0e080e504153956226817e9ca714842a44e419c82030a728c09f06a9393e04c83549c9b01c403789689c97377c0e34e49853a0a6c1c14e3f82c2369471f82249c8f13640ff42dd85ba02dc1c34e0f8b3e03ac22b86cd80c61b3232ace0f0ca9391601c80809b4336840404d7d810235f40614e439bea0312720c5df0c3d38fe30d86069bef02bc2918df7018938f613686190b7e088c04581cb040d180620a8035056d001e0b38021000e180271dc025002538e614180c51c6f177c3164e1d815e092470e4e35884600ec6c24e338b0e16342b54e318b921a32717c5ab0a5a15aa716c161180938ae27185988613120418444a389461662714c4810371389e00e80669c4b14c411c4e238a560e642b54e21849e16841414e1f80de01fa70ec5230449386e223817a9c330fdc1534e178b42385614185491c271a7c3134e1182c20892707c667068938361b28d969c17018c7054df98b4e37e2705c06f02c201fc6d28d990b95356e6ad82089c1301cc1854e078a660e22702c2ab09b2024c1a24e03812e081a6ebc4771bad3806038830b058612326ffc06f1bfb0a0c6f4807e9bf711e46fccded1b82122a6fbc5491beb178435f4df3816614941124d8d9b1a03126f8c477061137be01d808086e714841b94dbd87c206546bc85759b0e1172247c5230d6a11e40b086911b3218646de81b88913123c2ba84889bdb03b46f5c5a7050537a62e9862c9baf01c41844dc98d2e12326e3c47705560c2a6e0c62f0d3936f606a82249b77009401f4db58162148418783709b4717540404da18ca6172a6cec4810375361604085d5091935f62e885dc8b7b16f431b4d578a420dc2349c6930a91180e07280a8851709cc14540278c0617a2012c025004e03a2217c3e9085d)) (q (ReplayFast.packedGroup 6 0xc941998d369a5b35041968d2c8aeb06542ba44a989520c7a732c3e1021130be6168c2f057a2bf26e4ce6518b5318e7df8dc918c60ae462c4dc9857e0b146274c13982637227e3cb0b058e31627e2cba1182206246454d4b980e06245cb4c139a96304c0c28ba29f8730140c78c4a9a9b062c6a68c129b93301462581891729305e2d38dc91bd92ede0578a9296d72dac60b8187176d14062d2850105093f0620f848c9f7f31fc62f82bb18a93ef62d382849f772d6427b8b5c9f73169c2454fb7986a31fc27b8c8296e70af45b94fb58bbe02fa7b3c4cb0a253b7e6e08dea9dbb3e3c76f409f9f1e027c7aa8f7d1db9394e0c38e528a93148c057854893731484058839106e115267b38548911726e4121824f111526e6453824113713ece3f588328447034c1114611821a099c0d745018c2214027d8c0fd01f206923f5c7eb0fda092441047eb8486093c3f54d479a820e946a3423984b608e26d4c2651b513ebe23483d29f5b11b42b54fab85ee15aa7d4c15d02aa00f40994da988da36a27d3c26105113e660e98f99046d0a4601182909d4b096c0e98ea4890f0f1c1e684869f4b1694140499d89aa135c4ce4f099e12004a206c40d0561269e4e888910492269a7d1c0fd01f206a27cec10d02b927264e4835f1f3926d605880af13693e866868d450576347a7cfc41f1666347415e8d0a868b012c02480e8805f00bc15a40d989aa0aac06c83449f3b0d6c4e149c993920d844df4f9b83a63b3c7ccc0df040d3e5e27b8d3a82af10640ab4e7f872e39fa72bc0fd01f603fc72b4f81880a10c233ec0ed049e19f43088f809f2b3c341ab4f6987263da214ac0f705293e4e221846e9f23074c11b4f8f81f603fc1024f8d8d6e151a360c3a11b6a148433886c09f1739e412480af1c813e26202842c9f0f107c2804f8583ae08da7c1c867049e24f27c0c59d096613fa795c4c51cf9360679d8f271c19075608e81d4896b107c795434f896a36020eac1d5040902761a9834f013a0ad27bfc29d05320d3a7bec1d5040d3dee32c8dc69ef316242c9809906ce144424f83529e57083c7954f77872e0e027bac1d51c0524b6496835f06b624c2496c92d06c224da5e0cbc1057a2efa799c0710ca9141620f8f328a0314142b985009ecb3d944af4f738486148c7b8c4b30a8d3dbe028817c9edb01cc32ac0930ca93dae29080b11ed3151c7b3cdf501853d964ae84b312a9195615584d90ca93d8e2e9861e9aef074c6bb4f61813e082a7afc0930685055e01c81568cab19541854f5d872e39ea7adc11d02a93d6606f820a9a330c741c040d981b20c2a591cd1916452ee616482c317710a4620182909eaf02e418f4f55813e08227a9c3630a313d4600f81089e9f03b47a6c24f0cf93aee33886269d3b12c41da4e5380363aec6bace9d1a9d032e0588e431ca503266ba82d6818f031c06580c89e970ad403b81c09e9327a44e0820f132d3d1e108898c9e8b236c10788c69e87043c0ae4f41809601aa79fc2f707513cf61cd8564825f00d40974b298c22140a591cb3116522c8a08dc6290c26046a79dc3651c9d3cde79b88b09e7308ac0bf4f37855622d279ac2ab06893cce21288b69e6313dc6a04f2f873602ea796c11d0d853cae26b85029e5300ac6b34ef59dea22da793c02b05693bd620f88b8852b0a5477a4acf89322b3a0b5c48502d51b1e0c786c69de7010c7794e8d9a92322a6fdc5a71bf5123e123848e9bff03bc6ff46b99d1a1ae2787c4051e1d292e00d8a4a9e4b00741524d5f87be357a75bc2711d6d3c8e0778e1e9b6b0e3c6da4165831e059278fc14f1e3d3c2604d8f089d07092c6f64e7b86ca3a0a73cc2491cf538862968e789b5b03b4710428f851e36b2318c0f50c61098e2d682629e433c84791878104821c5a791c243049e1be2790c76f0f32092437e4165808610fc0b24e5189d6394278fc3eb0a1a374a78ec405080e1662081c0f10b6a17b40814f1b89ae07fa78cc15307de056a78bc1691da53c560a88d9a9a43348469c836d1a553c4e1e283bd08593c4601982b29e1f110c1f483d29e1b103415a4f0b805e03a2784c123041139d60a48e74953305e409d813715313c1e07d8299082a3642782c6770cb9380623b80710c5a18ac2e986590d2e38040404f0380e211dc1854f018b660ea277fc04d02fd3bf62c4858f0ac93bee2d485109df312540e742af86720aba77bc04d033a01aa2cbc14b007d0c5e1b683170b2d3a4e7498108862b051c18a4ef5811212642f44ef3831602f40334d7d81d635f2778c44702fd3bbe1f982a69ddb111c237468189fa1aac3404eeb8cce178a774c495097d3b9e3238672942b063c50a4ee587920c82771c059089e0b7a770c00900d5146e00f851a9dbf081c10481d51dbb04941e94edb80e638a276cc5a708ee03bc1428dc99b9218aa76bce130a8d3b5601582b29da714cc05c82389c2b16842908e149da303ec07c81549d9f09746df431787660c5a762c5f71af13b0629583809d6b06a40d7825b03010196022806485ab011421e82d49b6710fc0c78db29d6316342c384cf0acd39a62758e689ac7011421e8d6305a93a960b680b504652b3e04481d1159e042a731c5f50c7238e600f83e705492b662d282810c2213fa567c60b0bd92b267108ab78b7e1892552c57502112a4e0768e38951f) (ReplayFast.packedGroup 6 0xa5c14c8ccf19b20af458d508388ee1e7a840c0710f3d41fe767852d20fb078c2b4507b8ec239a43da4f8d8a4236d42ce84b30cde3e3283ccf0d038d0dee2cc837b20e915462ad85510b3141de2668516a0eb05fc18f506b84ce06aa221c443088a16627f0c46b08ca0f4a798c16920d5269e24283d3088e0712444c9a71e62222412789b69e6309047f044c98b26162428c44c3898613241e94bc7978e13dc5e44d3d9e6234f25bbc5b120c12dd65bb8b75065a2dea778c41109be0ada5d9c4471de12ebe5d784f517652a2e10c8a8b02cd3bc6778817b00a2071a1a9c09909be0d9c1a9419f888e067c77f4d4d847a35346db46998d322e8c0c88b5a9ec313ac7b0507387860eec2165071874a39f2837c4e10d8517f61208dec831b063422e85fd1b55031605782490189032e1c880caa0db0cd4792443387860eec21944a389460762835c25b03493c5e1fa815c819f300c60d82191855020e12d8f1680fb01f406780829f8f168c314862b0d561a5c7e38502a0d3037c11b50678b4202c41c88a92a0cb01c47434da181de01c46d08f029cbb09046f680af1cb9418e2d882889f0b14bc7c2442f9ff210ba7e9c13702722bf25ebcfd317ad418627085189c1703ac705502f811240ba82fc3db0209417623b8654a0b710a421583d2968b163411b4b3d967a06145a25043a08607b24c7c4b3131d2dde192833316ed346e68d8cf0a0b30f041dc842c825f394409785e8850f0f841438a4a9edb12047b650579f5e159a81fc4cb207d4156106811717ad3a4e0cd811281eb03d402185b4897f0f9474984be9a37346c1968d10a0a70e3435245738ae615c4187834306e241463388664a09f102415840b7816e004a823d0470a89390e7218546a09b17a40a784349c27151c7098fa4a097083c33e5049817214cc11b50478d7e18bc141504588123aaa821c3bf07a21342820c3eb09a140fe2d485149c0f02e4703503587360e02756c647008d289e19a8ad085b3289c81a8a2113ea0f0c756404787460e7c023844105b140f60d88eb2a07727dc0538a409d5b3ab4514503185a240c478250398bee0c5281bc1930cbd40ce1d1839f206540d65138a211d2e28a2782c39f20690c461cf83a109260c42339c39f0742124c19586731e0a0c42339c39f0a7a0cac1ca45bd873e0e8419684930b7a19ca81ac53d072916f62de831085a30e8c1cf843d05a140ce02282d2a06318f433a502f8932073a816c377063e0c6c2718e4e9cab0ca453b4bc1887a0b5a5dcc36718fd009e07a80268b2f00a42cb4af584ee13842cc4415806a1052577caef17722f0220ac41505692bc66cf810a95df2bd457782bb15e139062738354960708b472a407580ea070a252c2b9160512860578e411c3905fe25284a10b3101d603a817e893b102c098449b893a126c2cc502b81de093414146cd81d61b326f7c0ef1bdd36760398d9c8bab137426d83d28403169c10085d51b153ebe2318faea05311dc2454de981de37a2813c23d1b4d40962708ddd03c639f2811c0ef00e2169c23b8d848b8701942e182d49bd337a4040502189c23cb280fc4fd1f8f15fc2464c7f89be0d52583cd55160e31fc1648c549aab3f1c16582c51601354e6a98d55028a04fc5c0501d9e3a10b2802d0050869406e2058152a0330af462e501786be036280ac601081a071a809c5af06d20ea2808cb9905862bb2807c0ef1b81403607782829a6b03bc2d38e010505181623c81bb0c0a3f02693cd271a8a0db469a4fc18b463f0249bc9370caa243a805c30f0556344a06cc4770b46107c24686950d36199c06c500981de140206cc65901b1401e7bd869aa00b054c801c40b085940061e1842c9fff0d6c3e04ffd89aa0d7c79a4ffb878600ba7fcc3b7078211ba6a9cc391aa62e4a7fbc4771e653fd6015803e9fe7315c1648b089fe323ac20f88e896532ca414242238c5218943098619044607fa7f7c2670ad90c2676d83090cb21822716c23f1c593fb620484309fd71014766484f8486213a7f4c2611b4d3f9e42888df049223327f0c24311493f2e21184889efb2d640c38c1082db05b47f04f7589ca3df20eac4e503a938262408e0894970f845254f5589ca3dd22f4c4eb1ea904be20a812e81ef03dc2f44fc98b1e16242028fc90ace133c7e54d5597c204dc5d04d5382762f5a5b5cfb709f213ec6464b43831e2daa59dcd53171a35540c38b5a966f1f2c3ea830f0f7d063e0c78197031a064c59b418f831e2cec0c48b42831f06540c74fe5872a3f8e33b86349fc302d411c4fdf9fbe3122089c3f502253f7e5ca813b17b1231610788c48c630d841af89e2804f110401386309fbb2304120884c9cef39dc46d414195fa30e40a08bd69fb722bc45c820f11552e366a981891aa9063e0c78197171937066e08dea95d730e461682c915f92ba657482bb15d53f66212842313d137066e08fb89faf0cd453b4fd5842608444824fd382862bda7e8c3e5191d1b2636483e507ce31727e7cc0d03123202737ce6f1ceb39d4585814515d912fe24984be9f9b2c34576818915f53f2e26584329f9310147dfc3e9086139de467824110a935066a08b0b16060aec5804d419cee0b0c1648c4e976f09045db4d379e8a23d2696cb0718aa0af462f4c09887a3022687cd59015133fe6968d071a1e0c9c67f4d2d9a5a))) (q (q (ReplayFast.packedGroup 6 0x1bbc1d1833f0392037c18c826d08ee1a0c32c80710f2a371c3e840df84da0cfc14c829b053a148c2ce85e107160e441c987b70b361b8c3df8e490702037c2c6879f2102420c1ab83a30d063dec3da45e18bc203b41b145e18f2e1c543cf859b067e178423b87150f7d17862ce852304da1782362c3a50605178636285e106751c56291833f0b3a092425985470d7a177c6ed8362839334a4136833f0e2a0e7c29287610392166c3df85a30ec711dc20f8d6883930e742d583a90e2a1d8c1ce838f1e2607241b1824103d2029c66747638ec20cfc1ce8f130f2a1c1c389870b083e0aac37f47618e061c5419f81db052e0a6414d829d0f3e0e3c1ce87ab1e26107c7cf80a71a411cce18787a28b370cfc14c829d0b351c5619f87d50f6e0e7478987a7083e1bfc15587950f8d19c623686108bcb0c3c7af459b89aa135c83d42a185320a7426a84d70541100e1358362867f1f041e783bd1e26100c26887e5067e1f6438a8393072e07260ed8297053a342c05381c919b20b2415e86fe880734a43ec833f8f5a1f040ed8299053a1e543e682ab061e34441d28d13071e1c5218cc299053a135418c433d89ae1d8a19dc2491bb10c6626b876c85431f1c734876683b70c641ac81db1f960a843da870b03b60d6414d829d07520d8c809859b0b0a16ac07687cd07021f443e3824f072612cc7b5433988ee3702150c35f1ffd076e17b81da8047126401141db83b60cfc338840307160e741cb87c30f6e148405885e506c60cf437187bf0f3e09ac07685a70675076e20182a1073a076c19c433f867e100a338c35b080518361998c528bf716846f445e5849e0d8a2dac2ab1c1111062d3848c8543100c150839d03960ce61ad835f07161f043e183971bba0cfc19c87610162148413780930dc61efc3cf80eb0b3e0cee03884770675100e18c870b0f960e743e886e70f46167c0758e011b5a0d8a150c31905421c2c150833f86b61c1a19cc35b0f6d0a8618c82a106721ed419f840306c50cfe14b829d067e332c648832703c6334a201c24f073a1f4219cc33906c6092c127824106b61ddc3998e210f850ce61508339067e0e2c1cb87b706720cfc1b183b50bae194c3cf86e30f7e0ae4781433f853a0c941998c9303c6338a19cc29705320a74665833919910cf614c829d067a0cfc66a43fd9c6e403219dc39f01ba1794341867106750c661ac8318878b1dec70387c6876b03b405880c286db14842d0854685430a840f4835903ba0c643da836d05320a741af82b9174e327c5b08ca107ce124c6f18f2486db0a5c14c829d19320ce464b431985320a7420042ad9cb639e2151c06315250a860f482a106660c9414e81dd19490a860f481dd052e0a7464c832719390a367e78b9c840b003400082f71cd507461f38f50833f1384102400d9f4e41a40a8800c8047022410c81d10c1a36aa006c3bd078a10c2000c00d00023e9c0a89068800330d414b829918c642140008fa705320a745ce8c7318be0f9c00f800d026a053c6a78bdd0bda17d401184030bf218e407981f11842078c17b8c8316aa0cb4792400d9f4e003401f40f187420e7c18c4001852e0a6c14e8c7d054233e467d8bbd06da421c14e829719f60a64678800d1f4e00fc09a832b1a1232bc0f18c9b00020f6c682814f17e60a8c0f885fb0c1e40ba000c29d052e33ec0068fa7007e0cac68481e319360224657829b19f20db409a80f100020a7414b8cfb053633e41b6829919e2126408285ed0c7a196c18c82ab05a503c60068fa7053a0a5c67d829919e200fc09a8d4f0bda17e432d82a317e6053c3c383fd03c6326c24c808901e20ab418c40f18c1603c414e829719f60a6c67c828d093202241da81d10b6a10f42208217008a067a151c023080603cc0f881e319350a860068fa7007e04d463e829705320a745b78bbb06520cd415082a31a2234bc65e8d4f057617b469585f9029e2ff4011840301e607c40f18ca296df00347d3803f026a0a745b7851b17892dbe0068fa7007e04d414d8b6f0a362f0a5b7cb6f18f9146e1f3851a96df0db4843419f98322dbc0cf8d06a10f0a6c14e87b7070216141d45085852e3152834c2970532318a65ec29d197940d60e98205040616348344fcb8b5e0ea27d3c297053234b27bfc3e71a9d390e2c685850a292e3608681528edb1db473487d086e3114c5c6433b86760dc23cac0990f2937de1cb90128f37168c3cd4d8580e211dc71a479b80e211dc2108d8486c70a2c1b1479785320a741d083a30f460d94200479585320a741b283508f1f09546d34787852e0a7469c8d2b0652341237fc29705320a7468e8cf5065234522d8c5b11f4d0a262c282888dbf3f2c01d8da2896301c423b8e0e880302641a840c583a607b2013c249015e148c136859f08ee01c41d18393018a37dc72185d708aa186432985eb096238746f88f030802009a1b1c6df06c600e43c3879508ee01c414b8299053a1bfc3cd859f1a821064789848d06a61a6c7bd878e8dff0a642d5839d075239ec80983590f1e03643cb43638dbe1e543c3847700e21bfc04085cb0ba6194c34d8dc71f821e3c3cb84df06c63dfa742c2491d091bfe07586fe9a530a6c14e852b206933ce14b829919e5342e14b829d1a0734a4681832d1a7533ce68f82bd1a19336614b82991a162c941618cf2999f) (ReplayFast.packedGroup 6 0x163c2c483d1001602741d4838706b20c7c1b680270dc21bac36c905d0dc9009e14484a70b1203f407d81c1013a002c2c780e11e1a0ea41ac838700da164c72b80ff047611c401383a1067203ac2f0875d0f3a1dc43d2826f09b2024c057838f0a4a15cc59a45e187a20c7c32a87650ebe0e3c8054341a0a21a9219cc7010caa1bda013c289094e03ec07e81c100da164c72b83bf0b1202742c780e1054e002c07283a907a20e1c18f836d06b203fc11d84710f421ecc38487c5071e009c19c830308da1cd40318b56804f1c24075828901f603f43e486cf01fe070407084a70b1e08ec3bc87a100da03e4007805d00d60be40c181a7004e08f43e78e871b521e3204ec289094e03ec07e81c100da164c72b8471074a027219cc6f506721bdc37c870d0e0a178438b433986721df43ac87750efe1e0413784d90b3e1b0219cc0f9077e0f3407e86fb08a611bc0d2823d06721da43e987e10bc21eea19cc0eb06720d047f48798868302bc13680eb0746148c2cf8e850d7a1adc32c80dd0bd60d0478146fb81f203f459d8fa30e721d0439487310bc313642f046f581f203f43e787790e12092407586f516763e8c39a46f58f920efc1e6845308de0ce47f4878c86db164c7ca409d85ee0f4407c83c701fa0bd41cb8b3b1f460c7c04e87290e621cbc39a835b0ca90a2637a86fb06da1c9c144874701f203f43a78e830c561a5c3a4847706e23ee237dc36d001e01aa373c0f901fa397a065c0f901fa069c0d2845300ba032a2a2c4531f450db62a2836d01fe03e413381ec8bcb03fc07e825f1ba9152629585688a8b1d5414487470dea093c07685491e9a18b42ef85450bca1d1419e874d07220ed22f2c2890e8e093c07680af017e01747d845458eaa1bd42a4825b0e8a0a243a380ed1e9a18b42ef85451bb5152637a875506da0a243a3874f0b4e03fc07c81ed04b61d141448747049e03b407f80fb1ba21d2c3a18393041e15243a884531f46166e17b901286db0a243a384030eaa0db412786f486db1bd42018755095a0a243a385e50e9a166c1b645e585121d1c3a784030eaa12b42d3833d0e8a148c2a285470b371afc3178dac8a8b0e4c3a5453981fe03ec6e8436d87220db2201c26701f203f423681a6851303fc07d82891ba21d0a144ce731fd214e43a8874f0b46100c144874504c61d54291872708ae151435b8619077e0f342378c3b05121d1407d86f51cf207c45f1453985121d14131875504921bd2201c40304c61d52201ce730ea212cc3a5428981fe03f412a828904690cf605c833c879f03fc07e825d1ba90f2e205814f1b890f1626e8416877b168476b827e86c70ccc1938cfc867f0cc419783231a010cf607f80fd0a6608ea18cc0ed01d61b72182c305162e0b0c6684305857a0aec58e42a1833a2c0a102c14f0861076e1b49024801b13642f2400183b608140c1800106d2003214ec4e10531081614e800d03b60ef41e5846f06d208147e5429d801a0a6e1ce901281b311e406c42998b523d9a14bc06302c22d0206fcfd317ad036608a81ba802309ac0588ac8801b1e5400880d9001a34a419f829d073a1e7c38187a70f563c4c1c7841f1a610366008800d1a521e7c39987a680230034694833f03b600441ce8b371e26037c06c87b481bf0cfc20f80df052e0a6437f82ab078a1b9c3858363071e408c01c8f9e8023003406f833f00220a6c15587b5078a1dec710839d0e6e1b9c78987cb0e1601ac20f838f00c62df214dc29d0532076c68883a51a260034694833f1e26345420f87bf0faa0e3c389400d81be0cfc14c829b053a100c2cd800d0f06381c3ee87950fa20c3c3f18f13083e0aac68a400d8806037c1508393060a0034150840307261c3a150c00d08060cfc25983cf077a134438c87950ec5003619f81db079e0ef4268840309660e3400687151a75003619f81db079e0ef4268840309660e3400682f51a8d00360068403071a14e41c9833f096616742cd83a3079e0ef426880df03b63c4c18282a10faa11dc20f8ae30d010c1614d829d1c0e1bea006c00d03b60f3c1de84d108060cfc25987610632166c38c83050b3a0e8c3ca87630a42151c38386b70bd6135419e47638b36037c15583c585360a741e2470783b60f3c1de84d108060cfc25987610632166c38c83050b3a0e8c2a386b70e0e17aa3b0cad7074a2b7a383c7950e0d1c660ed829705320a7468d83a51a3d00361e783bd09a2100c19f84b3001a1c56201833f09660e941e783bd09a20a5c14c8f131f411c1e06f833f09a613543bd86ef83a6380a006c1db000200340c98bc88dc70c3c1a1c34301a6355a2cdc403079e0ef426880df067e076c14d829d0f563c4c3d88773083e12cc7038d3f0f4e0e9469344038f3e0cfc3e1859d053a0a6c06f87771c0e1edc2908403053a0a6c06f87771c0e1edc1cf859b067e1d8c3df431983b60a6c69283a51a4507262c6856881bf0c64371836304860cfc06f870709660f3c1de81c909a2085c0ed87950e161bbc13481830002029c0ed818300020a5c14c829d0e060aac68b8cf7165a0e941948cf28ddf076c14b829919ce337466980a7057a2c7a371c27b06c517862f2905120a50c6606f81c90e31037e19f81c901be178418c85a30fc5178614d829d0a3a14947bb87dc8633072406f87b10392037c3f181c901be)) (q (ReplayFast.packedGroup 6 0x816205820486830d0400640018002269a261c00109851c1e0008fe08e0b00047d747038002392a37fc00120b51bee0009056816f000405b45d58002175237bc0011ab51bd60008d0e8de3000476e409f8002027a373c0011e111b960008f0e82d700040b546d3800239b2242c00109091b3e0008e3a8d77000435d46bd8002364235bc0011ab11ab60008d5c8027000400943d380020f4a352c41f1d010eae29e83aa8bc30ecc35645c181fe03ec6e8875a89ff002c13086dc89b7137c1b381e90a2912d60bc8a45027e28da071c0e30b3102762d0809c86c70cc41b1444188f2110221bc24f20cd0f460388dee870f0fac7f54373803e3dfa1b7c9fd14650bae1f1906c854303bc7de427d809a0a82111c0010362009c6ef421f87223daa0fcc5a5096907de2d08f72833f136c79540df81be2e045c9813d15d902ce0598436822f310c1948c3e81972d040c28b388017002c08b800f01961a94379400b81fe03f40058dd5022e178417586fc822f032c08b80ff01fa002c6ea800f0bc21b541c386a4822f369c013827d022e03ac037800b01fe03f46ea827101f607dc7b081f904461dfc3e480af0742087c2df8625033d088e07f802701d601bc00580fd1baa09c423c8deb0c4a299c10f85bf015e1adc3be421f81fe03ec10f41f981fe03ec0fb802704fa045c075806f04e20e7c05881f91bd618b406e821f8116080a0fcc0ff01f607e40cfd00d0b4a067c3ef41f981fe03f40058dd50efe009c31286191be6032c39d41f7804e09f408b80eb00de03fc07e800b1baa09c407d837309fe0e7c05881f90efe1da43ef85250b4a083c26b900d0c5a088c06e81f717b107e6058839f06d6009c075806f01fe03f40058dd504e20f4423c85a71bd618b431280dd1b3219fc2e081f90eb208040fb85eb192a0dbc18f8c9283f3009c23c8deb0c4a366433f8da50c32169c1cf806f04e237cc6c481f9043e1ca227fc37304fa045c00584ff14ce0e7401380eb022e37ac3128d991b4a169c23c800b0b5603fc07e8dd504e21af43eb877d0eca135c0b085eb0e7214747d646bd822e009c23c800b0d6f0db42298df889ff002c2d587690fbe1f4c2d2820f09ae14ac1cc900d0ad218a425686ab09fe0d641d4437386e6114c013827d022e37ec35e81170d6d1af600780cb00d51ade005846d0dce1cea2e0c39d00150dce0058373077b0e742b643738996002a1b6c5ab1c4509f606580ff01fa002c6ea876f001e01ac13e872c822f17841b68241048a045a1b6c0ff01fa002c6ea85e10ede0bae065836c84ff1dbc05786fc84fb0914373400b84fa0be400580f901fa304a13ec27d0dce002a13ec27d0016178412682510df909f6376800b004e17843cc80fd04fa38b43c0427d8bc21e64077802700de002c0c1827101fe003c07d80fd067a08cc35e87db01561dac0358717073e092c0318b3f16be07c40fb8ab704f9087e31586970c5a174c01380f901fa3ee435b8f22840318946cc862d04e201bc077867f03fa037209cc5a1201a36b4368400b80163b4420c80fb01f2054c01c80cb0272009c36a82010e7506d607f80fb033d04e62f081178e5a032e07c80fd022d002e2f080ff01f203f406581390e421dbc00581b504fe086410f8b8a84ff03fc07c80fd1722087e09b80ce836b03fc07d80fd179e08645ea400b8bc2002c3904139836a032c2f08f21001703e400580fb17b22e5409c803f15fd06d6065802704e203fc07d80fd0e4a1c7c13f85a10da62f645338c05183a01bc077809d036a087c316862501ba3a2404581fb09a6082c38e427f8e4a090c38f40cb81f203f40658741022f3ec417c81a681971af42f0802701f6032c13f82eb022e415437e42fb803a3a7a08bc0270bc203f4065827f0d7a0bac08b833d01f2093c396879107220bec0d280fb06e60c045ef4373842e03e407d80fd17122f4c5ff82ed17f636ac34285ed05fa2a3c5fb42fb8bc2093c39680fd01f22892001c49900062b3a175c75b049e1bda13fc721049e1bc2065c5e1004e0bac13f811701961c6a175c0ff01fa08d428e86bd067a03e43ad87290eca1bdc076839105d509fe07d80f9170603fc07e8bd1046a147419e82170bc20ef413f80cb867a1c8439186f10b4203b406542eba0ce1adc70b427f8bc2085c19e80ff01fa08cc07d8bd10156009c17586fd0e1a1684106827f0c5a18943228d991b3a0bec2e0837285f70e3438242eb81f603e45c180fd17a2085c3678bf10dca2fbc17582fb17da2fac6d58d9f151d1b9607d80f917060e4c53b82f117d51b3e07d80f90bc2085c19e80ff01fa08d428e8bd1170628941dec72d0e361ce4379820d072203b483383bd1c2a006c1f28af11b651af607f80fb01fa08d4119858d1eb11ade229805d03590f1e1df83c70861178683185e08d4b01ac373454580ba15122f0c0ff01f2098c821457381322ee20abc6970ba203e407d84770d96055c246422188de2cea0fcc22103ee07e459a44a78b4240aa1c3c6dd0db60904368438597d2331409d8bb086db0db437982410e550db611f824b0df10ce636a872f0e761cb437987410513169c0778e011b5903961c786a4813b090c80640278512129c07e80fb038203842c7858907a2003c1e6802705be0e5c1c283a906ca0c72013c289094e03ec07e81c100da164c72b80e501c2) (q (ReplayFast.packedGroup 6 0x1d6e42c884f10a11d660eb82348eab2c3c1638c5c806f1ab41a480368ea315cc04c83671e5202a2353c6a70b311d3e484891b20aa23f23a6c24912211d2e434824f127d1d2612089168e8f3f54490820d121d103e0bc840e8e8b301c1648afa82772f9c5d5813b19651d0e09f814517091d0602d80b504d11cee00584c30acd1ce642b884d041e214239bcb43167a062c0c88b8e8e6b07fc1344247876e0f0c2684245889a05ea11fc245047e221412388948e6730ac5c9819318751cc650c8a83032a28ca397c8cb11be083c47c472d98922bfc1648c3e8e572d2461d819718551ca66a68fc31b6d1c9e6a58c5a847f08fc126888c8e4b2d340c58c06848b092c128824513551c8e53589fb0e430b24540471f95da2e6415e8b968e3b29540c28a328197397c065819103162e2a389c1831d421c4a38acc2b169206445c946998d322e545a5819518951c4e52a8e6114311c461f08fd08e1b0bd4809470989ca380a381c0551e711c061cb831a869b0d342cc46fd87d21ba22aec3eb0a9e407211dc23b0a5e19b22a9c3e9097a3fe42ae855320391be62c985890a291bce29785310dfd1bb62048e408dd714bc11d46e18b1a1b82374c44308dd08b6226822c8dc3114427246dd89ba04ca116c22d02f51b6e0bf831c8db32de427b8b7a856f00cc15b412b805a04aa36ac4d720951b460e987148d6b1ad457482c916e51ad65b68b7105862b9a353ce2b09ce0f4a349c829107e083c40f466d8a620f4a331cdb9060519566638d3c8c3f2d8c27a8b6489cb13a427283d28c3b2ecc0e1461b8446071a303c6070c3633bc27c8ce48c3713dc27d8ce68c2b185466882bf1991185615c82c519b518262ea85128a8b028c0744305860a15146644607995632a427a8ca68bd717942c682988bcf0fd477645e5899617062d485668b5b16342c285128b0700ac20a90788a8b336c1648b18814b029407445438a7a150c626452588ee305a290c275068a004a27fc8031002083c40544bf99ae30ea23fc01b1aea019600d806488f7065421e8286819310f4064444b80ae014c6b84229845208bc0d6437f86fe0b7e22582de831b10fc0c644378462060220ed0130869086e21f829483ff02d400940f788f23f02043c4d50b4a195421b8e05041e024c23f847b0cda198c30a862f0d4e07fc7d28e670a061254043821b083a03da25ac277012e03a2247c3690b5e138404b906f153e1462245c5ab07320ea21bbc34d06ea0ddc2cc80331e19121e2d5839d075110de1d1826f06be024c7758e0486730e4c19c40319e8a084c7a3402d806200b4074440389be0d9c28a43cd80aa03a21dfcc8d028e2c3a19ed00109a104161f08104867316747b843198baa145218bc3c3077610c2184c63d0cb60c5a13fc017028612fa132c18914bd098620584308007086400142599dca0b7a12bc3e51dd109562fb81d0844b398c0e8422184262662105c009007d08060388e2883fb2a6425a41d59eb604740ea810f090a1c0a0fdc46108ce17520b0c4cd098a0f4a0abc52b1e7904e626f851481f30b9c59d40b387221c4a007c1fd0166055c005826101f20efc00783cd01fa01ac11086f28167009c0fd806f0272055c0d88487001608f40fe827304ca09642d687010de61be405981610e1a0c246d2852b07320b3c30485991e020e0432c834b1b8e1c220fec1570e0207ec09c8157001608f469a86fc83f71b440abc027036204e4243847904aa055c37086db03f61b5411286ed0b3e0804057802700e60e8c005823d01fe03ec18c86dd050618b43128eb71b323a2404581bb09a607f410586d8844b100c36a41fb815e009c23c800b047a123c0b086ed06123b6c2d582cf0c0e366430d86250d2208942fe85710a3a149436e848b0dd209cc229839907021664780856506963afa0abc13904aa055c0fd828b004e1cb4705876e83f7009c037800b047a169c2278d350e5d055e005826700160984075802700de04e412a847904ae1dbc3cc878504fe167c0ab8e350e41055e1d1859f0a4603ac013806f08f209c40ab85c10c3a179c2c181fb1cf1095e0058139047a009c0378479201e151474342558272002c11e8339067a095412b85e50f3234d43d7425582720ce419e800b047a0954397874104b234d4396425582720ce419e802700de002c11e80631d0e0f3c12a8798867b002c11e802701f2003c07e86ed04be096403586d50dba0dc46fd4339867a04e4005833904b613fa19cc537004e04e423c806f1c1e10dc0058255067113fe2cf800b047a009c37486d50a420e4422b86930d6910de12d800a840309ec27f41398f521c743f086eb0e2203ac013800b047a10dc3e9833d0efe148c05781390f26098439d80631c223d8c70f41398dd61c44075802709020e8c005823d04e203fc07d85a1027218b43128eb70bd6022c269820104161da221bc6eb0e2203ac013806f001608f405885210722187c3c985a1086e385c227805d08a63e8c39d461f801608f4013826104aa1cec3bf80631c22363430f471d8dd61c4407587a90016009c201873b00c6387c2e58d991db6058412e877e8e370fa4237403380663c2a38cc0b90a66096c7c8444f80c637f202cc059089e05f238bc25d0e0a05bc75883d28e2b08ec07481bd1bc91c4e0588d571d763d3a387c5930b12144a385cda31f81) (ReplayFast.packedGroup 6 0x1ce03780731009118e63a832d19110616231855b08d1000e0c28002846f14bc11b455d801e1e0a0eac00f03a90e262d78388885f14c4217437f8e261cc20dfc449037d0d7e02b837e810f0d7c043455984ee1b42290c5590ab903fe07f8520867b0fac19e43cf879e1c5a37dc00b0df51d763ae8c2a8e7716a439d47cd896621aa353c1c70c3a03846df45498b560e642a441bf837e3dba2c3c5870d4d1bc643f889d041e223a272c09709ca1bc217fc2ff196d1f2e6618cbf09ea3302306cb9d0c1a2e923e4cfb30fd6209412087f28f8b00a401f4023981a31146348c21004631ca3b4c76910611eee5358a79057229ba30ac61519991836193860c8f6f319c80c8b0e8bcb17945a641c183823aca252cd2d0f6e0b1c25247b796020b0462747b5866a089203bd01500ee0aca3d8cff3190907060e08415076e3d2a1b7c27506de1d6a1a0c945129a25941a089628f4f1bb463f84bc8aab152c2aa901c869b12545a3417f82fe0d3235dcc5318ba0cac62b41c1882a1aec7fd81c086470c8c629479d844607123c9cb9f190a051c584478784460702341c4790d0507262c381c886eb26744d084d913e10d3618f8375069a1b6a3c0c3e50972042a254c6bd0ad10d8e4708d350ff10cfe1b1833f09520cd43c044a9867e1e4c68442339da612a411943639a060d8c68683251a651a9e2c685930b2a1a9a3c0c32b19f51da641182410fe11d860e986ef0b1a08d239cc7610e71088611087688ed707ac3b547618ec2084c10688828ef313e427d8b7e8ed707942b647478d7a159a38ac4e50d8508463ad8737012a084c108898e879b2424498820f1235014602883cc8e03028c37bc34500d50e2626f8f5286f70acc7788f5286970d2c1bd4347868e0e22375c5a1208d1b4e6268c4b0a7a311a364cb0918c20af462b45e596b20b2457245db9692300c0c58c2a896b083c4c8449d82fe0c82217c16f047108de375819d046d0f1e0ec81ec871332d458a82bd19610d1e3d3876b16210abe01a86f6812b222c3c34059855e031c02c8095055e3734737828b115e22e47068b2f0c0612d445a88ab06be083c61a42ff997213d465d42af812a2c1a116c7471fb5039e211893a812b10d402c8e0d165e180c07380a9096a0a6c3dd8d9b012a127411680df0d920d6c45a422d916624bc403886112662494075859f1b09016602c82f1160e01641f483c70bc9031e177901280b3016406382f31b9a10ba063cb0700b3031c80982ef0c062cbc25a80a9012a12740738e0d0f76366c063901301be0bdc34c8b3b1cd61ed43db8317038e07a418e8059045a0e2415740c7818e10d43e240c785160bfc11e8e0d165e180c0f280a9096a022c36984bf1cd607a46a884f90e0239bc746873911e2232447587fd09b20cc41938063018e2b942ed866705860d1a380c4bf1cd6354427c828b0c062cbc25a80a9012a383424e80df0e7223ac3fe8331064e018c5ab870116a51b4e054809505fe0794369828d1f9a10d41658fc4885f3a3473582cb0f390bfe6d38b2f0c0612d417f842f0f621c540898e6f0ef21e0439c84fb11ba1ff412587c780c62d2a3d8c7b1085f366c3e18487085d0bfe3e382ff0f8e1ec63d887c28f8f366c17c87c285ff0bfc5834209882a08223e2c2f1160d1c563d887148f87304c6b586988f830b2c59047bf8c5a03547da46c99e6e317a073c0e701510abe6a886c90ede0c7c3bf8333054a18cc31d865b0bee074415747bb88120ada3dbc6f907d63e023dac1dd0d3117a678e83d2841317a41588f11082208223d9cfcd0e4f0b1c39347b19b9a2c1a3d7c009017600b23d6cc5b187e065c5a647ab87da09823cecb0d15da0654572471b8e362bcc09b8af88e37050c09e8b868bcb10d41dc879d0e3513062f2858d207d12ee26083ad09751ea68148d931e05187e30f8b668f4f0b1c15c8b128f4b08d40b980128f431d6c44487a508421e1e3d089a90492274a237c3c908dd1cde39b8787138a09244d247a58eb62224210888a8e6f1e1c12782411365063e0c787368f4711e423b88728f43222c44946e18b261b823cfc5af20c1144e2ca858b0a251dee3bd879e8c13153429582df06050abe5cc8b9b055e2e4202cc18300b111a623486088ef710943bd89ce8f3f1dec46d479d8baa40fa3ccc2670bd51dfe00f877e87730f041dc84308f2f00ac78645118b1a16142884795988a065c5aa405980b22cea3c9c3291a5d08ce3ac8f5704651e4661f8c45057231023c6c8d711da093c4294787910e227c121888e88df0eec237478596d63edc61c84f518791e0e24281c68f032d645d0819118911dfe00e8b388efb02f461b477b8846107c46e4779973a2d540c88c44889f092c227401181da0042000c00f000109961f082648d4b168c352409f89d6027a0b5c00f02d51aee00786ba8ecb1d9453147598a5e1d623b1c76314c5179e0cd85e6881f045420743fd81d60ff2008c39f00210a8e12582a28eef0e3c7c6477584ba41fa143c195050d128612484a08ee73e3c00947718e9624823b7cb9718b606545a642218442262410889c28edb167470946f79f1e1bda3b5c2c119591da647588c511ad1d9e0b881a88ecb05e409e89fa8ec705e409b8a328ec3224c108887c8ebb2f6409f8c488eb71d743ad475f919a230410788d08ebb3f9c127824111a5))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc1c88574841b05542078fa883471ab41ab4111819e22ea016c1fd005a1c0408841a18a1e10a425486ba82233a8c016806b00923d040fe8d711b2e3b8435a40cf8da6150c3ec409b8136080a016c10d0059025604a832318a90256194832f18e500c61628c48805b07840168435005a0c041b483ef1d4610c420484a4805b0c040d081eb0332068c01685ad046a17047518da70e5a1d6c44487c9084600ec585402d834207ac02e81a30332369c180858f0306003c088802d042e375427a876104660fec0188221012a30a460a8c8f18f610fc1ff8294812b033c29f80950e5e2bec0a48c10819f31e4196832b18b60bf4643409587fe14fc52f872f0d1a18841298213041a268a018cc1b187a300c61d8c3307ba086a016c1fd09220c0400780a3068a004c088805d0342068c0cc81eb1b4e163c018802d187a033c6018c3b18720f7429f818d0f4230c41768fee80631b846e8870905b61eba016c1eb034600b404a82f71fdd00b60f5819903460684018802d084213dc3af8c2904323052016c22103fa32346128c8b18222c2c25983dd042208647f787310ebe0634176802d027a2fe22c7caff18563124626814909ee23d446e87fd20ca2392248c301082f3a8c58343018b2e07846e881fd00d2029c0d08da703d606640d1800f1b763fd43988301086a0ee42ea43018a2e1e141808095046a16342c78c63082e0fe427a43018eba30746158bd903e223220fec05d05e61c84519874705da0794351849114d607f41808a65150e298452a8a8314e60f8c10c853f03191c8608082f314d61d4453c8179022a029c74c836913f610d439047518b160d6479f474785e629ac0fe87470ea228cc54387b514f91d4653e805d05e612440fe85910b1607942b48a630d4605e413a8277150e298452a8a6503e208642a089868e8f04d402e82f3092207f40bc85910b1609dc2ca87631b9615943b280a714f214545438a6114fa2a0c53181f10a7a13e44d141fd83d6298c3a3875103fa07a40f187a582f209d413b827314c229940f88fdd11851d463a8858b1e7d1d463a3874f8a1a10d23a3cea905ee162c05383a88e870f4c38ac1250e2915561f885548d770fa47fc86bb08591c5e00786cf0de91bf659d874e8d77143c28486fc895f1d0c09d40b7816e0c7a1a7c4af069d15362d282131651010e2a685ea80370f840c3801b008617c408545ff829a09822f4c4090b8b0fac76643e5803605141fa83b31b7904261f28017028604221d7c349209d0a1e0a787c480cf292c14385ef075e3b0a021c0430bfe17143448db300ce092452f449b87d6143424d90408aaf01146af8e311c4d153600585a9085210ac3a3449b8aae153424d85e880f303bc03c46958aca187429485270dfd190e747831f0a4e1592234cfe30549118e35d846908c518762d685648be7006c2f987ea8973006c00b8ae487eb0f9425c810887e70fa41fa83f303ae360c631458988ee11e44b444ab975e13ec27c8bcc893b0c7419f41d782ba01620dfc1511fe900de1fa800f006e18742c4858f090a3e4c26381e502e70bd42b4403787ea003c089878702e6186c2c9858f090a3e4c0df84c703ae09742558ecf0f4a412418d803d006e2cba238c47110cd0d0e358866b0c8a0d0a238c82310ba190c23888690b46107c24e464388ee217a24ec8611046217438b87e7091a1a5434d865908e221a41b0885f00e2371c4318365093a121c3e6449d8c861aac16684fd0552134c79d447190be21842d9827308e20da4809839710ca21243a8904f10c61274155830f06b63442424c86106d21f9c5bb838910b6218c1ad8f3290471c5c3f3885f2046368420f82a90556208c434471780721c5c70688628e2f219c01c87e700762124426871710d1213643388610fce123c42d8e0d10c60d6c7fb885e8e2f405c42f42a18e2e0a82412c365090d11c6433882510d211c42c98fc10d3619643f3885f202e3c0c43182a91e752096238886706d21f9c42f8071053621ac2cf84c908321d44246900710c5208e2b98862903f0b0c7814167887e059a156c2ad1b59201676f84409003317428d8ba48ff30ca471c47eb8036353a3f2c50d06791f8e76a8c628fc30b1c15c8b2a828f2ce4572814716b11f7e62e8b0f05923232288c92f083e24c2128c00b1df614440fd85c0849b09344e9825111251f7648c901712391f6e7c1891e8a8715042a18c8e8fb3321c29f8c888e9b1d3449143ff87ba0f5c64640f387fe03ca3ebc43f18111b561b086d48aeb0f842ba8a4a8fab2dd45a6474f8e9e22ca3e9c52d0b56159a2eac1eb0222175473e440d9cf640b420040e38562103420880e28abf10d43e78221187110de23683031d7241aa0c2c55f0309038e02a80e3089a10da3e8c04517811f3e7ec8ff08f0727144cd820f13d91d661c789f28e97239c47588e9202e2382398c56d1baa3cba11dc1df04751c762958d188adf083c48c44a3845e128a1abc58706ad13d62b784f48d6b129474a8b068a0b10d463140e781ce3bd21bec13717e9039e28280e683232bbc35a81910609096602b837d04b11b863708e02896f13ec7cb424d8e96093412588a687b30f6425b4003887e000a38bc41f1f8d1c4e4ad898d1eda271a27ac75907a512de27a84b68da311e460b455b9efa2e82297c71d14c911a619a832918f5) (ReplayFast.packedGroup 6 0x2ae415e8a05014e14ba083c5450a822a8c0f28a3d066a0bac319865b06222b0431d85f70a6e11bc1f98ac3058a2b1c20484311dda04d40838a5c88df11bc74b43778c6618dc31e8679008e0ddc50b85371dd915161cf82eb066a3f92299d0330c8e3c92297c3e3003a0a94319863d20662b0c15c8ab887bf029c505439585f22a241ca819b1436295c1788a6d07be0cd417a8a7e87bf0f8c1ef82e514e90f7e7568f24872b2a240c18a3505ea0bc453f8fd714d905261ca89f70292291a1cac145028628321bbc39f07290a6616a8d6107bd07261b28daf1c9e16bc1bb9012830b061426581c9053114ae591852b058a1f82295c52b05820afc593452b8f8233d2290c0330565144e4b788750a260da473989550a42121c4b945219026093c69a8960879f099c7aa8761079e1bba108c0ef0421144e145897112aa2584409896f083e405c811896d00723832285c4771bf1141e12e873a89db27a43ac88a289a30f8455244c3973a32045aa8c7d019231a2257c15300b10d8e1b182a68947048403a43f988da3fba1fbc47101da03ac401436388ce0e742d583f70aca15b46e183f907da0edc133861d05e636041d480a701460d8c7378b3b1e860b5a1b1c0511605094e474836311ad04ee09d84af04a504fe09f8137028a300209fcbcb027e2e22250c4ed01f90116022853289230114248449b808a1c5a24ac0450d75117e0228554834301140d0444b808a112a028c04500a1116e022849a88870114251417f808a05fa1a5c045069510fe02287ae8867011429042b7808a0ada1f3c0450a89029602280a4879301142a9412b808a04aa1bbc04506ed00ce022803286ff011483a436f808a15421a2c04508b50c8e022834485f701146dd4237808a185a0cec0451ae106660228f1c82d30114367412d808a35b207ec0450b3103a602280e881bf037c1c3839081bf01141d3852b07223c741f5845e806b35ac0cc819d01fa01342cd8013046e00d40b480df1b4e38640968e6f0eb6383403b830481bf369c05380291c3204b46a9875b092900d611b80fd009a166c0098a1d1ad606740cc8ebd006a029c0158e1901bd04b6219904081bf0cf463140358026091c35b8da71c32037c01a812d1eea41046a040dfa06a037c19e855f15d61ce439782f707261ec211bc0fd009a166c0098a1d03c635ac01e8f9d171a410408f8ebd046e1f945974025808a009216bc8b5116e22c480b88b8851f01c436642799dfe198a0c0c04500a2060203ac0750ab908fe11f84710e921d3213bc4c7099e0f4a117c04500a2004a08ecf2d023a164c30d40ff9d4a004a062c10d04b60312012c22f004a03fa09ecd531d4604f213acff518c504f609a813d04e73fd412fc0a718c505061b484d0827b097c0a08149027a2f8212fcaf7161604fc0a0423b832e197a10cc04507d2142c28384290886130c3744125847609a2062c00b09c240d40628f99024a1334262866c82fb01140be4211884a15320fec85500c622da0d9c25f0fa505e6138868282cb12ac5e38bac80cb0a9c1dd8e96808b298c0328a811bce0112032c41900ca29840228179022a09dc13981fd03c2078c0ee815506fe144c1168eef035d01960228e1902f207c409f8419008a045413b8a870a2613dc4648ea302a901165358045058a29e4053804508321c8a022c065008a29ac0bc827504ee09e45408a6514aa3ae453981651c363a6c0bd8a8314320f240ec8a61036607c453141b3832e09d413b82731206241412082430aad059613a827314ca07f453181650eca06cc0f08ec7064618443d241b382f204540a981af08da0dba0b2ca6314ca164413a858b04ee165413980a702ca04d43b181eb1d262a1c2b385150421059613a81fd04f2059476480091ace1eea0b2c1e102a21e92032c16502be011453581fd03661d8c2978a6514661dfc50c8a8306e617d42e38ef300c906ce0b2804503c207f40bc827504ee09e41398a65143229840c5821914c607c44818941103625fc4c2810d036603bc36f88c082cb057c022845303fa1ca40b281eb03c22994543843f14c105960fe876308a601140af872914d628cc0b28a18843f00f40094045808a2a0c0fe8a1914d6079451983e70ec600741bf8d4f0bea18e40fe8a1914d607a454382eb00cb0bd453e404594d6079451983e70ec607f450c801d06fe353c2f886890bea18e42e385ed0c7a08f413a859504f209cc147816514aa3ae453985f30192357c022806507be10f416b82d514fa167c075821f1a6a07a425084b320e226a20b2c3e7003a353c2fa8639051e17c434485c70bda1a14729816505f5150e1238f2682cb03ac6bd81651b660bec52f83930b3e0cec2ee8d8a8a673c7428c450f86923afa27acce91a8a14fc6a144e581da28c224acff50c2910fe29f83dd087e297c34386850c16125454544a988f206ea248c3d30d7a110c2b54323821a1d6a001c3e1000506d60da832281930f84064442183fa1c021efc3df1afd103629c84e487ff0d9420643fb83fa35ca1c8c5ab02ad0dbe139836e86970d2c36d437b9ace0dea1bec54b0c110d5e0fe86f6847302e429982388647138437343018b5e14643cf86dc82fb01440be42ed890e0fcc776429588162e32129c37d177d08d66d884c908a108ce1f785fe8437065428d40c9808a292c064843d032a)) (q (ReplayFast.packedGroup 6 0xffa002c2bb058e09641588005003e034417382f9140a06fc5074005801e03441fd825501a20e8c1cf83a105ce38e4319863d0cb60c4c00282d3002600ac55c42b181a2095455d82b1140d0aee07882bb058e27da15dc25501e228ec06882b180560fec143c00f002509660688325065e0bdc565425584b20954158828705762b4a148c2f915a90a1e15c825984aa0ac40838ab3057e2aba12ac2b1020e0954557804d0c9218fc1488a4d05820a1c500425581a20b9c12c82b104aa190432582b915aa0b44561425588320ac415e829105720952019c6e507d612f401983d285630ac4053838085630e5415e82b106ee0eec1e182910c82192c16880a714090f0e05389f88777007428683eb20050e5600e82b10a1a09641f58107156a013432886490bee18fc1488a4d1e3e374c0a68a01026a28e400b8e648563029c15882bb057a2832158c10705610e06083838104b22ad21c0c2bd04b2283a1bbc2e701a1013606882f905ce013455a40a58092012c05243118f8a04f216cc2f701a10a66068801d03c60bcc546425985f2034212aca09149e0a1c56940d79aca036a068c01d07460e7c1d080d11d1e27741b28099080236bc2738f270151034600e80d1093e0c741b280990392122c12380a91e4e3d72068c0d7072e381c760838101a216341b28dae8393137c0e4412d84aa194206bc2e505c604b400e81e903d60a641b6904901a2035c80985431c19035e172801d03d207ac14c836d025a412406882e31cf5034600e84ad0afa0e8c06b80d10aee0e844ea889713be09644d6429987460e7c771818f035a249a12cc2491ed104b60f1801c820f386400e40f183d6007206dc499011203c2019c4450259007612c8033003a041c06d8a2f15120bbc1708a2b2062288a12cc033003a036c5448299142209644fa82ef14560cc40538a2885333a8c0194259803a036c0198de7145a041c51782e114460b4481c865081b70bcc019c01d020e2a2414c8033143e2ad40168a3901b617b40848a9081b718f4173804d85a22aaa019c04d0532036c00e810715120cd4196846f15ba28ac565802d148609642f6863d057a0b4455e8033158909660848a96809b036c16c829900320964016831115120f8c08382e7054a18ec2fb8109009a2b740df8ac4809b2a24083804d15390c460838a891486013452442d981b600740838a89143e2ad41888ab08533036c00e810715120a6450f8ab515620b64188d03105ce2aaa16cc2991402036c5588a890662029c557429981b62a2414c833507be11ba14cc2d901b6041c1888add005a290c00f81bf05310c4616c831106ee00b481d4377820e2a2400f804d141e029c56a4311820e0c44507802d14920b14570828714a62a741b9c13704490c46544804d058a007c15c831106e600b44fb4373805a3ca451d4311805a291a16cca8901b600740838a2f145627d419a86731e0a096433a801f0b6e28442cb8a1305220b6451082c51e5228b214cc2e7158901361f1804c84b32a241f1801d020e28bc515804d88d23c12023c04f009a011a0dfcee705a1036e00e82f714350076544825907ba036c14c801d0b7a0a9429986370cf23c140df8ac105c62b2a0dfc0db05322a2412c83dd0a660c4417181bf074a2b0a0dfc01d07ba0a9431d85f70a660b1456382c70572281455c81bf1fea28f409a819506e50c4600e83dd054a18dc33c8f050c7617dc31985b70a662b146bc831114862b441628adb06ee0b1c5054377837e165c55e829114a10c4601982e3157a290c15e82911416165c52842999512096406d829906ee0bbc1708ac51e0a19ec35086790d1614f41888de71d460e545638a3d158606542f083d886230ddc14c80db04b22a241dd8ac10622197433b8f0505de2b121ddc2e106ef0a6455580db04b2041c54483a306ee2ac429e8f050cf21a2c50a8a5b1dc60e444ed43778a5e0a6606d8a8904b229b417783a305aa193433c8f0505323a8c521429987460a6206dc25915120e8c1dd83c301b611bc5588ea306ed036e1e182591512036c17783f30a5f0b8c55543f3874610f416a863d0d0e0a6451c81e504762a8214cc2d51d8a194206dc3dd0b020e8c06880db0aee007419983f305c62b0c16a8d630b860a64328853f1c6a17dc553837303ca29021f9c195032e29040f28aa685230e8c1d0829087cb13dc1f243c387860eec544825900ba041c1d28ab1003a16f45658ab1060600cc1f98abc87870eec12c8ea305de0e8c1bbca431af217b431e82d506ed0eee544825907ba0e8c29e833506560eec1ca8aad1d460b8451f83c315810eee19883350a7a0f741d18aaf1d460b8452083c315850e5612c8a890a7a0e2c1ee805d072a14bc75183a305c20a9c1dd8e9714760f0c55c452f820e2aa40198302872b14f41ee8a6d05c20e521e1c1951ac50e567518de7146a0e8c0ca8d63158e029c1618a0484b3041c542403386920acc12c803286ef0b84562404794b6011c555410785e2041c53642b195660b0c500410786ee041c54483e3072a14cc196833505ea2b2c1f98abd1d2e0d241e182b087e70af41ef439585f2286a1bbc10705e20e5417c8a8907e60bd453683e308de14cc5148a2b058a28b41bb82c71c7227d478a8a1088df0ccc513410785e20b941ca82f91512288c555810705ea2b12083c335020e) (q (ReplayFast.packedGroup 6 0x2dc07441578a2e04e2068c4090979021e238880901d624bc1698935001e1cf4068893d04c616ac1ce829b123e24ec496892909aa01c41558211010e22dc486823f1eaa08240ab893906420c3c1c78d1282af1c7416d82e504ee055a068c92f05a624d416c80d1123e36b4314862d0cce19146da8939072e404c4948ffd1275034616c892f05a624d41ad80d11276409c17e40d1901203ac49782d3126a404c0ed8397121a24e4494826f001b003405880d085fb24bc169893506b60b6440484d512523cd403882ab0cca19a434f8657067215ec18542d9925e2024169893501a6024c48681db12760b64145891e85b316741c9824f07f90b4e497836505a63c041c585b3101211c407582630f1e369c49e8913047a136c291833b127637d419c42d385a624ec0bfd01306a616bc2b98e0d0f2e05fa169c91f104a11c449e8dad0c5a177c16982fd041e0b6217ec91f046e2094238893d1b5a189c34f880901d60e4c3ed84b30a8e15e41b08a58805700ac2b942d99aee2432169c471127a0e4c48f80ed0676244a0ffc5a90996100a003c67f000e06e20e9c30d06a5026e12d81d31d4a026c0ff8b450ee50b4609e8785027104ae095813c8583000c21a42bb82a20692149ccc70caa30d2130ce4d00fd007e00c801f15d908c61f58140837f11940df404589ba0112115c5390e85085e0808b3a83430fa40d0413f827e0e12101c5af06f5071e03889d6831f074c10141799f762d2209cc85711ea04e413188f902f222e43fe84b111c905e67f4813991ba215c07688f50b4e04e40bc8282827304e442b88dd0496090445c8e2111a105e646e88f50b4e1ff470088e482d33e6c27483ce827323e442b88f511ba093c3fe8d3511c901e601c807882530be47d540d980de03bc2d3900d100a189420c8d9901b20562083c46302f102565cb8aed05922e82011c2930859006e2c681dd040d000e2d78317027213347f68573063a0984837800f077205842658107014e082c6f381eb03c605a400981e920c6006c094870d00060aea00dc2310a6a0de4809400383d2063c04a80f105c6008c001801b16a5000e1928c5b000630fa00dcc7918162e6c00d8c428273029c18b83b90416379c00783191c861be409c83e907de2bd418e83cb02d2071c24e860d0faa33fc6bc85ed0d0a0e5c05d82171b6608ac0f68443058108ae11582c1980e30541998c0c838f0b040f68e7301c2071c15d8eb50e050b0607081dd0886418c0e382bb83521bf20fdc5a903f603f2158c44b00250abe81f85a90996099c2c684070df508de2d285a3123d000e193832518ba2e5c60381e30006307a114c4c90789019e15383d51dde38647518de700160bcc05380a10c0e145c17082ef0ada08a409a803d002601440d6818f08e2202c39f8931127e0e4c27a8b6919d6337c6768bb500ce018420d8236845338647778de71d460bcc05386070a2e07b4177856d03960bec3e28fdf10ae1ff447588f901d61f1c1c98f8b117208a44684299813200ac1aa40d180e2199c06842978a1a17141b18246845f0fbc204842c82970c7c23140fb805200fc0a5814f1c32145c1778c3505e612fc05080fb035224b420a8e7a81f703ec1174295853212f20c0c435052a10b2087c83d13d2270400782131e9223a404b823f1136416425e842d07da043c15782bb0d8637442c981d3135e3c6401e861b0026144c0c08323052e0ac215dc097001e048c0a7860100263724191805106e20ac60d4892e855f413470642a393ce02c41514199833210b214cd01b08690936126877085270fa478b41118ada04420a1c14318790a463008152851b17e430583b11cb109b6137826b04da25fa098c43f026109fe1f081950be508fe00783b707821c5205ac23f016a3e141e981771c49026e091809a84b31bcc6d842559e2a01620bdc5ab0751015617a844702f638fc02a8774846f10f41498d4f09a23a742f6402b801e365c015820b002508d600482ae83a308d40b041bf80d21d9a0a4c1491cd505e638f8dc90d921edc53b853d18a609fc5804149830635ac14641458a1a0e1c82c907308b504b6580851b15d9041e1f581990861009e0d88027090903c65cf8c75190e303c623800318450016002817881bb00146b440db800a1a0206bc0051d1103560028e3c81a300142f1404f800a0372026c0050b7d012e053815c808f16a434a401d889e03541514005800a29ec023804b0bd20072023c25501a2011c12c8255008e035c55f4047809a011c027803901e20e8c16c80db15b62a6c5668149065210540ac88e081b7035c023404d808e013c002801d0a1e0132023c01d008e041c06d850f1559036e0838ab3009e03c451c83150bda196c06d829881af0b24027c005009e2a5405389fe809f013c078800504aa007406b8a09140627dc0a482d9141607442fa86390ff2143c50340d7809e035c0788005014e29040a2812d000a03441738ac305a20a4206bc00515a6029c506404f808e029c00e8e19140101361648ad2809709545384005800a0d64023c047020e06fc026801c808f034400e8049009e012c11b81e31d7e0ac417e8047155a035c54642b187460e7c1d0838313b9013655681e3151a035c026425985e62aa2002c35901a20074002849f063a06fc04c8322837f007424f831d001e004c6cb849b0056) (ReplayFast.packedGroup 6 0x44037842920260da40cf807d05de0abc1a389eb007217ea05fc0bf0856034e1b4819f044605aa05fc11d132e043405989e31136003c07a815513d6045408d8f4e8167226c05f8353061a07fc4f580b3018b07244f340bf86ca02fc24389ea817f0d944f480991136003c08680a900be087c37684bd0646023e02881a8811b139444d407b811a20f4077901302f6226c4f4835906ca278c26a8211001a01ec02e8063125e11b41b180910606275c14082cf00e20aac3168659060d01ee44d808d107a01ec04381c7089d01ee41e808d1bfe144c0bd8359202627a41b289e309aa084400680ef04f601dc048828115b212b4133835900f60bc42b6407b93d220f4314862d0d56174c030807b00720c1420c810f0a0502362d2901313d102161e889d680c3071c41e405f907a071c7a786290c26169403c805f01a602bc0588f1b135e279c0e5825b2091017e2d280791e9e18b42ef824f107a03bc135810d026a060c0278085011a024c4f180bf0f7a018402f8103175207a41b28164810b023c03cc079132d004641e851300de09c408681350306003c3de85b101ea27044f580ef010a00442d089af050a03543168625132e174c30c889b055a02bc70e8f23039a013c0b18061011e040c5c94011810a20f400780f513d613bc289806f021a04d40c180c504b6265c44d824f19522ea482f83db0bde00442dc8be50232109a06ac523048603bc2d082850c4a138406a80af113502160078091113603d404289ea81eb1e641338184810b20f4289806f012202144cb810d01de36b407c862d135e174c0088e4502b100466d686251b32144c4cb81151d6606dc2b9815f13c608e4049801113cd021641e81ef204241bc14e80850a25024644d827b13d2043c7a4820f0b4a01e60ea8097107a144c03c89eb010a37440c781cb020d02164f58dad0c4a366431685d3049e01bc11f810d030603bc13587b90f7a045409181b70376057c2bd847d0252096c4d782ad015e058c06a804f09d602144f180911e46018407a85bb0d0e183c0e78ef9075a116437541299eaa003c383801300d206b203cc10d1eaa08fc007826702d21c144d78241201a18b431285d31b32275c03782011b3a057c08a81ad02b2017403c4107855a26ba07ccdad0c4a03b413582ad015e07cc02640f78ae215ec24640e985ee1072072c44702f9033612f8d40816f14a429386ff0b5902560e581ec81030bc4396407d9d562cbc15b4033882a318a005c00b001e00cc2148246806712f4262803280db4114148400b88be11b42b0800b043100ae0f8828d0429008e2ad85e5012a061c3a2400d90aa00ac467802311de003409c84d511d20d741458e7700da0334479406d801a0a2c09c88db0056233c3fd88e900da23dc1c981f70d7e18bc04e406d8516003409c806d1a6e3d54015802307321c7421a807d01020b941b6408184ce15840f380871b7203e203ec7fb0a920e4413382f903fa05e2036c00d02720a2c46d85a5005639dc467802311de1354474835d0ff603ac140867d15b218b447b84ad0c8a01b407288f280db1fec2a4839104ce0be40fe8b48805700ac47b802311de003409c84d511d20d7414588db0cfa093c69b8777012e1bbc0c788f30b1a104c05c855880571fec296825d04c6236c2d5802b010e07f41258129169500ae13188db004623bc006813909aa23a41ae87fb01d605a469b8a59095a11b40d9400d804623bc474835b0516236c13590130ff603ac0ed88c701260e5c479800d11c5008e1b2802b05160d9404c800f0272008c69b80e91eaa13ac0978d6f046a088c05b40238ff603ac14588db104a23dc47483930966093c3b6857906c22b62002c007000a20fc104883501d2405c41d4005800e008c07780390b4e01b404085d10c5637ac2e9869b0b96194c6cc820901d201f42898479088212a46d28e8b07ae045436184d3000a14ec10e818d1bae3f044ec40e986ca394203ec023007201f43a587cf0426408c4ec407d823a001a036c007012e01b4037807101d2144c10489d907fe084c08e874a804720a401180711375008e414888f01d600e44dd89c308ee1c2a003c6930046262400385131e9226ec038807d1c1a088c0ce858307fd01f64df89c920b9008e0fa807d0072383411083cd021a3d2407b80070a262e343388f9d00ee102c19e90730302008c18e83ed094a0e94083407d83ea0f3403e8221021a1a4c7a480070a263cc433887371a6a12d44ec407d8d261bc4075805d00fa173c2e886ab0c5636b43c18f490bfa37ac2438e2106b226c40fc898083eb02b47a440f781ee02b41e68221171a047c0078069002502b63498183015a1bc42d380ef00c63a0c12587bf089d03de0038512815b02b44e1848706ca26ec80b89be815b270c2d183cd0d261e0c22b80ad0de20a3c4dd40ad88ee26ea003cf490d2601bc37880eb000e01fc2e9869b0ba218ac2e5865308f202b4243836501ee27942da89d8815b1bc43c18dad0c9e107c4e1400788f21a4c0378271036203ac110805d00c2017c03183cd021a0b643c182db0b3e1e2c4e187891312107c26b8fc10e1607d406e8691015e02b428f8d99000d0b6e03780eb1b5a093c06cc62d01b2174c72242d986c60e74710843683eb11e4349806f04e2270c4c48fc10c0a1a6c0fa804e85a7241c2b7892a816f)))) (q (q (ReplayFast.packedGroup 6 0x2e8a084c019161a00a4162803f029e322a044c01900622c3200cc01918b60bcc5ad801918b63864647803902122e8c0b98c811bce322c73882c318ca0bbc1708065190e31bc63c8089184e07740258699035e0442044c32b062a022418485ec82e7006462d82cb1bce322a084c0191d46316a00cc039053e006416382c91b923204645802b075e323c63c83e3065a124c15286370d1e04245d18ecb045d042600c802b191e0f8c152863b0bee042461d416b858a322a0b4c3ef2005058e30d8eb482c335040aac415025d05061788183028205161f48ff90e1a10b20a0c1831ff204fe6318f27160d03ee07482c0808b30b457e8031008901ee09a8de70621011657e80a715fa01ec07d8de702aa379c70c8517186a0bbc17982e1027e04e42558145008a050209fcde701f604f203dcafd014e2bf41788e191bce03ec28b8293027e01ea0afc10d0869056e03e84090822146208ed013086a34e208bc42909ba146205bc3650751010e08b84cb0b52010c05b8172822f045c26585ad0e1e04742f5411789960ef47e481170a120dbc8094117899616a40ad83b9022e13020adc4cb04a1045e1f48116817f092405f41598bce16ac0cd805482af08f41e340b5847a02d20a8c0670f2101d6013807481f70bc407d4063968e018c5ab41458c3e1de436c41418f9612dc6a284f91a7104be0aa803102b504a67a787e8802711dc7e0400f801e004a092c00f043d02de00780b68247003c13b409b801e026a08ec00f03f5046e00782b08233003c12c4117801e0c6208ac00f03a102d600780b4808f003c023410f801e0492083c00f0921040e00781a081ff003c2c340fd801e1cd207cc00f02c103de007870681eb003c37f40ed801e0f4a026c189009a0992052c0a500d500c60f280ed021a07ac01682c1006103b60f58f150063165c09e80a700621e140ab403182a2029c28b8785007a369c01880a1050e04340f08051049a375448a403180ce30fc0538c45007e054401840df8f1a094a06ecc8b191a14f464240c58326031481b40db8a5214c4134409381de024a06cc20f121503561cb82dc818b0ba434640c181da090414140bf8a460ce205dc0ef00de036414140b3a06a048c00780fe815735041a284a4815300ac6a040939dbe1222048c5a7046e2482045c41f084604e2042c3ed200501fe0ae813880f7055409c40638a7a095a02fc4f109e613dc06e4013802601443c3404581920bfa00ec0a700f6018c03d80a7001e145c72185a9008a0ee47df801d0736141c02f4063807e00a421a806280f73fd40538e190996141200ec5a90039018e28b82d080bf0bec10580ba80bb30ac3be8b4880570fac28683a7033200ac296833c8057017401585c50e9e0fac2868f8920e64164251405d8e9e171420580a7171900ae286807f00be1d3c286907320b20d641f5802b11321fc4726822b06ca01ea015c50d0e9e41cc2f483eb001e051400584331c5e017c14585c5081641640318297026a106420680910116021416c806900ba001c1b68e2f136a003c1ac80a7034600ac3b480eb04c217342ec80c1071e25dc4f789e11eda267a015c02b09da0e3c2c48c17139900ae58d8bef192a3384044802a810b245404240919c5e0762045c1eb0e9e002c2868433001e05140318297172630b43998c371caa30ca02fc00f028a17a473d805e80ff41cc118405f8a1a41cc1f5805f02820a2c3a7800f028a1434839905900160fac2568419086616ac1b68e2f033214741ac822b04da01fc41b89bd132a083c804407f80fe168c06d84790f46144c1a0838f12c9017e3a7800f028a1434839800b07d6017c0a084331c5d017e2e2874f047e0a2c2e2840707d614347c48359095a1064048805f0ae215e428e84fd01fa1abc2d5869701ee222202fc26d0116168c23b805f01b61a7426b84d50c5e260c4c585fd1101022e1ba87130b4a022c06d85010902083c4a340918516003c0a283eb0a1a41cc0318297028210cc042408b81de03b43f74085988e30ac08b800680ff135c26a899280bf11dc02f407b9146220c82e88a080f301c423b8d951be1018e28683eb1d4e1d3c00580df1d1d018605d83e680bf168c246404f801e1bd2026cd870215007637c85151c8607ec6e14011803a27ac1458011113627046d6862d0ba60134006401d803a098c4e089e911360044006821309ca18b42e9804d810a20f200ec011001a20f401d889b01d6404c1b481db132e09bc1cb82f713ae279c03886cb0162172c026808b012602a44f180030711004602785af0022363c4e04011809e404c1c58011010e226c41e801d0b420a6c4f5404f809e004402f889b107a021c03180eb094e18b42e981c700fd017e4f48011010e27ac13189c10b4a226c125807b113620f41c5839905450046008804f85162702008c89b107a017c048801113c607fc4f5824f0b42013c316900c809f07fc4f58353061a226c32289b90189004602f809104d620f444d80eb091e0da44cb809300c2067c03c804f0c5a004404ac0d3011b10ac83b401180be024444d80111b5a0abc4f5407980be024444d800f015602bc05889af13ce10bc04186ff0021017e05f89e9016618c405f89e90b4a023431486ab0166278c73384ad09aa140c20c86131136043402f807913d6391c1338094817f02cc41e80bf0a26) (ReplayFast.packedGroup 6 0x1c097813d05ad00de1b185ab075215941c8803706060b7c1af804780a60f9a01bc5ab06c6006c2b2852707223bf4131901304fa08f413381c30091006e11e803700360d8c13185ab0aca149c2968529008e0e4477e8fef04f21e74024c007029611c4043851312361444368401b803600dc26584330b56012408f854f03ce0832024c5ab0036153c2078133016e132c09184c70906128201bc1e90b56363c00d85ab0aca149c296839106c600dc1fc80070296246c0738807124a021c1168ed8806f16ac6f081308037025c01b820703be16ac00d8564806f07a46e14023884a018a002c005002100860438007800e0084011803705f2032a01bc02100460bc400381831ad6016c05380a306ca0da4072829500ee0642011c00703061f0a010c007030600842108ef700d63d04024819d03ae008c0a48fcd006e031c3934037800e060c0108ef708423d040358049033a075c01184af010a0222011c70d07910086003818300b6029c01082f1074e38341b483c9019a008c290807701c5008602d80a3000e060c0338b3b006e10d482c80211d3100de003805b014e12fc03380191a92012c73a806280431c0c05483e6800f00c40f281eb004200bc0168007003201f40cb872c804300b400380670032060c78a81691bce08bc0f28021006d001e016805b030607ac17881e50226029c14583a503c202b424a8233020615246e8822f20e630bc0a58006815b00b402d8183014e044c178816081570da4216407d9d4601f2010c021057a2d3c0cb8c4080cf0da402dc0bb0282019c0558d511cd6006405a806701861dbc3bf80ab1aa239ac199801907ba02b415286370d1e3a440ee805a817702b4058806701761dbc061c0ab1bce00ba05dc0ad0162006405580671aa20f74735853706661dfc15286370d1e12ec05680b10032019c0558d511cd602d627c8cd68163158c0bd40ad80ce1a640a082f502f502ae033818303d21a6406583f1090e3bb2054c1bd02f9019e0f58ea30306019c12a814d03c207940568dd11e2a369c01b8755015202aa033c031016207ac03340b1806202b40f380af805e2c1a056cb5503061e54622801903160bb460640ab83061cac17685da81530ccc163800700421c3400c403783061eb461f8725006e056203ec0310bc900860108afe80cf00bc6aa405b972206545a3404f80b600261b48009009e16bc0bf815b018e404c14382f70052000c114813e8013031c1b48009041605fc35a405b818e404c1b485af022e019c7068603165e01f417b82e30a56013c02d819f01ea112422680aa80df0d6c7fb406786d201941438e7306d201942d781172026067c033808d01da02d438682e30406054413480fd01b605dc228810f0df1019e1b4819f006200e42d7811703b6019c037823d02ae03e41fd844b08ca05c415d811480df0da404a806720260e2c054883312be225403789aa81530da404a80670152206442387f308f237b460b862d083219641c488430b6a20e2054d013071602a44bd88a5136e01be03780af1af902a62d38d35017625aa033c11902d90196004803d009d018e045800c805f0bcc1778065020202a405080ad0f0a145c03d8139007a0bc43888019054e0edc031828702360144261821703521f5c49680c51e02121c73d8067005e1d02031c0a900f60bc400c806516ba32240648062815b029c054c065020202a417982f1003d02a628b878500ff39bc03f406581523a8c0328b9d0a2e2e4c5d284f705e200641778b9f066214f400889ed0ada370c7f7826303ba24c470180ac80cb02a475180b1173601940539010816302a475182ef173e2e94195804b018e1f3a054cea3174102263d9814880c70b84638405f805a069a026c0a90d6900860cb8ae4803f013400f804d0032017c01080630fbe2c3c0a18063020220043db83af074a118a031cde7077e0b841778c7101923222010ce19020200ac737804d00422c040968d410a1e2c1419483a51611008600c8101005639bc010821b059235042878c7706520e9464240218032292c2f6802b18b230b42fc82c3189e10545ed81e3004203cc0f88c1e80bf2d740158062809b040400c8195009a017c6a880639c32179202fc04d0032065408081470d3212e425681790096003422b83f503ba0d32026c1010056379c00b8d50803f006425c80171bce0b84177801f0a7a3abc5a88c6d07ca30c200fc3dd0972042c2f886890bda18f40808b090f2632146358b5704fe11fc23d843d0fa20b5411d80eb0162030c2eb8653103d005e080801907ba007c5808017074a315c29e805f18a201347578c0703261dbc77b8c3e80bf006400f83a518ae14f4580801714d204041738b4d0ede35e46de85f1076610ec21c86890f020eac02f8c2c803f0e94080801f00320f740448109054a29dc1818637030606541b886990d1e36e41138062821312b419a84630f620ebc3644089895a022419a84631612040415e8c611d2e0d243d8806d062d022653b81830841006600c8b0d014e00645868c810112316c6f3810918ca05547fa41099902022462d8de7057e322a044c019161a04246478089064a0cbc63c8c8702d63a3c75f83eb1e520e6c2b98ea6811330ec0848c8f01122e8c00c8b0d02d60fac0888137040a2f8a088c089044a2e8a084cc3b02122f8c199808906e6)) (q (ReplayFast.packedGroup 6 0x4e0098001004225f443c824f004d004e28980150966004c016836105423e1c359862f025100b62898361041e144c00a8013005a107c43685a71b5a093c01b402d8a2600b400a4037896618a431386ab0d3e13f42bc8338805b00dc3f4802d1b5900de0038003001a00dc04e8dad0056026c23840378966004c2d386290c561aac34b841f203d00b631586970c4e1a7c009824f067215ec7e040158002004c2d3800710321d5c3a980ef10f6107c1b082a1041e252400a8deb182e024c314857f08e611d4355834f09f9009e00080210026205c4be89690b4e403431586970c5a19642e980ef1e061b2c161802680430da40108003001a011c01b40218026010c010800708e20a2401640478b5e045c0cf808d01da043407b825b02de06b417b8fca806f004c01b80208087001c001800d0ffe16bc1b481db008d008614d804e8027004c000897a8027008443b89790026144a010c02103b6251a010c02112f2010c289402183de0084001800d0b5e0da4023c11700ca04cc0cf808d01da04345c681bf0249010e36a8876802736b4313869f0042004c05f86d512ea253c38c8946806f00ac12185a100861b5c40884770fd2030428585250c4a106c06b8037176e0e4c28940438056090c69a8042806f115429182ad006e3972021c02b013a189c34f8873008602fc289404392d200b6809838b072e25946d6862d0bbe093c1da402b80020a2c4a8886f1296253c406824f1a6a253200ac23d000600341258241120202cc4a84003826a000c7f48007001a00ac00a800700761ffa015c7ff01d611c200ac007002a23fc3ff8087001a1e6c47d40159ce6000e001800d005600b4211800110321fa400a8810805b00ac00680030b4e03bc6c284230056000c000896b10e636b41278627182e1a7c2bd851300260ce44b28df712d100ae001800d102a00044bd88771b5a18b42e983d112cd0036425800d0056000a006c7f501d6003400088bf0b3e36b470088bc80573fa400388a8804f11dc327401781fe0d5200ac477049e305a009cdad0c5a177c12783930769004600a8ea3005a00c400883a500260da40f587b115d61f7c2f284f7002e079439640178002150405e88a6802b029c0098e6f02ba00441b480628023029c1d28013190a001c0088ba11cde005470c8c590a363504194850f18ed00560178c8d0f6a3162008c1eb00263a8c1d28c8518b200b45ac8007191a0cd4175863b0c6a1724344801500320374000828b1abe004200acb0b005a2d6400a800103ca179c0408ef31821004e1d280130002005c24a836902bd004e009802d1bce1b1416780270516000401584190022079406740118022271442089db0b4e01e2013c3a707de00ac6f3846306961014055401787d2029c1b490048027029c0158de71c1a107403687b7002e1c7a001c013000e00040238003007200ec41988290fda200c1c98027086a20c42598e0d10561a9435886a90cd6191434f8043017e20b441080b901061c640954027808e00040018013007620cc2cf87ed105200e480981db103a0e5c413882d08ee009c706882a8007012c80983970096012414f85af06d2166c029800300aa0d4c3f14055863e0c6c7bc837e80a7012c1b483970026011c2118049053e2c2c2528317209e0c7c1a9404b809610d41888012809710d43bd8b0a8093012c0248fcb05de2c02025c049002600c402585af018e076c0268db10d7204ea026d01305ee000a025c01300f61dec21a8c588093029c0238013084601241d28b2516661eac57e8ea30e3501261c58013008e108c8098435164e3a8c7374047808e272c4de8397105e004c01d800113a2404c44884350ef601241b289c700220aac1c98d1d1daa2cca024c04713960e5c809877b139e224400089d100220e4c1b0811c808f00444178013007600044e8889101d6011c4de86cb0b9619bc6da89b903a6271a023c00113a20e341b5882f002600ec4e7877b0b3a12cc1b08047138e373c74084d50685011e21a800106ca2cc469f82471e4e0122009c01311b20034023901711a9004e00687f7008e235402482a91e06194c348801280930d9404c83551cf610042718397063d011e02388d90272076c46180010fee003446a806f01bd011e09c84df06ce0a62011c4ef0045010e26a835d0dc500de24b86c6804f09bc26c86c0803701941434001873a000400d85ab06c611b4710836d0ad614a40bd801f1dc60c0c75e80690446018200fc05f0355000600d80010b5615ac1b1856d016e0ea400f8ee1014a0acc026401f8ada0df41818057008d0006230846700020be4229801b1b4e010c2d5800708e205ec1ac805d010e024416984ff08ee02dc03887a9126e0aac06c87dc800310340bd8001003616ac00f802700aa14b483e8dd4803f05ec00d85ab00020db42b58e2f048a10842b6800708e2010c21a8e190ed6029c32181e3003e1cb407880bd1671000600d8da70b56006c00080270ada131c2678e33020e15ac2948043000e01d47838127045a15b470c80a7185d009e00d8043086a029c1788da7000e11c40898e6f115e22b4120872c8003006c2d5852d1c5e15a41f884c7004e1dd40f180e10d4e103c000401b803611b4809803700360f242d580b7000e029c0f2815d1cde0b5a01bc0b1003716ac00d9013016e0ea401b802b04ce) (q (ReplayFast.packedGroup 5 0x4421a8001009a005a001c0110002005c00080070062007c0028020800300440008de700ca000c70686b4800700046f380110062006400d82b9001500060088001082e00aa000c007002200040018031024a005400f801909f6003c0068013004634d4004400f80ca04bc28b80290992009c00e800f004a03e2002c01100620064002801e8007000c043402b8006075a011c0030499008600180e6802f000c02c401380062482006c003101500264958003801a000c0048435002607ac00f4013801a07ac001800900c6008c0458845007610d409e87c5002d003600680090062000c21a8011015d00360018009086a00440158139062201fa004c10d002200640048de700360b1c15c801700173ca40094009803e004400c82c5001a006a002c2c5018e006a001c009000a00842158002800b04340058153004210ac6f3802d207a0012005c03d0e1a0284005828680530da40144021804204ba016c40d037e06d2010c36900ca0082001c0d300050016002871e805700140b2402983620c02013c223000500960ba8002803f00145d0401d8242000a00dc005172d00660028b9c802f00145764015800a2e4a009c0051731003e0e28002800b0014007800908690016002800d00222c1a007c0050202003c20a8152801f004400780050949003e6f3800502020572002c005001b379c70c802e80170fec047400585160284002835700160b04002800b002a106400383f701420d5c053800d007a006c0a7811b001e01440098002802b00040a24013800e021c23c804108e2006418183e1020a1f5c1c585ed0be21a14344845d0c9e1a6c34885df1b3201cc19d81670371002e0538275014e00cc09740058142040400a80050026082c00e803f086a0ee418b802920de002c0d7801f006a07b401283c68017029c0f486f901d2058a002c015014e3fa40c180a10202006c1fd80510352002c38680d10f4e009c002401584e6029c7f481830142040400d812f07f606fc02881a9034a1c3423581e9000a005400b802785ea0ea419f858501aa0c6a010c369012a0c02002c00d0072146c0028044802b180404f81c080271c3421a400d826a0c4409a80fa80070a2c28980130002257c4ad8015000625747b2800d12ae1a9435886a90c8a198434f8871072636d405f833712b200ac1868e7e801b004c001895d00023d9400a895f10e20e4c04c83650026256c20f800112be167c7068039001a1ac427e84d309ae3cec1048942801b188c33082cd066e0aa41868350800700542d7801312b6203c001800d06d2076c0328943022e254c15a8ff70ae6255a00ac01306c20d6c4ae817f12ad) (ReplayFast.packedGroup 0 0x14580030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19713 : (runProg 6 (evenMask 217) (s19713,get4 s19713 0) p19713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19713 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4786 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1366,Z5991,Z1366,Z1366⟩,⟨(R u49 Z2608 49),Z7395,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3524⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5121 u78 78),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1629,(R (R Z6390 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u63 Z2826 63),(R (R Z7559 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩,⟨⟨Z864,Z5326,Z864,Z864⟩,⟨(R u102 Z1970 102),(R (R Z6796 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3095,Z7758,Z3095,Z3095⟩,(R (R Z4158 u78 78) u103 103)⟩,⟨⟨Z1075,(R Z5591 u106 106),Z1075,Z1075⟩,⟨(R Z2342 u111 111),(R (R Z7174 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3244 63),Z4510⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4838 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1465,Z6067,Z1465,Z1465⟩,⟨Z2665,(R (R Z7496 u24 24) u88 88),Z2665,Z2665⟩,Z3604⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z5181 u78 78),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u36 Z1726 36),Z6495,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2952 113),Z7604,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨Z950,Z5371,Z950,Z950⟩,⟨(R Z2135 u73 73),Z6839,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3127 63),Z7809,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4210⟩,⟨⟨Z1119,(R Z5650 u120 120),Z1119,Z1119⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7212 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63),(R Z4626 u103 103)⟩⟩,⟨⟨⟨Z194,(R (R Z4888 u72 72) u106 106),Z194,Z194⟩,⟨Z1503,Z6215,Z1503,Z1503⟩,⟨(R u49 Z2719 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩,⟨⟨(R Z693 u10 10),Z5235,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u36 Z1827 36),Z6607,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2991 u26 26),(R Z7682 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3880⟩,⟨⟨Z980,Z5431,Z980,Z980⟩,⟨Z2209,(R (R Z6932 u24 24) u88 88),Z2209,Z2209⟩,⟨Z3196,Z7848,Z3196,Z3196⟩,Z4310⟩,⟨⟨(R Z1176 u88 88),(R (R Z5735 u106 106) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2530 113),Z7262,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3326,(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z258,(R (R Z5081 u78 78) u106 106),Z258,Z258⟩,⟨(R u90 Z1537 90),(R (R Z6350 u24 24) u88 88),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u102 Z2787 102),(R (R Z7535 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3713⟩,⟨⟨(R u79 Z748 79),(R (R Z5285 u103 103) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6703,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3051 127),Z7719,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z1025,(R (R Z5481 u103 103) u106 106),Z1025,Z1025⟩,⟨(R u36 Z2256 36),Z6962,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3221,(R Z4444 u106 106)⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),(R Z5830 u103 103),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u49 Z2548 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3458,(R Z4726 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4796 u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1392 u92 92),Z6011,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2623 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3542⟩,⟨⟨(R u1 Z426 1),(R (R Z5135 u78 78) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6399 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7563 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3813⟩,⟨⟨(R Z888 u26 26),(R Z5345 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2001 u40 40),(R (R Z6802 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3105,Z7762,Z3105,Z3105⟩,(R Z4166 u78 78)⟩,⟨⟨Z1083,(R Z5601 u106 106),Z1083,Z1083⟩,⟨(R Z2347 u111 111),Z7186,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3250 127),(R Z4525 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4852 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1479,Z6083,Z1479,Z1479⟩,⟨Z2682,(R (R Z7500 u24 24) u88 88),Z2682,Z2682⟩,Z3616⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z5193,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1765,Z6535,Z1765,Z1765⟩,⟨(R u113 Z2958 113),(R Z7640 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3859⟩,⟨⟨Z962,(R (R Z5394 u103 103) u120 120),Z962,Z962⟩,⟨Z2141,Z6851,Z2141,Z2141⟩,⟨(R u127 Z3152 127),Z7833,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4262⟩,⟨⟨(R Z1125 u88 88),Z5661,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7227 u92 92),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,(R u127 Z3291 127),(R (R Z4638 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5057 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1510,Z6227,Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩,⟨⟨(R Z697 u10 10),Z5245,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u36 Z1834 36),Z6654,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3002,Z7688,Z3002,Z3002⟩,Z3884⟩,⟨⟨Z990,Z5442,Z990,Z990⟩,⟨Z2217,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2217,Z2217⟩,⟨Z3201,Z7852,Z3201,Z3201⟩,(R Z4338 u103 103)⟩,⟨⟨Z1181,Z5741,Z1181,Z1181⟩,⟨(R u113 Z2534 113),Z7286,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u102 Z283 102),(R Z5086 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1550 u78 78),(R (R Z6361 u24 24) u88 88),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2797,(R (R Z7541 u24 24) u88 88),Z2797,Z2797⟩,Z3721⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5295 u106 106) u120 120),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u102 Z1957 102),Z6722,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3062 127),Z7727,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4030 u72 72)⟩,⟨⟨Z1051,(R Z5486 u103 103),Z1051,Z1051⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6988,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3226,(R Z4458 u120 120)⟩,⟨⟨(R u90 (R u74 Z1333 74) 90),(R (R Z5850 u106 106) u120 120),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u113 Z2568 113),(R Z7341 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3464,(R (R Z4753 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4805 u72 72) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1403,Z6035,Z1403,Z1403⟩,⟨(R u113 Z2634 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3561⟩,⟨⟨(R u15 Z530 15),(R (R Z5145 u78 78) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6455 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2912,Z7578,Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u90 Z908 90),Z5352,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2104,(R Z6819 u92 92),Z2104,Z2104⟩,⟨Z3118,Z7782,Z3118,Z3118⟩,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨Z1093,(R (R Z5625 u103 103) u106 106),Z1093,Z1093⟩,⟨Z2358,(R (R Z7202 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3256 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4857 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1493,Z6098,Z1493,Z1493⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3620⟩,⟨⟨(R u15 Z622 15),(R Z5200 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6555,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2971,(R Z7647 u92 92),Z2971,Z2971⟩,Z3863⟩,⟨⟨Z967,(R Z5401 u106 106),Z967,Z967⟩,⟨Z2148,Z6875,Z2148,Z2148⟩,⟨(R u127 Z3165 127),Z7837,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4286 u106 106)⟩,⟨⟨Z1129,(R Z5691 u106 106),Z1129,Z1129⟩,⟨(R u49 Z2515 49),(R Z7236 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3297 127),(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5062 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1520,Z6279,Z1520,Z1520⟩,⟨Z2750,(R (R Z7523 u24 24) u88 88),Z2750,Z2750⟩,Z3670⟩,⟨⟨(R u15 Z730 15),Z5256,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6675,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3012 u106 106),Z7694,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1012,Z5453,Z1012,Z1012⟩,⟨(R Z2237 u111 111),(R (R Z6951 u24 24) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3211,Z4362⟩,⟨⟨(R Z1260 u26 26),(R Z5751 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2538 113),Z7296,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395,Z4692⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5091 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R (R Z7545 u24 24) u88 88),Z2806,Z2806⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5301,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6755,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3075,Z7736,Z3075,Z3075⟩,(R Z4122 u78 78)⟩,⟨⟨Z1059,(R Z5492 u106 106),Z1059,Z1059⟩,⟨Z2318,Z6998,Z2318,Z2318⟩,(R u63 Z3232 63),(R Z4482 u103 103)⟩,⟨⟨Z1343,(R Z5860 u120 120),Z1343,Z1343⟩,⟨(R u113 Z2572 113),Z7351,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3491,(R (R Z4766 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4812 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1452,(R (R Z6046 u24 24) u88 88),Z1452,Z1452⟩,⟨Z2647,Z7448,Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5170 u78 78) u103 103),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6482 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2932 49),Z7591,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩,⟨⟨Z935,(R Z5365 u103 103),Z935,Z935⟩,⟨Z2109,Z6830,Z2109,Z2109⟩,⟨(R Z3122 u92 92),Z7788,(R Z3122 u92 92),(R Z3122 u92 92)⟩,(R Z4188 u78 78)⟩,⟨⟨Z1108,(R Z5636 u106 106),Z1108,Z1108⟩,⟨(R u112 Z2377 112),(R (R Z7206 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 (R Z3263 u111 111) 127),Z4550⟩⟩,⟨⟨⟨Z141,(R (R Z4882 u72 72) u103 103),Z141,Z141⟩,⟨Z1497,Z6195,Z1497,Z1497⟩,⟨(R u49 Z2701 49),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),Z5206,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1820 36),Z6571,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2987 u26 26),(R Z7664 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3874⟩,⟨⟨Z973,(R Z5409 u120 120),Z973,Z973⟩,⟨Z2191,(R (R Z6903 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3185,Z7843,Z3185,Z3185⟩,Z4294⟩,⟨⟨(R Z1153 u24 24),Z5707,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2526 113),Z7248,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3320,(R (R Z4661 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5072 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1530,(R Z6302 u92 92),Z1530,Z1530⟩,⟨(R Z2776 u38 38),(R (R Z7528 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3686⟩,⟨⟨(R u15 Z735 15),Z5262,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6686,Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z7701,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z1020 u92 92),Z5459,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2242,(R (R Z6956 u24 24) u88 88),Z2242,Z2242⟩,Z3216,Z4422⟩,⟨⟨(R Z1287 u73 73),(R (R Z5821 u103 103) u106 106),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u49 Z2543 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452,Z4704⟩⟩,⟨⟨⟨(R Z374 u24 24),(R Z5100 u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6382 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R (R Z7555 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5312,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6775,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3087,Z7743,Z3087,Z3087⟩,(R Z4142 u78 78)⟩,⟨⟨Z1070,(R Z5506 u120 120),Z1070,Z1070⟩,⟨Z2331,Z7028,Z2331,Z2331⟩,(R u63 Z3237 63),Z4490⟩,⟨⟨Z1356,Z5967,Z1356,Z1356⟩,⟨(R u113 Z2577 113),Z7374,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3498,(R (R Z4777 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4788 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1388 u92 92),Z5995,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2610 49),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5125 u78 78),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R (R Z6394 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2847 127),(R (R Z7560 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩,⟨⟨(R Z885 u26 26),Z5340,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1975 102),(R (R Z6797 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3096,Z7759,Z3096,Z3096⟩,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R Z2343 u111 111),Z7177,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3247 63),Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4847 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1470,Z6071,Z1470,Z1470⟩,⟨(R u36 Z2666 36),(R (R Z7497 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3613⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z5190 u78 78) u120 120),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u36 Z1727 36),Z6503,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2953 113),Z7618,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩,⟨⟨Z951,Z5372,Z951,Z951⟩,⟨Z2137,Z6843,Z2137,Z2137⟩,⟨(R u63 Z3128 63),Z7811,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4234⟩,⟨⟨Z1121,Z5652,Z1121,Z1121⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7213 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4893 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,Z6219,Z1504,Z1504⟩,⟨(R u113 Z2727 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3654⟩,⟨⟨(R Z694 u10 10),Z5236,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u36 Z1828 36),Z6611,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2992,(R Z7684 u92 92),Z2992,Z2992⟩,Z3881⟩,⟨⟨Z984,Z5432,Z984,Z984⟩,⟨Z2212,Z6935,Z2212,Z2212⟩,⟨Z3197,Z7849,Z3197,Z3197⟩,Z4318⟩,⟨⟨(R Z1177 u88 88),(R Z5736 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2531 113),Z7267,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z261,(R Z5082 u78 78),Z261,Z261⟩,⟨(R u90 Z1539 90),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2788,(R (R Z7536 u24 24) u88 88),Z2788,Z2788⟩,Z3716⟩,⟨⟨(R u79 Z749 79),(R (R Z5289 u103 103) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6705,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3056 127),Z7722,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z1037,(R Z5482 u103 103),Z1037,Z1037⟩,⟨(R u112 Z2274 112),(R Z6977 u92 92),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3223,Z4448⟩,⟨⟨(R u90 (R u74 Z1324 74) 90),(R (R Z5840 u106 106) u120 120),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u49 Z2549 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460,(R Z4728 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4797 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1393,Z6015,Z1393,Z1393⟩,⟨(R u113 Z2624 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩,⟨⟨Z512,(R Z5136 u78 78),Z512,Z512⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z6402 u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7564 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3814⟩,⟨⟨(R Z889 u26 26),Z5346,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2002 u40 40),(R (R Z6803 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3108,Z7763,Z3108,Z3108⟩,(R Z4168 u78 78)⟩,⟨⟨Z1084,Z5602,Z1084,Z1084⟩,⟨Z2348,(R (R Z7188 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3252 127),(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4853 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1481,Z6087,Z1481,Z1481⟩,⟨Z2688,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2688,Z2688⟩,Z3617⟩,⟨⟨Z618,Z5195,Z618,Z618⟩,⟨(R u36 Z1770 36),Z6539,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2961,(R Z7642 u92 92),Z2961,Z2961⟩,Z3860⟩,⟨⟨Z964,(R Z5395 u103 103),Z964,Z964⟩,⟨Z2142,Z6853,Z2142,Z2142⟩,⟨(R u127 Z3153 127),Z7834,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4266⟩,⟨⟨(R Z1126 u88 88),Z5662,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u49 Z2510 49),(R Z7228 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5058 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1514,(R (R Z6238 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u113 Z2743 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩,⟨⟨(R u15 Z726 15),Z5246,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1838 36),Z6659,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u90 Z3004 90),Z7691,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3885⟩,⟨⟨Z999,Z5443,Z999,Z999⟩,⟨Z2218,(R (R Z6948 u24 24) u88 88),Z2218,Z2218⟩,Z3208,(R Z4342 u106 106)⟩,⟨⟨Z1235,(R Z5744 u120 120),Z1235,Z1235⟩,⟨(R u113 Z2535 113),Z7290,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z5087 u78 78),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2798 102),(R (R Z7542 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3722⟩,⟨⟨(R u15 Z760 15),(R Z5296 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1958 102),Z6728,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3063 127),Z7728,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z1053,(R Z5487 u103 103),Z1053,Z1053⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,Z3227,Z4466⟩,⟨⟨(R u90 (R u74 Z1334 74) 90),(R (R Z5851 u106 106) u120 120),(R u90 (R u74 Z1334 74) 90),(R u90 (R u74 Z1334 74) 90)⟩,⟨(R u113 Z2569 113),Z7343,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465,(R (R Z4756 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4806 u72 72) u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1412,Z6039,Z1412,Z1412⟩,⟨(R u113 Z2635 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),(R Z5146 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6470 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),Z7582,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3827⟩,⟨⟨(R Z913 u66 66),(R Z5360 u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z2105,(R Z6820 u92 92),Z2105,Z2105⟩,⟨(R Z3119 u92 92),Z7783,(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R (R Z4180 u78 78) u120 120)⟩,⟨⟨Z1094,(R Z5626 u103 103),Z1094,Z1094⟩,⟨Z2367,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2367,Z2367⟩,(R u127 Z3257 127),(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4858 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1494,(R (R Z6178 u24 24) u88 88),Z1494,Z1494⟩,⟨(R Z2697 u100 100),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3632⟩,⟨⟨(R u15 Z634 15),(R Z5201 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6559,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2977,(R Z7649 u92 92),Z2977,Z2977⟩,Z3864⟩,⟨⟨Z969,(R Z5402 u106 106),Z969,Z969⟩,⟨Z2150,Z6878,Z2150,Z2150⟩,⟨(R u127 Z3166 127),Z7839,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4288 u106 106)⟩,⟨⟨Z1141,(R Z5692 u106 106),Z1141,Z1141⟩,⟨(R u49 Z2518 49),(R Z7237 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u112 Z3300 112) 127),(R Z4650 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5066 u78 78) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1522 u26 26),Z6287,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2753,(R (R Z7525 u24 24) u88 88),Z2753,Z2753⟩,Z3680⟩,⟨⟨(R u15 Z731 15),Z5257,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6679,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z7696,Z3018,Z3018⟩,(R Z3982 u72 72)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5456 u103 103),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2238 u111 111),(R (R Z6953 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3212,Z4365⟩,⟨⟨(R u90 Z1262 90),Z5752,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2540 113),Z7305,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5094 u78 78) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2808 63),(R (R Z7552 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5304 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6760,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3084,Z7737,Z3084,Z3084⟩,(R Z4126 u78 78)⟩,⟨⟨Z1063,(R Z5493 u106 106),Z1063,Z1063⟩,⟨Z2319,Z7006,Z2319,Z2319⟩,(R u63 Z3233 63),(R Z4484 u103 103)⟩,⟨⟨Z1344,(R Z5866 u120 120),Z1344,Z1344⟩,⟨(R u113 Z2573 113),Z7357,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3493,(R (R Z4767 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4826 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1453,(R (R Z6047 u24 24) u88 88),Z1453,Z1453⟩,⟨(R u36 Z2653 36),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3591⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5175 u78 78) u106 106) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6483 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2940 113),Z7592,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩,⟨⟨Z941,(R Z5366 u106 106),Z941,Z941⟩,⟨(R (R Z2131 u73 73) u106 106),Z6835,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R Z3123 u92 92),Z7790,(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4190⟩,⟨⟨Z1109,(R Z5637 u106 106),Z1109,Z1109⟩,⟨(R u102 Z2382 102),(R (R Z7209 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3264,Z4552⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4883 u72 72) u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1499,Z6199,Z1499,Z1499⟩,⟨(R u49 Z2705 49),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3641⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z5207,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u36 Z1821 36),Z6579,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2988 u26 26),(R Z7666 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3875⟩,⟨⟨Z974,(R Z5415 u120 120),Z974,Z974⟩,⟨Z2192,Z6906,Z2192,Z2192⟩,⟨Z3186,Z7845,Z3186,Z3186⟩,(R Z4302 u120 120)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5725 u103 103) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2527 113),Z7251,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3323,(R (R Z4662 u106 106) u120 120)⟩⟩,⟨⟨⟨Z244,(R Z5075 u78 78),Z244,Z244⟩,⟨(R u90 Z1531 90),Z6311,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2777 u38 38),(R (R Z7529 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3697⟩,⟨⟨(R u15 Z739 15),(R Z5265 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1905 102),Z6691,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3045 127),Z7702,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4002 u72 72)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z5461 u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2244 36),(R (R Z6957 u24 24) u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3217,Z4426⟩,⟨⟨(R u90 Z1319 90),(R (R Z5822 u103 103) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2545 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3454,Z4706⟩⟩,⟨⟨⟨(R Z375 u40 40),(R Z5101 u78 78),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1606,(R (R Z6383 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u63 Z2820 63),(R (R Z7556 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3747⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5319 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),(R (R Z6779 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3091,Z7754,Z3091,Z3091⟩,(R Z4144 u78 78)⟩,⟨⟨Z1071,(R Z5507 u120 120),Z1071,Z1071⟩,⟨Z2338,Z7030,Z2338,Z2338⟩,(R u63 Z3238 63),Z4492⟩,⟨⟨Z1357,(R (R Z5974 u24 24) u88 88),Z1357,Z1357⟩,⟨Z2594,Z7375,Z2594,Z2594⟩,Z3503,(R (R Z4781 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4791 u72 72) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1389 u92 92),Z5999,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2621 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩,⟨⟨(R u1 Z420 1),(R Z5127 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1631 u24 24),(R (R Z6395 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2850 127),(R (R Z7561 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩,⟨⟨(R Z886 u26 26),Z5341,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1989,(R (R Z6800 u24 24) u88 88),Z1989,Z1989⟩,⟨Z3097,Z7760,Z3097,Z3097⟩,(R (R Z4162 u78 78) u106 106)⟩,⟨⟨Z1081,(R Z5595 u120 120),Z1081,Z1081⟩,⟨(R Z2344 u111 111),Z7178,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3248 127),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4848 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1471,Z6078,Z1471,Z1471⟩,⟨(R u36 Z2667 36),(R (R Z7498 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3614⟩,⟨⟨(R u76 Z600 76),(R (R Z5191 u78 78) u120 120),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1737 u38 38),Z6514,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2955 113),Z7622,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩,⟨⟨Z952,(R (R Z5390 u103 103) u106 106),Z952,Z952⟩,⟨Z2138,Z6844,Z2138,Z2138⟩,⟨(R u63 Z3140 63),Z7814,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4250⟩,⟨⟨(R Z1123 u88 88),(R Z5656 u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z7214 u24 24) u88 88),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,(R u63 Z3271 63),(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4901 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1508,Z6222,Z1508,Z1508⟩,⟨(R u113 Z2731 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3658⟩,⟨⟨Z695,(R Z5240 u106 106),Z695,Z695⟩,⟨(R u36 Z1832 36),Z6615,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u90 Z2995 90),(R Z7685 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3882⟩,⟨⟨Z985,(R Z5435 u103 103),Z985,Z985⟩,⟨Z2214,Z6944,Z2214,Z2214⟩,⟨Z3199,Z7850,Z3199,Z3199⟩,Z4322⟩,⟨⟨(R Z1179 u88 88),(R Z5737 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2532 113),Z7278,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375,Z4674⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5083 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1541,(R (R Z6358 u24 24) u88 88),Z1541,Z1541⟩,⟨(R u102 Z2789 102),(R (R Z7537 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3718⟩,⟨⟨(R u79 Z751 79),(R Z5290 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6717 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3057 127),Z7724,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1046,(R Z5483 u103 103),Z1046,Z1046⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6979 u92 92),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3224,Z4450⟩,⟨⟨(R u90 (R u74 Z1331 74) 90),(R Z5841 u106 106),(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R u49 Z2550 49),(R Z7332 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3462,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4801 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1399,Z6019,Z1399,Z1399⟩,⟨(R u113 Z2632 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨(R u15 Z524 15),(R Z5137 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1659,Z6411,Z1659,Z1659⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7565 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3817⟩,⟨⟨(R u90 Z901 90),(R Z5349 u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2083,(R (R Z6804 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3111,Z7765,Z3111,Z3111⟩,(R Z4170 u78 78)⟩,⟨⟨Z1085,(R Z5605 u120 120),Z1085,Z1085⟩,⟨Z2354,Z7191,Z2354,Z2354⟩,(R u127 Z3253 127),Z4530⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4854 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1482,Z6091,Z1482,Z1482⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3618⟩,⟨⟨(R u15 Z619 15),Z5196,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1774 36),Z6547,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2965,(R Z7643 u92 92),Z2965,Z2965⟩,Z3861⟩,⟨⟨Z965,(R Z5397 u106 106),Z965,Z965⟩,⟨Z2144,Z6855,Z2144,Z2144⟩,⟨(R u127 Z3154 127),Z7835,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4270⟩,⟨⟨Z1127,(R Z5681 u103 103),Z1127,Z1127⟩,⟨(R u49 Z2511 49),(R Z7233 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3294 127),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5060 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1515,Z6255,Z1515,Z1515⟩,⟨(R u113 Z2744 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3666⟩,⟨⟨(R u15 Z727 15),Z5247,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6663,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u90 Z3006 90),Z7692,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3886⟩,⟨⟨Z1000,(R Z5446 u103 103),Z1000,Z1000⟩,⟨Z2229,(R (R Z6949 u24 24) u88 88),Z2229,Z2229⟩,Z3209,Z4350⟩,⟨⟨Z1247,Z5745,Z1247,Z1247⟩,⟨(R u113 Z2536 113),Z7291,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393,Z4688⟩⟩,⟨⟨⟨Z300,(R Z5089 u78 78),Z300,Z300⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6363 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2799 102),(R (R Z7543 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3724⟩,⟨⟨(R u15 Z761 15),(R Z5297 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1959 102),(R (R Z6750 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3068,Z7729,Z3068,Z3068⟩,(R Z4046 u72 72)⟩,⟨⟨Z1057,(R Z5488 u106 106),Z1057,Z1057⟩,⟨Z2300,Z6992,Z2300,Z2300⟩,Z3228,Z4468⟩,⟨⟨(R (R u90 Z1336 90) u92 92),(R Z5852 u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u113 Z2570 113),Z7345,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3488,(R (R Z4757 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4810 u72 72) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6042,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2636 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5147 u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6475 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),Z7584,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩,⟨⟨Z917,Z5361,Z917,Z917⟩,⟨Z2107,(R Z6824 u92 92),Z2107,Z2107⟩,⟨(R Z3120 u92 92),Z7784,(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4184 u78 78)⟩,⟨⟨Z1095,(R (R Z5629 u103 103) u120 120),Z1095,Z1095⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7204 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3259 127),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1495,(R (R Z6179 u24 24) u88 88),Z1495,Z1495⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R (R Z7507 u24 24) u88 88) u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),Z5202,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6563,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2979,(R Z7655 u92 92),Z2979,Z2979⟩,Z3866⟩,⟨⟨Z970,(R Z5405 u120 120),Z970,Z970⟩,⟨Z2153,Z6880,Z2153,Z2153⟩,⟨Z3175,Z7841,Z3175,Z3175⟩,Z4290⟩,⟨⟨Z1142,Z5700,Z1142,Z1142⟩,⟨(R u49 Z2524 49),Z7244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5070 u78 78) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1527 90),(R (R Z6294 u24 24) u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2764,(R (R Z7526 u24 24) u88 88),Z2764,Z2764⟩,Z3683⟩,⟨⟨(R u15 Z732 15),(R Z5260 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z6683,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),Z7699,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3986 u72 72)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z5457 u106 106),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2240 u111 111),(R (R Z6954 u24 24) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3214,Z4366⟩,⟨⟨(R u90 Z1265 90),(R (R Z5817 u103 103) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2541,(R (R Z7307 u24 24) u88 88),Z2541,Z2541⟩,Z3399,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5095 u78 78) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6371 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z7553 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3742⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6761,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3085,Z7738,Z3085,Z3085⟩,(R Z4130 u78 78)⟩,⟨⟨Z1065,(R Z5500 u120 120),Z1065,Z1065⟩,⟨Z2327,Z7022,Z2327,Z2327⟩,(R u63 Z3234 63),(R Z4486 u106 106)⟩,⟨⟨Z1349,Z5955,Z1349,Z1349⟩,⟨(R u113 Z2574 113),Z7359,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3495,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4827 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1456,(R Z6054 u92 92),Z1456,Z1456⟩,⟨(R u36 Z2661 36),(R (R Z7490 u24 24) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3594⟩,⟨⟨(R u79 Z556 79),(R (R Z5176 u78 78) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6487 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2943 113),Z7596,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩,⟨⟨Z948,Z5367,Z948,Z948⟩,⟨(R (R Z2133 u73 73) u106 106),Z6836,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z3124,Z7791,Z3124,Z3124⟩,Z4202⟩,⟨⟨Z1110,(R Z5640 u120 120),Z1110,Z1110⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z7210 u24 24) u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,(R u63 Z3265 63),(R (R Z4622 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1500,Z6203,Z1500,Z1500⟩,⟨(R u49 Z2706 49),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨Z691,(R Z5214 u103 103),Z691,Z691⟩,⟨(R u36 Z1822 36),Z6587,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2989 u26 26),(R Z7673 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3878⟩,⟨⟨Z978,(R Z5416 u120 120),Z978,Z978⟩,⟨Z2193,Z6915,Z2193,Z2193⟩,⟨Z3194,Z7846,Z3194,Z3194⟩,(R Z4303 u120 120)⟩,⟨⟨Z1167,(R (R Z5729 u103 103) u120 120),Z1167,Z1167⟩,⟨(R u113 Z2528 113),Z7252,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3324,(R (R Z4663 u106 106) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5077 u78 78),Z247,Z247⟩,⟨(R u90 Z1533 90),Z6319,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2778 u38 38),(R (R Z7530 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),Z5266,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),Z6695,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3049 127),Z7704,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4006 u72 72)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z5462,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2245,(R (R Z6958 u24 24) u88 88),Z2245,Z2245⟩,Z3218,(R Z4438 u103 103)⟩,⟨⟨(R u90 (R u74 Z1320 74) 90),(R Z5823 u103 103),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u49 Z2546 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3455,Z4708⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R Z5116 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1627 u24 24),(R (R Z6386 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2821 63),(R (R Z7557 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5320 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3092,Z7755,Z3092,Z3092⟩,(R Z4146 u78 78)⟩,⟨⟨Z1072,Z5508,Z1072,Z1072⟩,⟨Z2339,Z7031,Z2339,Z2339⟩,(R u63 Z3239 63),Z4494⟩,⟨⟨Z1361,(R Z5982 u92 92),Z1361,Z1361⟩,⟨(R u49 Z2597 49),Z7383,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3517,(R Z4782 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4792 u72 72) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1390 u92 92),Z6007,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2622 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3538⟩,⟨⟨(R u1 Z423 1),(R (R Z5131 u78 78) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6398 u24 24) u88 88),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7562 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3810⟩,⟨⟨Z887,(R Z5344 u103 103),Z887,Z887⟩,⟨(R Z1999 u40 40),(R (R Z6801 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3099,Z7761,Z3099,Z3099⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨Z1082,Z5597,Z1082,Z1082⟩,⟨(R Z2345 u111 111),Z7184,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3249 127),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4851 u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1478,Z6079,Z1478,Z1478⟩,⟨Z2669,(R (R Z7499 u24 24) u88 88),Z2669,Z2669⟩,Z3615⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z5192 u78 78),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6515,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u113 Z2956 113),(R Z7638 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3858⟩,⟨⟨Z961,(R Z5392 u103 103),Z961,Z961⟩,⟨Z2139,Z6845,Z2139,Z2139⟩,⟨(R u127 Z3151 127),Z7816,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4254⟩,⟨⟨(R Z1124 u88 88),(R Z5660 u120 120),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7218,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,(R u63 Z3273 63),(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4902 u72 72) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1509,Z6223,Z1509,Z1509⟩,⟨(R u113 Z2733 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩,⟨⟨(R Z696 u10 10),(R Z5244 u120 120),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u36 Z1833 36),Z6619,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u90 Z2998 90),(R Z7687 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3883⟩,⟨⟨Z986,(R Z5440 u120 120),Z986,Z986⟩,⟨Z2215,(R (R Z6946 u24 24) u88 88),Z2215,Z2215⟩,⟨Z3200,Z7851,Z3200,Z3200⟩,Z4326⟩,⟨⟨(R Z1180 u88 88),(R Z5740 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2533 113),Z7284,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378,Z4676⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5085 u78 78) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1544 90),(R (R Z6359 u24 24) u88 88),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u102 Z2796 102),(R (R Z7538 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3719⟩,⟨⟨(R u79 Z752 79),(R Z5292 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6721,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3061 127),Z7726,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1048,(R (R Z5485 u103 103) u120 120),Z1048,Z1048⟩,⟨(R u76 Z2278 76),(R Z6981 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3225,Z4452⟩,⟨⟨(R u90 Z1332 90),(R (R Z5844 u106 106) u120 120),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2551 49),(R Z7333 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3463,(R (R Z4752 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4802 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1401,Z6023,Z1401,Z1401⟩,⟨(R u113 Z2633 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨(R u15 Z529 15),(R (R Z5141 u78 78) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6450 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7566 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u90 Z905 90),Z5350,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2084,(R (R Z6805 u24 24) u88 88),Z2084,Z2084⟩,⟨Z3114,Z7768,Z3114,Z3114⟩,(R Z4172 u78 78)⟩,⟨⟨Z1086,Z5607,Z1086,Z1086⟩,⟨Z2355,Z7200,Z2355,Z2355⟩,(R u127 Z3254 127),Z4532⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4856 u72 72) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1490,Z6095,Z1490,Z1490⟩,⟨(R Z2695 u120 120),(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3619⟩,⟨⟨(R u15 Z621 15),Z5197,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1791,Z6551,Z1791,Z1791⟩,⟨Z2968,(R Z7646 u92 92),Z2968,Z2968⟩,Z3862⟩,⟨⟨Z966,(R (R Z5400 u106 106) u120 120),Z966,Z966⟩,⟨Z2147,Z6870,Z2147,Z2147⟩,⟨(R u127 Z3163 127),Z7836,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4282 u103 103)⟩,⟨⟨(R Z1128 u88 88),(R (R Z5690 u106 106) u120 120),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u49 Z2514 49),(R Z7235 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 (R u112 Z3296 112) 127),(R Z4646 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5061 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,Z6275,Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩,⟨⟨(R u15 Z728 15),(R Z5255 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6670,Z1871,Z1871⟩,⟨(R u90 Z3009 90),Z7693,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3951⟩,⟨⟨Z1006,(R Z5451 u120 120),Z1006,Z1006⟩,⟨(R Z2236 u111 111),(R (R Z6950 u24 24) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3210,(R Z4358 u120 120)⟩,⟨⟨(R Z1259 u26 26),(R Z5750 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2537 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394,Z4690⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5090 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2801 u120 120),(R (R Z7544 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3733⟩,⟨⟨(R u15 Z766 15),(R Z5300 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6754,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3071,Z7731,Z3071,Z3071⟩,(R Z4048 u72 72)⟩,⟨⟨Z1058,(R (R Z5491 u106 106) u120 120),Z1058,Z1058⟩,⟨Z2301,Z6996,Z2301,Z2301⟩,Z3229,Z4470⟩,⟨⟨Z1341,Z5855,Z1341,Z1341⟩,⟨(R u113 Z2571 113),Z7349,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3489,(R (R (R Z4765 u72 72) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4811 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1447,Z6043,Z1447,Z1447⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3581⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5166 u78 78) u103 103),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6479 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2927 49),Z7588,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3829⟩,⟨⟨Z922,Z5362,Z922,Z922⟩,⟨Z2108,Z6829,Z2108,Z2108⟩,⟨(R Z3121 u92 92),Z7786,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4186 u78 78)⟩,⟨⟨Z1096,(R (R Z5635 u106 106) u120 120),Z1096,Z1096⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R Z7205 u24 24) u88 88),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u127 Z3261 127),Z4548⟩⟩,⟨⟨⟨Z139,(R (R (R Z4880 u72 72) u103 103) u120 120),Z139,Z139⟩,⟨Z1496,(R Z6186 u92 92),Z1496,Z1496⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R Z5205 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1817 u103 103),Z6566,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2986,(R Z7662 u92 92),Z2986,Z2986⟩,Z3873⟩,⟨⟨Z972,Z5406,Z972,Z972⟩,⟨(R Z2159 u10 10),Z6902,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3177,Z7842,Z3177,Z3177⟩,Z4292⟩,⟨⟨(R Z1150 u24 24),(R Z5706 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2525 113),Z7246,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5071 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1528,(R (R Z6295 u24 24) u88 88),Z1528,Z1528⟩,⟨Z2768,(R (R Z7527 u24 24) u88 88),Z2768,Z2768⟩,Z3684⟩,⟨⟨(R u15 Z734 15),(R Z5261 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6685,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),Z7700,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3991 u72 72)⟩,⟨⟨(R Z1019 u88 88),Z5458,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2241 u111 111),(R (R Z6955 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3215,Z4367⟩,⟨⟨(R u90 Z1268 90),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451,Z4702⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5099 u78 78) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z7554 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6765 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3086,Z7740,Z3086,Z3086⟩,(R Z4138 u78 78)⟩,⟨⟨Z1069,Z5501,Z1069,Z1069⟩,⟨Z2328,Z7026,Z2328,Z2328⟩,(R u63 Z3235 63),(R Z4488 u106 106)⟩,⟨⟨Z1355,Z5963,Z1355,Z1355⟩,⟨(R u113 Z2575 113),Z7360,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3496,(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4831 u72 72) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1464,Z6063,Z1464,Z1464⟩,⟨(R u36 Z2664 36),(R (R Z7491 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3595⟩,⟨⟨(R u79 Z557 79),(R (R Z5177 u78 78) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z6490 u92 92),Z1712,Z1712⟩,⟨(R u113 Z2946 113),Z7599,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨Z949,(R Z5370 u120 120),Z949,Z949⟩,⟨(R (R Z2134 u73 73) u106 106),Z6838,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u63 Z3126 63),Z7793,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4206⟩,⟨⟨Z1112,Z5645,Z1112,Z1112⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7211 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3266 63),(R (R Z4624 u103 103) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R (R Z4887 u72 72) u106 106),(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,⟨Z1502,Z6211,Z1502,Z1502⟩,⟨(R u49 Z2707 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R Z692 u10 10),Z5221,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u36 Z1826 36),Z6591,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2990 u26 26),(R Z7678 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3879⟩,⟨⟨Z979,Z5417,Z979,Z979⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,⟨Z3195,Z7847,Z3195,Z3195⟩,Z4305⟩,⟨⟨Z1171,(R Z5732 u106 106),Z1171,Z1171⟩,⟨(R u113 Z2529 113),Z7254,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3325,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨Z249,(R (R Z5080 u78 78) u103 103),Z249,Z249⟩,⟨Z1535,Z6330,Z1535,Z1535⟩,⟨(R Z2779 u38 38),(R (R Z7534 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),Z5267,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1923 u103 103),Z6697,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3050 127),Z7708,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4008 u72 72)⟩,⟨⟨Z1023,Z5463,Z1023,Z1023⟩,⟨(R u36 Z2250 36),Z6960,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3220,(R Z4442 u106 106)⟩,⟨⟨(R u90 Z1321 90),(R Z5827 u103 103),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2547 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3456,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5120 u78 78) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1628 u24 24),(R (R Z6387 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2823 63),(R (R Z7558 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5325,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),(R (R Z6795 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3094,Z7757,Z3094,Z3094⟩,(R Z4148 u78 78)⟩,⟨⟨Z1074,Z5587,Z1074,Z1074⟩,⟨Z2341,Z7035,Z2341,Z2341⟩,(R u63 Z3241 63),(R Z4502 u120 120)⟩,⟨⟨Z1364,(R Z5983 u92 92),Z1364,Z1364⟩,⟨(R u49 Z2598 49),Z7393,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3521,(R Z4784 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19713 ok19713)
