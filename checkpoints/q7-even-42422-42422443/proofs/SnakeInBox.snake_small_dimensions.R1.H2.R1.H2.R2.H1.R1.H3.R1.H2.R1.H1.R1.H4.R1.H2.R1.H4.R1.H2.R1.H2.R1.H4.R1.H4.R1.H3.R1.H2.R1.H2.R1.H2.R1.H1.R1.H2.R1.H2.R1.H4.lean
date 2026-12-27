import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s35448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 120959433146436) (lf 57349)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 136353669906516) (lf 1843407) (lf 1843407)) (node (lf 139104396091565) (lf 6567671468958578475016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731907719) (lf 3228009) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 9298023790048298139676) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711950551) (lf 9396019212) (lf 16711950551) (lf 16711950551)) (node (lf 13724936101522781798484) (lf 7231871351402665394188) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136297) (lf 8855392010868080934952) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 1004413778584485924) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 16375513108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832378013) (lf 963872585778118714) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 8043735274921919152174) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 6567806593440074252326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3195205) (lf 127558113624156) (lf 1335431)) (node (lf 6715398561535624495238) (lf 100065222246416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 8265096221399022469198) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 8117306057544056471560) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1062926485121916940) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618670227) (lf 837761900606865448) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550758555) (lf 8264961094718503436332) (lf 12550758555) (lf 12550758555)) (node (lf 1892581) (lf 882796792805621798) (lf 1892581) (lf 1892581)) (node (lf 16980549853) (lf 1098999263142838292) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269911) (lf 1116998271643877440) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 8855392018564662329398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 127550328922168) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260685) (lf 7748515307749944885286) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 990899676335603768) (lf 2483200005)) (node (lf 92919941079177) (lf 9150539902853831098384) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135158293) (lf 8855446081551400173658) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 127552476479496) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 3506557) (lf 10537279629) (lf 10537279629)) (node (lf 12282388627) (lf 9297933724652820332584) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057755) (lf 14965735444) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393833) (lf 9002893890470824935436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 927836092177694764) (lf 12282159239) (lf 12282159239)) (node (lf 16980074653) (lf 117659287601196) (lf 16980074653) (lf 16980074653)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 108862657576996) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 16107724912) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 117660629778496) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 909835982755938374) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 801734195918815274) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 8560235113882099269700) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 9297915703657241051164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672326) (lf 891817738707189768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 990868890009632780) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 8264979106917989695528) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733455517) (lf 134153237331988) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 990882084149297172) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 8855446056262632734764) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 14966997074) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 9002893903664964468772) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 1613965) (lf 8855419045659984740416) (lf 1613965) (lf 1613965)) (node (lf 68727060930605) (lf 1004423677276291154) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326247) (lf 115460666966066) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 90119) (lf 3473723) (lf 120959567364166) (lf 90119)) (node (lf 56628540203047) (lf 6715371526736136437776) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974497) (lf 138552827412566) (lf 1974497) (lf 1974497)) (node (lf 16980484269) (lf 8707493781512778776584) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342585993) (lf 3178861) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843413) (lf 882782499154460684) (lf 1843413) (lf 1843413)) (node (lf 139104664576213) (lf 9002758782482003574796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 720655664502898824) (lf 13087506460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1405189058262908968) (lf 9150593959243499175976) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12987084341976450695200) (lf 990896932388569124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 127550328602644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 1135009371618508858) (lf 270351) (lf 270351)) (node (lf 1459212463387459588) (lf 7822257256844736544822) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870068535266164902) (lf 1062972119552196658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 11140530214) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3342661) (lf 134155988795496) (lf 1597579)) (node (lf 8486322024707295297670) (lf 105562780467216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 9298122896727891165262) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 91268592222216) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 6420241649148895789096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139035) (lf 90166329114644) (lf 138003542139035) (lf 138003542139035)) (node (lf 7986667575) (lf 120955675049996) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 954855485616750627) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 7896044227642150830124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 8707610890496253411364) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 13825761358) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 8265123229802647207990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 134155384815672) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408145) (lf 9002956955159259398182) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 1062960569982206008) (lf 11074084997)) (node (lf 92919873962120) (lf 8855446040869469945872) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327135043605) (lf 9298276037806919712880) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 1044909887320424456) (lf 17248952553) (lf 17248952553))) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 8264925063722461151272) (lf 16308920467) (lf 16308920467)) (node (lf 68725718605853) (lf 122608834625556) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515496) (lf 8117513225325939146764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10738647176) (lf 1008900885470511148) (lf 10738647176) (lf 10738647176)) (node (lf 12953428125) (lf 138550008840236) (lf 12953428125) (lf 12953428125)) (node (lf 7047258149) (lf 12819251250) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 127554355527716) (lf 2056383) (lf 2056383))) (node (node (lf 15100813469) (lf 16912449603) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 136352327729216) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1062958370959122502) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 8707746001783609655338) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9003056050843736145988) (lf 13355835527)) (node (lf 129204361732267) (lf 7084333436405832597532) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134471) (lf 990866691188293640) (lf 14430134471) (lf 14430134471)) (node (lf 16846315699) (lf 6272631652368769122316) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 13087408144) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 8265006128515753967656) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 12819136548) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 945847186716147732) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 12215148598) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 15570108479) (lf 15369543845) (lf 15369543845)) (node (lf 8657969217) (lf 8117477209723059650596) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351717) (lf 1135023665269669972) (lf 1351717) (lf 1351717)) (node (lf 14832672909) (lf 9298167925027583557696) (lf 14832672909) (lf 14832672909)) (node (lf 13429788193594314407980) (lf 1099000918718709842) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 120959835799626) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429406352) (lf 138553095848026) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584210991) (lf 882780298318872584) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 15906218149) (lf 7822347314543632957468) (lf 15906218149) (lf 15906218149)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 139104933028053) (lf 7231889365801174908940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 95669054717996) (lf 67623924949035) (lf 67623924949035)) (node (lf 2105569) (lf 1062939679261450276) (lf 2105569) (lf 2105569)) (node (lf 16980599005) (lf 1044942872669356052) (lf 16980599005) (lf 16980599005))) (node (node (lf 188431) (lf 13087801408) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 113261912113206) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 108858027065400) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 120957419880486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1044932977064607794) (lf 1089541)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 8855419056655101018196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129856946281) (lf 93467615510536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 94569274638376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407790235) (lf 1564692) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130743) (lf 7231925394598193938444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678521843716) (lf 1134999476013858856) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953542829) (lf 105564659515436) (lf 12953542829) (lf 12953542829)) (node (lf 1892515) (lf 1062940778773078054) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 7305676355290286866468) (lf 1007711) (lf 1007711))) (node (node (lf 1826959) (lf 14362894422) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 945863680263340100) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522833) (lf 107763548586026) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 1062970465587003448) (lf 13221798021)) (node (lf 127554691580040) (lf 6346436651858344083484) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206611) (lf 1004392885984198664) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679251) (lf 8707809033486695284744) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 89619861889040) (lf 1140973579) (lf 1140973579)) (node (lf 1466533) (lf 7822239234749645635624) (lf 1466533) (lf 1466533)) (node (lf 68725718556701) (lf 122609640030228) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712130805) (lf 8707854071681992327180) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 1135001672419213347) (lf 6107144219) (lf 6107144219)) (node (lf 2072749) (lf 8265096202707324796972) (lf 2072749) (lf 2072749)) (node (lf 7852564549) (lf 13154115652) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 7748434241857140441124) (lf 1958111) (lf 1958111))) (node (node (lf 12953329809) (lf 963883580894396494) (lf 12953329809) (lf 12953329809)) (node (lf 1941707) (lf 8043735284817523802176) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 945866978798223434) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 9002920928561263624234) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 9003002015344788996178) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 7822239228152575868956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430036119) (lf 1099000913752653832) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867123) (lf 7305649320498383061004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 117659019165736) (lf 135801968418983) (lf 135801968418983)) (node (lf 9298167940976811344028) (lf 90166329278500) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846315739) (lf 458772) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 981884785264377910) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922720) (lf 105564793733166) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274535) (lf 15838576735) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 9002956954059747770404) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348921001831055364) (lf 1008926174237950042) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 119860592590926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177963) (lf 1062970465587028060) (lf 16175177963) (lf 16175177963)) (node (lf 3522863) (lf 14093533240) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 120960372670546) (lf 1335429)) (node (lf 127005875314855) (lf 7822194185559232315408) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 136355548954736) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 90169080578056) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 8855392004271011168284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 67626072694859) (lf 990896930777956364) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549861) (lf 8707628891700623392780) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 6863008545114027376684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 12819152934) (lf 942181) (lf 942181)) (node (lf 17249050861) (lf 990907372917112852) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319063) (lf 963875884313002048) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 122609640030264) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293449) (lf 801731996895559718) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 8560280139982768406578) (lf 4630585349)) (node (lf 31338833158153) (lf 136349106503696) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 9150666041026793046100) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200723052) (lf 107761266884616) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 95118293049483) (lf 3375485) (lf 95118293049483) (lf 95118293049483)) (node (lf 11289668611578869858322) (lf 8043555127638289121320) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029609626) (lf 97862910623764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 990868890009927692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237127) (lf 11543085091) (lf 1237127) (lf 1237127)) (node (lf 1532061) (lf 8855301941074556616748) (lf 1532061) (lf 1532061)) (node (lf 1990851) (lf 11409285162) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 9002776810074652622884) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 15033983072) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 138550948364346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 1062957271447494724) (lf 8255283307) (lf 8255283307)) (node (lf 3277077) (lf 120957688315946) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 8707755023276515573828) (lf 2617319431)) (node (lf 25841543503883) (lf 7822176177757792567324) (lf 25841543503883) (lf 25841543503883)) (node (lf 16443416773) (lf 1004400582565707784) (lf 16443416773) (lf 16443416773)) (node (lf 7718199347) (lf 738667307118788620) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 117658683621443) (lf 3154239499) (lf 3154239499)) (node (lf 16376021156) (lf 9297978760649094119464) (lf 16376021156) (lf 16376021156)) (node (lf 139103322218715) (lf 127550328922132) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114409) (lf 11006148628) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 11678277678) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8265105209906579554348) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 13557555274) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 1062939679261130788) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 9298113881832055013440) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930667) (lf 1062972121162809418) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 8707908131370195288106) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 1004393985764278284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 8707601870102859120652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 756694358065217564) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107989974220062870) (lf 136350717116456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 891802892548751396) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 14093533204) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875817996) (lf 12483584058) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 614467) (lf 116559910174766) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 16376389748) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 8707908128071660404772) (lf 17248952545) (lf 17248952545))) (node (node (lf 15369314469) (lf 1117015863829921888) (lf 15369314469) (lf 15369314469)) (node (lf 16040714439) (lf 138552290541646) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091621) (lf 1099008066416705644) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309875) (lf 16375513144) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3326265) (lf 127556503011396) (lf 90117)) (node (lf 30239724216359) (lf 7822122127965194256400) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974479) (lf 138552693194836) (lf 1974479) (lf 1974479)) (node (lf 16175177901) (lf 7231754255613330292744) (lf 16175177901) (lf 16175177901))) (node (node (lf 11342520455) (lf 3260777) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 113260167282716) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843415) (lf 801717705861644300) (lf 1843415) (lf 1843415)) (node (lf 13724936103172250566740) (lf 7748380185467472363532) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520417976457) (lf 878304192388087836) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 9150539916047970631720) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 945860936114782244) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 107756703383572) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832345229) (lf 981886984287633466) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 765703199876530214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3227973) (lf 129757136912476) (lf 1597575)) (node (lf 8486322024707362447522) (lf 8264961079325340647440) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 9150539936938691559502) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 8560027915313891016712) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 1062972117002059788) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 864783498371137576) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845856939) (lf 9150404810258172526636) (lf 16845856939) (lf 16845856939)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 16980484317) (lf 6272640672762163413028) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269903) (lf 1135012667535654947) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 9150539923744552026166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 129755190755384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 8707745999584586399782) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 1044942872669356088) (lf 4630683653)) (node (lf 128104447402149) (lf 9298113855443775946768) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327672045637) (lf 9150593986731289870426) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347177) (lf 129751499767816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611021453) (lf 3539325) (lf 11611021453) (lf 11611021453)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 107758515421204) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295481) (lf 8707754992490189996044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 954857689941966892) (lf 14429905047) (lf 14429905047)) (node (lf 1581229) (lf 123156845821996) (lf 1581229) (lf 1581229)) (node (lf 7315726437) (lf 1004418177033715754) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 111061680865316) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 16644595832) (lf 1319069) (lf 1319069)) (node (lf 13893197963) (lf 119859653066816) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1004418178912763974) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 882798990016839722) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 9002956971651933814852) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 6715389547731715719196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12617996332616565440534) (lf 1004411577682149384) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 1062926485121302540) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 9150422822457658785832) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 134155384815636) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 1098968476816801812) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 9150593961442522431532) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 14765514844) (lf 15906676901) (lf 15906676901)) (node (lf 8658034785) (lf 8117459195324550135844) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 1941725) (lf 9298140903429819285568) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314408036) (lf 1044950569250971730) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 120958225186866) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 129755660517446) (lf 155655)) (node (lf 56628540137479) (lf 7084306408210998558736) (lf 56628540137479) (lf 56628540137479)) (node (lf 1843345) (lf 123159932829786) (lf 1843345) (lf 1843345)) (node (lf 9298240007368016167084) (lf 9002641686692668473352) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 756683911430455428) (lf 3244397) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234445) (lf 131951865233436) (lf 11611234445) (lf 11611234445)) (node (lf 2040021) (lf 1004410478438940684) (lf 2040021) (lf 2040021)) (node (lf 16980549875) (lf 93467883945996) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 927831143905607708) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695592) (lf 9298167911833444024360) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 12987084341976450695200) (lf 990882084351082532) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 134148203675668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 12885426211) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 105565330604086) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1099000916571226162) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3162439) (lf 134156257230956) (lf 1335443)) (node (lf 1384489) (lf 7822284257551779889168) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 8265123242996786741326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 747672308692598792) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 6715389554328785485864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 122606552645652) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678521843730) (lf 954855485616971816) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 138001260044443) (lf 8264979109117012951084) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 990883183862710310) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 93469494558756) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 13826023502) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 9150593966940080570422) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 891820484734795844) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440913) (lf 8707908129171172032550) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 990907372917112888) (lf 13221568645)) (node (lf 127554691580068) (lf 9150593946049359642640) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832804051) (lf 860264503768612872) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837160) (lf 8117459179931387346952) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611119757) (lf 3473791) (lf 11611119757) (lf 11611119757)) (node (lf 133602945163411) (lf 6863008542915004121128) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 111057050353684) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515448) (lf 8707809035685718540300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1269787) (lf 1269787)) (node (lf 16980123821) (lf 7822347323339725979692) (lf 16980123821) (lf 16980123821)) (node (lf 7852630117) (lf 1564728) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 129753378816036) (lf 2023663) (lf 2023663))) (node (node (lf 1319057) (lf 16913031292) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 138551351017536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1062972120894373958) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 9002893906963499352106) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9003074065242245660740) (lf 11208417415)) (node (lf 129204227498123) (lf 95667980976156) (lf 129204227498123) (lf 129204227498123)) (node (lf 16577650899) (lf 1044909887320743944) (lf 16577650899) (lf 16577650899)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 9298023796645367906344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 11006631972) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 1098969576328445972) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 7822239238048180518958) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 9003074085041038983332) (lf 15570821224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657838145) (lf 9002920925262728740900) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773096719422698307588) (lf 981902377450422358) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906414733) (lf 9298239982621621616704) (lf 15906414733) (lf 15906414733)) (node (lf 13429788191944845590572) (lf 1044956072647655516) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408175) (lf 13153894456) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 127556905664586) (lf 1106053)) (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 945830694041583624) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 15906218125) (lf 8265069172313467502620) (lf 15906218125) (lf 15906218125)) (node (lf 51133398278219) (lf 909804096918732812) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980582645) (lf 7305676342096147333132) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 981874339434151964) (lf 3422773267) (lf 3422773267)) (node (lf 11584834533905444192282) (lf 7822203208151649861676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843361) (lf 1062972118612672548) (lf 1843361) (lf 1843361)) (node (lf 141304224719085) (lf 1098986069003108372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 927847087293972544) (lf 778263) (lf 778263)) (node (lf 14295801989) (lf 116560447045686) (lf 14295801989) (lf 14295801989)) (node (lf 62129454227497) (lf 122608834625592) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7748515314347014651954) (lf 872488965)) (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 9298140914424935563348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 7748398197666958622728) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 7600833269868454576168) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 778260) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 8707664920497642422284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 12953542813) (lf 7822284272944942678060) (lf 12953542813) (lf 12953542813)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 7748398213060121411620) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 14631067738) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 123157785346106) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465768) (lf 1004418178778546244) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178773) (lf 108863060230186) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882795696314450053) (lf 3539287) (lf 1098999263142838328) (lf 882795696314450053)) (node (lf 127554691563656) (lf 6715371533333206204444) (lf 127554691563656) (lf 127554691563656)) (node (lf 134704470319301) (lf 860280996443275272) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 9002956938666584981512) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 94568939282476) (lf 1140973575) (lf 1140973575)) (node (lf 2007219) (lf 7896026211044618059816) (lf 2007219) (lf 2007219)) (node (lf 12839492374438441861204) (lf 120959097602068) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712130793) (lf 9003001976861882023948) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127827) (lf 1135001675037114412) (lf 6107127827) (lf 6107127827)) (node (lf 2072733) (lf 8855392013067104190508) (lf 2072733) (lf 2072733)) (node (lf 7852564517) (lf 14966882372) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 8117369123332002562084) (lf 1958079) (lf 1958079))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 15100813457) (lf 15100813457)) (node (lf 1663117) (lf 8265096213702441074752) (lf 1663117) (lf 1663117)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 9002956957358282653738) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8707908158857985982556) (lf 1122313)) (node (lf 8633913991695816810658) (lf 9150404801462079504412) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 135804116164807) (lf 76972189450252) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 7748371178268217606156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 855784546461073558) (lf 119858042454056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794719) (lf 122606552809508) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 13153894420) (lf 16846315707) (lf 16846315707))) (node (node (lf 10477894764999764770828) (lf 1080963977066709046) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 7896071250339426730030) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 16375513151) (lf 7986798663) (lf 7986798663)) (node (lf 17249050817) (lf 8560280132286187012132) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348923200854310916) (lf 1080983768276009050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339913230) (lf 123159127523406) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 1098999268176199772) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162419) (lf 14764703800) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 127557442535506) (lf 1597573)) (node (lf 100617059360903) (lf 8264916043329066860560) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 138554572243056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 7231862342004387381256) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 9150539909450900865052) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104575551798932480008470554) (lf 990868890211549196) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980549845) (lf 9002776796880513089548) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 7084369473998944649260) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 14966636582) (lf 942183) (lf 942183)) (node (lf 17249050845) (lf 1044950569250865172) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319055) (lf 981890282822516800) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 138550679928886) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 120959097602104) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326217) (lf 8560090982201348735014) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 8707854092572713254962) (lf 1409392645)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 9298239993616737894484) (lf 51132995624981) (lf 51132995624981)) (node (lf 1657395039200723048) (lf 111059801817096) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 8264916056523206393896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 122607492284436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 1062926485121597452) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499287) (lf 11544059948) (lf 1499287) (lf 1499287)) (node (lf 2072763) (lf 9150449846254446313516) (lf 2072763) (lf 2072763)) (node (lf 1990819) (lf 801734198536060970) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 97867541135396) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 16107044899) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 8265105217603160948794) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 127554758180906) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 8560199085085080240196) (lf 4764803079)) (node (lf 32438613270539) (lf 8043537106642709839900) (lf 32438613270539) (lf 32438613270539)) (node (lf 1098999269653364932) (lf 74773166489608) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 9395404812) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 7084387486198430908456) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 129755190755348) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018089) (lf 90163711868948) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 11677491246) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 9150548925446248644652) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 13556768842) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 7748515306650433257508) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 963886879429279828) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 8855401031261475225664) (lf 14832722061) (lf 14832722061)) (node (lf 62129722712109) (lf 1099000918181838922) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162407) (lf 9003074050948594499626) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3342691) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 8043645193033766928412) (lf 1417261) (lf 1417261)) (node (lf 15101255893) (lf 860280996711710732) (lf 15101255893) (lf 15101255893)) (node (lf 13724936103172250681444) (lf 9002749775282748817420) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784712) (lf 774708756574732316) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1004411579561197604) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 14764703764) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361549) (lf 13087752250) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 105015306289202) (lf 15638257863) (lf 15638257863)) (node (lf 17248952513) (lf 9003056033251550101540) (lf 17248952513) (lf 17248952513))) (node (node (lf 11611185285) (lf 1135030262339436640) (lf 11611185285) (lf 11611185285)) (node (lf 13893165199) (lf 119860995244116) (lf 13893165199) (lf 13893165199)) (node (lf 16175177957) (lf 630578715964833800) (lf 16175177957) (lf 16175177957)) (node (lf 3424567) (lf 108864805060676) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 129755526299716) (lf 155653)) (node (lf 30239321546759) (lf 8264843985735028801552) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695889) (lf 123159664394326) (lf 1695889) (lf 1695889)) (node (lf 16980484325) (lf 7748263089678137262088) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 11611234469) (lf 116558702215196) (lf 11611234469) (lf 11611234469)) (node (lf 2040023) (lf 1004400582834143244) (lf 2040023) (lf 2040023)) (node (lf 139104933028083) (lf 8560036924712169029644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940489) (lf 864780749122306076) (lf 9731940489) (lf 9731940489)) (node (lf 1405158271937331240) (lf 9298113868637915480104) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1585337444088922204) (lf 945846088077295652) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14020102025499227619420) (lf 115454224302100) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990879889489084556) (lf 1008908582051905594) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1004418177570586674) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 8707628905994274553894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3260741) (lf 134155183489116) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9150404794865009737744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410819158163) (lf 9298113889528636407886) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943791) (lf 8707601867903835865096) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 9298167905236374257692) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 1098983321835044876) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 11275624488) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845856923) (lf 9297978762848117375020) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 1004411579695415334) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 91270471270436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 1135012670153392192) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 9298113876334496874550) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 129749620613176) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326221) (lf 9002893904764476096550) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 1062957271447273528) (lf 4630814725)) (node (lf 128104447402121) (lf 8265105194513416765456) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177961) (lf 134149546344456) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 95668786282536) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605909) (lf 122608700391444) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077753) (lf 8117477196528920117260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237129) (lf 963864889196724268) (lf 1237129) (lf 1237129)) (node (lf 1581213) (lf 131952938975276) (lf 1581213) (lf 1581213)) (node (lf 7852597349) (lf 1062942977796333610) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 115459727441956) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 16912449571) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 123158187999296) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 990900776048754758) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 1062942977796014122) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 9003002007648207601732) (lf 13355786375)) (node (lf 102816082665643) (lf 94568469331996) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856248672278) (lf 909801897895477256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 1098955282677137420) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 105564391079976) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 747687704472633380) (lf 14832853149) (lf 14832853149)) (node (lf 8255332443) (lf 11140382740) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 9298167914032467279916) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 14764728412) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 8707755005684329529380) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 1080980469741125716) (lf 1400995) (lf 1400995)) (node (lf 1810573) (lf 8855446067257749012544) (lf 1810573) (lf 1810573)) (node (lf 110016824881924623630630956) (lf 1062964968028889170) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 127555295051826) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 134153707094086) (lf 155659)) (node (lf 88859811120685952419553314) (lf 92368640737296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1974417) (lf 131956025983066) (lf 1974417) (lf 1974417)) (node (lf 1957999) (lf 738665108095533064) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3260781) (lf 1138699) (lf 1138699)) (node (lf 15906218155) (lf 136349911810076) (lf 15906218155) (lf 15906218155)) (node (lf 2040033) (lf 891817738975625228) (lf 2040033) (lf 2040033)) (node (lf 16443662549) (lf 6567806579146423091212) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 927848736091652124) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 1044940127917113380) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980599029) (lf 945863679390810132) (lf 16980599029) (lf 16980599029))) (node (node (lf 221199) (lf 12886237248) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 7822284278442500816950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 107758515421240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3211591) (lf 945853783786061874) (lf 1597587)) (node (lf 31338833174565) (lf 8265006115321614434320) (lf 31338833174565) (lf 31338833174565)) (node (lf 8043744303020015894674) (lf 8855401042256591503444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 8117315064743311228936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 6862963506918730334248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 91265840758804) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 129751768203276) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243039678052057092) (lf 1008898686447255592) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227823600260169882) (lf 9150422824656682041388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 765702100364902436) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 14228414548) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 105565599039546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 1004411581708681284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457297) (lf 97867943788586) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3342675) (lf 1044950569250865208) (lf 11074117765)) (node (lf 1044928033423917192) (lf 9150666003643397701648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916741) (lf 74773166194696) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 8117477194329896861704) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213598867) (lf 7084369471799921393704) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 115461539381268) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259417144) (lf 9002956940865608237068) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378251) (lf 1080958479508570156) (lf 1946378251) (lf 1946378251)) (node (lf 16980123805) (lf 8265069181109560524844) (lf 16980123805) (lf 16980123805)) (node (lf 7315693637) (lf 1826872) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 134151425392676) (lf 2023647) (lf 2023647))) (node (node (lf 1581217) (lf 954876381639639118) (lf 1581217) (lf 1581217)) (node (lf 1663173) (lf 7896134310629814681664) (lf 1663173) (lf 1663173)) (node (lf 16040943787) (lf 1099000917913403462) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 8707755008982864412714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8560280153176907939914) (lf 13355901063)) (node (lf 129205167055019) (lf 7084369465202851627036) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134423) (lf 1062954524547579912) (lf 14430134423) (lf 14430134423)) (node (lf 9224480056519836713138) (lf 738667308461096972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 954870333050617872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 113260972589096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 1004400584444756004) (lf 16980353237) (lf 16980353237)) (node (lf 16980599003) (lf 11408850964) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 13087719478) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 15571083368) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 8117513238520078680100) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348923201055662114) (lf 1080981569252753494) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1062970471896088716) (lf 116562057658446) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788193594314358828) (lf 1044956066809110620) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457327) (lf 13288128568) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 129755928952906) (lf 1138821)) (node (lf 127005338443943) (lf 7084324422609508073488) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 136354475212896) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 990866690986377224) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 8043735265026314502172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 67626206978123) (lf 945860934504169484) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114405) (lf 8117333081340843999244) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909034) (lf 8264925065921484406828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843877) (lf 1099000915631702052) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 990902974870536212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 954868685058244672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 123157516910646) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 111057050353720) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 8707746006181656166450) (lf 1409359877)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242088) (lf 97865662087176) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 32439284424723) (lf 7822194198753371848744) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 1826836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 882782497342423052) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 837764099630121004) (lf 5838921751) (lf 5838921751)) (node (lf 16980123835) (lf 7896071249239915102252) (lf 16980123835) (lf 16980123835)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 8117333094534983532580) (lf 909407) (lf 909407))) (node (node (lf 1318945) (lf 14631329882) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 131953878499386) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621449384) (lf 990899676537126980) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195157) (lf 111062083518506) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1062977062656868408) (lf 1105927)) (node (lf 1400875) (lf 7084306414808068325404) (lf 1400875) (lf 1400875)) (node (lf 14832804037) (lf 12818907144) (lf 14832804037) (lf 14832804037)) (node (lf 7986896947) (lf 8707854069482969071624) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 105564055560256) (lf 3154255887) (lf 3154255887)) (node (lf 16443138213) (lf 8264961092519480180776) (lf 16443138213) (lf 16443138213)) (node (lf 12839366271999406669852) (lf 120952655151124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956283625) (lf 8707908114877520871436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 1135001672419401772) (lf 6107389979) (lf 6107389979)) (node (lf 16979959965) (lf 9150539918246993887276) (lf 16979959965) (lf 16979959965)) (node (lf 6778560549) (lf 13288333382) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 8560090981101837107236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15101075617) (lf 981897979403911246) (lf 15101075617) (lf 15101075617)) (node (lf 14832722117) (lf 8855392024062220468288) (lf 14832722117) (lf 14832722117)) (node (lf 9224444023324234301610) (lf 1044946171204460618) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 8707854088174666743850) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3228003) (lf 9003074085033454960744) (lf 22541129293831)) (node (lf 8633859947400709554314) (lf 102265050841116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211661586583) (lf 122604941901836) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867109) (lf 8117306059743079727116) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 1080953530431176720) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220161190) (lf 123156577386536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778331) (lf 882795693293994020) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 13288128532) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 16376127604) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 8707854084876131860516) (lf 17249018097) (lf 17249018097))) (node (node (lf 11611218085) (lf 1135026963804553306) (lf 11611218085) (lf 11611218085)) (node (lf 13893198023) (lf 131955220676686) (lf 13893198023) (lf 13893198023)) (node (lf 16980484331) (lf 1099000919389798492) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 15570108472) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 129756465823826) (lf 1138823)) (node (lf 127005875364007) (lf 9150359758868735950864) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 138555109113976) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 7305649318299359805448) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 9298113862040845713436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 1044912086343999500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547861) (lf 97865930522636) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 100067101294636) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 1004400584578973734) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 1098993765584617492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 1008911880586788928) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 8043735279319965663286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 120952655151160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 8707664934791293583398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 8707908135768241799218) (lf 2483134469)) (node (lf 57727112224777) (lf 8265069165716397735952) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 9298276022413756923988) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 115457848393736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357025861650) (lf 8855211866882985787432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 12818251796) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 7748515293456293724172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1761431) (lf 11543273516) (lf 1761431) (lf 1761431)) (node (lf 12550774941) (lf 113261241024556) (lf 12550774941) (lf 12550774941)) (node (lf 1597603) (lf 93464864161834) (lf 1597603) (lf 1597603)) (node (lf 2105583) (lf 11006312484) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 16107462768) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 113262583201856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 129753781469226) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 9002920942854914785348) (lf 4765048839)) (node (lf 58827831877675) (lf 8264898035527627112476) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 882810539452432392) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 882782497342128140) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 102265856147496) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 129749620613140) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410315284712) (lf 882795691481792532) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 13087653934) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 8265123224305089069100) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 14094426194) (lf 15638241445) (lf 15638241445)) (node (lf 8658067553) (lf 8560172045895129923620) (lf 8658067553) (lf 8658067553))) (node (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 1810629) (lf 9298122889031309770816) (lf 1810629) (lf 1810629)) (node (lf 68727060930661) (lf 990907379560972370) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 11945836594) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711868629) (lf 765688908842614796) (lf 16711868629) (lf 16711868629)) (node (lf 13724936103172250681428) (lf 6272640659568023879692) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1224996691971768328) (lf 878296495806578716) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558569) (lf 8043735271623384268840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 909832139095752740) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 15570108436) (lf 2072701) (lf 2072701))) (node (node (lf 14832345243) (lf 927843788759089210) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 122607492333618) (lf 15638257831) (lf 15638257831)) (node (lf 17248821441) (lf 9003074047650059616292) (lf 17248821441) (lf 17248821441))) (node (node (lf 15369347237) (lf 1135039058432458864) (lf 15369347237) (lf 15369347237)) (node (lf 16040714383) (lf 123159530176596) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 6051162634893771505672) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522871) (lf 111063828348996) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 134153572876356) (lf 548869)) (node (lf 56628540153895) (lf 9150287701274697891856) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079631) (lf 131955757547606) (lf 16175079631) (lf 16175079631)) (node (lf 15906676909) (lf 8117197971152999383048) (lf 15906676909) (lf 15906676909))) (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950549) (lf 122604942196748) (lf 16711950549) (lf 16711950549)) (node (lf 16712114419) (lf 8707610877302113878028) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715081) (lf 10940022812) (lf 10805715081) (lf 10805715081)) (node (lf 11511308769138242404392) (lf 8265123222106065813544) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1585320401457348640) (lf 1004418176631062564) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 14020102025499227553884) (lf 120952453529620) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270363) (lf 1080966176089964602) (lf 270363) (lf 270363)) (node (lf 1459221260487139394) (lf 102266795671606) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3293509) (lf 129757942218856) (lf 1335435)) (node (lf 8486322021408760414342) (lf 102264245534736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 8265105228598277226574) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040911055) (lf 9002749773083725561864) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 9298275991627431346204) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 1099000914021089292) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986798647) (lf 115458116829196) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891726479364) (lf 13087604776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816351084699) (lf 102266124582956) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 6567788577942053109796) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 1135012667535679552) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 8265105215404137693238) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 129757338239032) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375377) (lf 8707809049979369701414) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 1098986069003108408) (lf 9463472261)) (node (lf 128104447385737) (lf 8265123208911926280208) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952557) (lf 8117369107938839773192) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246853) (lf 3383707) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 7822203205952626606120) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294557) (lf 108858027065364) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621024313) (lf 9002920912068589207564) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1319049) (lf 981879287706239020) (lf 1319049) (lf 1319049)) (node (lf 2072769) (lf 136350985551916) (lf 2072769) (lf 2072769)) (node (lf 7047258181) (lf 1099000916034355242) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 120957285662756) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 16912769148) (lf 12953329821) (lf 12953329821)) (node (lf 14698504331) (lf 131954281152576) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 1044943972181205062) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 8560172049193664806954) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8707908145663846449220) (lf 11208351879)) (node (lf 96218878664843) (lf 7822194192156302082076) (lf 96218878664843) (lf 96218878664843)) (node (lf 12618104422856248573974) (lf 1004418174752014344) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315731) (lf 6125057699778824273932) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 7822284270745919422504) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 1004393987374891044) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 882796790993436692) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 12214255651) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 9298276000423524368428) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 14967079004) (lf 16443547813) (lf 16443547813)) (node (lf 8657969249) (lf 9002902910864219226148) (lf 8657969249) (lf 8657969249))) (node (node (lf 1466531) (lf 1080980471888609364) (lf 1466531) (lf 1466531)) (node (lf 1941645) (lf 9150593972437638709312) (lf 1941645) (lf 1941645)) (node (lf 13429734148749317144620) (lf 1062972121699680338) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326251) (lf 129754318340146) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 115462277578826) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7822176171160722800656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079569) (lf 136354072559706) (lf 16175079569) (lf 16175079569)) (node (lf 7584211023) (lf 9126969352) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 11611185293) (lf 138548935098396) (lf 11611185293) (lf 11611185293)) (node (lf 136354475983060) (lf 1004411577950584844) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104933028069) (lf 765688906225369100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 954852741669879836) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 7084333445201925619756) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 1044925280483532836) (lf 1843421) (lf 1843421)) (node (lf 16980599021) (lf 990899676335603732) (lf 16980599021) (lf 16980599021))) (node (node (lf 778267) (lf 12885450816) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 8265006136212335362102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 122608700391480) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293443) (lf 111061815083046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 990889780730855474) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 113259361976336) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 7084324435803647606824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855771) (lf 122606686879764) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130775) (lf 134149814779916) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 1008913530189774888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581243) (lf 9297996777246626889772) (lf 1581243) (lf 1581243)) (node (lf 1892547) (lf 1044926379995160614) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 7231889378995314442276) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 14228676692) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 7896071256936496496698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 909834883244310596) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490065) (lf 11408965674) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 1098993765584617528) (lf 13221601413)) (node (lf 1044928033423917192) (lf 9298275985030361579536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16443416787) (lf 738665112055087112) (lf 16443416787) (lf 16443416787)) (node (lf 8255348851) (lf 8117513223126915891208) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 115455096930324) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554793) (lf 8560280119092047478796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 1116987276527599660) (lf 3959660571) (lf 3959660571)) (node (lf 1417373) (lf 8043735273822407524396) (lf 1417373) (lf 1417373)) (node (lf 7315693605) (lf 13154902084) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 7305712384087305895972) (lf 2023615) (lf 2023615))) (node (node (lf 1843361) (lf 954876383787122766) (lf 1843361) (lf 1843361)) (node (lf 1810635) (lf 8855365002464456196160) (lf 1810635) (lf 1810635)) (node (lf 16846250187) (lf 945866985240674378) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 8117477213021594533930) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8707854105766852788298) (lf 13356032135)) (node (lf 129204361715851) (lf 100066027552796) (lf 129204361715851) (lf 129204361715851)) (node (lf 16577650887) (lf 1062924286098661384) (lf 16577650887) (lf 16577650887)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 963859940119330832) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 116559507521576) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 105014366765092) (lf 14832803997) (lf 14832803997)) (node (lf 16980598971) (lf 11945787412) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 954870335600754742) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441222253865320480) (lf 7822257252446690033710) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274567) (lf 15839256684) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 8707809048879858073636) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274378863047984037892) (lf 1135024764781297750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 117661569302606) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1062970471157170268) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 13556596792) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 134153975529546) (lf 1204357)) (node (lf 100616656707719) (lf 94567664025616) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033483997203) (lf 138553498501216) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449927727) (lf 1062924286098046984) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 1004418175020449804) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114389) (lf 8560054939110678544396) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 9150368781461153497132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 765703202493775910) (lf 876645) (lf 876645)) (node (lf 17249050869) (lf 1062960569982205972) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319067) (lf 963875879145439267) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 131953610063926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 115455096930360) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8560235103986494619698) (lf 2483101701)) (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9298167936022699835476) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 9127264264) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 63225878470707) (lf 7895981175048344272936) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 105015306240020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 945832893065134092) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237139) (lf 864785697394393132) (lf 1237139) (lf 1237139)) (node (lf 1532077) (lf 8265006130714777223212) (lf 1532077) (lf 1532077)) (node (lf 1925283) (lf 12819185706) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 8560054952304818077732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 15033720928) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 136351925076026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227)) (node (lf 3227925) (lf 115460130095146) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1099005860212703288) (lf 1543577607)) (node (lf 32438747504683) (lf 92369446043676) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443482325) (lf 9127583752) (lf 16443482325) (lf 16443482325)) (node (lf 8255332435) (lf 9003001974662858768392) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 116561319460899) (lf 5301739535) (lf 5301739535)) (node (lf 2007205) (lf 8855256902879259574312) (lf 2007205) (lf 2007205)) (node (lf 15101305051) (lf 127556167467028) (lf 15101305051) (lf 15101305051)) (node (lf 17249018101) (lf 9003074034455920082956) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 11677319203) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697289372) (lf 9298113870836938735660) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15906709733) (lf 14966898758) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 990882084149461028) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1008919577168183374) (lf 1335331) (lf 1335331)) (node (lf 15906463941) (lf 9150539929242110165056) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 1062960569982378058) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 9003001993354556440618) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633913990596238000266) (lf 105563585773596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116066455) (lf 1004392886252634124) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 8560027917512914272268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224988445433233416) (lf 1134996725959720976) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161174) (lf 131952670539816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 1004410480049553444) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 13556596756) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 864793393975787578) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 581699) (lf 113261375242286) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463)) (node (lf 17249018049) (lf 9003001990056021557284) (lf 17249018049) (lf 17249018049))) (node (node (lf 11342749829) (lf 1080987066810892384) (lf 11342749829) (lf 11342749829)) (node (lf 13893197967) (lf 136353267253326) (lf 13893197967) (lf 13893197967)) (node (lf 15906726061) (lf 1062977062656868447) (lf 15906726061) (lf 15906726061)) (node (lf 3277107) (lf 15838576696) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 134154512400466) (lf 1204359)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020455122562727954) (lf 8043735292514105196622) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 7748371176069194350600) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 8265123215508996046876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 1062954524816015372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298276040563618513108) (lf 9395699724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 774711505823563816) (lf 14161436819) (lf 14161436819)) (node (lf 16845856947) (lf 7822239236948668891180) (lf 16845856947) (lf 16845856947)) (node (lf 106994141370981130044981282) (lf 122606687027238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 1062970465587003412) (lf 16980549869) (lf 16980549869))) (node (node (lf 1826977) (lf 1080969474624847936) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 8265096208204882935862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 127556167467064) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 1062940778772758566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 945863679390810168) (lf 4630618117)) (node (lf 57728185999369) (lf 8265096187314162008080) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 120955406614536) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940485) (lf 3473789) (lf 9731940485) (lf 9731940485)) (node (lf 12550856883) (lf 9150359772062875484200) (lf 12550856883) (lf 12550856883)) (node (lf 53332555817045) (lf 6375800852) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 8707745985290935238668) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 13087637548) (lf 12282159251) (lf 12282159251)) (node (lf 16980074669) (lf 116559775957036) (lf 16980074669) (lf 16980074669)) (node (lf 8929278100447367282850) (lf 882798991828877354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 107763145932836) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 16107044931) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 116561118134336) (lf 14698537163) (lf 14698537163)) (node (lf 8255266891) (lf 1099000917779185732) (lf 8255266891) (lf 8255266891)) (node (lf 3375389) (lf 134151828045866) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 8117513256112264724548) (lf 9597689991)) (node (lf 58827831894059) (lf 9150341751067296202780) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 882780300131205128) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 945832893064839180) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 7822257249148155150376) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103053766869) (lf 129757338238996) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 945846087204503572) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 954870335063883822) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 9298140892434703007788) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 14093639762) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 8707745998485074772004) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 981901277938794580) (lf 417827) (lf 417827)) (node (lf 1941701) (lf 8265123235300205346880) (lf 1941701) (lf 1941701)) (node (lf 62129722662957) (lf 990907373118521426) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309863) (lf 107764085456946) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972292932182020) (lf 3211625) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 59926403964965) (lf 9150449837458353291292) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761493) (lf 12818939916) (lf 1761493) (lf 1761493)) (node (lf 13724918087124272316500) (lf 91268860657676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 8265096200508301541416) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 909817291058266148) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 15838576660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805813389) (lf 954865386523361338) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 93469628776486) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8412490009117514285188) (lf 1135043456478969976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092016033906830) (lf 131955623329876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 76974940848136) (lf 16980517101) (lf 16980517101)) (node (lf 3211577) (lf 115461874925636) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p35448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438e03290e2a1eb0ddc87a50b586ce42d2155c36705550ac61b382b087ff14041ff427183ca09c213ac1e504e909ce0f28272896713f425943cb87020f2a17ac36505e90be61b282f885f70d9417d442b870610aa196c3630659089e0f182268447078c111422983c608a213bc1e504ed10ce1c18432885b0e0c216422183c608821d6c37f075911e627f847885e70d9417942f786ca0bda167c1e7059d09e60f2827887570dfc1d543a786fe0e9a1d4c37f075110c61c18430897713f425d44b789fa12da25ac4fd096912e627e84b8875f0dfc1d751638706458a8a8c1e522a114f629e916ea19f0d9486742ad8442089c2c082aca35f0f9414a51ad9e9a1c047a347cb8f9606528d5c043071946a609791a7a2760e323fdc8b10ff54696310864aa34719fc8d0c38d233f209c4544eeb821e3e92773cee71dd517e63dd88a88b0b16142be86dc8bdf17bc2fc853ea33b1d5415381b2875f01bc2c383aea337079c37786e9059d466607380e3005d0e361ba838ca32f14bc01182249f430d94358813b05ed3ba6279876b0a1110be1c1842e9dcf3b9c77484491f413b9e220843d1dcd4656266918aa327078402491650a4207fa8c8c14f02ed417e220905ea0c311242209060a31f059406f81b2a31b06ec43881770f8f20743e3518b838245ca8c4c1550dce105424e518783960522882d10502e91436279850c872f012c1cb518589fe13ec24751838afa16c28c0c61d0c3614fa8bfc36502760bca8bec869115f22c44574be189e606ec266850897b72f545ed841517c145ee2be85aca27315a489c50659e42419421f90709f531cec3a187249f4b0dd4021812d22760e32217c66b085d3bae7758fa9087e3e928bccce31bd210fc6df5177a00e3c0421f901e885f047c2175175898e1334621517389e61dac284910106dd126e0a88415093545c61c085d30a7d45be2978023044d45b60cb81a1029145ae2de808f0a3e098443d87e7901e1f9a8b4c19f035a05228b3d16122cb018c113516389fa13fc21551618b0a16043aa42bb83be0aea8afc1c302914576222843f1ed943f63b790fca2b70e0c21751598ade016c2cd888580fa22143ccc8630f31455e09d82f8a2ab0dfc2bd83aaa153078c2be82228fd342a43f4515381aa0a7a8a8c5d3014a09da157c367055d453e2a3859aa29b0aac8a5c6290c4a14fa1c4c3750711098e0ee808f04c50dc63be8370a293151c1c651478fc61e728a1c75b0e0942661bc85c12132450a8a2c03f071d450e0ee809304c50e3e2a6838e904f218c41351418222010422090c5227f42f409647bb90c61eea89ec37502e2432c87c913b90521ef640787bca27301440ff51378a5614b437d51358a46149437d50878b0e421a899c61106be035414e5131917622f444b512f8c22178431c512d8ebe0db2285c4f30ece142a895c3750a9a0e2a894c54f0b7a077404790d104c21f8c3e751278fe61eca892d10b0eda1d52891c09304c11fce45a87f2a24344842a9854f20d544867af854b1ec1447e79f822f1f15447608f8432a2371e5c41051198aba07fa83bc35920ed445e01c838aa22b00bc84682cb05ed444e02681fea2232044887c8c70fd1443643387c1917a1f02885c6eb0dd214fa0ffc1e103fd08960f18224a10f078c843510986c21ddc1b8510786c20dc2882c18d01f1440e308863aa2032064436c86f10d943fe1b186f721fb186c3aa50fb81c2074408450e18a3e43842f550f98892043c09750f78a9207c287ac57500ba0e82879c7d10f2f22dc3cb50f1820a022a877c76f0e4943b644587d2a1d7076411e81f0a1d308f40f750e78e0217aa872c783103d438e29385210755438644488b510e5437e38084470d0143460ec803d21a143762dd85e6a1b70c840d950d98716435e2f590d59046222e456888a820705fc08180cca1a722242f3478d8f1a229c34050d1850607ca867c6bb02860bda419c833116a207a866c833116a1f3a865c551008611241c750c98c8618f43aa50c78882044409750c58aa607ca861c1bb032a14243e488c710c943061bd86510222107a85fc12f217b1f543dcc8930f7142ee41988b50f3942e636786d50ea942de0cd8199055e1d2c17c50b58c420aba859c099019917b636986db0ea917a62f685170bd142c62dd85eaa15f0b5c785509f8fe622d445147e18fc2427a856c367055942ae280862b07fd4276036802e800f001c001909ca14304ec0a447e187c242823c9c7930fc120c64318830a153231c44a50a7914620ae45a88328f071e0c41550a5905622d443e47e3916a1f8a851c13d0365200e3c9880290931e34424487f8b361e1e3c3887ea14300e401a8ef2a13f00cc01a8e5a8fef1e343fb482d8f0e20b284ec5bb0771426e41b88ad108d1f763ee88b70fe942661dc87910fc9425e2f58833116a222284ac75b0c7520ee45b87dc85530d9c15447918f2220ea3edc8b50fb5424e1be8396a12303f4847c86b0f5b22743d6508d828204fc017508b827204dc017508981aa03ea843c06f044d421640288c711710dbe1ac836ea10702bc0794fbd9d160a0c7de50819cd63d2c1408f2aa0ff0a0c757507d8a8a1b1433c507b888610dc82741ef83b207ba83cc06700d606ca72cd07920f600cc01b8e58a0f741e4706803d1bf541e601a803b008237f283bc1c106d9) (ReplayFast.packedGroup 6 0x4a86059929f8f4a20a294ec0110fc94a6e1dd88370f114a662cd92978f0e208294ad1bd23614a4e2c183aca40f1bb490352918f8205e2947d10f0535487e13a82710ba6487a946c85110d14a2e42b8866a5130dbc0bc92878f8a2062942c0d701f11fde91e838c8f171fdc3c5528382ae056401752738c220354432886b221e1eb444d913324e603e2940c5eb24ff1e94448527da20645ba93dc75f244949e63598754a4ef18641f846658cca1d5293ac619053949ce1408638a4e31e1c3e8526f903221b4286526d8f221f22935c03f016949a62e88278a4cf0354308918ea4cb1d7c1b75263836e185c8a9526181aa03e292fc75d2361440e435889b0f5a219488780d50c22440c464823701f549760a786e30631496e2e48272a4b3159484950a389fe428a92bc75f24ab0dbc38388a71025494e2c591a4a4a3095c18c524f82ba481a926d1df0c71492e0638184a37f1d9c8df916ea49302bc91c52218ed24882923c2a9055e189413b52458aaa490e0229241870e48fe0f8923d8fb220a291dd08f0a1948e606a825701f244cc91bd10f0f4d48d604481cb245648ce0d48148a463423417c522f81ba0fca916c4cf0d4d47be37c84ba8d4f06ec057916f23de21ac0c687ad01f1185e371814f06b6133c3ae81bb09e6219443388050f82229c18c831702ee05e438387052246023c2de8653021e179c44487e30fe621cc13082bb0d4e185c43b522b8112072c084522982760bda8f6c60f23d9489e06a922586de47d407c42cd8de6057c166832ca4471844910d1f923c218e290fc16709711f2e3e087caa43b1c1c90dc7c7118548660aa86e70631485e11780f2a42b05e43e180f8a427033c0d9521180c60892907c57d044948368fa836ea417057425c52098c1e0fc224fc15109921b8424f5207877e12e2902c54f05064344901d0ed0bd547be0dd91eea403070c0c251ff8786029a8eec6e321ce184412b8895221e20148ee829ca3fb0efc8fdc1670df212e28fcc1b923ef1da41b751f58f5e20628f9c76b06dd47c60b88efca3df45bc8868178a3db035c1f851eb8ab216c28f4c89b0c75479e0a78178a3cb467c34151e38e4e0dba8f0c81b1141477e8e8850ca3bb063418c51dba36a022a8ecc1510dc2475e20a849ca3ab183c31d51d3a3624746436889ea39f188485651cd8c5642b28e5c619053d47262ad857b0b611ec607d87b10c751f0e3d687c2a38f15748c151c5909220928e1c6e1093944c68988706a38346c48dfc707237b229c43351bba2de46e684780fa8fcf08dc7a4437186c20dc23e6c7e70f9946de43b8864838f071c88351b580be01840d951b380221f228d1c1cd220d4246848916ea33b065443c518f81f218e43d8c7b1114146262a891a2a2d702ec017516781ae03ea8abcf3f0aa23d328a9c75d099e46c28a6c43d1de545266ff8e43050238c28a0ceab204e0a047dd513d913618e2897c621055544b64068870a253095418c51238e0a152c383511786ce467288ac1dd22d543f61b29114a18713cc86150d986ea4362156c1e3055943e61b29156a1ef0d9c8a650f183c6459a24dc4f5093514263b18508a1cf1d6c89750df8a96437a862c54b21cd420e0db9082a16f13f48c7509989ea4622467c0392291233637590fc9197024c84c48c986be454a463c359225922f60ec9140871f0dd41c748bb850644a245bc375222d22d6021913c9163170489148ad833a42da44ec041218921be0ec90f68207011c0814863808643e242cc04721e10ae60ef82b883d707640f5429d86be0a72130c1dd04c10ef61bc83bc903b06f4844439b86ee0e6a1d0c37707410bae1ae82ea8423076c108420d83b60832107c1db041d0a7e1af829e85330d7c14c43b986f20ee2176c35d05d90c561ad831485370d7c14d41f183b207c20f6c1d903d907ce0ec81f2857b077c15e436d86b20db21b5c35906d50e2e1ba838a870f0dd41c3441d86f610721cec37707390e7e1bb839e87470ddc1d1441986f6106220dc37b0835127e27a849e87e313e41f8481b903a206a406c81d10191ff640e87fc8fe320743f847b1903a1ec20cac86f03291f1643787c4908721bc421480f90de21623d7c86f0f5d1f6640787d88f4b203c3d2479b901e1e6a008c86300211e8e43187a29097218c425489b913a226a420c89d10811fb644e87ec90a322c442848a7917a22ea42bc8bd10ad201e45e880690ef231c43b478f918e1e3a42ac8c710a920fe463883e900b231c40248939126229a42fc89310bd2006449880090bb22b442e4837915a20da3cfc8ad0f3d1ffe45b87fe90e722d44394781916a1e02422c8b510891cde4658736918b233c39b487b91921cda43cc8cd0e6d21de46287368a3f21dc28f487590ea147a439c8730a3d1f3643d851e8f9321e428f41958f9a06523c7c7c9032900463c780108f171e2c00847898f1200423c2c78500211e063c0801086270d6c189431786b60c5a18cc35b0631127627a849c88c313dc230446589ee1192231c4f708c5119e27b846687e713e41f943b786f20eda1ddc37907750ed61bc83b4883f0dec20f51b189e61422282c4f30a09141e27985069dd3070477451938482464a1cbc37d072d0dc60ea8370a2cb078c8b2517183ca45c28b7c1bf0a1541de3b59076a23b19ac88e50cb86ea432a868c54f21a1)) (q (ReplayFast.packedGroup 6 0x9f469b53b598964d249e6854903e6312c9a493cd0a921f5c413838b1a9d314e6298d4e98db4efc3eb4c5398a6312c636538fa69a3152636d349279a15249c79349279a15240f94c53989634646a78c53269a08ac9a493cd0a924ed41c54c539896353c68c827b27864d249e6854907164ee4629827f07ce31b29dcc8290fb2312c9a493cd18c308f44374c4ba692011401e8c4b18f631846a74c7b9a3209ec9e1934918f609fc9eb4c61a692011468c8c5d87d60f649dc93d6989734649e69349006e318401e8045006215241b2836718964d34031822b045207b429087d10f0e31fc9ed93d11a9d312e9a48037007a011462e83e118954f6e6a783eb1add4f462a1859b1a961b149e88d74a7b315bc2cc53cda79a35aa9a4cd19269233a29ebcd1904f64f0c6a78d6f1a6e0fac13e8c7ea7ab197c8ad53d38ab24f4622c9092a79f044409653cd86ca34641b390a9048a4f0291fd23f07154f2e36c85aaa7930b649c3c5590e424e1a9e3d11b07194f169c781ee906320c43e453c386c60d941b3939f84e64e7c1385349a6924f060d5819d02914efe3cc93baa69309049a647e9a6921fa44644ba385fa2e8a250c4a108553bae2248eeaa29f01148a781f0a77b49c42cb514f8fa21e1c8a753bb80b601f2630d3a306ca0d9c2b6856f0452018c63053b98e920d8c3a9836506ce09ec9dc852b0baa08a400e8270a7730d8c1b3827b04fe09cc69b53b78a5608a29dac8290fb221ba9d9c36306ce4ec62e980a504f14ebe01b886ea75b4d5486f53aba4e216629d4c5c107714e9e2a981f0a74b13e406e81948f0b20b43c25363821e4d8a9d1c36506ce4e862c3806f04514e7e295801d04514e462a781f321da42c2979c09125e602d2943c555008a4e420bbd28702ed4e2e048938aa73b1fdc0f9539b8ade0e6a9ccc469272f01941d65395812617041dd5393812202d29c8c1f3271f1f5c9c6c82707154e2e3eb87a301694e263ea88930cf54e1e36c93858cbe1a7a9c1c36306ca4e0608f866b059d4da69b480b2a6ff153c2f3537d8fe223129bdc36306ce4d929bcc0510ad2424a9bbc05121254dd61b1836724b54dce329810f26e60bfc9b753718ca6043c9b8937385761fe43dd812ca6e30c049b7c12d0bf219fa9b6d27f01694dae04780b4a6d31e7c3e953678ab6424a9b2c09904e14d8e09690bd10dd4d862b7805b07414d7e020812d217a07c28a7c56f229d4d76234935b8af60eb29acc56508b20e5a9abc1f30cfe4d5644987d4a6a715941cb53518ca619fa9a7c55b072d4d361b283672697018c11053498c2218e29a3c35b0dc621da9a2c769244b06f49125343808a0e1c91e81eea68307940f182aaa67f1dec8d1533d8eea16a432546658cd2199299dc6e30e0d4ce616481210cbe0b62955c02f23324aaa99bc04103d54cd685682af04d2085429f53338f6604b293bc0dd24ed4cc639d874b0c954cbe01b82390aa643ce03e90f303e14cb688d8388a13b06cc97e909ca657059c37c84b6a37b1d748de532982b2055c993c085010200ba992d1f506d94c8e0a793218dc60c5a98fc75d098246c2942c1bf25094c6e354813505d507460e89108a5f3095c92e50fb83a2038487d92f8a633133c0bc5311899e2c12987c2391e9143ee87d81e501324c3c0e880e12622441c39d8343065e09dc295853526324c6c009930ca63b15541c6531ba142089a98cc04700c64c4c8b253179fee3d2c11d9026a62b38dc7fa823d1e794c4e846802f05820bda988c32f0686491a987c1d121f602641a1832f04ee022429a81e5017e4c368458148a61713242638c368b6b06ec2da50fb81c248ac87d53099d560a0c7a453079d3e0a0c79e50fba1f64bec070873d055e074497c930706c2074439f92fd0706018c39c873b03ca0d1419783432612021401792c1216e137409e813b2616456a984d2fd00c64c240d9813d027610cc985c52d22c94c1e87d92fb01c21cf415780630e7e1ce439d81d125f20d840428345065e0d0c9838063261205140d95309814209dc0b4852b023648a41135307a2a2079425d80a102c209dc29a802ea3ab16548ea5305828611e2981c6e123814c067a6907f20554bfe35186caa5fb047408c81b2a5f7074488352f9a15a1cf488352f783a24bd63bd9106a5e713241dd52f18912424a8f9c1c1102247ca977c27d19d147fe07291fea5db095c90c52eb8b56093a974c31925ca0dba973c31925cb201c4095299a5320e2a971c5c904e94b860e091f2a5bf02bc73552af8dce4ab22dac14f0dce130c18c92af02f116ce2d985210b694b7606b81b725b7454c96cd08f01f14b5e073821b055d4b5602380cca5a7016410852c38c564b0a968c2a903520bea967c5d104ed4b363708706a59704fc1794841908221aa8ded1b1237a1c123fec7fd11894b26219845aa3831d748e052c7a3320aba962c383070212d2961c0eb055d4ab612b9133255a0c628b5c4ef034204e409b9201249645aa960c3c7257f059425c52bd8eb606dc2f092bb815e463a95cc1350d52467295bc16103654ad603980faa567441c953c73b0e7a4a9a90dd21b02f14ac626e91fca55f1f1440552ad900e1faa90ec14f0dc648740bc52ab84ce42b2936c3f307e215bc93683baa5530f3c25d52a784260abc0d482f8a54b161c03783aca54709948e6c0eb2399) (q (ReplayFast.packedGroup 6 0x4dda68dc03527750ebe27f85011aae0ebc68d5445889e4efaa21d0bd1a3d506e220867ea6ab4d540f847b58f2e1ed268fc0410259323e647916899cf08ec0f84c8fa8b2502c2b794211b86511c6738c8f022215c468f85150b1604b43dc87bb104a22a4a22944328ba1164a0d54458a2a146c979541b8e7e1d349a9941a99cf15bc2b88435087e1104a2293532885323e647804119cd323e01885710ade50846928063196a090401d8043191e511489c80c3011551662b8856f0ada06b43a682f7288e5164692945b008200d46738c6328bf09048b254598ada5162a2ec38d2889516ea2381ad0e9a0bdc2b785710ada1cfc2c59169284234946c19165045609046739363086a461436e93bf26a6370c21f9444a8b313fc28083a69a3f13fc2808d93075e347a9d7c23d275d323e27f8501191d339e27f850119cd515e1f58cf6a8ab026413a5453808a48fa848c1bf2121114622893be8cf31c0433c54518ad20e5aa27c82b16dd51360b586fd09e143a62a490e8a897172413b4ce78ae215bc67383af19f53ba60e0876b06da440477454498c5e1042a23c4ff0a0215c42b78caf075e3322a11ca8d0986305291dc4ff09fa1134a1147c9802e424a3c8c0d7037e48ec07d400f89260de462e88390f2221243e4800f083d511627f85010ae215bc69183af1b59510e27f85011a6a0ebc6e65441807e02d43d28829071550fe2e4860aa87b15941cb9168a877152401e81f2a87308ec437543789264fca94fc28126d64a7c1c7543580ba15d41cf54338ca2501c8635431a2fa1b32a17c6530d0150b6419838ea85716ec4238849106e20941dd8003071d50a60218111159a0e3aa13c4930e023042a12c5bb09260ed2a11c42d22c6005c2929092a84313fc2809304a83f1e34412541d821e04b2a0dc6dd23091e8605a87a10f7204c2a0cc44d072d31ee1408c7aa82f14cc2194a9d89f613f454e8c33098630daa0ac4fd0a02504e05285d30795504639084f0a81f1ee44128388a76b010c9da540d803a0332a05c4ff09fa4e3aa04c12d280f17e4340540585ee0be41619403843214fa566cacd105149d606e9274a8034e3c22d53ff8bfe10429fec1bb0f3e46c29fdc3e30c954fde2ff864aa7df1da430781bd23d20db28e8c76722de1e7e8e8863a8f131e7c3c453e7818648aa8f4d1e9102d4f763cd93baa79313fc27e810b0222043c64b8c850cd610ca9dfc65f22c54e3e1c1911c991f323c1d78c78a60b01941d45297953a2a562608a94a4ab1d7c3709254a51316ec920c54d277d449e0f181e10495142627984cb0cee14248be86caa12f114c1cb4def821e194c0969127057937ae94b85989b474bf4227915a841f01741074d9b850622726bdc51d083d33362e48ccc99c30c6c8a84cdba17e4342425c84b0ff1335e3ec90d0999b0c6c13b4cbd84ea14ac1124cb7852a0cdc13c4b6f81222dba5c4c56f00b60e7a5b7c5bb07712dae2de828104c52b5e2b7859a909b2134566c7bd0259298e89f90d08fbb1aec98245e5812216ec84b83b884b747141c6420d808a4c72102cd4f040a33a42aa8045086a1fdc2aa938e840b08146a74207840e1f3c0f885190a2a0aec3ee820c840f1f6c3f993dc840b33a46de8c7f1a9208142aa80451896081c12d85e5088a110c21b8cd719c233342ac865f0db21a7c37e871f197a336c116827f0b7a18ce90181f08bcb0814103825b18960d8c1b28361196210fc22485e51be637ac6ee85590cbe1b6434f835106a61c7c6cd8def05ba09fc58c8b1b14c62c8c18781b90eca4a222f2c43f1ad64f246ae425b9962043c222844904b6060c6b1425b989608c42aa804503e21f4c44587cf0fe60d8c1b2836104b60d5c37e8d750e421c7c6cd8def05ba09fc2de85e516322c6c5318633061e09760dc928884b7162c3a987410526192c6a58c4b04020d941b082dd04960ae45668a5315ae0c3c0dc87692511081610282079a6e0a2c9bd42059a9232c41028b891ae908160878555008a0dd462581db06c60d9c32987f7113a07c413d8b6b040a081c1018b6f04b609748d94b89971232dc2aa804527de312c5b582dd19792e262aa804518960d8c1b093f71af6043c9208b6b05ba368c38f93e696d70d8c1b2836717122dac12b8b1ea4830a4c6b74d7b8aaa011462592411af54fce08a93f2a7f3155402281f2a7ef09fc9fac555273b01149ce53f38cb2107a9f8c555008a0e2a9f7c27b27394fb62de85ea9167206c45953eb8eca1b2c459881b06d94fa63b2836ca7cf0d5c0b591a8a7cb148c9f1c5330d3d4f86249841ea4f706f493d53df8af64e629eec20d27b7146c15d4dbd9b7a4f5e1688ce8a7a31e043d953cd8086112408893b5825a1ee441290ca9b7b4ed42aa855305a636f29c7c04503e24e3c62553bf871a43542f350f380b208bc87953b59962352c6a79383276a4ee621f8d5ca76b312c0229240a71f08b46a55241845a49029a4cd75087a3572979c6c50cfd346614181ee98f716f48624c5d8122124c1dd4c53a1da179a625cc5307c2312c9e693491a3208ac11e938e98974f3462e8c4b269215240f787cf0fae1f4c41587a3111631ec62e8c5318964d249e6854918fe0f341ee8d591ac642c42dd92f298f735bc1ef8c5298bb314c1c293491a324ee462e8c7a98a7314c9da8c7f2773346413d93c32692) (ReplayFast.packedGroup 6 0x54b609e848eaa57170c305552983c6079c17a55278b9a5152a92d3470dc622e4382552389ee4764370952190ae21eaa8fc5770b5550563139414aa3b1d6433b86ca8847108ca35551984265462a8dc4f107d9546616182f4aa2b1cf43a59514a567079c1c1866b0a7d22b695982131159252e4a4894b0a7d545e16182f6aa2b1a1c36e5513858648a2a88c1e503c65282a87c15d0861543633b8704aa1703b40d9550989c612e2a83c09d04e90c563718314a52b4a5499d5505822234caa81c15d09ca12e2273c4e724151e263c480b4aa030c6c13954ff8ec61432a7ec14305f553ee2668506a9f304d4232424d80e609328c6d18d236153de88691b0a9eb0cbc98dc2cf05b11ff61ae86a90ffa4c6aa79c74b0e7a1b72a78c4cf1dd153be109824aa9db12e4259816122b553ae3b3850ca9d352dc0d954e7808a0e32a72c327036518d63b386350a19532634e94c8a9c7046c0d946ff8dfe21daa70c5290a4e4c32a6fc575074553760b3815f0861536e0a182f8a9b301140f853c5808a4f1207ad08f01e9083e2ba820ea9af06e446354d589de4802866d0cd0775534e22493f4a9a30eac07382a8a99f12ec27854cd86360b62a65c06b044d53261c8856aa97b025ca5e54c789c61c92a62c1670659530e337856aa23701bc112407fa23601faa60c36d11661b32a5bc1a3296e0aa2a5fc06d08e20eb2a06c01328191f963cc87e4a97b05ec06654bba1aa0e3a937c1c124dd52e639e874b0d2a169c36e4e1b806a386aa5bc3210142491aa5ac32104ed04260d48108a4df1dac9379076a967121c20854b18ae25112a57c50f082152b601280cca95713b43925431a8621432a54c21321f1529e0329154a94b446c45b54a3a2fa1432a50c0e1055118d6435889b0c69527e151862ca7a34f44097549d832e068c084549b80861124a4cc6532311525e03283aaa92b194c08782bc9bd737ac1c5549387f2517aa48c12f001a02d2a47c10f1be9523600e8274a9170a8c13954458a8e4a6266dc03d19b5298e01e8a629b4751146d152aba6824aaa99ad14b266944561409114a1fb14e487e50d98a9a4362979c54525e5447625f911c8cf3152c33c5489807e0e2a284c7590a114c0e2609302a68715549a1536380824d8a3f4c6110fd1453e2a3914ea90f4c24813531983764c628b5c19922d5488e3b49222a44f06f491350f1a69a43c2a31c57728c54b660df92d8a1d7130c8754d19807a3462a42c04103e135ee21d8d7aa357151c8d54d9b83b2366aa41c03f071952062a690b0a74b0d7c9d2530b89864c2aa3fc1cd0291492e277924aa2e706fc8b951d9898e476224dc4c7093551e61409478a8e70914a3942178282085aa23c049288d43a601b90e8a12f159484b5265837249928a9c1bb22a5481e2719206a49f1394927514586ea4512467c375119d22c60ee88b0913b076444e546d809251b2a3ec15b065951ee2a388b6a73b1554222939ca17f110485f5479811e51de2de8260a8eb15441c64ce78a8e011467354738ab21b648c154718aee15e43aa51bf899e46faa37c099012a42b2a36c247223151ae0ae84b6a8d301b41d45467834206640c254658b960f2aa31c5c30aae14faa30c4ef09ca10c2a2fc57f0755517603481b2842f085c17c545ba62a4c3e11f930ea8b3043c6995447848e0d3c88c543d989608c41168d9ea867217442354158c4614fa96cc0d525b245ba9f0c5e10eb618e21f9c0d70c1e0fca9c6c6610d3d4dde5b785bb07de51242f352b7813209da94bc73d0e8a1c92945c1cb216e4c9c91fc4fd256d45e63bb91a2a2c7183c8e850eb82a243aa88ed0992516141a875c1bb02f142fe02094329a8f376ca0a8d469beb194c15d4de189f613f46058a87099e30426bdc11127c13586088810f1b09355e27f84fd0cbe10ca699c041217e07c21d7c3af1aa61164a1e4d2da52e2a5a1d7c3af288a35821d7c547196a0ebc0218111159a0e3268ec241011531e665a83af18f2348c2a38d1c9a4f124c6bd8c5c98f3355c69483af191e378422c84551a6a34b42a2865107c231e41e683df1a4e34cc2dd800e9bc350f439f84fb09fe1d342c586dd091d355e1d7923b1a46151c91d8d231a3b3e9427f84fd0222043c694938f1a39319e00581288f2f010c65a43af886a0ebc9df8c67008215243cb843f1b3208ec91f4797886a319c02085490f2e13ec27f8d8f047607c46f087d10f0e1524647859a875f1e5c6a98c67008215243cb8435075e13ec27f84fd089245e469a8383223a10b48b18d8b0216007c296864d1aae0aec16d82270456453c6f0c6bf091d355e9c687f898cf1e5c6ab8c671bc233dc2248d149bc310d40d684ff0e9a13f46fa8d231bc236ca6fac435035a13fc3a684fd089245e469a8de1870644748b1916905ee14b4a2f4c679aae10d43a881ad034e1d349df8d071a5207842b38c6722d1355e3cb843f088233dc6918dbf22d2159c0f084130ea206b40d3874d18cf0124031824105aa07fc17b81210a7a4aac11047978f2e10d429291630aca0f746f04797886a0e5c21a83af09fe13f46ab8df507d24ddc21a879718ce1104a1e8c708f2f396421a87971a0e1104a1e8d148f2f152411e93bb0f2e1f448754df5a88e10d4a1e8de1a8b237d42208de0a8b3111c21d8de8a88f10d427f84fd26ef1f242164d57886a)))) (q (q (ReplayFast.packedGroup 6 0x20404281cb0aee18b43a580ff2aa6420431095d121f257e42d8869305b20cecab485392ae942062bb85b30b5e1a4c2939080a567565ca755281abfe56f43a2873d29d24a04ade81452b0e0d1c316874b2c024a04ac395ff068e18b43a5959d256657daad0cf93045a3d22959d5bd0c5a1d143a8873d0e9643c42c092112a264accad0848eac030b4417b95e8abef43e4af4d5e917332e64180830317154a06ade8145039657fc3a2873d1de24a04a74d35907ba1c92940cfeb008657dcaff8ff71fea150c37e80ef2502436e2e694e921b52e665cc82fd179157fe1ef840b0c5a56dcac395bd1f7a1d4c3a8874b0202041c0a2808103661c8cafe811b03ce524caff83830cd64a2c218847f271d57fead9869b08b557f638f82d8ab6f18f4adb55fb982630342618a8aabf3149434c82d9067655a2afbc1052b7957d61188f889e5b0a0c79655f39fea3cf47c495f31fd54206aba82d89f7b0124af64f2fa1022f9c7de827d1d593a462bb855b0b5d39be737828305023cba737ce9104fe39baaf9c23128a53f667bc8fd91da9517e032945eabe32f4c53c84c317a157be2618bc2aba3018caea485d90ba208aae5c0a3095a05a2a29c55528a53af62208ebca9335264ae88ee2a93310f42248edea3cb1544021844923c945de01f9498a29b572c8a69176abdb158c0ff55eb84fa4fd2af1d5e31e02110c77955e3888e11148034bababc63f12568c2ff15a12ba657482fd06062eaa458c58104451f362e087cd1161474e3b391d30c7157a65728af905fe2b3aa4fc581293d579e71b8ff5046e3e22af2c5770aba16baaded5bd0211578e79682811cd957868c58af48cf7147433d51e196623ba45a14abf955e2afc17f8aaa9f8b3d6475d827d1f892f9e840827f1f792e3e8f091f695d32f9c1808b8e95ab2ba456a82ff161156360e081bb14ed47868f0958ca753024c9d455df9cd63b640b88f4694b712fc52d51e5a3ca0e2a8d9c44327e93db602e91b29dc33db477084411eed57762a88f7a9e0b3c0c785843d1e092c6e18183011635576e11c8e289c93044421f8fa49c5f154c8154e2b9c5608ec1168e2e9c5738ac72455d98a9a151c7bc55d78a92153c2aa9066abab160411255d3a056112477f4e2b846238aa8abd1570aa61554803504faba6112421f904eaba7411c220903eaba310fc7b855cf84fe3bb2ae4c7e71c82572470c47e7ab9a1f9c79255cd847a08bc7c95315a62a4c3e9878e4104763862ae5d177088211247ff55c9847a08c471455c79126571632886809eb73d6c76e84411ec1570e7218e1904fe38c2ae0c6930b6156fe7c48e37045e3cf2adec3e70e8a1cf420595a107ca1c9434995a6ab77165460a55b983964c32adbc5770aae16baadad00327ea3d22ad9c48f027a11e2ad8c6990d1646027ecc27d1fb156be2dd8fb480ff22dc01c807eaaeb079caba462d811218b408452819f5e4a0474f41098212461a316c0890c5956b60218449231156ae02d80591f1918b631687450e7a56ac34983e50e4956ae316840b2b42569a901c283240555c633595709c23010470855a98a9e07c2ad3c1cb2a59569639082d8a50316f4140808f250202caad1c041272148f62a6912098c300e4a3d923d18c156863a2873d29571a6ca55559f83f2567634c856aab373d247dd827f204d56667d8827f1e7d3ece7a0827f1f65565e3b3879ea3d31da48f491f8972f306417f8b96ab2b06e4a60559383c207dc017552daa5a0522404c8090fda49d2aa3c7530ea248ae97e842c9e33095c93a462d8c5a03841f3922a9e1f3c6421e8f0e90a72034429462d8bfe170c0449547080a18b2ac8c76906d92e9e3518ba6ab1f3aac3628eaeab1b1da431c514da29a3be2926c7672499562e0e095898ed6143488092e0ab0f1cf43a595858d261b7231bc7690c6e560e8f091f6a80b54a4a025403aa52050ca6d951728055606370815109921272ab4d569059d44b68a9912d24b955fe0d081a9014e422a26fc4df0e4948060ae9200aafb19dc26591bcaaf70174108520b89b6482a459c8b325fd55e62608a7aaaef07042865575aad200baab9c2530496020c11454318ec61a8ca185571823e10c2ab7c4d90e494c6e19b931aa9831a9417f94c0a78b15549e254df80ba537aab6c76117a955ae2598168a52b133c94a55698ea61d4408b94e2aacf14c429b862ca9831d94a604217842e4c4aab2c5cd04f1558e2638bdeaac31564a8f555f8ab6547aaaec57f074d04260cc8108aab72a042618be2aab307940f08294aaaf07d412955558eca1da460c4ba78d4a2e9a213c7450e9614e43368427005d552e3a987450ea21cf4aa555538ea61d44aa8c097012a06caaa7c04f019953a63a9875105460a94a7450db8ea61d44aa0950721b501a603483aaaa9b02840d9554ba2c208a2aa4c2d10659551e2bb858104a1551600a8274aa8707940f3899b298a25daa7bc28126754c6626794f7263155062e68272a48f00740739246aa7f06ec0a794eb225a0c4aa9ec04d2165108e2708422a5a307940f181e725a14ace3a5814325661f741bf914b03c6079c17d52b38c4a18a43a583832566452c0f182faaa7724fc49d853eaa7315dc2d7553780420eaaa9ac1e303c20922a8ec1bf0a19231e0dc88c711665472a99d45f08f154c617b82f502820892a97c5ff0e49) (ReplayFast.packedGroup 6 0x589e31090b52c47588c15556258a56148c2d853578aa64d5a331c6670cc61d52359c6b30eaa199c23c562381c609dab10d1550af601a403790b4ac3f15f41135085a10a0c62b0ec65d0cb61d52459c1bd06db1d94459836cac3706dc05781789097194c08a8df51096107295dc1b72575472e06e91caac33186410188c8ac1f155c2d546ab8d5a1aac29f55f58eee071a2f7c7750bde1aac34286dca64b183c31c477d837a4c920e9c1d30efa441a992d32501f5545e3b3951ca6fb1db43924ba18ec25474434886b115e226c36487330c7522860c280a904090a9e23a806d07590566027936682af120c244840909d60a9c1a78353174207240c2848d26fa055c043960e82af4df40ab88a109d60a9c19c834f039206140ac827102ba0d14200840b091a1024a8b8f2f156230e4ad0cb3106062d1aa8bd51700920f2c29181fe948357d4ad0823b046a3c920abc3df039213ac153818502ae05745208489085929061538401039213ac0c28159081212341a7946706a62e84b0c88a1067209c41a2840b22be1224b0d808727c62902b0dd3e302ba055c2168ba12c1e0f7c520ca412bc62ffc3078becac33457c024960f1f79585e2c18754ac2351c42d55517aa2e01441f6560f81064a0c29885290b56449ab03d6150b6558162be8248aadb3fcc7fb87011ff1545e1f6856921260fb2a32d2a5055e18acaae48a191424df615384eb0392519c0a44c3996622d1c5a28ab1142e581459e48a1891222825ead341005e466403182ae91430a9c2758409039206142058511080212342419107069e05740ab842d02b2056c0d194b726fa078c03190ad28ca228497583ed009600ba450c60d00c6078c1ef88a1005e0d4c5d048a18bae021c0248a410e3e4534b0788a12c0d29062eb93e3229a545cb0788a191422f541818c38914355b431c88a110362efc18190bd1481583e5738a0f25fe2c02b05c1e305614df68a882770b92148c1cb83eca5ff06f45c752eb87020df41f650bd837a0dba5fac4f906be18649be829e97430e041be85350a4e182c1f64a33927e25744bd91dd139528be99280f88ffb01040f8853da17a049a24ac1e30a6214a40f092ea854f0a9c1f0960e854f122424184eb07c22e84b058bf5081214f424684892c2212541f085110802120c06080bb018e02a40e484fb2c32148429285270a52159c8458205036628bc51b876909f2183c5198a392c2e092c041820101da084c15386bd14421d5417f86df0ff92fd624a83e1081214f42468ba10912120c05d80c7015213ac0e484fb2c16586429385290ace422c10281b3019e4d1497f8bf4ac330d4c16b96170d3e051404193398a724ce2b08c5590b5614b41a9869e892b0f841b880c1092a28a2b06c1bd241a03ca99cc53b267200ba9f1c55f27c6182a5fac40908022fd297fc0d718321d94912449586e2102424a8bc6a427197c21544958392120c5d08371091a032c05d80c701522f245988bc1131a26443b086a3211605240398495185b10045de449589ee035c30780f70f4e1ebc41f8855113e0fc49f083b11796139c1a08bc3175a426424a835b10f12e861b88489177e583c337961109121024241848d0176031c0e484fb037a58344f389e5187230b4845876506de1d940de80a9102a206445787af25fe0bfc0a48ba100e60d94079817b24255836060848906e202ec06380a903921da4b06561784a65384b0ac2490afa16aab09c52d0b55584606084891461583e27595e30392102427580a9018e02ec060848906e21234ab6960d946226b45df89af037a422c0a480732bfd55b6ab687690eca30e2ab6d56d2bc62f5aa9bc5312a6d57fe90680fcabe724ec49f802ea41714b4034453d8182031c2758409039213ec2468483091210041f083d30a22071c29e808b2416007c21695f318022efc57783032c0d57ce06380c12c1657dc8ed95ff1ab914f606085b30176031c85095e92c0e14f4af1d5e3200240942248efa8a7b0b5caf9915f03c614f4845560b82ba055c2169609abee57fc77c84451ffd581e5f68c0114622ffc5df8aef2c0b16549f756038a4214ac30555f59fea57d479e560180ca022aaffc43708763bca905c1c909f60574905874923b557e680d9003087e3bf2afbd001203210fc77d55eb8b8a182aaecc7450e72192aae0c5a30b3a442a974c7690c22570414e8189031a4ba2ae0c7eb221e201c4088319030e47daaded27524ee210c3f743af8b3e16948854131875e35b2095c555087e04449af40058262001409555978af616ba9fec76727f940ce088810f206515de2bb93caa3e347c4755557585465742ab4c7670eba2faa53dc4cd097e29eaaa9cb071616132452e4a5b899a296aa8cceab04fa3eeaa8bce9f1fd63cf4af58fae8c5b0d4431650bf8aa642faa44c5472911527e2e6949eaa271554aec523d8bae48f2a74c6b52a2d536e35a9518a45f1864917548b8b9a522a68cc54f1a314a0635a951288471bc421144e78dda139a88dc6bb29b542762c3911a94cf0dfc84e462d881657fcade862d0e8a1cf4940857729d21c945338455269d299e940864114cd53a634c95c0a103453459f4a67abfe56f4a36814529d2020404281cb0b160d1c31687530ea218342d98693090a122c1a982d9085e453408081b3210202847978b53166647a453354e9ab7a)) (q (ReplayFast.packedGroup 6 0x461ab89c4dd08b55bfe1ac835f2dfd5c463078b8eae1f16a4127570da78a3cf2b85cf3d278a3faab84c7690c7505de0bb90bca9b31b843af8704a5cb4b94991425d815e0972a1bc1a70ea9096e022855504b650da41dc55529b11fd635882f4822b0b7408a87f5107624ba9b9c03b26e55c1e30185aeae0b20cc5b755c7ab8e2232b81d17913215c0601b854f18a607ba98cc75d26315bfe014895caaf7153445b54a58aaa07ba90ec54d050247be2f390d5116d2f9ea52807c925f15d4abd491d83ea092248cc5d717cd24360df91d292070c6c4ec4029805243ec4c848fd819a3cba44bc50f125d1ec63b080d70c1e16543d8402993220d1c4c891ef005212f4b7e96ff121a24740e692f51232183c44b834311f9225e3ad93e1112e229c197921d12055bfe1a28990a3df264401492dd23dd5b5e05491e6a3df0d0c8f749d9839a04ecb6b82f693a713cc27b84f913b2120c4e952eb8e960aaa8f7c93f06e223a44dc81b7139602bc25e915310ce1f048f390eb07020e0c4bd91ef13694b761a389908f871f0c875521d8bc24cea014c8e913220d1401452099e5e57ca016d08f250900a64c8802d0052006c1a180cc805b24241a392eb2dfa48241b88603005a008c014801b139657cc4d589b9015e4b72904c34725d6149c29a83430c151f3630b91528f7f1e043ca807c8ae7053c371835b0eb6183c06b84f909a2479c90e921b0f7e1774402883f10ee19cc92e920907e615cc3e6566f87020e0c376966eadfb18ac1bf838101d60ffab7dc25721554b160ae92c4a1574a1491b927493bb03ac855496f92de1f744ee56f98a4214b42ce8ebeadef199c2155553a8c2061252dca5b2aa55bd6276845aade71d5425596f0a9cb157ca7256f18cc610c2b77c2f92ddb160c35d9396add73cbc55856e9868607fa8e0c4cf03764702b73c0a307955b962e8832304f15b8e41583ef07715b86255845aadbf187ca2f56dd85ae0a52b6dc5c30b8a1d52a85d5512a155b6630385f70a7d5b5e39d9106a9cb452c29f85c921590bbe17794e4adab1ce433655d78d2a15aaa89c65f08613d7e04e809f0ba91a3eaeb95131ebe150c7ae46858d0a1a3c29f56d38d620beab66c5c92d995afe29996beada3010c1c556cf8a8e15c46f54a0994160bfc50456cda89609cc04e82aead97010c22291a8ad93038415754ff837e53fab63c76f23495b1609d94ca90fb194c43e51a7a34e0012a7ec6bb29f95b0e8158eaf05023efab60c1cd21415afe13490f6ad7b115c368848ead77159c0ff56b987ea58a2b5bc5a30d555ad629685250b555ace11390a900ce42b2b58c7bb0009107e422841ead5f084c15756ad8d6243e2affc1bd015e57fab55c2bf1f4121ce221948284171fcc0ed8653021e21cc3c0820b1be949e627f9278ad5314b429285b0ad4f1994167536f8ca204449b7418982c2109425a40fd863a0b3a07bc0f7031203f2b52c75f02a2132412e56a381ae4d12973d1f9029e4b9ab50c233046e1b32aa6c271013a5532b4fc30320ed5a76116822f1c6d576eaed8f88ad3718443cfc7670f3e545a939c76724e6545a924c1b72491413e251842a9e0b413c7824659aae21f7208ac1150cb15a662a481ecaba31d2cae882f8ad2f16842d3853ead2b1d0c23c50758a9a151c2a89074abbb151caee56938a56148c2d5560b83ca582aa71c365027e538c35882f69f930b041794ebfa302192a737ce6f1f923d7c13e8ebead230fd4a53568f8a9e314c68c51eb8db247aa8cfc2fd04063e221c3c387233e4bca43ec57105ba08d42cd887d0fb61fcc108800b05755a360ee808f0f011ed609687b500f93db60ed8f6cad1713fc280967ea5434a8445b53558aa64d54ae2568982221104b43c651083d49c60b08120a1d3152411e90e924e22b5ab42c77b0c9546f626781bb2379215e2629098909f215c427568386ce18a43aa568185a6433ab3fc57b074d59f632f84530d3d59c60b29670a437486c382567b848a16ca1e4c6f10a7e0f2425c567985fe231aa35c65d0cbe51aab3bc81b06dd59d62bd9396ace7156434f45c78702157c2e3567182c200ba8f7c16723dd59be27184b28de31bc437a853eaa5f1dbca97566d8fb23462b35c4f509e6302ab34c4f909ea13cc615847b183d599e085935eaccb0134066566390660ef2b2bc4f909ea595ab30c1711072597e42f84d4809f013c84945c78b8e14fab2ec03f2c8a20cc1c543bd89f213d404985c1077958e6b2496392c95596e3ec93ae89d713d427984e509d6302ab2cc4471985595e4178783106e207c1db80030715591627c84f52c8959562248004aca7110c2248cd4aca3043c16e8df4ac9713d4279964aac9f08aca29564d89ea13dc3288418a86713d427b865108725934a198418ac9b13d427987010872134a8e2c4f509ee10f432891c5071d592e38084d2a38b471420c564989f213d42dd83b4a73713e427b939aac8f08eca42564581220edab21d1c52c7959060b8963d28661352b1fc17109a958f627a84f70222106ab1dc3b72c7320ac42d563789e613e45f9563580b60e7232cc659057558ce2dd83baa7fb183c26693fca51b53ac9468466ac63133c8b947cd83ba1f3268ec04900c63472b17c3650d621d52b14c06f2c5158b62d1859d0a7d58ae35786dca0f341e411456298b0e0eaa967c323259d) (q (ReplayFast.packedGroup 6 0x27960f081e314810b9e3f787ed032a0b9c39b49e3a5c2444414f49e192ee053c482497984ae25e24efc905099e26721b9c6e30ebe4cec1b9925693b7277c26789da93bf244c260891493b713244f849d38dbe1b84371954293a32044887881906be03540de88c905d206524e7c75f217a499446d49cb8372495a4d9c1e703c61fd24d6c901015e238a4c0c52912d314c42d749598152272a22fc95903c60794a50845e91fb079c0f1917e917309ec0f0802703ca006447e445f92b222e422f8969082125ce1a788da8623182c79742e586220b8c172919c92d3078c0f2912e8efb035c3be4945899e462a4a1cf9f20aa08c47ac491183ce0794a3e490f921e27c448a84c713c1243e4888913097e243a488c4c3099a277a473c9df121e250c4ca89e9015e5a9246cc1bd2e2122e6075862b2c15117e0ab845e909f078429481e30a6209242d7445f83ca14ec0f085290a6e14c422f83d107a6273a22fc9592a22239c4ac934103ca078c15489d30e8a068c25c874b25a212240f3832d08be241c4b486a9136626b44bc971b098e213c84c45738a7614a429b85312a75117e4ac934103c64b0c0f2912f0552033c3a592d1091214a400c89d30e8a068c8498021035214ec01584b90862278c0f3832d0c1a27444ed891113d6131c2b9845f07da18244a280af1d5115ce48881b712b2078c0f2912f13da23640f382a903464d043a2832d13024b0c4e880cf2a22009c00c80a9019a09ec2b989ef268a0d2c4cc445f93ce117c47f89011226243c1bf891a88bf117c4c1896312fe261c4c4835d0d521d6ca91445f8a5214dc51685d70c16117c4b989f313fa0dfc4f2445f836e5c4422f83431349117e0a7835b036e13e4371875b2676230445c8843032a21dc22f83f2945b07840f28f2f2ab2251c4a9893312860dfe354837e93cf07840f28911036e279c79795591289279e4f685290a6e175c3059711068626624f1c74b2a65274e1f2853b03c214a429b853103ca0f8c4e7cf2f2ab254ea4e5c5d72ab1270e26494d8938302a4aac49b98c1255624dac1e703c20b6243dc16710f526c62be824522c926be23492a49357010c2a8937093231b4436b875492f718fc323961c92df43941c5496d982e2a242648c0a92c34a944afd6ed21f12576222843f2095252e31095d0927f15542a38f48924f08c49b149098d5a1622476c04b011523a600d86f30dee58b246bc4c709a213346224897837606e40db8a2c90f7079c0f286f906591c1e0dc81b711c9064e267870680472bfc52c8ae729e22c1200dc01b032612344dc401b8036008a43cc1bf24cd215e3ba91a48fff3fac7f8843f1de1006e00d926e8f97205c1b547c785164b3a33ac2450b5d0e06358867080530ffc208401b8036064c01481d1132212344dc848b135e4654484837d818248d2014c02311d2064c24689b9037e5622011d7030325006e00d848d0325006e1c081930046006c474808b2dfe249c4dc8485037e13cc4d8848b135e19d40148991232e25743bb96ad12da04d41a381c706860cbc4e58909127e25ec265814f06f919d60c9848b135e0bf44b6813b22be46544844381832612341c0958b13710e061c08990881f184420746718eda561230ac0af0c27095c7454539ad3a576a29ac57502223db2297c81d246e2322293c7ff0fa1103e100829e87071ac417c438183a2064a1bec0d50f96586a0e9c03917cd064e0e9819312f5074e19d8a33135e14e42938a330d3e0e0c1be914c8327074c0ab819312110dce0c3908483a726e41b98a33135e270c0e985390a4e28cc4b7869f06fa0e0c33b84cb20c90dce51989af1386074c4dc84bd0dc619dc3ac870506e623021bfd71b109e215a1b9c86d0a09074e4b789ca832725bc4e58a33032613444d741938a5e28cc0c981bb037206dc4f1899103a623b20c9c19313a614bc51989cf06fe270c3ac838112be00a429a860f0c261854b3b8a330a5e279c01488d713861d64371814f06e621c446191b10e0a448c99d89e30ce221d4207888b11da09742f345358eb21b8c0a7835b118a54943e3881b101a19d40bc919129ae4dcc99143818dc6053c1ad837d07021864462887910f61f1c43688a702f246c499d80a913c6175c105c50f07d9064e297837f13861d64371814f06b628cc1b996fd080a100c4af88ed13ce06dc06a86110a6a064c46295250f8e1fc4406867502f24644899829f2646023c01d810d04be082c9994535a18610044f1452f946614e4293896f0d3e270c33b89ab06fa19dc1c187590dc61c1445c880526460acc8de816b061a3c1416c852f06d20c0c1ab81f5112d14be01489910686143c29c85270a6a14bc4b092f9129526ae1be838320c925beb378a33135e4b744da896f138626ac20484c709061b9c27a835b138226c43b0860f0d46548484c49aba5ba055c484496f9356100496e437f938628cc1bf838312dd4b764dc8a33135e0d4c484919525b95c762c6859121c15c6e20a94f892df1a8c352896ea14b0bfc83b4ad79712429456b56f58c5a5b22519ca3306fa0e0c34d96f4ae33211445195c4ae2f3ebc79e827f1fed49ce0df9272ae2b3ebc79e827d1d3d4b160df91b8946712244dc89cb258a28ca880c75d217a4404a8e52c5a31612f426084cf136a4b144844a3393224cfc014832f068628cc4e051878112) (ReplayFast.packedGroup 6 0x237c37084c90bc244c48734093ac1626f404982e7061e125c27383371309139e273869106860cdc4bb469188be1dac8c592e1244e12f426784c3099a206405488430d2225f44c4898312fe49dc3b786010dda137c1d883ed08a612ca348c87b067e27d2273c90125ba21ec198891b120a276c8c54497861e0b9c04989bd2c16139c3488907037e117c24b8793015e49843d6886b102e454c97089a512ee1bbcaa144978986125c8c589368d23117c06a8949130a24544ce80af10f606dcae0926113e21d5c3af87650f5205444fd89f90f821bbc0bc85ff097a243c348872489cf0c3c17380932c16117c2738949130a2454057887b066a06dc93089f113f61ea40a889db0f871f04b0d44e7804e024c00c80cd061e0b9c0f081e5037e139c47d890110f60cd4489891b12324c0a273c1bf08be139c3c980af24c21eb443591530f860d1c4c447c390f60cd44fa4793926a21ec4a344e7892e0cbc49a4497837e117c05787c324c10c3e17380932c16236c47988e310f623c4261832f23162392173d60b061e125c479833d05cd125e1878343092e0c3c13d8093137a1e4c3f3860309cd1f9e0eb890511aa498c4d2479386a20c3a273c45f0ed627049134497ac1626da1a0c34313390cf61b492d0861f009c0498019019a582c22f849706820cf41878949122a095c40492f8861f117c0eb830f04ae23ec4699262861f117c93a830f0fdd125e049960b08be236c47588f311be06ec0a7825724ea1fbc3f5886d100e4944393850c8683024cb05845f0682275c4a4891504ae06dc0579275246e49821a0c45f01aa009c0498019019a0d0424b890b132625043b595c0892f125cac58936892f117c12b90ab24ea02bc88791f312090d0622f8347067a246cb0b8952867b117c0f2890b0c2a2502049c34501250c3e3ae886d2a39024e4de960b012623cc173d58b11c9024e22f8093049a562c4fd89d706820d544c2894904ae56f493a83b10fd6139c40392ed13e1093622f8993134a0d041aa8977126e095cade927507621fac273880725da266a049c24d136e26343ae816b08be4b848c592271032204426584c101521ebc421910f103a024c4ea89cd02ba5352049c0330152117c0f081e303ca49dc91792752396024c9ca883d0f261e9449780b50fce1914797424d88be0d7c126899d13ae1d7c27c8619244e42f440c881110261ebc421910f114e207493b92752c3201cc49682e7130a0cf4488887b12921b7c4f8828110ee4b3424b89d085cf07840f193470d4a5c3c4fc424d88be1d7412692e12316489c40c881109821ebc421910f103a00cc4d49277245e49d4b0c939527ba20f2126c1bf08be264c1268977067a21ec49b899b263e4c0c432886b221e1eb493a82812509093622f861913a61d740df84f301aa0d7c0f381e303ca26544d0824d1246080cb0c8f7f1f0e0c3c173499588be18644e9875d09e60d7c35288c5069e1fc478c8936849b1d740df81e703c216a412691b10996265434b82d8849b07840f1886b0f5a09348b3499988be0d7c0f381e329fa26cc4cc89a10d4646dca7f5617815e5beab05c409137957768ee88e2ab9b47744c248a1834a0674450545d80da5172ae0c0af244956e60e280c109de56c694181848ba702942e98274ab2703a40175591837e55f28ddc06511d920c60df91ba873f20c41cf55898a6215f42bd958580e200baabfc5a311d21bc40b45577a9e6192aab4c6e1098221dc432925eaa7714fc46685aaaa67197c229915aa9cb15f40f185590daa42e4b0e85d10a7d19d62be86748aff15fcb0b401b80365392342c01b0d09549600d96d8aa43006cb7c52c780364b1aa84c01b2d6d536600d96bea9af006cb4b43c980360f22378c01b0de13afe00d8ebea94b006cb384bd580362f52941c01b25050ebe00d83aea8fb006cae045ef803617ba355c01b0d5548c600d9230a8c7006cb16545b803656e2a1bc01b2b61505600d957ea80b006ca0254038036500a9b9c01b2b25085e00d8216a61b006c986537180365052945c01b25154cd600d9462a64f006c993532980364ca2955c01b25554cce00d9334a627006c989514b8036452a8b5c01b22d5460600d9180a1ef006c87b512580364492885c01b2215423600d908ca117006c845402f803600ba29fc01b0a7d4c6638085e8a5bb0cfc1aa8900a5a30d0c47252af868e254a91ac93306a223f44ba493391fa24ca686c45f04ae258c91a833910f60cbc47f89711a1a259294ac27f050639f292ace6724aa3ca292bce6724ab0a04791523592c60cec4ba51999f0a09f47434d0d83721324b52828124a92eae0f081e5175533be6258d0d046a33ba8cbc1a5286d46360f381e32da528ce0dd8a32a25f06ec98c51238ebe42f212dc43704b54446308970889bf1bb426f45778ab215da715d5cd1c5543f6039945a93df14ec4f750c3808a5292827c76b2aed199e333904ea1331884b5740fd823603f2842c6ed2a1121ce2a888729f931554aee4f9f8a92591a7b6c1bd2b2104fe09f8fc89d171dacab447c781321f1a718c01b052e117c8cc4da383764632519c75d2529109e29d8426945b0a2ca9349f38cbe368a4f7c6b521f914e629c8f251e7a08cc70c49ed868a24da4f5c54d0bc527a67958f7f045e022c718415582aa4aba4f3c1e103ca3caa43cc76710f1))))) (q (q (q (ReplayFast.packedGroup 6 0xd441a3833b01621ebc013816b00320334008845f03c2078c0f280d5029618540bc825f03ae3c9212fc3510dfa0364408910f08be03540f182e30532232412f8611240a25342ff8f9485c7117c0ebc203126505e673592171cfd052e22f80d5004e05ac00c80cd002207840f18935135a4b7c841822f1cfd02c6013816b00320334008845f03c2078c40c80b101aa036496f80af106239fc4bb822d06d5036619f836b05fa48d2058c8191016117c46f88e50162238a008c45f05ca052c47b834706760d4c1a888e511c6236c46f81b9029e004440588190163478c928401182960b9447b833b11c61f140588011056a23f447040b182960b9447b835111be117c19d88e304ae079c0f28fac8023075c0a582e511ee0d4446f835311b607940f081e711a2009c00c80cd068e23940dc845f0676238c12b814f02f2036c06c82e3016200443fc87df0f021f3c0f18313080e4e9c0f88519057615cc7e282dd1f0915ce0a582e511ee0d4446f845f0676238c12b81e50e3e3efa203c14b05ca23dc1a888df08be0cec471825713cd0c4e0f081e303ca175c1418f2317560b749ed821085c739a474681730082043cafe87811d321f3cad4417982960b9447b835311b60cec471814f068e0d4446f883108be095c47281b906be079c0f181e502f223841718f811a76201a171c45f06be078c0f282e311720652171c1e303ca345c16e8d3c82f3052c17288f706a6236c19d88e3029e0d1c1a888df106223940dc845f06be079c0f194fd05e623bc09984f70329052e37382e508be03540498027003205e41a3833b06a60334171831311f6240412b8407217a20448878805053a4bb4397891324a2052c903440786a61da43b58917080e245224bc25701aa1fbc40c872886271b9c2b9892505ca1b9c0bc834706760d4c0138019019a0b8c17380930626184c24b88188c274b848fb8985080e261a24bc45f01aa1ebc84180732a690c4e05786e702f20d4c0138019019a117c0f2861285c70b9c22f80d506be079c0f181e5067e27844828977015e095c4188c7d1d1a39f40ca82e302660bcc4b242e7837a06dc482417985ca05e40de81b7134a0d1448d41798dce0b944a98925012614a429b82e7131221ec19c832f092e27d448d815112a602bc4d2845f01aa0c4c84180730f5220643e2817921d6131c4fd848911cd1ea60f081e3217a1d94b8789fe862727d448d8953015e1ea43e090eb080e27ea173c6e705ca254c0498313029e246c1a2840305cd1ca614e872921790b9e4d2809313fa0b9c8fb431388be095c06a8831062613cc39889fb255a101c4fe431388be0d7c0f381e3032a04cc18982f312e90c4e0f181e5062622e616f82e31f0520c622f82570fde202c404c29d0e5e4942189c45f06be079c0f181e506263e044058807832a0b847e046e785ca024c1a783510682246c34886e713f91a468fc82e788020b9c4fd434186860d444d2433fa55e24da19ec34f13d90c4604984cf0621064e371809303260c4620088f285d3068c0cd818485cb024c22f840308020b9447a88f30c220ba40e08b8f23161784267897311bd0b9637e82e5037e06f40db833f06221a42172c45f01aa1bf40f085290a6e079417289f70eba0d04305894d0fd6245c1a2899f067a489a3f5c0af25b50d061a78343122e25144cf42e58fd60b9443689b722a60d3c1a1890505ce273a172c81923ee0d0440c91f708be035430887ef053e44cc405875b09e6117c06a835f069e0d0c19b890513a625dc4f0899926460b944b247eb927614a429b86fd0c161d6c22f81e103ca178419e92668fcf117c46e820311c11b9e20180928d2306fc0ab899c89cf1bb4a6344d985023df224bc60b11710d5606594d4867f06fc0db891486230cfc4fb430f837e03e2126c0d51061024e12680930a065122174c45f11ca0ba446d915310d6226c87392d111bd0b9e40c886d2a2d0936188824d08be0c3c06a809305ce18441aa890512364bfc9a285d70bc202a4aac88fa86ab0d3c188824d08be0c3c06a80930c5e0784294853703ca182c2b98f2f01524d144c64311849a0b9c0498311067f117c4fd891506920cccae689488623093404982e702ae0d0c31781e10a52009c29b81e50032033418888fa849b0b9c126834d120d0cf60548f2e849b0c3c17389070dfa117c06a80930c2200ac01081e1004e079400c8355049a4bfc9a285d701524822187c2e711b6055c47942e988be0d2419995dd11bd0b9e22f8297012618bcab38611004e008407682e7061e23ac47988e3067e237c24b88f70eb60cf40a7845f01ba13e40f381e30e0e23941b7881910224e94887934702660a7c35082e905f6238224bc35111bd0cfe0a784fb08be18448ee825711ee56f493a877107621fac88788071022225418c91f90e4e1b7c37388e50c7223c41b081d50bae136425987550e4a11ac4f9430f81260b9c18781b708be035419f80f90f4e443c899845f12f215ca19fc02b0042009c00c80af2be50c3e1a1898d0126117c06a861125fe25649a242e785ce0c3c19f89c6861f00ac0108027003257cc04982e7061e117c06a80af268a0cec19789a4861f05ac22f81e1004e079400c88f7067e0cd406688df11ca246491142e790f6024c187833705cd0c3e22f80930c22035495e83370ae50b9e3ad845f11e2) (ReplayFast.packedGroup 6 0x83c63a42598ca613fc27e881f104a1f6c3f98893125e37d433f822b02161afcb548432841f0a3ca3641d983b21e5c6a941d98f26076416b8cf683b31e4c662825f089e36cc0888d8f0dce0ddc21a81d922d2347ca3987b30f72348c3ed87d500ba08b410795a9266e1e0414b82591b7609ec04692e31a811e4e12f843505ae1f7c2aa94e7248620a43de822b0db2156412f844f086a460c3c987e79a3e0b4c6b047df84be113c21a8d07195604443e5d40f02591ea613f93ec8f2733041168cae8e53341c9e78caa8dcf5a2c12f84351b5a1b9c67d8729089e1b646648dc300860444566968b1992010c12f8435071e372c8b4946d048e180c2d94729ad1636b412f8435097a373422d8cc92816360c383c10f27691b9eb458dad04be10d42aa92432d16364c12f84bd035a13fc3a684fd045a08e46928c6328e626c4a0082f68d5351b412386030b591a460c284968cf315f42d7463982d6125a30ad4170795184ea118c0e8ae7010c8d344a78b921c7c146860a892f13ec27e896d1bc2130c2608a8e883b58cc0069686880f154ca17437399be1cfc3a384bd0e4a338c380825f09f6069c27e8c171822130c54783e129a90b96328865305ca341a1b5c4ff09fa36249c78de68683097c21a93c926bd0b96a058cec84bf097c17284fb09fe1a4c247433f86062e8a12fc73f0e8e12f4172825f0e490b96172833f06822a7219fc4fb09fa235c19f84bf098a2a9219fc4fd09f6235c55084cb153d097e12f836b088e0cfa1b5cce3088a0f7c6df425f8bae0b9427d84fd0a020d0454e85ff06d62a5c5488a990c1e097c1a395f086d70b941a08a9d0bfe175c27e836b098606ec618876723be13f42808c1f0c1e1d9c31c436b8bae0b941a08a9d09f617fc61a850109f63084307834724422f4a1a0c2e509f613f41a08a95152d0d0627d84fd099e1324617433d90564e52189d38f1b310c4602b87be85cf035c30785e1231d0b9617282d3277e0b5c1a9816b05ce35b465a813106220c4c2a482310ff90c4e0d6874d05ee13ec27e8ced1a0e33cc21d82dd174a2e742608b9e85cb32d419e8341097a069c0cf818505ca09ec0b581ad0e7e13ec27f874d09fa123c35f800502921b743dc946d269e209416c831321964e3c3288db2867b0d04172827b035a1cfc27d84ff033e1d341b587b9104a0dcc24781490dba51b49a7833d1a290dce0218035008236fc63894511a290dae1a0816b00090d0619f8447087611146f4923b1b7d0cfe67184390886334491d8cc4867b4c746df43138f721eec41288a9219619fc33c855328ae344a188c4ff09fa042c2168d6085cf1b648c242e589f60b9c1728311098a0d3c1a98b6486230b9427d84fd069e2d72172c2e709fa0d3c1a982e485cf13f4173834f169d0b9e1738353069e2d5a173c4fb09820d3c5a842e5899612fc5af42e390d61eb41874299803a022a12fc1c1171d080ea058d8083af129cb704193a87a33ba0bcd4ef0426536c0fb81f9027e452c96341778d5253e20a5ced704fa3f6a079c5f10bf614fa06cc5f50c0a1aaa058c6950d0e14fa049c0430711009e088843f083900662a884430e02507c1c740118022117c0f180d900320d0c19b80b080330364008814b03c2009c0f181e50032024c0bc80f3065e0d1448080cd135a05dc96f4179802208ac01081e103c6079400c89e881e7024c008845f03c2078c079827d1e4a080c47e8d0c81e7024c06c801103c2009c0f181e5003203cc19c80cd1cd605de73f822d2e2903ce22f81e3016325dc47e919f12c5024e06c814b0162024c1f781e703ca254c49a879306720cbc47d82e7126e5a9426481510ebe273c05681771032204c40788a7093e470c4e188cb088237bc7d640d983ca117c008814b01b2009c0bc801902d6033430a80b1061a0d5c0f180f3040645e47c48301129d03ce0f2845f029603640138179003205ac0668615126503660bc801108be07840f181e501b203cc12b8f7f1e5608b47d740f3867a23ea06cc011029605e40eb845f01aa06f40c980a901e61eb43d78817092e448c06c41d788be07840f2807304be080c11781d684bf07840f195db1e49064e0bc801108be078c0f281931efe095c8cf8932832705e4008845f03c20794101819303af3cac12b89328327004422f8203029606f40bc80b1045a0dac4088805061a0da41ab845f03c2079447e893312ea095c48c92ed06e625c425e920082f300441a1834f02f2241422f81e311fa467c47f417982960d0c1a782e708be0354049814f02f20d040c980a9242a10044ef419382f255642eb83430682274c0a580930c06267c8df8401133905e6008822b0a5214c40bc95592e0e27920bcc14b0162024c0bc8691080627f20bcc0a908be052c06a927a829702c447b814b25a20cdc1a7875f139e238c46d8819102606e43e288a70326175caac80a90622479a0a5c14b016223dc22f81e1004e079400c88df04ae238c43d8339065e23c446d80cd11ca1b8426489191395052e008822b03c607940bc40b186a202c4008845f03c6079419d835311f6240412b8f7f040623f447f40b18022078401381e3003205ac1a883470676033438380b1029e27844718935135a052c96f8e7f0f5a08b43e540b1802208ac22f81e303ca0d4419d80b111be238c12b81799efe23f43f340b18dfa)) (q (ReplayFast.packedGroup 6 0x1992373c05d14cd16b602e92fc8a0301748da44ff80ba445a27ec05d119913ee02e9160894f0174878449780ba4492228c05d2171101e02e90c886ab017487f42bb80ba1d520d9c05d036509663ac950c8407053c371921a83bf0174a2e83aa835b15141aa867e834f0cec34f419f88924ed2098c6510a69017602e81a71ace13ec27f8497091e10d422b844b03be32d40cf813122d2069c6b387510e7e13ec2808089048e4fec208419f840636649e68da88263080c65a849709f613fc2478435034e359c22b844b03be04c46b685471f4a0b446b04131a2d2125c27d84ff091e10d40d38d6708ae112c0ef81ad033e1d342ae85b30fbe04c20efc1df0406325c63b840718e9077e65a820303be129c68a41df840615549fa8e49050609646f3413185f24bd4af4405d8d7e080c0d38d67026201740ef8e490a9a15441f18df883bf080c671843d0dcd01768b4874d0e7e04c424586dd0d7e140427f81ad09fa1144a05842d08560bdc08580250c9a14cc4d883cb196a140427f9169260a080c1ba80432b5a37346d48d8b1a6a376c24b81df05ba017465382bb01221e2a228c203034e359c27d84fd1bd233442a891e50086112437e85ad234d04c635f8203034e359c22886d91ada04c46478547196a010c7248d99046a4a62373c4970ca231d401f91888d53018c122920e8407080c6a94691850643b486e4681a1a200f49b446398a5a14942d745ad82d613c2253d3cd1a0d125e0d383e51acd101e2aa8e4886e714942d6436b806e43ca1aac87f11490d0632982dd291e427c979431382221ed2172c5511dd5097e22a937884b3069c1f18d668407069c1ee8d6683b30a0c9e241b18abe129a0d3ccb503b206c40988d6d034e08c42a4825f086a52149af87d702161eec6ab87e6836307646b681a70a92097c21a84bd0362353411d8cb526c6116c92182028363069c65a81b11b520f8464383130f721f541ef8d9b1b4d06c60ec8cb504be35b40d38549086a08ec7cf936326be1f5c3ea81110f76224c002816b02e20dcc1a086c507d61a0c380836a834f06b40cf8149034e4d641aa8d52834f076412c8cb506aa35b412f8435097a06b43a681a71b1e116c6df940b05ee360432992f3114622a43f987bb291e001416e817118f2322c1479192834f07643a6873f0dba35b412f843509f613f41728d4d034e06c40b583730a8a1b1434184c9099e310a1b9c4bd0e8e1cfc65383eb080d06c60d38d4d05ca35e412f81d9196a35b421a85450d8a4bcc00286830ca2194c3d987010fe606c41f5836a834f12f40d381d9033e02a40c28cb5007605c46a6874d0e7e1b746b68747079a0f7c392923b092e1b141b98aa6892f00ec0b8825f086a376c6fc8de90b76044462e81290f7a20f21b9c1d91ada097c21a85450d8a1c049b78de685cb32d445487bb06e60b9418983e1190d0c4e12f843509fe13f40b8803b025218e408883131af90dce45487bb196a097c21a84ff09fa0f846538171007604a431c81111b164e3c6f442e591521eec45187f304be32d421a800502e20f840d8c1d9196a35b43a881b1035a1d3416882f7190a523c16e8c792326018c1208285215a088212cc35504b207646b6825f086a31446798cf726b234541f082e518ee32d40b892f32d6222a21aac79703b235b42a3825f086a0e34412889306aa125c1b98130892f33cc0ec8d6d04be10d439f84fb0e9a13f436e8d150d8a0b946078c15098241f21aac1d91ada151c12f8435071a20a43de838504b212f40d6873f09f6069c3a684fd196a125c63c81310dba116c31c940b1b1635f462c82f70d8a464c60783552845125e0ec8cb51ada151c12f8435071a20a43de8385097a0b5c22d940b22d2508431c84971af918e612f84352839125e4108787103e1f6c64782350b361b146c58dcd05ba24ba1b9ccf303b235b42a3825f086a0e34410878710521ef464782350b361b1468a844f0e5109660cf81ad00e605220ecc1ad033e05240ec83df097a097c0ec844d06e60964683946d069e11643a3873f080f1c9424b425986e6096437386a90d210dce12f81d907221f7c1b98793080e096431c86e6880f01043a681ad05f2097c0ec844d08b210d46cc8de91a52379c2a9822d0e0207c43eb87d50fa61eec449888b0d02101c3d4864d1b0a350c68f831b0fdf042c167437384be076422c879306e51f7e122848b230518e6354825f03b2116439f8747097a175c39286391bb6351c1ec85bd240a329a31cc639217d1aa612f81d908b21cfc3a384bd0bae1c9427e849318211a4612f81d908b21cfc3a384bd0dce175c39286a903b212f40cf81a71a020f6434846e78dce1e4e1ef81d88f035c646bd46e784b2097c0ec8459086a37e466f86510dce344c2a990bf2b8a05c44518ca3108a0f646bd8dd88dcf097c0ec84590e7e1d1c25e87250d5351b41a7849684b309641f081d884b31bf425e81a7033e1a42107c82b108a349a0ecc6e704be12f40ec845b1aa645a410780432816097c21a82591b161aa41c6838f0aaa37e468a829128d91aa60878acc84b3010ca05825f086a13fc27e855121962094449870704b2042c219852d0c9a149400c867f1b121afc2d886a90456490c676425984be10d49da420f835a1d34a0582f71362097c21a8cc119c632ec657855105ba0964a7388731956) (q (ReplayFast.packedGroup 6 0x15d403083df0c5e08aca53837907be0184115857528da24144a794a7269e10d422c844d12ca25ec4c6491ba8864cda1bcd46d269e10d422c844d12ca246c4b188bd06f126467a18f471e8a24d4735498da04640547568935203925ee2a7828326be044475344b7a94a12da0e8c1d125ee16ca4a6c6f1096515d64bd85748a3f147c9c0457587c215d23dbc13702411e8601d87bb0f4652421bccea51d963b34764898d1ce504c61bc81308aeb0f741e6899507be556414a8905129e529c2ad804b081a018432486410b3e266c041822b066e556414a827b269e10d42ad894d004a09ac29f868d25021edc4c88575133a04446e787a11bb92536115934f009600bc845813f1322267c08d894c933f042c9a7843502420b4c0a381b30aea267601d812d0f661ee441588450faa07ac67e8d031a4e34224cdc1a30352017c04e933901da536429f4995932a022403045759922312c6528c9f192a32642ba8c8c93331f5c0f549958096156c4c9d2f10821264684b8979a7020b6248dc97920463d1c48d901892f31e840b89015201e25e47a1498d8e02568a4c4c3210529261e7d9900a930b3d1c7dc827f2045260e75c868120a125fe7f981711d3d25f62a99484826302442dd854b026125ee123806092f3044466d490580c615f4122890492ef4c1c7fb497591164c62483c27b1e5e241c8a8457583b615d420e49738926145c28c8c5d213610624b8c82b108a58cc006841a929f0184044894e92670a0c49949659e823c942ba89228d030a0c340494f929e01841158247079a0f7c1f084110c5e3b6472d8eff12b23bda4b1d0171d5e40ac4acc2830b765a3a49dcfed1f123fdc0ed85751ff224ec7f9494f89124d3a49bc5bb2199245e3168356920f4caca0947b785b2199418d82ce8043007c010801d0b3a55fa258c4b1095d1a4648b86911d8609f47e6469184fe0a0c74944af8b9e0f2a192c4af232d0776b5685b10af243e2030c3df07c2241c031805f003a4d3c2ad8937128e104432490b500c20c9424585b10e52253c48383df126e0f744a384110c921904030862f00c6017c85a83250ab64d3c24585b10af21ca44b187b70d220de400e805512b2024419b83512dca259489b8fd520763c7c24881dd0b82043c01d929a92cb16ec048827b066e0d4489b8491077620ac44485e70a9640924b1c063003e43e419b87de92b31edc1ee83e11d511ede3db8691269e018413d83df07c210d475687a11dfd253eb7296dc8f6f1a444838937128e1044317864900c601849a7827b23460f8421a855b08b2113424585b10af243e44a78ef90f6e57a4785494f920e018c2ad85b10af243e49a7844d086a1e844a787b72bd23ada4a7d34f08b23aba3d0c09102e200ec3d04691a69e0f34348844d201d252637884b88d2301849a783dd079a0f7c1f0890700aa10d41bd86911e2a41bc762811114c600ec7b4812d0f665a341428fce8d230f341f088f30d223a92479c3cd1ded1ede2a587012b8e4c62348c691079a0f7c80a469182e24d3c21a8937000a1edc445890700aa00ec088837b0f665a344a384110c5e1924031805f216a0184192827b079a0f7c1f0801d2632298c34896dd12921a5c4794949adca1ca2348cf6b050a3f42192d34f079a0f7c1ee83e1003a10d42ad8749091625242d896dd0ada113462581db1ade35646b18d75083a3572030c937128e104431783cd07be0f84a36806119d231fc6b78d5921a2153c3484061a69e122ca36804b120e018c49b8947082219242ad85b10e5215e4b54934f00c2007c4a7832512a7051c3a3494f85f20b3c4a6c45905b125262d896250e520d8c13c4947881212342d9494186c623a415d493b9fde10747f849378102241a29ac3770a6924d608881710076083c3d9812e9267024434049239e9a3d0c7a58f251e8e3d140ed841c90eb05140d9451fa3f64e3a20ec54b0b760de4249865110ea147c41b8849083914d6328854b012200ec2dd85349237044453149199cda3d5c0b88eda878f0f1c25a49179ce23d941408f30922b3cd473a82811ee9244e817810f1e0d241e9a789071223122c2d9490f899e1304543490b82c6057c0174907881a23b2482c8ed0ab610342d749018ab6240402583cd080a0ffc074808a9203187ca9c447788ee4a4a47fc19b246523ee1b2813b0365037e07280df082123de1b3813d0386428c0a48087250523d60e580e1036523ce2ad85b084b3134412c48f19c620ac2035c06b00ce06ca477c23d248923ae328802691cf00ec0b890c690fb151443e48e5864e06ca471c4492489238602496ba90c71124431913b28e9237e46f88e11e3a110c78648e1886e10e478948df9e1e3c8246ed0cf27410bbe083810102763e840d9928b0f2e0bbc99480a102d1236e05081b291ab1b8c8de48d39e9a40a411e8e4491a30a8cab248cd8d3e22e432d865d0c82192415d48b9ac261a7a452c54f03d9017602e945c90f70174a72457f80ba15fa439c05d2a7520c602e897a901f01744c8480b80ba542a403c05d2db51ff602e96f28ff30174b7842ef80ba0bba2f6c05d0bd91f9e02e954c8fbf0174b5347b580ba5a0a3cbc05d29c51e4e02e922a8d670174359478b80ba58423aac05d2aa1198e02e86628ea30174b0e474d80ba41e23a3c05d23b51cfe02e962e8e530174a38466580ba) (ReplayFast.packedGroup 6 0x3cb6220936e9e471d848ea4f2180925ba278fc2832d1d3c76a9493129e33113c9c24f159de23c4e7f58f3d29a63fe2787ced91dda09f472d4f0d9e7e40141418ea09a0f3b6477f82831cb51f2e02187ca97af10340088d06971b3e2c1168f3e867f0cfc5c6830117ad3bae5bc8bbf1db7467c5c94ed581fa0b6214cc01505313b163208649232d3b0e40f838c9d730a5475a8278973b10ec5ce90629d6f3fac9fa8f3c9d6b0c6c14a4b03aa5248c2568cb0315a22b9a08dc11b03652b8e625822d19d129fe3ba86dc94db29fc1808a6c95b72b645298ad514662b2e56d8acb05fe2b8a5cacb9517893a66ab2801d2a953a5e29985d11a9a0aea683d1811a0d3a4e05082789d1f38fc7c8822f1e8d2d7e8328b5f20be237a4e9c5ad0ff1270e5a38b3105fe2c722f7c5a9224e17bc893876f13a64cc4a9089c309fa1a12746d1810575041e083810103651ade35b82ba9cfb1dd4a904e7587b20f6c22d4e718c4222c2734c2d906760b3a732c1e30e8627ec2534b13963e2ccc8cf8b129c5f01ac112415b82ba056a0bbc85102ed329635196a12395056e0d2919702b632926fcc5ad086137d60af93269bd723ec051932696372c6c59d82fd164537661b18dd89bd30f6c2ea4de78d76123a6c7d2831b1d3786598958b168517be2f786ad0ce125ee30d861d12f5329e995842f194d3776100822309f7312c27d496d966249bc5a143558a5614cc35e8354921f25b44878a8f098630425fac06324224d2c29684fb11f62fd4a52802f02be1bea6edcafb15ea133c52b4dd9921625926e7d4a5096924d621d89349b9b4c4452c4dcb8342029c8464dc38abe1a7a5fac16502c61bea06ec0dd17e936fe2678a849b770d5c6d9c2bf2451298626684cb14c136b63a8869e84b73fac7f78ff31fba3fc412d8f3c9b53447c71c4a559d423cfc13e8fb094a7297c52982ff14a92a8625f8aa09b4f46647944d998a4214acaa281fe9b2709fc1418e9693c703744f14d8f92160d5a6c5c5210a5a1a7a6c4c0a3294a0f2a6c2c03526dd360e38085e29b032bb41818bf69afb17441394d7ba08a3ad41408fc29af3174415d4d6d95ca562c57a4d678eea5484998864b0dba31fe30d80b095d739dc1408f3691cb31fc6b7828319d1050e1b2814311ca433a56ccad915d60bfc5864d619f8a35841408f2c9ac339b413f8e8e9aaf0b4417b4d53ab3240126a6c5790d79351e4c88ed89a6f09ec9ba8d369a870ca43ef4b95982a2e54aca8a889a6f34dc9778c7e9a833ec47508281200934f62a38543200934ee0f081f7261934d62b685710ade0eac7c64d2980863b62693c54f1c5d3496a59841109020f4428990850f25348e4fd92289a3f55241ab4d178b8a1bea68ac0a12969344e22693789a1b0d9c15782ab0bda038c9674cf3a2da42846794b578ea22d5a684c02504e1341e2ea853e926333cc124492d814209da490c557197523e64908931125a28cc47c4d0395c21b8c5854d018aba444a67ec7610d9933ee3b18759188d33dea9a878b817e02dca2d46f78aa2155491e8f7c8de71564386878a865b0cb437986f699e715f43a64b6985fe2da2677c5572c1e580c38c870f0f1533b615f835699c70a8c1244cdf86c60aec4d4c35513513346379832c995f1d0c65749e193c21f9a664c76f27ed33163628fc69983133cabc4c9f993e0d5a65dc8070c1532d62c286dd0d6208a2647c5d1191d32be2ea89fa99574e0422d4ca78df25312652c8070df5328e3b7864a993f0b44196816302be4dca64cc6050bea27ea64bc5370a52182a64ad0b301320ce41384c91a19e4a92647c32304e53236331915a99171dd4abb4c8780ba0eb20e2c1c5030932163529678952b1c4454a4c77a786066c63b4c79a9da10aa63bd5070a561d3263ac19b214131c64fd82ba98c71d0c18f82f698b302c436e4c5180ce089a429c01d10a5310e296915a986b2b949378af497a71db439f4bab89f6089a4cac55513292e9615d84fb13f6089a5d1c44508923f5a5cfc44508923dda5cec44511bd2d7e46f844920c926a6379853e90a7004c4d446b7a4f21adc29f472d90a605da284c1bf2b221cb42844b578cc6116a5a7c68529e512862ea844b09411bde37b853e959b10fc2248ecc954f198c54ec5ad22b52a5e72e8e65087a397a54ac71b05752a1e27683ec94cf060c8594a219442298e5318445088e411a531d0410892414a510d0af1e0627fe2218f0693fb15fc1d549fb8d721ad429f49f9a94a12e24fbc533059d173e2e782ba93eb02c416c49f18ec21d8c60949edad9a0aaa4f4c5c90a7d279e19080a12895278619081b293bf1c3c38c82ba93b719a437d49d788de0aea425c403075511de16e884a80db01b423b49d5813a03b24e9c7410ea6192a4e8d407025d273e35586dc939b02bc53b487d8d8a21f24e5c5892215271e04b80cc938753cc99e49c18ac650fa4d6c2011896199417888070a7d26a600f8bd4934b11f495249a18e861ce436e499f8d56125a4cec56f1335221e2a493d92cb6221a4cdc5471bd52656222924292f702c4a794965828e21d2231d28303651186434886510a2215423084630e5a062c24e496392c639e42a18e7692c715242a78ed4929f442c39249058de212ba030c3e100c115d65e28b9505fe30521bcca2114720bfc5144061932a0f341ee894f120a)))) (q (q (ReplayFast.packedGroup 6 0xb5c16889ab22fe15749e0916d1ada167c85a86450c8219242c5840d0022100c08d910b29560aec877848f097a11ac8a68b9482373f5c4d5840d00220d5c482830d19be0cb43a185d307da4bd424784350e0e485408d95ab0a9a2f9a97ac47f08d6533a7c4d3c10a720924b128f890ab20b64a808f2f157e4a7c889c1cf21413e260ee85b1157e1ca46478f2e9b331034322840907ca45b499f8649002236642ae8d01050e167c16b82d1065a253c1ab4d998a7209246b64a63a5e6191447f8a6304563662482c3a722aa11bc23f801d120a0aea6cccff71de23fac71b8f890086153402c8be694c742d42ae86450c5e444c2d88d9914c54bce3228f3d1fee38dc7c4854f06d545ae0e1840d002210248b5848e80e3422c03852ef93f643e2642cae515f22b3c57d8a57190a2bba5aacae51bb6578258fcb1f16aa0bfc59945e9a97617a2976d08b22bd236e04e88daa5c317a487688a4972b2e545df52dd802e52b25cad18b17294b6e06380bb211545ae8b58148a5af1b142a28d8497a329e45e884c917b14b46221870111092c7658e8b4729822cc2966c42f1e09298e7f58a631fed4b261d790ee8ffb11ac3fe4aab81aa57021bfcaab15822ab455a8ab906fe2ada91dc2512bce30d230dc40d0022186c30e8b4e939b27345144329865248ea482c6f1120a546a963d45524f7174c1f649aba4f63e1c1198e451c6a26ac70752b98b7a314a798c47d16ae4b22442c885071d3c2ea298e6a9e073bfc77682811cb5298e71b8e9f1e623eba4ffca631e0627fc78552afab7e092455d926f155d4aae9bd8d79256d49062de9240a1ab43541c54dcb8352372a950cb0515ce2bfc8808a0ea53f2abcac58aba910b43544f54599a9560d5a104d0f92bce18bc5628acf1fd638dc7c48ff50412415401c8059110a16628d4d1a91fd5314e2a78c5303e54a6e331842aa5331d44b39529387a60a5293dce3904663e2a93bc0c900a549d63108f82a4cf2f141818c14a4c3460c0ee52518b765c02926c6f109e12c6e05394152b0901ae00f806a957f2c6c55f52438a722ac2293c30b0a4e07c291eca0d015e295a91dc5d10df538be27d8e2e8b0758a42c1406d80da0ffa91ac3ad28ca52327b7c57b07fd28265048a12990f15ec6434f339792562c60a4e739e6639cc1408f6ea37303548dc4ab395762af45598a5127fa2ad24e9c9d3036548ce394853ea46308fc57c522f93f60be22c1d11b074e51a42c182f8a45718ac915484b881a5034425522b81d60ac2911ca35015e2a2290ec57d2d652e765ce8feaa4373d1c11c8e3e80d700740b4806a8e0f38e47228e0f0e0e38d290bc55d0cf148568038ef31bde3f7a3e5c00b0f95483e2ad8678a41354c48544f399c8638641418dfe89b339ec26c8f3880f700e403d50558a8e153482a51f39de23fac8f8cff90d070b947ee4327864e05a233ec6830a3219f28f1c63d01e6190c6a587511ff1477e308924ca3b7156cacb4aa191ae132c550503b8a6640ea8eacbc90b2a2f1a8e1cbcb178a13045e14c11897e132c60851bf8c42103400885f101e627ec10e85889eb752647ad49cba52e272a72ec42f11bd060672e81f282fb06040be81b2a37b529425d51b78e1a1ca28dac17f02f606ca657c74b195d46a69a18f3ca34f010c8d4411ba00a3bfc7f387072055045e08b811a973b491479e4b5f8c3a162246fcb5f11be111c5ce519f8e9e1d0436e519982ba13840e2519795622d1c2ca8b44a31f157c40387090c15461610e8908a2ef0384a5049d3864a274a8b4d1f1204145867bf8faea2670c6c79745cf8eda1b7217dc5cb0b9d0b2e16582faa11b09ec8464fd79fae010c01f8e5a885b135c2165127a2965742892c0632aea1cfc5d5511f931a3bfa72ec0451cb9445e3b689cea1ff066c1ff4c7186ca31c2864d0c9200640a477e89ab1fc943de65882e51a914196832823b2bf13f161348fc4a1e747348a889dca1e30b4493850eb8d623c727e8cfd11d4200f479f4fd1808a3f42866c6b92421432611a8f879f0e3e2c77289ab1f2d42fe57d8add15ea235452b50b98a56148c2d74ced99da0b62857c4cd09962a3a72ec03d00823972855c0652925427e3a587450cda4dc284dd0e5286942362e98f2e86e714b41b9508395ce49bc57f4eeb9dd62bba83ccff91de211247f545618ac20e5a837d3510cfe19447f050659e7e3d1421f8ed8a0c708ec7a3505f9d3e3fe47f591771fb9411601e8e5aa0771494305486390c6400a817ca5115762b045198aac9fb7452c1574fd79d4200ec7794fd1807e39aa7e7d2d7255523e64f288f89f9b44dc27d4fc78476577a431cf8b04623cfa156c8631e7503869a68063269603841564fc5843a14fa7e1cff11d3e3fbc7f989351de13f067f58fb3a50e3cf27c6cc990c5b18b44ef49418eea25026c2c4411b09006e7b2801a9ccb1cec7324a678516299a63bc2a118ed218e02188628f53153c3d44093888a024a4d5c44913553e0e9a092c69f03148ca6c4f7f807e4a7a7bec6bb28053dde7b293329eeb3d9487b4ae395c6352a143c2872a7933ee3b08cfa9203240403049c1851227021e3c165078d23d61b388f49ed704ec8af4be18ec62f82079cf6901e5279e14689e69ed310340084f65aa22004227dc20109f53cde27b92b8870f15441c34f3580724a82798c5bd2439) (q (ReplayFast.packedGroup 6 0x3a6a9a0c8e50fcd3306660955a927f24fc79f854920054ce6a8c8f489e173c2c7504fdb802200bc7ed80cca6674ccc80042ad855a3cfc77994591fbd0ab692282ad1e994cce9228f46a63f405c8128493203d283e9398a0e95ab053c56a531d812a03b2989cb3324de2d42988c55f1b590ab692282ad1db1420e21d903e984f13cc27b84f9184d2c2e0d494e894c329848418b0a917b22f480d530389f608a297ec2a113a91aae3558a7ea5ef0f8c1e884b490df21bc2a493aaa30b1e64005807c9fb74a0c0904c598d523162574c9b315d10b9e3ad82e69f0318a48c24f379eca3f6a0bccf6502f131262818c4891cb34dc4724c77834631da73ec5311cf93a5e7b28f80854b173415244b1814612c24f4c1e513d126f6008840d13792fd60f18bf485df0bbcb564deb89ea55a21cfc377073d34b62e68e9699e7072c6f546f38e2e1bca62cd3c119e52ba63588c58883b10e420e4887847a221a4d6c1e7135923362ac88cc95ab0d7479b4aa195d22b52262cd2d15421312979d1fb0dda4b04a25514793f64bca764c9fb25ed39867308ed308823b22130c08f26d6451c13052f9842623c2823d07b208d4bde6e582f696a728645a58b3311b22d4a97ac6c523c92b362358acc854b0a94a8346b58a5a1ad4a9852f39b965012495c73b12554bae00285f90cf92a6e98a917b0a7129c65388a9b05fe29e2966c13b255f27eca0248cb9f72232c8084d439162527c6a18baaa527018c47648b1a10e277445841ad835a19443298fe0a1d3406477d844120493dd68108e3f1e8e43a48044f6193ca2492668cf750552068c6684f5d8a221dfa760cec11f923d842a28f5c93a711b423589d2a4c710fc7a2523d9e8e4d0c800523ba0063bf481482e51fc9488e9c481ec94b7296c5fd510ba2164e82905ced927ea3bca885d1cd2215478ea3280e701d60ea2166cf75059a2c32885d10b2c521484a68407180e200ba530ca6117f52c3671882a8961306ec2864a5f961a2c242678a5e8a0b442c84e42e385c614128dbcc0115de16545ff516b8072010c7064a9995322f2a568cad118052a665e28a9914ed44669e28ffaa2174734b148f7524160aa2165d2eb059543569378bbea0c338c4856505f921e3f367a393c5200133ee7a39021047a38fa165cf75055206a41658e309163427411088b100ce0ffa527c4cf149d312667d875d0ece312278dc0e52b253bae08b87de953328cc5d64a03953229e450188d915213b067e485530a9241a275ecfcd0449373624083a897f7373457f4ad189822fea54fc15d0969131655284c5153d00a61e8802893570474ae5492b8e861d2c3a786b686ff48ac84389dc841343542f3411ba0c23c6c21e8f108047008c104811b091a4cfc1288d6c8413046c2d4820906a2008c246837e925310343178a591256283c4948aff160a498c56f463d95ea2b7457d912d14ad008e01189ab0a710dfe99f834f16a90826322811b0b521b6424584850eea5ab4320933f0412446447f93c1002e42d4646914d1dd5082699f86410412046c2d486d3091a122c24285a30b3a5ab420680110a720dfc24b88e5253d0dfe369840d002225042d1859d0b520dfc2f688e515610dfe378837f1e5e34346be4209823616a42468d01267e14e46b640238412094408d8209091a4cfc01195e70c792b3637884ba8c7b2bd4572848b15de3ba426585ff15f50826011860300464cfc31e811b0b4616742d487752d5a10340088d4b090a122c36985ed100e337c37896272dee478c7f58ff1087a3baa011c02304a2008c1044a218a3a178a011cacd069e23fc5668023216a4f0499f811b0b521234245859d23d65ab41a88eeb1e0a288427884a30c8217b2011cacd267e046c2d4848d091612142ce91eb00452b3608d85a915a216748f58acd0d7e0b447788feb1ff2112482f4ad1a67e046c2468acd12ee4aba566cacd04a22b34104c11b0eea0822566c11b0b522b341478d00804714e41a882d9259a008a566c11b25e6123499f923a952f2a5c536cacd1d7a3b02529ca6d14a50cfe19f8ad0a203192ca1b90eea1e32fdc17f8b9094e74cc487c411ba67e29cc08d840904a2046c6b6822b2b9257a4168917e94e7046c1288a7302361dbc2ff8209a662469410449ab85ae0b444d5508389a22972539c4090236094499f840d0022420c2fd85f125de29ca841c251267e103499890f914e72c6caf495e694db29b418182fd14e53e2653782ff15191fae0df87ea9b3327348c5922297cf48f45584b9597fa562c5df4b1b95ca2bec57a91011419298e3b194a30ec61b22359c13d0d65077e1fd81de83af46dc8f5411b82360d3c08d891d267e075c85081dd039e15741a8853916a9075e99f811b123a57a447f93c122da046c48e933f0c821924206801106a20cdc0eb929914c62e5416c85790af61ca489b81fb051e0a14204848f2b6612ac2148b1a94c74f0447f82d10fbe4e0429c81171e0a073c84141d782360cdc1a888ff278245b448e96a92c4a1904324840d002211fc6a682bb0df6298c5ca857b17ce0b640eb81fb051e0a1458d9415084a43c25f3c64502360cdc47f90b522da0b5c22b844f096a4ec49494b958b6247ac2ae82d894c70cdc16993812e25046e08d8905a2be04f48b547079f1624bc7fd411b8812298c3248645267e23fc85a8d991f12) (ReplayFast.packedGroup 6 0xac5c04479881a29045594193805602dc247814503264bec39d83470056021408288e5020e24c40808089039610342028c1f03c658a46fa928b08f224b4ab889d8983f239452094b715de278479783e327c6578a0c9c405005602dc082814511ca041c24781010112064c5c0c1e32c5237d4945892d0cb31964867493187be424c79785231a291bfe4988252816f042437f8c1f170202dc0844b81a62a307c5c09179091a35b2618d5e313e657da60fccf702112f4658f93129703102c5a8c02b2b4d25a65df8b93150a5654600478b977e2e4c17f8c00817f30745e582ff173502de0e5840d016e02fc3c594e112d11bde37b9120909b21348604adb964a0c045b349e3898a4c2c46b8b811862307c6178bd10c22278a543d51529724dc24f3d04112ba3c1a4dacbc71323562c60949338402312c850916d0e99249e36c85b2922f446cb56848e91f72cfc47ccb7917622ffc8ee8c02865b0b4c19641838df2060a47acb512b162cca450c53b151121d64e1896c8a77562c53b4183a5524caa07fd56314f903864958478805703841a7840d11ea022424585b3028a00ac07f80e110ea10d40c191b5189622846de82d71a9232c46a58d6b068235d2015c8f5020203848cc847f011221d421a840d091605142d988f903ca078401581e70a76247c49384331e5e05f422d871f192d23e647a808101c20214adc48f5821203040704495a0ea1254834854b20cd12562a1854520d50386070810501c21bfc24580e1081a12542d99315124a1e2a37fc1e10f15125624580e1081a12543c5407b80724cb403d45998376477a110c039278d064e5208d6c81c3102c08481010442064c084808901c2072c2eb829111f6122c4b2836106c62b8c61a835115b5064e0c980e10b3204220c9c0e1021205140c98361020d064e084810110ea04240448221091610342d980e112ca0d8c37f8255050a4ecc0c98a871fb11bfe1109559021203844b2874910ea0a5416b88f5079e1bfc22d92c1084a4c9a47ac10901c2051443a83ed014e112c99388bd85a2048237fc8751a9e1d243a0814508fe116c392936f121e334c6f982e51b0d08861108361021203840a281068443042407082210b330d9409d810684430424044808101c2103424581450b6623d411085991f7a29047de81071a6e4a7a2ccc1070e820d8c2cc41ad8dfe2bd2070c40b293a021404480e1035a0a44af641ad88fe5274044848b01c20b4416b81e110ea10144da83cf089606b40fe8343050a418caf4840d0b66350c45e41ad90ea0b5c23f8405136a112c836840d0112122c2d982d103c20214040843503fe363c29189d91a2a464c47c81ad2282432455841ad8b66465cb618d3521921b140d648f98b6622f48cb96c31e061a0c6bd48bda086415c82693cd1e110386a4e8089034a068c0d08875086a072c20688f90686122c1a3832f21f616cc4f080e10bae580c9088a4107c60f4481789331e1e29542279245132103860d081cb034a068c47c834321f62784a4e808909160214040887525f61cec797840d01c216cc21a84570896465c9059029117a3d22070cf2f081a16cc1f680a31e3a03845208ab091f30684206949d0112122c2d98f610bae279c1f183d1122e182419b86070bee24cc337868d05a623e4206877f011216cc04281a503460684945853f0df63b2427d8a41186a294c5508ad911aa2b2a499c47f10ea0b649b7845a922f103448b81e72bfa325a48bc085010206940d181cb081a37d46c789170d363e344994f618342072c23f840d0112122c2d98085010206940d18875080a3d84945906d1b1e0a540509413264e0fb408b845705b141b634d84ed136926ae4d583ec9ee74a94158922b2ab9350e6c98c34936b116c1f684ad823a12b230ac7430e72463a256c0a3095a185243ac8750182072c43a8d43010a020422c8455136a56c26a1c14908aa519a43acf73010a022443a8d430ad2030c0ff4d4390ea030c7b9887507d603fc042808108b2072c4da82d91bb202dc017811706c21d042ccc7490b3121d643a82d11ee621d40f080850112113424583cd08160f741ef839103fe0d0c1428d4320c732bc9144d439a862e647e14d43abd230d243ac8751ee6116422a8489091611340a2840d01124da4042808103960f7c08083cd13120a54aac82551b9e0d0c1a882d91eba260c7ec8a410326045c6a14fd9986a2b2c56c8a53225a2a824c1c36511f60c9e08b832692670b6476a8eeb0e3240ea43acf730396040449981a1035621d2499c3cd08160f747b9810107be10340449369010a020422c81cb01de122c22689b505b237646e78fd906c20d1c87d81170fce4c9c797808d1562243c499906313053f6616c80850102373c04481cb122e3f649a681b3022e0c9c7978ab12b423f0a7ecc1cb14825b2455893411e5d3dce1f081089d9f4a9412749f7863627dca80491f93ca247a193c0a1064d24ce4998ece8deb4cac8a882770dea12ca499cf7320e624cc8364d938dfe49bc8ea4aeb9fb22bac6c98fd8a6d3156c9b4536fa7064dba493cc4b19d2352465889271ad524b6044934b22ca038447a852b12594dbe0f3938f0396109485b93269307260c7ab5369ab2e24026fac1631be926261b183df1312041a37fd5bb182518c631886fea68b06a40908f1a949f293c5254e9b84fe))) (q (ReplayFast.packedGroup 6 0x5c00f808a8ea7017c076474fa48a351a3a0c45b2b6518b6235862583464d121acc35d06b22e2a2e5caf315de131c52b4543aba6401229bc73b2da912c62e8827481ff29ec07f44af991e436c15d42c5804a0b14a25446d87ca578a1bed0852c062522194c50f2bc5084628788de838b11b454e41098cca0ca415d41078a96150c81440c18e4a3ea44e540b78ae20842044c5bd2b5d020627384af0e4900ae04080c1016e022408481a506c20204015840d038a0d3c658850f020e2b8c472929e820f1d043a7946d11c24de436e8d751a9e11240834109810203041be84b1010210344c08109020214da1bec37d010112c604080c1096116268a68a4115dd12c605b810101120204206834f06a612c429bd32912c912c60f281e10a6e247a1a5c2f3219a48a2193c54f240634620e5cb13156907062bf83ac832745f467e41078b660d941b091b7067e367a042c3590ed2548a040c34b028a02140408193091a12143168107005610340e0836706ca0d8c4988d4f039618e436c8d7519620bbc3f7819e85df43dc6ba41cb86c604148cf866f05de42fc4dc81ca85df467c16b8ae28397467c337874f269a1d4c20293050b120d8c1b38101020a0bbc85f860909c60d9c0e542ef85de17dc05842ef820204144f881cb85ae26220e0c34b032610140808105028a0214040848d0c5a041c01581cb081a06cc0e08f651bb24a2c193934f0c7242e42588d8907da13c42e5879705de3f3caf282948b97587cb7a43278396064c242834b020200ac0a2810703823d9494580850c5a06cc2029305020a123419385cb0f2e3e047e7873d0c4a2ba22e5c405020a00ac8bb9413051a27c41f6432787be4de4528832705290706316840d038226040c981c10da618b420690b90c7200ac1a5934f028a04040e581b3080a04140428081091a041c6ec928b1b123a4c258829507da579454a84f089631824adb9525226e17b20e0c1c113ca10141a58101020a0514042819322f2123424286bf0c5a00ac0e5840d25161e4c25896ad0d62080490885210a560e5c3388bf509e21b5c7eb89e32042409480c8efb2002151c79644b183260d2c080802b028a4a2c31681c1080a04142468107269624c42e589f10961172e1488a408963072c242802b028a4a2c3c981b3010a02048bc848d07da362425885cb101e237c3ff41c18056072c0c9848506960404316840d038218e454e86d9269e453457741c18c5a24941a58193090a101498281010c5a070452d9177215a3e04a7986250161296e0e0834b020205149458085010218b46ec8405020a064c24681070056072c1339413264e045c52889f104aa0fb4304863c94a34d644ecd37905b107060e58193090a0d2c080802b028a4a2c3c98085010218b46ec8105091a041c20689d90f2e5ab43588cf32422148429583970ce22fd427886d707da237c2eb81c093b324c44ec89f186a213c24eccaef11be19bc1a890be926304149bc89308697041c0618108832700ac0e584050816123c09e819306ca245c2c190cf0fba078c32c811f216e4c9ca964193820e18b4202802b081610345a88081010a04041a583430b6657a40c9434b95ea2be45768a5715ee2bbc4928acf09e627c45f0860f1bb21a94432887115ba206c9a390a515f60d2c5724989aab20fb414a8dd9276124c69ac83df13120e5c14a85230a4a09e4012931a8fff1ffc5c982fd177d24b6048963291f3295c546859515151ffe86a8bfc8c5b18b40d491868c5b4f9c08345999dce08b47ad4537992e3cba23ccd6115d608d411d925483832bfc52c8b010b322b1a083c0b70112021401581cb0202041ca3688e1227207fc29281c1090a12348bc919f153a07468a68b948383102c05b8089028a00ac24781c1269a10144ec41c1838202dc0448085020e07fc292913911c251b40f08101028a00ac5598361068e4a2c0e884f111be2cfa0e0c0b70112021408381ff0a42078408081450056072c205848f03824d348c9921113b24a2c86789832399070605b8089010a041c0ff8525010204040f08dd9227223840a2802b081a245c0e08361068e43ec0e8914d11f1070601580b70112021408381ff0a4a04040f0913911c251b40a2840d038245340e88c4b1ad6352c11a8d6c83a300ac0e5928b1bf1070619f84790327364c7fa4107816e04040a280890056072c2068193269e16cc36c863903a2121424681c1020e4d3454e8529a29a23d2083c02b2d5a041c6588d4f1aea112447a41079daa041a0e0c089081a18e42d9810511ca041c76a918d2d5a0bbc33a85571e5d064e05b8101028a022404280810056072c0c98485091a45e4294853703c64d346ec928b125a1e4c0e09179091a23d431690650ffd18b6358917926b2173c67641c1955e2ad455d8ab7155a2ae40e0911c8a6f29045578ab514a2465455d4529816e064c8bc8105028a2394083852903c637d449682ef0d623cbc3168dba8a5302dc0c98a4100560214082814511ca041c498840d14b6079429b852903ce3cbcafe860a94b7051408288e522f212342428101011200ac0e5928b0f2611e48a68a5b282230c252dc69314b511e657f958b15cd064e20580b70112064c23c8361269a2aca23cc40508f12ace20691970056245c55f8ff488f302dc20680890326465c015848f028a11e44ecc1070202) (q (ReplayFast.packedGroup 6 0x4f842f0875b22610a7e308829e87d714b4940822682c708ac0b18e0f0096077c0458efd00c63b9411a8ef082c70fac20e8efd02c60f741159379227210d44798f01051e1702479c22b0d2e3bc48c182331dc9170672d8efb04560a441428eff1dda3bc43808c7b04662234772889323061afc33e441d847e3bc20b1c5690ab63b640b18efc87d73b6411c8ef082c708ac11e82311c1e3b94007c04b1201001e9ac8f0100960e5c22a8efb000e3b647b28efd001e022c89c8f3525e2122c0318351069e3bc4772823514bd003e9ac8f01000e3b647b28efd0a8a506477c8651072e115477d84351962090477281db0ae2107477f83d707d63bdc72d800f0b8216dc776802b0512038c13992e32a0e058c4b2441d883a23ca7b2c24703bd001e003822b1eca077c77e4007a6b23c042a9839708aa3beca0c8ef9086a3dbc77e806107de3dcc01e8e5b07d60f6477f8ef70e02001c85395c49ee70e5c21a93550e020f7c77f4f6fa6b23c042a994191df219441cb843507c2396c01e81f10faa224c79a867e9ecb08ec7784f618056347279ac6c51de13c3e00f8017011522de047854d06ea16f40b7816d0066436410488b71e6a1d6c40f80f10fc651e4308863b113e065408680572d193c26020897d26be46143eb4f07821e194ca0442179366085a193c54f064d06960d181a493af07944eb4ee791fa4b32152c4c70549266e075899a8e9318243a444b18962487a771c7711dc501b63a5806c9d330a8c74c4e8d80ce4bf20efc02b03bd37ae20680110402312c3b78e8c93270e444c94a9b84562a6a3fec7fd1919075e38b81d6953f17ec8df475d8eba37aa3a4c4e325e51b9e9a6912489c307947e244238846057427089bd249e0efc3a28749153e062477383ff038626f492586e70176554a773c19b24963c6a771c6ed2add085e35882169dc3133c76fd153146644b443385d704aa1f04b6b82948c2f185c8a94ecd866e2eb230bc61717593b2699e85a912f53a4e2c582529cc30ce45d6473786ba1d6435287369cbf156c6928061079a32ba6fcc8291bde1f6479d8fe71b363a726face611bea3c0421d8ecc9beb10e42238e5e9be73b846f98ee308763dc26f9c439088e3b7a6ecd61504a5372e2be891c9b3f09549734d93838656c26c4cd890ec61d945e24d89982a1dac5e44d8780760e2c41487bd288200340944b1385b253349c0423780b2153411b81d2926f157458943278122346449b85bb050618a426483269af7012c0454d6190a6022a6a1ccb704e934de1e789dc9a4b100c030478580b61e149b0486f8ae221ba67ec24b09f655ca67bd3b9196133ce9bc892491bb4874011465d8abe01bc2c383ad08de0eac9d181e30dae201c29f865d0cc249e431588dc99a706a417b8c5099a3427c1ff4cafaa3e3dbc2d5414182820bca64bcc97208e414a64bcc97209610f48204c97a0f610e481f4c758a9a074a61dd3b704f130c67a38ea90506408a60fc53f17f708649774bf588b20562490c5572c0624842d54be1aac2156432f9180947f28fc8c58a2a97a700ac5c9c01125b52e0e86e8b8181224db2490c6db0da624825a9c75311fd27865c18c37187649cc52141a5834206944f04431a94a10c235ac2c30d69190e328941a816b43443eb87a30f9e20ac01e85bb01220eec90280b509225132203c6430aae103400884070e5254242d84b518aca11640274b3d9b9632bc17c4b13848619e2574c23902552b1e2bd8ab98ab24f2a55bc5b32306008a559c02b2c012abe1169484940709144f7c06310b12406031808a83c307840fe81fb04ce27bc7e247cb8a9a47ba03dc7cb00f508262a6820883bf46ec48040a3814625920bfc17f03be46d24f6c047297a0a6408187468e17156436c84570e1659ca4ebd14b2ac91c2e38a870b0ea248ca4cdcf7313b90ab6af182ac923f011c08287468d6f1c9435b86eb0dd2535a42ec9dd245618ac4eb92a48fbb1004a09477b90ba0e32391cff71d3e45847f546b793421c92336c5830fb918a601e938b123d170e01e80371bfd109e59e8b31142e23645a24387a6d649fc9f642cd8ef64692036c1a900d90b162ac82bb075e36b2154c02b0092091cb0042a582a2475a071c563058a27b45578f652296188492392c307ce0a9415480e3059a23fa1b3cff31de23a7c7f58fdd116a3fe2166c68b05a21c8c1a983470c9a175ca368049084e0f7caf18a0316a628c40578eab1d5e3a7c1c38ea0854b158c7b282c513da452c55794b70c4218a42e192c306ce09dc15280152bda25943a587450d160b4433682511a4a583a162c563058a012402882d10676008c4e08cd0858b158c162833b155d0b162b182cd06ce3e0c157815f058a06a419d89c102421adc07986470cc51ade7c18563059a0b140af82af035257b4090833b1382172419182d7045615b42cf85630c5e0c341f38f6506ce0f8c1ef83d10c8e47ec35b929b086a3f5c90a899b24752abe310952a94f7084c84c813f18ea29860438e3093a3194c08789d087032f4c37486eb29ae0e0252dc5d711b12946972926493e3560c88849e5851a50fa4f1c5532445137e34d84de9173156445c49cba00e4d0c7a649b9a6b63b3a4c4ca6117f5260684780f69263007400a808b8056022a492c243048e008a48fc03d03dd1ffe51c80af15191fbe36c88cc8f2f) (ReplayFast.packedGroup 6 0x8b411d8e84846b3de411a8f28924339dc11a8e66825704ac490417f825605fa051c12b0145236e09588da923f04ac48f470b82561c2a203c12b080d0b1609582c493db04ac4f6485d82562172257c12b095d1fbe09587ee838304ac0e041c582560712084c12b02111bfe09586fe9af304ac98849d38256274a6bac12b1dd51ff609587fc8d6704ac3594d6182564a6a696c12b1e61075e09581d699df04ac94c4ce3825638ba646c12b1919321e0958c8680d704ac03541178256045a0bec12b02f932ee0958cba8c2b04ac30a4a9d82562a72624c12b23690bee09582fa93bf04ac4ef4c33825634b25d5c12b1b592a560958a948de704ac3794b5782562d5a4b2c12b12c92e960958cee93fb04ac4fe4aa782562eaa4cfc12b133d233609588cc80bb04ac02e457f825615fa439c12b10e520c60958830901f04ac407480b8256202a403c12b100d1fe609587f88fcf04ac3f347df82561f7a3c9c12b0f251d5609587548cc704ac331475182561d423a6c12b0e991d1e095874694ff04ac91f49f38256428a394c12b0e51235e09589f28ccb04ac33245ad825616b2280c12b0a0111460958450857704ac15d41b3825606ca45cc12b154d21ee0958ba48f6b1b6422788b88cb704ac3b786ed0e5118c603288588b9b04ac151887a86e75aa4b39435b85fe29ba0f2c28b013207949f28275256e00ac1ad954f050e503496a86310d3e4e349c2832f06e6094c2e643738cb60fac01183728cb704ac32d8ce30ea25ad43bc95b308065882262c4c52616235c61984cf185d1b06afb93328c6300ac04c835b25aa0a1c0f293e5256e1564129832f06361564015940d0b9b4c546c585cd044e5a04889848e8b9b45fc642435b83ca4f9419c92b683cb1b5c368812b03ca17346bc41e58132079413a80b10f8e1ed2198c331068a29fa198c02b141a29fc57c8af715f606b462484f311f2376c916915310ca219c453833115ba0d6c371933b0e0a1b04318433186622ac253fc02b163526b60248d608b4f133c0dd9153221a479a294d36524f513f622c9258892f125c5a242798256236c13c4497815e2a2a10bd6231e6d07468bc812b1f421ac409d8d5705a64a040158011042e3dac67685cf03a213f4a3141d1ad5a3e8416986b10276355c10b8f6b19da1db42c28485091610bc2e79281091a125c90781d0892f04ac01580110b4e535c24b86230821085e0958fa10d6204ec6ab82d31b661234b56802b0022018c4d686a90ce229fc2458357090a051c21787e70a52021c23180df042d14a6031921125262164b018528935b3e8435882d31b66123401589ad14fe12148f190f3082126b66ba8485135935d635894a91b66123401590b9053209dc6b7d1cd19ed26b635894a903be5ab410e80631f4204ec6ab82d32502123401580110eea252c2d194630e7e216424589ad0ba21bc4b7b85299e5e14a26b5c3bf13b9038e12080e29ac7475457245ed825617b24d4c7431351118e09581c308c52986a5482130e962474157813f14c1357623e865899a324942ae8ab6989704ac23489f294831c047834993821e3f92367ca410456312c89c83371aba1b3c1158c4b05ae0b440248ab3079a35ec02f93790ad200ac0088d1319a2264a6aec6cf0456312c89c834f1aba5764015879705320f741e680491a2655ac4a94d5d87be312a6acc48b072d254e095802b12a5312e16b82d11895353e0b48d4b877e0ffa6a4c48d09121a7a67bc02b082133a69b884109963112cab84c5587a62f5a625d0c923e51a0e7f586831de11b56085819e8d9f1b3c36a95e695c705c46c346d5847e08cc7c946cf9c52390411a95e68d0b04ac2ab86d50d9e1684403868519750cb61968356959f513c3e749d9848645ea472c08302911ffe0158a308b83465c47c80af17ce17043ff48ab84863402426ce43204e40ac80e92d71dfd0f5e2a78549204d0e1e1158cbd2b910d967cf87d511261b1422387010cf90d8e3628f0086c31f544498642840b154c78441af82e200120d5c3cd07fd04ae0958d4a833b05c41c3412b840a35ac0d5819d025608146b58f65278106ae0d58d75040a35ac09586bf196206bc7b2825f1a264de462a8d631aba10d401a8d85109a152c2498d6f07ae35620d7c1ab1aea32c435f8c4b19d22b8c2a9897d0f9e1f543f988930c8635749c196511a9106ae1028d6b0db208146b5812b033a01449e9419d8256312c10081af033a397c124419d825606ac0ce81df0291081609581ab033a08149ac8148840b08146a48cb1270635746ba85450d8a190c45587d91f3e4f5a102cc4b056604ac65893c1040a35d41a0843513b108169ac812b840a0b5c0954205996204ac6a582051a9e312c6ba844906820b446a4412b9a9e08146258d4b046a162c100836519d2092c658812b1aba4e0c6a482dd159d0bbe0418087005d08166588d6b040a02a41778d4f06c60d849c182d31aba4d246ba81110aa2432c4128893234e57140b586fd06ae09ec16894d319d10bbe6588d4f05de33a447294d327ea4e746ba843519ee4e1c6b142ef85de353a102cd4f1b7a0814177c2d705dd3cd608781269ddb15f49044e5588d24f5252fc1711ca9223e3d0888e909b04444264a138076284a50ec3ed0806504a509c0350086380a480c76705c523ce50e81f5142517062ca8a36883b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x374c14184d3ac8a42ec9c9445399020f74229845102e23592229c3dd079a0f7c27c8cd519ba332c2288453111a4de42688ca90a9e1792229c1af086a114c66784d305a632e2269c4f527e6211c41b83cd2c8a332a256c17108a313e42798a8308022a221dec5c508a106be0d783bd095a134c1ee8c9a89a706bc2568c7309a632841de8d77088e58e41e68c92895b0f841decd7710fe0ef425696591b691d56b248dae895b399c1dec87f0fba1d5401c8c25095a134c6bb84f509e630bc62b8c7d105621143bd964d07a630a48658dd71be237944148825077a26bc3ec885f1a8a34c426a816b050e3444117897c98af1f743aa80391aee1544761477b89a635dc6e2877b1b9130be2698d7718ae33523eec87f035e134c6bb8c891b7230bc6da475590fe06bc2698d770eaa32246dc8db50fba30beb1c83d31b5d1f763aa887f1b6a59646bb475590fe35dcb2987dd10fe1d5466a84d310fe37c40218c2119ad1d563ee84d31aee32cc021877b18de134c6bb80430ef612b43aa8df7140634c40238c2f1b92319472f4c2f895a004443f84f509e65a449ef80652cea116c6e78483185d1d560238d7700861dec00884d31cee37240328145028e1d5436a802e98af1dec66e47dd9aee21fc0d78c9b088630940218c72895b12b43ee810518ad12b643f8d511aee12b4b2980391aee3094610877b19af0f4c6e9477b8aa21dea63ecdf518cb43948654c299aee15441c6882510be3084b258ddf1ba601746e24c2787a63192612cd770aa206bc2698ca119361dee3bd964a984350b4b24487f835e0f9464047dd990206be6bb84ad0a9631f40d7803f238a0e34419882510be592c3ee8dd1079e377a3eecc7d035e35dc256854b106621fc3ee83cf1995223627c84f317fa10045f647dd807e152c1c6882510be592c41487d9103e1e0c4198dd321a21f7243fcd77095a31f40d7803f0a960e34412885f2c9620a43ec881f0f0620cc6cd887f0fba374a43fcd77095a31f40d7854b10660f3c6ad47dd80ba0f3c6e28d0b1bea397c6348f611a5506be63e84ad1aee335c3ee83cd07ba374cb2588610f7a06bc66b87dd079a332a3eeccd71aee12b46d7887f19ae36bc63e84ad09a635dc27c84f71d7e36d4380964b10be223463d8d3f18421f7477183bf185210846124c21acd60efc27c84f3184e10846104ebf99ae3afa43fcdb1286621fa66bcc7d1aee12b46a884f916de20e442f964b109259341ee8ddf19ae344c6854cd789f2335a75fc3cf1b5d335e5b78cd7107931f663e8d511ccf35dc2248cb29cbf13e427b94de9a7313d4279963719d70efc6054a498bc202bc5244c7d99d610d4256937907ba13e468590d10f9e20ac5b78c7c99d710d46bb8443088e12b46bb87010a9635441e6937909f232a466585e58506179264ec09109f213d4b1d8c82895b134c6b8405d88d20fd41d48c27095a144c02e4c7d879a374a43fc3cf1b69134e1ef887f09a6330a43fc87f1aee1544b2e83e7190121fe26983d11995134e1ef83d119d60f9c6bb84f509e631f42698daf089234e2269cd7707ce33ac1e883df18fa134c2a2887f1d7e134c2a28c7d10fe397a641c4f509e658fa63ec4f909ea322464990cb103e1fcc41583bd076e0ed463e808d0b6e09dc186831b292a320a269ceeb1cce32246498c9d0aae19141f190cb1936207c412882b10be0ef42698c7d0dfa50fa733ceeb09ea13cc7338daf1a730f8c8658dd31a722092775c4491d7f111c1f18db49ccf397c2a888329cbf13d427983e32c8a59846da4d3982e2597a43fc44910675914419948290431544a3a91891042146c43f4ceb87ce35dc6758289190234e41ef8d511cbe110c1f18d649cbf154472f8e669cef51d4734d0e52735399e1e88d5a9cbf598ca414ceb9aee09ec67583e307be35948d98d509c5f38bc627823f1a1d38be11d823918d5134e27a84f309a538a642d84d49beb13e427b96348147027c0514df3906659226dec55d0b5e57942d991370bd936b629185330b9230cc75f4d9f8d8a4ef4a1c453d808214f40f94a2f837a28ba3bcc7790c95118e0158011010e020c2314c39805600441fd806508c52d3ea2382d8954f00bc21484b693af2d3c4cf46338bc2474a0b1c35102c5102e2a7863282c710246d68d9f02c60d1c3b8840b039e1234244840107c20f7c27e93530026005485086f318723cbc345870d067623fc13889d704a62a9c1574c399386094c61c4dad9b3e1a6c9bc4d87a1d2361c77c84391e01367e274877107be1c9437481630912424c00b839726f2444c7344c6d842a085a580cfa90ce12ad622687f894bf152cae24a159c2e297c70448d3829e0c5a2e5ca65037206dc50a4395a75e00dc63641638c0a13a42b283510ab610243b887250dde4a5c2738569072a0e44291852102ae0d1c2058dad02c64b74a0692b70ff2418411286cf15de172c87441638dbe2ad458081630d9e4a4c469844719f52c06b7592cf22a200943fc8dbc956b37cc55a8b0115be29645738d9f1e5d37ce3679293262936b630284e90aca0d442ad877109ce15a41c88525045636b416c957107c20f347978b3f1b7b43a46c38df31bea3bfc1938ef69b5b13a41a887710e4a323c9678179004a39a26c3d0e90876111c80f4d859e021b1477e4d798e3e35e211ac235045a08ec7d549219242) (ReplayFast.packedGroup 6 0x7661a48db7012e0ed467a823d0a920764106c11108764d7a082c1af09f213dc227846917de10042474097812e000402e81af09ea041462d8d91046e0f4c6ce8d95028e32fc1f3837d088a36946cb942b2c79041604b83b5020a313c717823718d220ec3eb8827041a11146264105877a025c1da8001020a331c1de83b50002025c0828cf900ba3e7c3eb8827045e11141ce422f812e46ac1de410580ba04140048011008e06bc11b806507a65804017822b028e0f9c085837d045e010c20c915d19fe3084688422f80ba0414008804719aa32a46678437045d10662a38f9f0f9e4d7c41584451ba659246f843bd812e0ed4000805d1b8e31ac687823700ca041402385552c0237b400880090456336401784452ccd025e1da81af077a4d6467a8097107a330c6c687d91f3e36da1dec05d035e2d4462f43b5877a0ed46a844059922442a1dec05d07ce01746b883d31966356c0218c2107ca11146b243b7887e590c46743b5835e017402684fc874b00046aa439d87ca37121cdcdf32af508be000805d09f213d427b83d3041a207c41588450836003408583b7005e01946e0418fa66a1564b0783bd0a7d025601b822f03dd00061a48001012a317c6fa882f106e025e02e83e707a61d546dc409580020d2402e81af07ce0f4c6dc8daf2c9220d44168e5f27363484a398db68013025404b89648003017400085472736595c3c1881f2da20f4c6654001800220bc3c18837103e00240c78cdd2c92332c1e9805c801313e427a96d10a2e15341da818f00ba0f4c6eb400180ba13e427a84f71bea397c1ce839b0012000402a85150716207c41583b7080a041442c83a5083234741238d2e883306bc687947319c91016613805c874b0174b278858874727bc367434987c2017211bc3e500b9076602e83e11985063e1f3805d86920f3c0ec834919020e9427a84f31aca0e8c0c7817109aa216c42f8845104a114c8a283d10692372402e8de4831f063c2888349074a06bc66383f52d7254dc1e88419195a3374626823719b2156436c857b2cfe16ac2d8847b08de190416243a399020e941a481af080a0e8c66c83d119ba451420e881e874732041d2803f09f213d427b84f302e2135442d886110be1e0c3de88252906145463383a28833063c2888349035e0fd40329493260a438c6e689fd0ea211ecb3486ed0d3d07661d281d9088a10fc6ef84191b8a10842028dec88430e940ec8445087e377c20c8dc5035e10d4640803f0fde1c7c42384210f06207c8954421835e37d472f8c6928e634aa0ecc3a519aa10dc6678419198e10140ec8cd8883b1e0c6fa8e5f189a51cc656441980ba0d22202c3a50a8e320401f8e69071507660d783a5190210d43f7871f108e0b5c0eb8ca9045607621a4c34919020e940d784f509e610146e98ccb02e211142e284d510be20948d591451baa375c322871f0f6910161a48c81074a00fc0d784f509ee591441c882b1092217c40f8405184220cc10684db0a32106420e86d90c8a1c7c2d9812b0f6a07d4682441d874a320441985471bda320c66c440599025914415881f074a10d4202841d19b2151cb2e441d86920e941c2841d035d101621a8349074a0e140d78445080a37b420ec7ef0e3e0fb2202c3a50a8e5b421bec469260a0fec6254349831e135c3bd818f89ea13cc605834908a2063c27184bd035e19bc39a873109f21cac2798bf3182e100c6098705083a230c5a1881b24ca0d0c5e2418f874a0e140c784f9080613cc1a48a931902103451e80af169a180c69c83ec831f0d241d28385035e134c13d84eb23fa0efc20283ed0022157c30a837d258212cc0d1944b0cbe4dc41ff857f031e108423993e319761ddc1ab418f8e62063c27b84f31776291461f899b255a2e122bfc55f0e2617d42bf853e89d7134c1a48c8109f213cc54980af005628f2269c02b074a0e140d784f709e6134c20883bf07da157c2758b590c2a12cc32f84210e3e370c30586af0eee201a275c34309a70e941c2873509f213cc2698b4d16c22cdc50d83bf07da175c97f44d389a60efc20844d386920e941c281af0cde1cc439584f307da175c30484d309d6311c5f287031186206c93244eb8e6a48840d7866f0e6a1cc439584f317d21c0c89e88be89a71cd42798a0515464bfc53e434999020e9401f81af02d61f742028403002213ac2af83d107c60d240ae837d04f6134c6ad4349835e13ac38f85d70fba100c202866f0e6a1cc427a872b09e631045238c4525fe1c0c5ef88bf0692226c9f08b5c89d713ac3ee83a5070a13d42798ceb07d9211e1d28cdd088a37c23eec4f509e613e461585e589ca480226dc4db19b9171627a84f31ba6332cb208dd089b737c464e8dd6895b1854a95880f27c5114e21d963c8393136c0ae81c903090e961d28cc31902114c2e284ad1b69171627c84f50b8a100426b8bf08b8b114c27981af074a32045448721182e13e45f983cf1b5e0f8c20184052c8a36e460982d7107a29242ee8cf50fb20602229c4eb09f213d422981c9030a05742f2445389ea13cc9008c0a874b06bc27c84f509ee13cc2b284530b8a12f41e687dd18162fcc60289b728d605741e49371030a0e9487f47dd88a607240c2815d0ef713e427a85e588022fc22e2c3dd08a605ac64081af19aa171416b8d0a8b8b00ec1ef83cd1be2)) (q (ReplayFast.packedGroup 6 0x1eec3e7884526aa5a2426490c685573fac79e8ff911c63bc2135c11f05b103f60eb8247081a0044692808701064cfc07e800907ca102401782d9023e116c46f8b9481fb4cfc041808704d619140eb82471a4a1bdc3208649048a16942d4859f04561034008862f05b2199429f85b70d1203f42e289650bce042c012811f06aa11fc241860b02d6364c2018753079e0aac28b8b1f152e3d6c78f853d0c523c5a1aac59f0c8a16943248641010e020c0eb824705b2091413586650d121034008933f0b520d540ab8d9309de123a344c145028e020c043840d002243e453d813f057e1d0c3f3802f01462f5a1aac40d0022167c2d2853f0b520d546a6887306ad182e320864903ae091c16c933f04d6349412285a9081a162c88d85c50b962c722f3c40d0022199429f802f0fbe26a47af45c5848e19149808f0d1a0e44cc0cf810b0fbd09ae320864903ae091412385a50b3e1034008814704d6446c16c83370cca1f7c6ba853f004a3a5c28c426b881219043248d2503ae091412385a50b5219142cf848f0106021c206801105b20cdc332853f0b8a04fc01780a3001209ac59e45c5881a00449c08dad235e116a2bfceb50fbd14ee1fb87528a33100c3a9451783ae091c2d494cd05b229ec13b811f18663c1423f9312880f4a0c405432da8a63fea0ebc4070c8a167c0eb840d0022156419685170516146434483af18a9146620685170012075c2278407065a0d3c023827b048e08ac22b843526b200441698409010600bc0a29271121e48f228bc1d708ae4d6432283ed080e075c1968645048e0a542cf85590d1a45c227fd24502290cb60eb869b0ab210340eb844f080e13fc2cf832c8a2b2d2446a8b26865b113c22b840d0022021c0418147028a4cfc0c28d8f03661a34169832d230204849a288db17aa275227fc011008e0024a5e81030a0200bc16987b689f325dc8d4440783ae10d49ac840d0db2589414c82d709f227b427f8eb712ee5c54967840689ff156436c947303ba4cfcaf444f9a6b2156436c947303ae077416b933f086a09ecaf48eb689ef3d5c9fa904085fb282451482fd060628920ebc6d909ee075c1b944f788121fbc39084f909fe0b4c27b44ff8b3e103400886d90ab21dbc43982c50cbe5b7cad944f7848e51cc36c933f0106021c247813d223619149ac840d0e761d2c2358cef06a2145427f84f71fed13fe20184fe8a2b00247ed44ff8c8a0fb44839609163d13e62d488cc822b3f7c7ff8f8b022a3fea27bc40d002250dc12dc76f0c8a1c8420680110db215641628bab09f20b4c67986d90812123c23584f707a6096a27bc6fd19e608ac31784f689f31bf4679822b0c5e2fd427bc97709ea4b8448c44f586a60d4453244f38db215dcb4996b50e1513ae04c92d489b7207426ad1f523ed134e2ac847b8e5216ba23bc4fb044911ce231915e88a7423ca8b445181aa28ba21bc29708be452a210c1110a7900060008736883b000445b441b8002467220cc001268d0656000819487eb00043c743bd800223121ddc00110ed0ede38b870d05750ed659b8a6316750e961d28d291e7d0e9602280411de506160e1818528ce068c231916c873b1db435b439b89fe338a1becb81216108de1f691511e5d038e0718fbc845f225c6cc918b179628a48a987eb10ce063494841af881a06bc60b8a3515122f145a180af0ebe489406b81d988062fca0d7c40d0a76133c5a48a3b179602bc3b5922501ae100c5fc419d982e28d45448bc516861d7c082d5c1031a097204bc097182e2a242688bfc812f42bc6df8c02812b113c9ea405d98920d5a001c05d012e0674800805d012e06740ec85bb0af652fc2eb81af1112224441587d90006041478640039e7e153c2bd80951ffe124ca12963307de000ca4b96291b5207ba04ac9af27be3e2c04a8e38835f3cfc2a7862f035e179c082c27b020a212a0ecc2a919a106be2eb8f0d26fe3cfa0cec5bb0af6190432485d7081a0044317855b07c2349420191552cfe58a4b108013003a007c22e846908de13f484982bb19be10d493481af033a08bc11b849318ba076441c96c31e062124b444237812216ec11b879d0f4a20ac44883bb1f6e31ec98f42379f6e00cc140936b02e23be2117c62f1d4e16ec2eb849312e2222411796c30a96360a117d3191d5d06762eb91491bfe07647298e131c66152c380803b033907662dd849312e625c486941af88de11a422e8b030fbe40647f190251f2211dc7f9417f8ab21d4429f410582f605fa04bc05d012e0f847fe40978bae100cb3f9155002601741f6855b08fe424a02ec3cd2d225ae40114001846e00041d281af0ab215ec36c85ab020a00042068011074a15ec0d7855900ba13e427a84f307a61024201894d18550006000805d03b2025c1f08daa812f00040ec8dc7012e0ed46308cf883b308bc0ec809706fa0e6c6d08de315d233621cdc37d046e08bc0ec809700e60ed402e84f9047a0e741db8dd307360f9c6f843b79abe10dc477439d87ea5ae41278aec86fb08bc0ec8097076a343c68283b7195108be04b8073076a13dc1178d0f19e211a44d7823f06f908be04b8073045e26bc715437d849e2bc21a4c44f1ca908bea2981d9812e01cc1da81af09ee0d2411b8db719ea36346da823d03b236c422784691caa26bc217824f1a424b2c6bf82dd15a5) (q (ReplayFast.packedGroup 6 0x44290852b17f5167e55c800323d514f697d8371082114d622490028a2f40ac362902689ef112441044f5881a0044346869d2301131e0a782571011114691b9166887751f42f642319f3208c4818441f8c0a17d44eb43b78a961c042cb88831102224c445867b0bc507560ea9106844b17244818276844734dc208420da5662cdc4f88b1482ff2604a7f40c9a4ea49a2010c0c900420eda064c02107ce322a010c02107c2000c32080c902fe42d40d1819b123e008a0bfc3e70b3a000c2f68743041a074462840c980420f84206800303a242a44f6802280430f6436c83e507b2190405e80c9019610241f0817f00420a3c11140218c8217b400188590042254a111c5ed00060f9c0118223044a1f1c90e4225843643aa111c023081a004473e85a30bda1bc447486d30eea253c001827b044608947768d5d003e4e3c69688df098a13dc90d892887b30f9c64583b7881a00441f38e7d0eea31fc325406780ce4c721aac6dd13421ac46ee420d8eea10340088621234a42b44a092aa82ff100cb1483e100461214982415980be0ffa097cb7b08a228d207ed01d2046083477f400381fa05640978003124a16942d486450b3e08ac20680110c5e1924320817f074a16dc1db83551e963b642a68445071a221441486fd0f7a3c649e78f44876f16dc7a3902310761f4c44586c113d61bf478c40fd825e000c492822b01fa578c99943b5a05609fc7df40fd81fa0d56b27815881fb19140ac8003124a03f43178e191e963d3401c92d10a3a00620acc0030c8a056480242bd96ae1acc2474159825e000c49280fd0b4a16a42cf822b0c5e400479f8e390a9e00dc1aa83b5057a5c040f785bd1f620a2c0ac42bd845619140018925025e400479f80fd1c7200dc1aa83b50a9e16942d4859f04f6354c0f88159881a3bcc79f854f2002004431787cf0fa61fcc422888b057a178c37e8f1905a658247ff8fdf20664fcc2648158857b3bcc28e85b70a7e4adc330865f061a3f7c81982bc876b3cfc2a7862f200e1c04779897d0faa1f4c449888b1442437a1aac003124a3cfc07e8e39006e153c09790010c8a167c115840d002218bc786970103de192432085b70fa605fc1aa43af8faa14743c6435591164c64803412f8006249407e8645045618bc097845706aa0ebc37b83e5079e396478681ef0fa6222c80290dd1ff90ebe1aa812f086a000c492864504560ebc9a183e51a0d0ebe1aa812f08ae10d400189250c8a08ac02286f70fee430c4be83e526010d560018925025e115c2258f3f1db23d349e68f44858b00dc70841599a66469c79f412f8a1e04ba098c4491e9904be20185a9091e04bc33685830cb21294098412f825e16a4247813d01fa457c8b684f102631034008859f0b4a1bc43248641079e2b3415d412f8b524cfc2478003081a00442c5876f075e0d4c3208721057611ac8a6896881c31304607400381c20e1407e85a50b52167c115840d002218bc09783dd0c9219041f083cd0006096c09881591c42381c4ac8e4c82b31914618822b0c5e40442dd97011e8d04c69bc824308b2056477d90111d523e4480c9025201200d409841599c2a381c7268e571c9e38b429a8e4a825f0f74322902301c30f8407081590c8a103400884bd0cde4b242d2859f0c921904204825b025e12f499f81851d4e40740b88701154a562c540412f825e03840ac840d0022167c2d284bd0c92190412d8645022219442238035025a1eec45490df07b1096e22687c90bcd056625e85a50b3e1034008860b0c8a103400884bd01c219bc96485a50b3e0f344a68ef91dfe509c77b40e1897a16942d486450b3e1034008858b01c23c0422c8b51076e33cc3208d070c920f3420487ef058a25342478353068e0d4435086bb0b9613d41da8bd1099a45d426394c11751038609785a50c8a0d540ac90930026005c07083b704b63ab4679822b1d4e39ac2a7820c84b705641db86410c8a0f640b885a919e6167c115840d002218bc32484090fde0b140bf848f06a60d1c12d86bb0b6e29c478f843b1e890f6625e901d08760f344c640e199e612f42d285a90c8a167c115840d002218bc9808f4d0c92190420484030bce123c8aa813d01c216dcb80853c86ab04bc21a8459089a0f341aa83e11e9a090c01a8eaf203e405c7cb817106f6044404881db00b24f421aac1e9089a116421a812f01fa1914115862f07c2145c980835524a23b1a097c0fd083e0f640978e0e87b303f4722412f8c8a03f409783d90b4a013c2268e43086a1c042a58e3d1c7619443c0412f81fa1914721841f01fa37fc09785c51a2638f22e2c62f01fa107c6ff864504563ce472293190b8a2244b368e0c8b8b18bc07e8dff02e2191479c8447111e4c62097ce0f0b8a044401d8171025e1eec4548e450e02297a20fc0fd0c8a08ac317845916a24f4c1db8cf300623ce431486891bf638146fe843b0222153c0f792e118a634cc3e7851d0992107a344ce0f02e238f421d811119b63862314c4bd142a394470b8e091c4a10ec3d089988c17113484980170c9219042f3c7fd191a1fe44a4846b06490ede2d2844d2126005c2d4840d002254cc5f0938508d60eda29eceff203a00d429e43559cf2398c76b8e5906aa3b2a2e2c43908763c0229ec4bd1b0e3bfc81583551e95145e0b88d272a0a407a1aac97d0fae) (ReplayFast.packedGroup 6 0x4b3c99c41e3890200ac32e871f00c6157c3e1847f03c6191ca1f960308220f444cd921083c7157c03184810056197438f87c3086a3c6438e829907ce2384330947326b2078c3a195eb08060f448d18fc31a8e11dca258e8d0656259223bc2d324522afc99c8a55047649120f1c1e30abe13ec23b85c713d2217407984108cbb157c03186610e3e35222d4c2d306951206240855f00c6198440586d10b5200ac3cb8629091a197436b860308220f8c01483d1034603ac25a83371d791206304855f00c619842fb8e650c061f0c23f92a5091200ac0f1848106861dfc43d833705a61bec9148217269519860f1852d105a089a240c0630e7a1d14405866109011c762af84570e3a1f0a419c23b27563e7a417c4450ae520b629986611a451f0e1f5869e88eb563c74f42a788ea310c15346338fd6454c0c687c310cd18063008ca2887306ec26785e10c661cbc8e0418b888e10e40b9818b08c920860e6952c901710dcaea440f8132553a127c0d5037a1da485e89f11022162c887840f049d2026768827d1fa91fd664887f48ffb4c54b8547f78006094a1fec6db07f91be6336920b0df23d2c9fa90048df319d49fa889d1ffa2b3c75046759cd63d0c79f970522890ff60ee863900561b642468145082219d431595d12bca0ff476a89648ceb00ac3cb81dd0c7218a4245848d0db2077c35f85ed0cea1be419c86ef098a13c43efd0251df640648008fd70aa23cb233ac1dd0bda00ac24684110db20a643cb86750fbe0b643fb8049077e05640454675890a59d43698147091a00ac87c81d118b219d41a882172269077601580110eea167400185a30f2e0a6436c86d30c8a190421d85ed19be1bc43fb87df021207740e88f6105291fde5a782d902d21fbe02489528fbb0f041ff47c98eda036415d47b58f921ed476c47c9808241123dac03b1cd506ae00881ab0821131e8878805098d1e86af1866722991e7636c9672820700740098103005652f4280478f8eca1d8459c436186c225f20ebc1d7124d1e36227865a8e2b1b5c38a8f188f0315642d5415980ca05621e1c41107860ffa0d5cf1b03551dee30880d5211248dc14e47559ec21b3a39bc2530e6b000c36c87318ab2581a32dc6d90b3e0dcca89865b0b651cae36c859f0af615e46c581632b651ca62bd94be8e0b1b1441046ed8aba1b7e2bd85aa8cd333147e545a98e1216a231ec09714622ff48b98bbe8b5f155c2d5421bab1a225c53e41e18436078229ec797161912060f18d23094d0c76376960e862f16cc6e585aa85f3279c4ae908284b715f42d542179ad610420f3c04522d5072602180411c35061e29585230b5500f610b86d90192156c16c81e7007a0c7c15f82c7063a17b40158e9126e2452c03084110a261bfa07ed1370e5103b6217911b270100f636c86db01920f341ef83dd07c2156c0c385ed00563a446ac822b05b2079c35f8e590492522c79780ed086a1134a598d4726e2349c07e864d26ae3c046b98eaf1f7e00f480f40ed85b2424c009801501da4e046c38b3e81db0b640f3821305864dc429e841101da0d5c28984810392551c6c388fa830f1b6416c8187041b156c6ac41878e8a1b7c15981e70db603241ef83e10ab6162c12d86f10afa168429c8d0d191e3cbc55e8aad15822aa43ad86110c76225440288d3062e29940c381c70392083212dc3e11cb219a43a281e70db61b6436986bf01920f341ef83dd0ab644dc08486fb0b5e096c79785b70456361c7e18d471a4e07cc07e87d70faa102c40082f91e021c0477d42f9ad6205ac1ab8369061503261e683df07ba0f842ad862f1ed2349432086490e061d0c0648e7d28fa1b64378825b05f239646c38d4705b219a408494631e5e16dc629911e8727519c8af42f98192085e24593788193156c32086490e06000c69283cd07ba16ac064805103fe344c1a883370d5e44da064c0030ab6460c8e485ab0c8219243818743081234941e683df07ba0f8410b829504aa0c8c06490932b66005c55a865b240218f404b8e8e81930a541918393089a0be40c483c701910be61a89136842f000cb5496250ab6460c32086490e060be46478323042d0be61f083dd00060f7c6928e590ab616ac2b691830c5e0f3479782f927a6424c21a844d12463cbc88f92b92b5e314a17cc55b0006460c32086490e061d0c2048393091e4cfc09e82f910e91c0e2f687290b551bb6b0285b28b9b4e842e6910a8d6f4eb44be46b385063d0a357d16d09691a2608e950e803f007c8ad46819ee209fc7e945bd84fe4ae22d8c8ff055d16ae2d880030b550dee11c8ff8832b4a94124416d8fb61fcc9ed92d280af016411987be807b04441bd85bd0a9e023c13e803d03e622ec9028c530d021f3c3eb80d50eb61f8cb4687a316d64dac371817102de05b438288c10f5e065402b80fa8cf70c341d291331e1a341c9808df9071919b67a693f5200d01ae03582268c53122c242915a8c174a546d345e7926a3fc21bec37d1ff20f7484b83e1079a3f0a1bec3dd0cde0f841ef8ef106fa25dc74f8ff31fee0b4401d84470e0205c42a589d11fb90df61e683e107be3fe4778837d1d76412401d83dd1f8641440b893930f461f5c44e8d131eb10df61ee8ff90a960f847788e9f1fe63fbc01d81710e020df22f1c00f0d9d17162bd859e8b531c4c15d45a58056)))) (q (q (ReplayFast.packedGroup 6 0xc2248f4d09e63d1a16ac0430f361ef479a85a1000a1124093800b0fb208ac41d80030a6201f44278e4509e60b5472345318a6201f471345318b8a167c2bb852b0a5a14c43858f63277638822d0c4450009063e00183e30e3e20240c796030b42362c1e8880b066e0d0c2278f5d01fa0f1c0c482ee831f063c2d7480b85ae20242ac80030492581c2be818f8d0e063a404c02b00210656b3a81948caf0f4c1ff4633899e18ca24cc27b215a3334a4343f187e2195c24c926c89ab00ac5188bbf037a01cc3b4880909aa03ea404c1570f1601cc06a80d716f210046118a91060657fc5778a6116951f9e25e918a8fbf000caab47c388a64a123c2c819049e1ebc95a4753802205140a3808701061f9c48589d512c91a7e407869e89275a649fc93371e21080e2688202841f0444249820f1c511cde9ac87368e9f053c371841a8e5713641418e9a8e3b43cc138443186860dc47b08073005605140a3841125860ea421896c3168a285c5888b432a2e06fc8dc443180120d14b3243a9865e1f9a1d3c1b30b5a10c200fc3a7075214b400f457b8af616ba389c5790b5d1bee2b18cba8daf396c75784491d4114d681485351df91b461698caa8d7b4b6c23944078022101a355c157178919864ee8a2d07fd0ac6067818d22520ac230fc595170517f61fe85b28be72454404827f05063a522e4cbcb092b562c60b43b79c06382c7008dfb0d8a526a0b6c4911259040e08782dd02d903d607a91b0809b1724026840d0bfa040c85989c707ce17ccaec96851a3d040e0b5804d081a00441f3840301760f9497682d105ae3d84317840d009a17241f083d30cc2004424a95e3020600bc08583b7234e187c80143b78d9e3bf477d8f011dfe361469a83b68cc33fac7f78ff71de23fcc02190550b765b2c968810f1ff20b547ee465da0063bcc30fd0071f160d047ef45fd8c42549c3a2804d081a52f432e85ff0c3e17f232ec65d0c3f02ec310861f081a004496d8b531891197631095270b925764026840d297a17cc2fed33f1a3d17ce2e48ca305ae0f9494b45c9800634022e3c41125864b1a1dac3b51e9914ee1f786f88203040429d458982722392153c8fd183d046608c82a68ac3116439542c5808a0b1225cc55d13b112063208e90834b065c0d241c58352071223bc1e91e5d0dde05781b722090ab68ab82ac83070ddc3c2416782ce060a1a5c23512850cfe09d834a844b274c45c41e3805627b20e2c1990389056e15f82f282870f7c19f843502b6050c2408fbd03c608947f58ef11d822e7478a8e490d9e3fc44f78b132e29089623b8143044a57a219fc47702b6050c11284811f7a078c2b0833f2bd241e219fc4b900560cfc59f8b1313da5c5225ccec1229a0cfc7788feb1c923fc223bc15b028600ac3cb84811f7a078c245848529e626842b084770eea3234253858888ef056c0f189a129e600ac00887c9090200ac245856102b6050c3cb8fbd03c6580c81d91650c5216220adc48103c600ac008855702b61b4c36d880708ee13fa0adc6450b65050e24081d10286155c9304143890207440158299002205141128143129610242ff85f10bf627ec917929308060f8c3238583057a2a7c3a9896502b636ea0a1c145028600ac25c80630022326430283eb224e277a2d4d0cb2276595225cc02b0022326487c4143805605140f1814321f20bcc88d96ef0e861d2c2d4891707be0f8c01483d108b6068c25c938e8b5308942408fbd03c616a20a1c4812c0608947de81e300560a640a39211028616a60ab8cec8287580c208862b239a03aca2585c9028648d4014422589023ef40f1933f06e2468c01587190e76580c81d8299082216a487c9211044a47322d4c02b0f2e53d2280c56f106513fe5d295b702561b4c4ef4481805600440f184810d7e122c242848d09fe0f8c20883d107ce18241fe94f313420564045804907be0d3c16c842f0fbe12cc26244ff8be617f423b448189020f7c0f182911de209ec789448183c60f7c1f183e70c0616cc148834f0c0609ecaf1866d2b6a1b1447c8fc715f111de1f381dd0d55078e0f1855f26b200ac0eb82990902019402f84ff0c8e18fc41890b50d9e468c28083e307a20f9c2ff860301e6238497189091e3211da280c40909ff051c24085010056004414c87970abe0f8c1e884ff0912123424181570a22025438f8d792a56362c4a6833702d113fe2af802b00221044240806500be00a49b8865f07c6075c0f193590d9e58243468aee8903120428886d70c8e1c4c3bf84ff068640ea27fc4810a22191c1e883e30abe1b5c3898f190efe078c045804910b2075c9ac8dc3086a11fc1a19603272e1b3c6a38fc305a613fa240c08b009200ac3cb81d703c6157c9ac83e3090216a424586d1090a123404a8671197609ec1a786cf2c12262491e45a98e3e171c24083e3011601240eb81450056078c2af93591e321974a1f903b19764f8cb01922b08fe16a435e465d802209ec8d185f725de1b3cb0495e92351171e24083e300561e5c0eb81e326b210442448483012a1b3cb048aee890300ac0eb81e30bfe102436791a3163511deb04929f0e9e2952195c909090a0ea20f1c55f26b2018ca39802b0cc2202c24088e10cba0f9c38f87970532078c24586d70da2203c3148cbb07c60f4499f96091f86351c95088f50476) (ReplayFast.packedGroup 6 0xcac6c5933f009a14841cb930508d2160c16883e311be1e2c1b341398806050ca5381388a03100c23f930482bf057c4b2411d886604744b24231857611bc11843f987be008a191c3231de63bd44ce8efc865b3fb47fa899d1fd50c8e191832d1e810c8e191899d204226547a44323927e400c2808f3e827358a412541199586562c564406d891a00ac1e684110d5e154c03693590fdd01b62428623254a00ac1ee848d08220fe435783cd09164de41f083df029245b409c946700da1ca408c94bf1372572425a82d9101e19c49bc83ef07ba123489b8989061a0c8c2f946238d5e00ac2468411079a154c245937900220ffc311862713e9154e245848507ba00ac00888ff00960e5c9ac934f0c4a14943d2447b8ab61b6c23d43618aa60d82357c2d30d5d17ce2f988ca8d5f0f3401583dd091a104424583df090a10bc1f087cd022e1fbc35786ff07261b7237fd37d2142466a36ec48d091613143e6802b07ba123420887ef079a12142459379029245b485086dd190e0ffc4ee86ff09011b76015848d082201b409c842f19f653cc36e83ff0eee26e46c387268fdf0f342458485072e4d3ca79852107fe05641d647cd891a00ac0d4848b26f2104406f80eb01d205240258397269e35ec87585212ae51e964d08c788c2f262c30b8a768f3b0f948fd478fa4de2f2a3c6cbad176e0bfc5c3473580564dda05ac283016905f654a817d09e118a63cb86288e5f1b1457c438193660e02393caff23162b9a053c0df014d1c8e16c94cd1a1227da38ac7690f1e2cea305cda70c16495a385c55b04b51bce2ad85aa8d13043c34446df8a9e07ca36cd26905751a7e89b869e8d13023c94e94788b8f47b4420916e8b3f13c41e791bc8ac35b0c362914086833bec7c8902506823f8a2acce9f1fe605c439144f9812e3f32279c2d9065e4e0221fc7970e8e0a640b44121aa7210fa038c02b002201c484581208693573c76c42f9ac121e2a04dc09b2cc9075e17c8ef0822b045436c81d700060d2436c868886935ad42ac8d48822b075c001802b022a0fbc20841158b3e15e436f81d700062b1c36c95b3086a15840c786f301521c2c12384f90dbe15840eb822b000600ac00884f30b3e15e456386d92b6610d4054818f08220d241f6908d247a0fdc2ac951f078615f40c382d3196e0454905939d0b8e05c47a58f7f1e551c2e16b873503ad1bce0eb8003158e1b6401585592a3e1bcc1d8841107fe1b7c0eb802b00220b4c312808711fd1bce379859f0af21b7c0eb8003158e1b64ad984350ac2063c8078ffd1dee50a480a46f38b3e15e436f81d700062b1c36c95b3086a15f42b0818f07a63ab47508fd71cfe3a8c84d838e89f308ac12384f88393072476e46df8db2156478c868983ae000c37941d78d12075c36c8559156d1aa660a8bc9232a2a3231dc6110ec218ea344c4fd0ac2005c3c646818cf214e2061c0c3082119b635890a88a7b13a429e465b8afa000cb6245a18ff211fc2194577a1da07ca29ec4ed1bce2a52298c64108771034008843a89474a8c208446b8c661f3221fc3fd008e2acc32b43a18e4e1cbc31d429387ca0a4a1cdc43501da237a149c28f05260a2c1d0843f0c5e0f8437b827b2bc60e94905866d073607cca6987d3200225d4802443f8d5200ac0088047017a422c3cb85b30c720e0c98d43a1808e10fc05e83a0887f011c015853c874326c40318f1d05e20b621cdc27b1e963cac9208f3e86930854961401f889a11a400f41658dea059497b42d596e249bc5bd423180ca0702117c55b0dbd071637586e929ae2682052c09d014a0ffa0cec1af033a47841178ee914ed04c69b88028824f0dec3de80050892010c79a81311fd20b54093810b087e10d42d087d9038a3f840eb814327aa544c1a4845d1fc612943f78043070a1a3c1cd883b04622abc6738f9a87370e143478f271e9e25bc87a41c583ae042c1d0865f27aa544c0e2846b1ec20e6c7a9903919ce244a1cdc4a3094a051c4b2839b19a6148438a43a183ae40dc1d08f611ea10e86673902c86f71ef400280431e6a04c421f8fe10f361f6402187bd1e6a16840028435087e049c005810b05aa04c42248fe91fc615dc1bd865b07410dee3de8005086a010c093810b08923cd40988fe927aa1f6416a865f0f36168421f800b1fc6544c251857708d60dec298879c8aef544c32f86290ace138c78c45318db215646f5917a86f74c541bd43a1ab920dee41d857682630b4c16a80430f7a049c0068005087e11242d087d90f4a0e14168837b028640ac0988f5b20e24fe4868868114da011c0158a66826311240a1902b074204c48688449028640ac13f827b086a55c4335802b0a6212943448ed309d62e8a298c1432056254c023907e874310d4ab8844927f249ac5cf8e7b094a011c4a9437b8f7a001416884491e9a1f643de8005089220ec1bd8e4485ab010c3de8127001600142248f350fb20e14115883b05aa14c47f4914d089210d4217845d08d20b447e48f7b07423d9a298c2d70fb208ac41d85310f7a498c002453185aa1f64115883b00861ef4093810b0016001421a8f3527aa0d2422e82d31eaa14c47a745c5828e236c1774577808601f47118e1f0a8e4f541a4845d07423872298c547074315bc1d08783103e5b4216ac7bd0b4200143ec822b10760b5401582470022)) (q (ReplayFast.packedGroup 6 0x1e442018aec805b1024206814d00ba000409d915f02e600b4057813706a22d541818c1501763072016c0e301c230545fb802d209d05d619b8add06062eda0b9ca5706062a320a6c409000236245e28403177a103451480d7037e263c09d862f0a1a1e4443580730f5a457c07c89cd16620cdc30b81ae8273295c56e8afb14a22b9209bd5a1156104d63548c0081eb353c4b240f38c565742071c4011e6603861818d6c817f11fc32c405d941a0c0c51c400180ba000405f83531f1102fe000802b06f202fc06b90f10802562c2ba40bf80ba0004015837901c2362405f40e180ba000401583790812555405fd5c106a2270a02ec001017e038c7c480e10aea017426884890f15017605f802b06f2000402e80f301aa038c7c4926510321ebc3af81bd2bd2041407d89c300e607d43ef824f172d03ce5b48b7c81c3000407080e3800203ccaf4802b00221af405480010ebe00ac1bc80cf11fe01ccb06405d80021d7c01583792bd201740ab857501e602a409c80e322be11cc03980eb0f222fda071c05d000200ac5c980f280bb000402e8b9700560de45cc80f50aea038c546813508022fda09ac75f037a0dbc40c88430f5e183cb5188d922ce0fcc8f480ad0bba4562071c00100ba2e5c07a857500560de4af482ff027229bc05480e324ca270c40881f5066e20143c6925d080209545c88a5b052903d6070800080bb0004af48065000618843bc857500ba038605d82ff128a29ba05dc94515190176af480030c4201943bc857500021d7c015837901e602a409c840317ee035c05d80e105c500060158379002257a40008b7101ea02fc09a8bc700ca000c31087790aea053453b81c300ba162406780d708e623dc8e78bbd026e478c052937305de1fda0a6c98b131e18cc2358ecd166104d6af4802b06f200045b880f5017e04d40498a77029a2f145e48173066e270c07182e7185905ceaf4802b06f200045b880f5017e04d40498a77029a2f145e4875917161a941ac878d029e1b8c2008bbd0c1e035c20d83bd05be2034990414d8c5e140c21c8b3103ea3b842518bac826b18bc07a800116e22f245c586a500560de400895e90d56055c0e1805d037e1624067819101ae23dc5de8bc1251a0e644ee822307a6061207ac35300022dc4af480f5178e049603280032d8d03d61a889c3005600045b8812517922e2c352837917320d643b080f5026a4b0c10084010aea29dc04986a51316263ca7f817f10d2219c43587fb0f821eb407c818d0322034406987e105da1efc15a810f175a05d48fe95ee826b18bc53b80931316263c0158411177a183c06b848301f24aec5e087ab0f4e1ebc2ed85df026a214441f83bb113e0fd423283a1029a0fc2092c9cd06a22cc207ac4e90aea00ac5e4837906a2270c07184bd14ee45bc433886b0f821eb41bb84ed00560de4848898b131e2e643c58901024a048c06880d30f7d01760158379037e140c5e480bf0eb200045b895e900ba03d45e1405d805600442729201067202ec1a780a925b601745e387c301d62ef205dc065000657641e9950280032f240158379052e03540b980010d560d4c1208763017e57a40e185890056004427292010176031c96d84cb080e108c3c5400182e62f1c032802b06f203545e48a7700021dbc1a889c301c60af46c4857505c6130c2668bc309be1e2a15ec17308122f1a000c173178e00042048bc4800329dc05f95e902e62f1c0018297057a07d412595730806080419b85210a56000215ec02b06f218cc4e14241978600ac1bc80d5179257a43558157037e1d8c1a980bf01eb470c37080bb030a55f4277878a8177070c0158379037e004405480c701764c3403980f482e718440b986ab04820d4c5e1802b06f206fc5e48b8b0d4a0d643ae80be848300ac1bc81bf09ca480419c834f01521e3491c89c282e705cc5d68241066e2cc2120ca7700560de40498bc901c6090405f82e7245a2ef42008bc4848305cc19d8bac82e729dc015837902e649244e1417386b200ac1bc8b8b17921a943b08611012629dc0a781730dc606be1a88bca82e703541de841b0fe20b84464413985fe259c4b5876500560de40de8b9906de489440c818d01a2034c43687c50f5e03dc3f087bf0272413c2ba413982ae1224537878b024605ca079d5e902ae06143f3857481c72734057835a812706dc0de8a7680cb100c04980650c5e050c115800307be0f9c1f18fd7065a0c8c04981430c060f9c1f1806507be103400181850c8e038c12081390bfe17c40798b5f0e86468c0418c9e81e7191c31f864500ca103400885fb081203cc41889cf057904e63a9814281270f7c04940dd8e1213ea049c60301261914129804d0456019431785ff08120f8c06e8185267e06ba06ed021200238fc01c9009133a4002049c6450c060374026813907c6024c7f58ff51d3e3bc41fc8ff28127024c755823f1bfd024e280900320423bf40b8809306f620a2280c23f1c7238fc70783f98a8e05c441741398812180c323840d0bfe2c6c57d8ab115da283457a81c701ae1fac52b40dd8c8a4c5406e840915e903763229315081a180c323850327fe0f9c58d8f0b038e2f9a000cbbd17922f2c5b88bad0eb21b8c8e5861901ba1fb400086a317163df45e040658c06100cb1483f90bfe100ca4b85012c52529ca2f80650272) (q (ReplayFast.packedGroup 6 0x1eec3e787f30fb615240f480e100ca084c06082830696096431782d301b615c42cb86c7016e4d6414392452069036e0f4806505060d2c7ce936326b20a1a060c04103d2096412b80e1042605fc032892112c652143eb882701823a14743860b01b64d648958e8081b707a47448b130d8a0d8474140c180ca084c12b81e912c605fc0708921290a1f443c3862f01b615c42cb80c105a6563a060d4850f9e1f6c3f987d70f761f5440087d10f0e18bc2b885970d8e02dc0f4806505b23acc9ac80c081b70194109825703d2521a060d4850fa21e1c3ea88010fae209c3dd87cf0fe61f6c020862f0ae2165c36380b722563ac205bc041021e3cd416e8207016e0ae418280db098e2044060428780ca07a4347804108121034141834b290a1f5c3ea87bb104e200414d903d050e3eaa14dc28300ca0a6ca448fa285370104317886e850f3cd416e80af060a4654511425981c2084c0328a7284af09ec02680e10426092c0f140e1842605fc070933f07b204d2070cf6100ca093c797827b03a21dd47b0821300ca576407086e6849f08840bf423584f63cbc7868d07260209dc224867a842705fc10981dd04434cfc09a4213800609ec0f1417f84f6084c0bf800303c505fe13d8213008e1034a5e8221009a2594004851904f601940bf971718ee092a110c27b03c6084e109837d1de23fac16b82d123e1084e032897683c301940f08aea8413103400880651acd0786032862f1cde5b3c30541af93fe4f540eb40e180ca038400195d919f905d6af1842d2299056e22185e8827f282c8c58a10826f0124b00411b889215441108d1a81cf039c3ac83711791039e1b88bca81c7055c52b81bd0eca1afc1b480e3026a021402e8af7158a18440738afb24ca27c440886c3083205d2073c3690d7e038c1a8805c81c7055c52b81bd00564fa440a8819090621443e28af111661a8c33b8afb06a20cec5f38add0316479a060c1b906dd026e371825880bb021409a8001005604ec04d805d026e2c445a28a1716621c5405fc1bd01aa1e141b7405d8056021409a805d01c602fc5b88bc714522eb430880d506764af45e540bf81c605ac02e8001027600ac04d8085026a55540608303017e16940738b6d1556289a073d55503720dbc40b889b057e0b6419d878104a601ccaff8a37143e439c51d40e380ba000409d802b010a04d407380e32aaa046c5458a0114ea056c100833b0fd21784547411b81c6055c19c958b1765038e7308a7680bb000409d802b0136021409a805d01ce038c5e38a7723ba0d4c5e540e3810a04d401580010276026c02e80e704ae562c071911302ae01cc5458a01037a1dea071c13501c628d4609824f037a01cc3bd40e796e22df4535830302ae2b140c68b7a80bb00ac09a800100ba2dc450f95552bfe562c039911316f50176015813500ba2f1c51b955515550176015805d249228a202ec61104ae06e48fc89f1249220442c5805d221e092c100829a8137000409a80110236039c04282d105ae355c86782f30e964a947b088ff2226457c799841107fe026c2e983d10ac1046e0c384b90aba4bba073c00105a20bcc7b091131bc1030651c8b7d15562a3205fcaf9141a2b945f38ac50eca489a042c001010a444c00a8085026a16cc05f930f1ad902fe05f801501c6000409d808522be00ac09a85b3018204dc79991cd050e039c75589cd06062f9a073c1352b16358a060c0bf000247340f092c2817f00ac09a8410810b0054015813500e6021405d8157082102ee015813501762f245728a29178e2ef404987b0817700ac09a805d2aaa06f41b788190f5e459c6c04085880218ac075801500560a6400080851ec24a4c4f7821d250204d42d980c1219e038c05f847f0176358c5e48a29178e2efc24c8ba1026e19dc0d740bb88fe25940ae80ba817f005407180012502021410e802b25263d840608135017e11fc234958b0b66358c5e48a29178e2efc08d8ba081c7499c57a40c18c5603ac01581350b660a5c22f800112c2277407180290782358c5e48a29178a2f1c29f94c3174102160158135029a04d400a802b000243e43a589ad0e861cec350895f22fe446c3cb92810b660a5c22f81570912456c15782d301ce03ac718814311da00c42b592ef0b6e0304676827b04d217541e28085046a166443184d50411021657b8ae515de2bc452b8aed15f62bcc30780848183050c2d989ad055e039c476856b052e117c29e80c0802b0004109802b052e04d40a6800108be084c09f813b2952073c3a582b5002a236c97c42b5842604fc1779112831b063400082130a0604d4120c02b029b4b0c2084135800200b409a814d00ca05fc0c6d58b16e105fe00192a72349053609a8409005a000453d8b7a826b04d42048d89000204ec20680d5029a05fc0de818d00e64834844418d826a10246c4814d01aa1034000813b02fe57048af958b151105fe6c48bc5037e143443587ad01f603e4039915f1399053609a84091b120004016800300ca05345e281bf0a1a4cc443290f9221e08048e5817388062ef20a6c135081200b40de80d51b1242f440c87af01f601cc3ef8de0826b10242068a292b1628d2070c003234902ee0708134805b10340a6805d08123624016807302e60c0c05d8af482e7102460a802d081a01cc6c4814d00ba1e442018bf68177) (ReplayFast.packedGroup 6 0x1bbc21f41218af2187408a86491d8a038419b91368187091ca36855d07fa008409080c284fb14ac1d687dc843b1c040b892ea84370d0481041d9acea4a9412541b98d8a1c048f2417381ce026a0a5c66d1dd9035e26c872b0295013e1f28065009e43bcaec80e7009e019487780d70f8e4a5c1f0802d11b9035e1a881e2809f1a6c34c804f081a0044a1b869301ce0d4403280d7156e328a097d5132b65035e20681e105324b52016c40901ce04bc06b81d1267e00b20b3c02b141a295c57a86331561035e09780d701ce18bc015819d267e262c4c78a29178a29dc10d802d1f4205cc432848b090a21545df8bc1085e06e45e5846b23b22eb40b38bc2837314c430d8600825f067499f80d700562f1453b821b025e1eb443581731b122c220b9c0d7091653ec5df412f8056035c10d8a77178a01940088403177a04bc3ba96ad0402122c5df84cd0a0e219488791cb16e2188410e88570e7e3fcc2d18531249904be20180d714ee00ac5148bc5177a4a140578b31043604bc6c48bc902e611fc5df83510a122f2a0b9c0d714ee2c24432910f10d222bc5e4898f01ce2b94032862f17821a8ca1896a10b16472c5b896c726622f2c6d98616825f00ac514916702e5035e0ce80e706d209f435f802d0eca04bcac5802b027643e40dc8201037a4fa440c88110f5e443c2048af5151207642018bf301ae472cae08b7b043a0ae46ab90fc85731afc2d586f30aba3f020ecd16703b109f60ce812f2b1648a4159827d08122a2420481d12d562ecc5288351182d04beac5802b0d6206e4097827d881230520dcc409146904be20180e706d21ac401681bd27d21d9435d873b0d42562c2048bf30efa20448878815115e1d940738369005a01943669253025d067609d81e122bd04be0738369005a49bc0bf82d5182a329460241258812125207cc67706d9039e20480e701f20da409a926f024a06e41a9812f01f2039c1b4813505a20b5c7ee8ff91de20f7415e412f8372039c07c8369026a019460b82d72ad9049607c80e706d204d420681b9151204940fa819c824b03e407383691b1204d42068a350372049409780af03ea2d0a12ec5d3097a09f448741b984ba1bf40dc80e701f20da409a82b90406055c4b642b9816e1fda12ec4090372039c07c8369026a097415c835324de305a15cc00300ca576407380f906d204d431789bd081a06741f2876f2201097607380f906d204d411580650c5e3fdc4bb92e11e7906e607380f906d204d41a881b908121e3c60b41b9881206e407c8369069e22820dcc0f90ebe039c1b48135081a53c42048a3508062fcc3be80730fed03e607c933f037229dc2068a2901262f2c12e8b3103ea10245e28ee11d99097607c933f0372039c09a827b04071034204819c8373100c1a7840d01f24cfc5148bbd01ae10245e2809301ce2f245e58759026a2cc42848bbf0372470c5e1925f05c621944338805114e0ce45d694f7243106e60ae840d267e28a45de80d708122f140dc830f015253520dcc409267e10345e280e7179228a43d6886b29fd024e0df86ab012503e61a38351166210240928b71081a28a406a80e717922f140df94ff10d61eb407c835313990546032933081cf18bc04d8065137a3b2204dc0e7091a026a073c09b22f226d204dc0ef17fe054454580e7178e026c8ca8c128137054454580e7178e30640778bff037201741a88c1b24ca204c4538337013506e60a88a8b01ce2f1c0dc8c1901de2ffc2418c070d464fac463866f183613a40b189fe81cf0544545825d068600ac51b8497036e0da460c80ef17fe0d1c1978c1b01ce2ed433b820284bb03bc5ff8c1902a22a2c6098347183619dc46a832f176905460ab815118360d344da415181de2ffc60c8157182600ac51b84cb2b22462c3718bc706662ed204dc09b176903be179825d005628dc17e825d01de30341798a8b02a212241a382b885fb0d0c24b42f3868a097612e8489182603bc6068c1b09820bca12ec353005628dc2448c13178e1dac0778c0d151657ec0a8825d05f90bce8c58bc681df122417980ef0822137417f8c1b05e6304c4dd89bf084647f4545846b17690bfe4c88347178d0bf61a88b4485e700ac51b42ed87a222c2173c065080200a2170cf951f2e1c047c842dfa04e40a4380902085bb3b9477e887d1ddd0b363b689cf073a0714b15866309410af61728fea8573304c545912f183503fe07f95f0856b4a3c408429ba29a1e2a143cc1115a109f68fd84b11afa4afa12cc08f0a9a1074a20420b84161042127d3810da256ca109d2891fdd081e82a96d083c30d3c1a28409016e37820bfc1351869038615d832509521d0206dc409016e082499f813512d9030679796c31e060b446a082e51fce3a741408fac816f093c05b821300ca322a05bc0db016e095c13d82d70f6a084c2068299002225ec34a8697072e0304967880e8183095c070821300ca11e406040b785ae095c0328f2f016e103406d829905ae096412b821302fe01940f082cd0109078613d8271065e0ce417e92df14a5036e16b80e10426092a060c25701c2084c0f040b7816e07a412b80651a0d02de0f4825704260194a4381e901c2019410980c105060d2c13e804104b205fc3178549016e40ac3628d9f06c215c47d38b131f0902de0bf8f9f0fa21e1c3ea88010fae))))) (q (q (q (ReplayFast.packedGroup 6 0x7d42fb822b0c121afc13d818f06b219341f183e707be1ed424a8435069e13e224ad15713964d5c33f91a11e7d0d8e03282ed19ed0836315954a83bf092c0048250805718ac075802a80c305a425289aa80970f344ee8cf6800f0d8c7784003879a0834117806103be000caaf83e107be156c9a78187048a4b0c025843504563d94657840103560f7407282e9021611342088eb904ea3cbc53280071236577a162c2d5065a1f7211bc27b046d079e1508f768393079c16281c885cf07cc3e7882b05ce1c042648fbf272a405a173c1f30fa6222c9c893ed1f6900ae01582e6859b2024166420b8056082a09fc02b027d11e6404859e88e720248a3446b90121712014c02b00510bbe40482ee88cb00ac25141318056202409841c5901207121d3c809074d117e40487c888872024543440f8056103a0d5c02b03550f0e01583c2844700ac11142178056085a21fc02b09d5107e404841e887300ac64a40678056019a218c02b0b950e76404839c885b2024342442990124bb2213c02b0b81109601589e08847202488b441d8056109a06cc80901b1106e0158a4e88232024312440d90124aba203c8091b9d0ff640484b687f300ac74643f790123c6a1f8c80912550f6601592dc879700ac5f343c990124bba1e2c02b28190f064048c70877b20244bd43a99012363a1cbc8091a450dee015966486f320244a643779012267a1b6c809128102c640480b086c300ac44b435b901254921acc80929ad0d5640483c8869b2024378434b901252921a0c809286d0cce4049414865b20249b84325805652ca191c8092115033601580cc805f202401742ff8056286217ec02b14350bce0158a2685ab202429f42bd8056292a15cc02b14510aa60158a3a853300ac50642878056285a123c02b143d083e0158a3483ff00ac52141cb805628aa0a6c02b142104de0158a38823b00ac50340f580562932071c27f0aee1ea2070c70b0491036e7f58f3f047238e2061d0a906a9030679d8e6b1db23cfc45a8f4c80930fb417d84010795004680f9025126a405a004c0090a1e03840fa8f6101c20024024845701ea036c01583e304be04740a6844b0022030427780c301c6020c0a28c9f06ae318c43a4011828a00ac00882850b8a069445e40498056038406d8009079e030c07a80e30efe3d840a68411010605140a380490022123c09484f108c604dc14282d10c5a12ba09bc0e1001203d408e82d71ec2245c1f1825f01c603040fa88f5000241e2094c14500560044a52896507f63c6c2149695097503d607081f505ae002406d848d00560f8c12f8f61029a122c06184bd01c604842a1809b0b9217846f040c381b6002412f84bd01c6030c7b0802b295e143c96184e309da03d424286710e965af4090876d1ac24532090c02b00e62de45ff8bfd049a28fa07ac0f51ec200ac06d8009295e4b0c094850f09da245c1f180e304be04740908874825305140a388db067609c2090c2d7018104761f2800881eb07d407040db81c2030c06d400981c2030c00480db83ea036a004c2d70011020602181290f7220948d5838f204d002607a8081023a3bc47fc8feb0056004407080090daa0bba08ec02b0102002407a80e12bc6030c0248f61023a123424589a117fa10440fa82d1019a086c1a9924f050d0476015801101c2020400482ef01ea578c0718f61026e047c22d8bff0f16135448b408181ea038c0708083018601247b0802b0022364c04085630242122423f848b08b6104408e81cb026e0d9a0e5c011023e19ac78d8130826f45fc000411d805600449cc83fb0a5a2594a52811c824303d407095e317fe3d8406180e3009200ac00880831b26020409085030906123426a8ef106ce3fcc74f83d1085e05c47f7820f1fe1048648b81210f163bc47f98e9f02e22a12090c01129e626843e4863c8103578c0a3802b002204845ff83ed01460bbc0408411122e0fdc1df811706ce1e2c10d8b010989020605195e3091a144420084d5010255b460141218056122422d8411028e00ac00883ed07ee028c2d682ee81eb03840a3806d06fa038c0fa805c81c7038406180491ec20dc48d1877303ea0d1416882d701c603d40a0813706fa4de421a8120828300ac00480cc826f578c1b38121921e086a071c147028a03840fa8f6100560dc499f814d221208ac061825f097a0ea416b82d107c60f9421880c1168a04843418d850d8a264c0714121805601cc4798b17049a2d8a07ac0e123461ce41b881472212020c024802b002227e425b80a326e62a9c212848e81c71b146c2819f2005038607080e30812030c99f8f610d9e05fa071c02b026e0124045805f01c600ac3cb829906e2468c1a2832f08221cf407a40e38282048424480e100562be45778ae501c628320a0c0c30ea904860618f610d9e0124070808b1ec230d400082d1028103860a3802b00921d1c3cb80c31ec2123424596ad26f2038406d96bb03fe53cc29185251a2a18a447886cf22f2453457b81cb17fa283c5bc40e189164de42468049011600ac09b814301863d8400881fd06a23c843678d6701c22424208815907820f3c05895e3069e262439340e1802253cc3438ce88187051c02482a9048e15747b2946d01c2123402482470116017c06140e180561d1c08a85b30b560784204861d0af21924762812101c2) (ReplayFast.packedGroup 6 0x325c49d415b9c6e02cc00d81930c5e095c010804f1e7a0dcc1f280451ff255b47fb815b1fe502ce00d8e37032610d40598f3d008a2444317825707a6084c7fb40b39e7a006c4bb843527ea064a047c08f0f9e1f5c3f1882b0f4651e45b780b30c321144464419382323faa0aac22b0006178a07fc70101fd04c616c82bf1da904661be8e3681ff111c09840ef8f3e53ac399819281bb1a8c946819101b9035eac58bfc8187030c1a383511bc1030e07783510676006c34980c3073a17bc06b958701fe04647978137a9160904aa0411980361a4c3b683e909ce5694658914c81ff006c12f824319ee4b0caa083e51a823c0c22496c281af03bc06185ef0d26071400d839d0eda17b4b1583dd01ae002447f811901fe4a940ef4119ab3e1a4c166914c81ff0d4419d915107fe08f206bc0ef01861a4c0e2876d05761ab42f6801b073a0f74acf83772c560e042f7811901fe37a406b411984623b3a06bc0ef01861a4c0e285ed00360e741ee959f070217bc11586bf01fe0b3473780d715d61a4421e914f1ce503fe1a8833b03be4e7c8798cf6818710d41a8833b068e006c349876d090a074407f8cf709ce04ac06181190c7210ac6c383dd229904663b6801b0d26139c58086cf097a2bdc0aa813f24e60462077c0ef01ff14c410440ef86a60d1c1a8833b00361a4c3b684e701fe33dc23e812b01de04dc0fd4155829a2c1c5708155159104deac5813681ff2ffc5fe88f52b1629e40e580ff0d4d08f62748cf68437002469d4141808e050210cc14508d5083e0328ba4841b01949f14093837a024a080c5652cf9027e04f810083b701944f241c780ca5a120ddc0650c9506d603295d8836301940d841a998da0b520d1c4350f41066e2228ae28333496c294419780ca28720b3c28b0871059611e83948263153c86883af240904ae8f190f28253123400d40df81be0f0a07ec1bb036e0bf206ec453061d015e0ed805681b308fc1db40c186e2006a034c3bf080d00fe9629516805301942af84ac803703f406c80650256006c07e806501b200a42af952b0c2a203a014c0fd01b20f9c1e8806507c6580c014801b297e0f7caf1803f135e11a436781df07060eb428f801306ce086c32e95ed248a030201fd5e308b645e45ca401b805203f406c80652c06006c1fd8068803703f406c83df00ca580c01494bf007e077c4d7806f254a58a481d83e307a20374094801b2d024e82094c0090456116c3608463010e04a426240dd80ca00a401f81df254a11bc07e80d904a6270437d910b2d823d7201fc02901fa03640328cf7007e09048e691e30c560bb435d90cf028626bc1f1816502123d747b581cd130500fe07e80d90052427436783e707c6050c1c9802b82ce2bea014c0fd01b2019481d9603005633dc1f183e7007e0ba401482c50e7a158c0e38143262a35b201fc02b07c60f9c0c2402b87be0f9c0328cf700560fbc07e83e307a203748108ea92022402480080910a8e00fc1c5881f0f0620ac5c493a9077238fc7dc85b704ea541c050c0a112c9037607e80d907a201941f180dd19ee00ac81d9603012e243c12e8435092204c42b1819702864c546ed41978456065a098c0650262068c1aa41979fae29541c49245103e3d0c19e8f2a81bb03f453280fd00ca2d1406c85d716920a1c5a18cf7037e133c01591d30c222c4206cc0dd01fa01945d280d9033600240328cf7032e00ac38f85f50c0a037407e870f0e3233f41ef81a9033210320d4d107001208ac02e82aa8337019467b8197005603640ef85f50c0a1c3c38c84fb035200a41e081a303361d320d4c70f01b2077c38c84fb032e468c3068065013633dc01580fd0bae24cc0da8b8f026d065e2fa860501b2077c95283f100ca33dc4ef81df00de4a947be820c81bb03643b6819703be18142fa841f01ba108a0cbc0d901fa019421681c508be33dc315860d0b160d4c2eb809b0352442419a81b5032e481c31a81fb841e2dec6058bb302aa2d0a0d4c1370c6e063e1b0958d151104de5988b71057249cc5e240d981fa019409b80d90e3e13fc2e7413780ca16cc07e81371fea0d1c02e413780ca03f41f383d10136063c1f18cf706a6175c0d68595084e04dc75488790c262df43a491cc831f01942d980fd06a62be41f383cb0e3e11d207ec289043207ec0d4806506a20cdc1a1877f055a077c1ef85af0e2615ec0c780fd05b2093c9c084dd2b650a2610c836305120d6c10a85870b0207ec0d480650c0e3764031860904320cdc1a1877f2606345c01481a325ee3c644bc428983f606a403286071bb2018c10c852d04520a346b7421985120a6410c85f70c0e0d6c161839685330a240fd8065028617dc303839705820b0c1ad85810b0e33dc01483df24ee0fda144d0f92502110a0fdc2890ac607d40fd829906620b2c35a90f908871ae41ad4331853201942b181fb03ea0a242828cf70bee47341cb86b505820fdc098429983ea0d8c304806503ea158c0d48009062e1b3c57b8241158a2bd4198969b053106a60d482ad8522050c30382ad068635b2156c0650d024c520d4c1f5092a0f7c0328cf70886077c30385f70456182413d83e307a20f9c1a78497241648f424c8029034606a4785905f012e10340b891fd096a1a5c9c082ac8933161c4d789a506f2131224bc1f5045609ec21a84f8892b)) (q (ReplayFast.packedGroup 6 0xb9c7548fb9202205bc04740ff802207a400f815507be349cb3383dd04d6361a069c02504ea09dc150815e807700ec008401f8022007c01dc03b20520f841ee8eab204203fc77e401f80220f841ee80d307be008c00f86c508ea001c07f8ff2803f004406983dd07c2007c74f8ea906ca396a00fc0110a9207a498a83e10b8607c43e9888b0f9e20ac06983dd050604047f98f7502960f3400f901108021cd2080c2830e02431428e89e281a700440f4931507c20f74757902507be0f34069802280770f7c01140118202004479e8f4d0d8a15141f083dd1cd63d1c09a8f45089a0f7c0118701079a3d0c76c95df0076111c4e8867d1e76228cab8882b02d904d6080801107ba3d1c1f08e6b1e7a3d3436285451e9a3b6432185f911cd00460049379086a04d41f0844d00223abc6ff8ea725ae396a008c00907ba052c1e683df0046004436281508023004478041518e02087477b8ef90b76194462e90a720f9052e8128e3f1df64b5c80c413587ba4de47f983e1079a11347788e9f0bce3fba097ce450e0238fa092d00d0e024022080cf4926f20f7c011810700123904814843508aa3bf416f80351e0e0b447f240e785020962069c327202d00461ee83cd1a260042068c0412052041c1e683dd202e409419381710c3d033600985b28193004c67b40c58012383a05ac54d21ae0e3a034c0d501a251da032c50f016901560348189096a0f1c1bc80e903425622011c013005a390c7fb8055004608ac11f8233204e485c7ca402380aa3bfc0168e431fee00d40329005004620a43cd93bb00fa402c0058059033e3e548158115204e34f44d78e49203901960098eff005a390c01a8065204e045449b8d1304be3e5480e8d8700b20c4a032c58b00a200b468984fd1099015677f802d1c863fdc7a5823900ca015481382531f3e05943ea900b1002427484382db06120c1435f8369010901560168e4304723bfc08a902b265e0814220805500b640749ae900a80cb3d2c7218f9506d60f5c08a8d26805b00b40098eff0006409c0048f4b00820f5c0aa8ff71f3e1f544009359028e145c036852706120da4029c2db000100b6009802310521f6477f900500123d2c2aa802d022a40ac7fb94d312fa2abc1158f95126242e45018234805b00247a58eff204e3e7c7fb4023a00a3bfc02190cb205604548138d3d07150086787931a80274cfc029801304be344c1e6802101a604d47e1401380a6002406980e70046471c01680c904f6014c004802301ce39c4664933f0026034c0328001019a056c06240c980a6002401180e71ce2332499f80d300ba067410140b78aba096a029c0b7019243e40648053016e008c06981510d721bca064c053016e14e40648101024a03240da801300a602dc01183dd2a5e034c0738539081200840328343052a0cdc1a782551fb1032602980c9016f004c069802101ce019405b827b1e5e04040c3857d005a089c00e94cd04ed0406010801300ca4c044bb805301a6039c98a872f290d02de05b834301a604d407380b70686014c069840902024c540bf410181a6040205bd33f01ce014c06980b715624c54080c70b1f8102de069813480a74cfc0698135016e01cc0e54013822a0b5c009845705a604040a880d301ce362c0ee933f0812034c073817e80270b4c010806500260fb4097868d2992052c14a9171066e4ec40cb834f09ea071c080840302a206d406980e708fe478c5af821f1e320ff402980730176066a0a5c12f09ea071c21a80130202100c0a8922902960d5c22780e7004201941f680d3120e4cac9058abf032e1562097c0d30202362c009815101ce0b4c09781dda62a0774367412f81ce034c204812f005a39c40e3817e83bb48a48b2412f82a2034c20480e700460bd40f080b703364cfc092818f1312294c5508ad9066e3b7c56540138202100c0a881b5079a1164009410186823322009d259002e004c06984090202362c25983ab025d06ee2b28baa833b034c482419b80e6064c1c28009004201940cd83ec824b039c55840d38eea034c09281ba829707841044125877a034e320802103ba034c064c0c90045034e06480e70b3a1b4c21d836d0b4617b41a680d313b6334c0a5802103ba10248e78197091613c432d915e81a716742d185ed069a1b4c21d87750042039c03282fb0ba20fb490e848b0812067427840cd824a2f2a062c0650c5e38dc7f78feb1fee16ec3e540b9839e0522026c0d301f50086073804d267e00840048073026a02ca026c021047a088402680651fee38dc21a862f01720f847f540b984f600e4920828b1f5d013e8af80b9018a0c8a026ce37267e013c073862f009a11fc79e88ff1de20104109862128de42d48f180cd1fda004c4438ff5022a587c7b58cec8427013479e80651fee039c3178213078a16f47d78099197a103c01140cd8852033211ec213267e013c20483e5026a025c7f9421397a6457a104d15f17a60e4a0fdc3d30f39066e1e883d312ee0f3c7f98193079a0f4434783d31de2066c22293f51cd9072e7d98192816738dc05980cb03c502ce71b80b310b20f1413d89ef03261b3cb8640b3928e02cc08a801b12ee064c79e93f503260e1483c415b879e55b2059c0b3003638dc7878193070a280c42c863100be056c67b85b30c720f4c1f28657090a1cf43a2915b09a6) (q (ReplayFast.packedGroup 6 0xb3468992f1045e046416880df00e100e611e85e11e0d001e0038ff91de23fac02b90cb103e20ac06483ef0016008c01c83e5079e3a7c5b78fee8073001c00580231ff2152c83c8feb1de2010cab6803880af002c01180071ff2152c7f58ef1008641e4244823d0bc200e678382d11fb9002e003801b07be3bc47f582d71ff20f9c287897f0b51001e003801b07be0dc4004800b11fe073c2418489091a444c46b83e305f100d61b8848309121234889842f0535002e003800900360dc41ef832909121234889878a800f002400382d105ae0f8401c80230016401c7ef8e390a9600d402b95e31482400202bc3e5000d002e00382d105ae0f8401c802300ae48ec005823f05c9002e16b846d0015015e13d80430a9a0e2c414812702d60dec04683751a0222ac115800b0892048c72280571f2d00e616b80231c1e3bcc7808eef0072194c00c83e51df5002e2a68fa50016043c0e98e34800f0b34062800900f61bb4003805125e2344c8b682d10f6e04640d54007859a01ec05b81150012001c7eb807f00f208cc1688f8680ff0b4406c4079859a02dc011807f05a201e203fc0b70dda56ac63a40799d423f7c7c5810300b21e543d98079015e3cd203dc009000e0b3401182d7003e041c03d8fd70a6a453436b82d101b208fc0fb825100fe401c3629159135e3fea03fc07f071507de11f8af90d8a401c03f96d081b30b9471c40c58012001c2ae85670ad21504166807b0a6a1b5c06290071c8a5b4411f807f90520b0403f40c58ad211243628e3903f248c2003c02301b20b4406280070aba15a42b38ef31e02361416540c580e60312003c2d101b2008c0fb8efd05ae001c17382cb1e0107de47f8f03059a09ec05b8119030e1bb42d582af0af2323c13a82bb0a22037a06cc2cd0046036406681f70aba045421a936704fe0464af1871b0e221c0a06cc2d70046007c08380091fae3bf47078f011b0a4534168823f22b20b744d78ef480f70b9c03d82d105c901ee1738023003e284c168807b1d563abc06c870480f745144148127015e01ea172ce3505ca3912173c023020e007c7868e3920063a84803803305a21b147ef935111521eeca0e8ef2859b0ab424680c28597152c16588a9104e45141c680391bfd0b2e2a593510cfa41bc2f08701047a112c7f142c59a0e112478642c1815e049a15fcb6f1ff90ab613f802285073cec1418e9c85531acc752427f817e178404d41b79e8a09fc7db418b84f60172082d32305660b6205fc0dd182e123414c8bcb020a026c3b482a9183a0c0c57d805d010a07d405f8b7e820b0a645e582a90136037460b810527de10045fc410581ba305c082848d183904162c5829917960aa404d8f6d10321f1440a88510ed2037460b8157151e06dc2ca8afb055a01cc2448c032aae120c5a48c09015e0414351818b27d50ab614c8bcb0552026c3b480dd182e055c54781931c6e57fc1c280092e150a6606e8371182d0a068e680c881bb0374281848b0532025c140429981ba57d428185c8850303748bc8280851306341f64281a3162f2a0c6c3bf019103760c68c1d050200041a18b490552026c1a2832f151e2ee4353924901ba2dfa140cb9b183a0aa40df850305022dfc9378bcb019203ac0e694ff057e21ac0c881330f5a03ec0d9807322d90a0660e809b0c221a941ae8767055206fc4e489c529fe03bc93991df10d221942c68591115e0eec36585b90c9e43820c6c2a901363074a7f88711036219488781bf031a41dc0778bcb0b16165457d88ad16fe0354140829e831b0aa404d8c1d29fe21c440d8767037e0634881969f16fe2f2c1a18b49055a0a641a28a8e831b0aa404d8c1d29fe21ac44d8865221e2bec0c680d5053e0a2431d418d96fe22b40c642bf8d4a0aa4a7f88690ff6140c175820104810ab61a280dd855206fc281809b151e243c04b80af08fe302406e8399042d0a6615486a701350a262c582818402077a135d6092426578a12ec6bf23c9096e7228e0f219638e209bcf47026e0f84a299000826f3d1c06483ef0036008c7548c311a321f3c4158b6f20220f3c1e68fcc8027004c09b404b8026012a090c0130241096600987308137004c04d420b8026082a053c013014d095e009831c80db004c036424f802611ea120c013048108f60098bfe846b004c232422780262bda111c0131bb1088600985fc843f004c5a241ab802606aa06fc01301bd08760098222842f004c10b421380260c5a104c0132c0d080e00984d283e3004c6de41e18026476a0eec013084d072e0098936838f004c21241b5802632ba0d6c0130839068600996b4833b004c0d6419b802623e20cbc013236d06260098d62830b004c8cb417f80262a6a0b7c0131eb905b6009867882bf004c85c415b802659ea0a8c0131d15052e009949e826b004caf241198026547a080c013064903fe0098bda81eb004c3bf40d180262dd2051c013179d023e00980f480cb004c5f5403ba2323d0200fc01f07be008c00881e902aa00ec0478f01000e0f846838e5b28761f4c44581011df611541ea80651ded023e1f0801301fe00ec00881e9003e051c036815507be008c0398119011e086457c86c52b1e4c04068408f802603fc008801f07be349c0aa8073290a00ec0f4814700da008c23b8295232e092c177820101460f740c28a650082) (ReplayFast.packedGroup 6 0x164c2c7862b042e028c5df92b108fa2eb495286e30561028e4c7816b066e2eb454c912d018a235204cc0b7099e02840a8809d06c2143443587ad01f603543c880a3177a0d84286886b0f5a03ec0c880cf10d221446a5839901364acc3998467013103163399114814718348e880a30c56034205cc01b09ba0a2205bc09d1789010620a84bf22de21ac3d680431136219442a876722ce4a142e3932500ee024402082a5093a054c3c440af800e3dac1a78abe81432f2404e80a1031e0ae40c48bc5013603bcb4d808516e10286003834f16610276246800f017e12245df8bc90cee062404d875b15ca10045de8f231132120c4578bc10d461b2204cc485178102360669002810303c41fa810d062101fe0e285d1069a276a03dc09d014101e60ab80c90c5603ac32b8bd3187101c63a8868701e901ae28a8b4280af195488a404d81964802024c6930739010e03a804c808316e437086e521c100e620a846080570b4c72e400f89d2003a012d571219e1e4c585842a801f003c304800f06e2001c2eb84010359004e0038a65030a45a2007c00f002604541a8801d800e077c3678ab0801f003c009c16309120d4400395e3167d003e0b18013001e08ac16b8016801f003c3b881d50d260002009c00f0ee2004c38684fb094e532c05c40138ee2075400784010ee21c943778ee30912058c0098351000e578c599818505fe2d2c10f8abf27dd004e3b881570b0a144c035400f8276004c17b82d30ee21c9437486eb091a073c0a4815b0012003c15381630ad5003e7718771126227bc0078048802f3bc47f98f3d132a3faa009cfa90d62055c37e8351068e0b5c003802314ca01747788f3d12fe01049c883d31fdd0046ab8951305b1003626a823c80171c0402086b70a3a102a003c0070016003421a84890036008c683801322660a0c0878011003a15041c880428023002c003800d0912006c011801322660a0c06483ef1a0e3cbc21a801704f603ac8469507030e521c0128977002208ec9b140118cea4d640084025801a122400d80070016005c797827b019203aca838187290e423407480e50046004c8998283061a0fbc68384351cb20e1c6f793632602116433a401d8016001c00684890036008c0099133050609ec797847f0192015ca6a8d07086a005c4b28223041205fca43936303ba39aa009c00b000e0034244801b1e5e032423f827b002604ac0388273003a027413e400d802e002c003800d004a341c0159301058a111c1ee8c30805700941568025000e002c6838017001a1c8461884451e1a058c9ac8565068e1cdc0bf8d6c804b005c13d80250e3e0832012c01b06e209ec00b83df001a017483c401782520b32006c02b018208f40118025001a005a012c23d00461784015834703fe30f41b88c370016001c797827b0cde04549f28ba1065e165413b8b05004a0864129402b84f6001c0158039001a002ca4382d900f2569419d82370e6e065a03cc00704f600ac01c800b12ee1e2c09d82f70e961cec16c8d0700460a0c087823d0bbe06ec021cfa51e1900e6afe820d05b100ae006823d0016001c13d82d3002e008c00d8483085e0f8c0c5971519c23f0a00bc01f0016001c2eb85e126124c1c683930125ea3c32006c23d0016001c13d820f00463cbc2ed801719c20034066800301c10036011800b000e0aa408a93011a0e3c34865819f103e0034b71820a802f045400382d8801700e40648017008600e400580990152001c13d802b01d64b0c31580790cae121409e89af189210fc03f807b07ca1bd203fc13d189210fc3e3846f0576121495b8821067603d203dc2550a4609b40c3825302fe2b7c52c8aff0b6a2bf2015c27b07ce008c0218017047a178401c800b26ca0cec0e3401787ca002c13d847f0072032403c94550a660264015807107c2116c8fe8433002e059a03cc0eb0c56478c32b4071825609c202bc1a5064204aa015c27b000e0f84005803908fe032408a8457089e015c1e9843f078a1f1c47f8253262a00ac33087170381015e0bd81c317a6031c0d9841101d60c6c0cc404387c211b421a8039001602641f0827b07ca582432f8043090a11a4064871d034e0f4c29189dd28a9010e005827b27aa0f641a981e480730f8413d83e70046055c244848307b200e40ba80952c121c8413f403989120f9c01180a9080208f413f87ff17da0d1cb518bbe80170f8413d83e70046001c0058d530a9a00e4021815709060f6404a8e49036d010e1f3800707c2354c011800b008611141f289848087010c11e82810ffe2ff49398b788087001c13d83e700720454acd83e11aa6008c00583a5086a11fc22780c9036e0fbc1c78111103e02043c1816b078a0504ae18b8904fe261c38b870d038100e600383e70072566c011800b07c2354c1da83e5130a06e4b8b403987ce008c005800707c2354c1da84490a9a0e940218039091611fc06680c904560fbc865881f105220ac3ec897d1e564ea47a183db077e39d44c2938f0e023c1c79d403987ce008c005800707c2354c22480430a9a0e9411e80390bc2097486588290fb2207c422882b019a0324247822b07de11744be88eb1e563cec7a293a92ae20efc7a140438b1609ec0e78157091212340a090a106e225a2005c349000f0b5c004800b04f6001c00f856900a244e412188ff22da)))) (q (q (ReplayFast.packedGroup 6 0x92c03a80a518750116113803909b604fa010c1e900360cdc1a7829505b2051c242807b0192008496182a123c6045c4b2821702d1008600d81e9052a004403d802b196e011429981df2d5a0082026c29511a215ac16c857f0cca138417886d8808b1afc00280070022124c3ea880100c608040f48fd10686006c1a7818f066e0a5412a803d196e32d461d85b70eae0b6c01682ab18a60c1c30882b506dd010e1a2832f00d62992020d3f50f16064a018c1e91fa2001424987cf1056006c34780c907de01cc21a80b908fe4fd49c7819308b600c41e786692752416c362905c80630014039852706de206443687af103a010a015c14700d9004608a81e90062004424680410252001c002800303d21bdc0f687d510020b6435f848b090a00ac9fa8feb01ae0c2a020c2d9091a000c2458485085e076425e9179043a453409040118082045400d81e9000a0684003800305b21bdc0f687d51002004421a93f51fd601141b4832f060a482c16d9667059d01160f48003000a00c40038011086a4fd47f5847f03b2006c37b81ed0f9e1f6c12280530e0d0046001801b03d21bdc01880c9034209140418087122e3b54008896507ee042c017d14d00a9004616c811f00222c4c076802f031a07ec0534041822a120c1b8848903d20b640038003085e08449fa823d09aa3faa018c0cd044200c424680c88063216402f86310cae1cf43a282030526078a002c05700c608ac045803103d2050c0038155008a008c2a786df0fae1eec4138041086a0e3c90580551d4200140b881112002112c7ff4041828e015c031822b011600c402681e900b2050c02283eb1262016c1508f0f02aa01cc1108145036608ac00381e90d1e4c5c0c087d7104e01fc24280810476010403e94dd00c10206895819280ff2a740f4807d04763f0203ed5f92b69016e1158143242214ac6a140598456050c02b822b000e055402281e9052a016c02c81d126961234140405980b201de943900280b708ac14a89b103a20332026c1550456001c1a1917900b2023402b8007068645e402c822b0182008c2a78371068a01149fc87cf0fa620ac445815b1d56004c39a804c80b308ac0c240578456011411086ce80ab07a41d2800703e644fc9054045808a08ac03981e90165011611583a30456000c0f489ef171a0114066812913de2164003822d07ca0f4c24680c902b21cf43a2820305c2008c9c88f8e80971d9c93e4049800e2ac2019c76701aa0d7c2679153006609341718865029e02b405580811b4500ce30880d5121a093496c916f0bb200cc432910f053e0a7402c82630fca01f201ec03d06e2012201ecb7b007a01dc0478055066e012a02ac03d00ee024a024cb71007b0124003824700aa00f45354055813a01260248b7a80a31b8c051404980aa0cdc03f8049017e003c5bd4049848e2db4371875f000e06f489188191022205c3d78843100a226c028860f11b25a8c8f6804922ce0fcc20c895712b61764048803300b615bc02b82610f120c54089831880af17743718a5100ae4b9a025c0bf0132012c562809d02e601dc5b686e300962b1412380a114d2133c8a9886510ce07d440288a7014704143379142814358c4535409d869e026603b958b011d024e1a8808f800e2c3a03fc04b02e62b1201fc0cf11fe01cc01f404b8456012c03bc34300ab001c588404b80962dec2468039158a026c0668b7d0b2a0c0c7fa405188022dda01ed631007a2c42025d58b007101263079094807b0d4405f4003807a156c001821300920cdc01e40498092097c0018d130ab64de41e6805102020154243803d00ee030c48e81f0809300f4001855b0412045403b824907c20f7c14a82d9049e0c7c24081e10a720f74024848715de03b46c340498096037c934403d80fe097c89c83cd07be023c0648093009200f2049c55b000623fc0da408f80fe12249bc407f80ee000c0038249248501de38583df0ab605b41ee804907c2072c2be8115007a0b6414a8eb500fe17b40a58e9905860cb203ac40500de161c3fa81e704510196011812f024a55b411f8ad6809b0f3c8094043811e047415e841b0a1501060b58007019a0d3c0c28abf06a6055c0e180af02764a0400d80f50192008c77e80091e1e03cc7a4854f0842406c2d0946102ba247c900403980720d440038b30807300e424580a080730ae405b8151013a01d40c7804d198246c40508ae5000e01dc03289a713462a045f18bd9007212145ee403990d61eb4021889b10ca2154152849b00720e8437285bf0b26163c020839e80ef01dc0268bc280ef01d453b82b9016e054404e8075031e013466091b110d61eb443387c110ca215441f80a115ca001c24f95810762121407f9103177e476420b8b35132e2dcc03b8bcd01262ebc46a84412321024eb55826506fd01de942879122c60fcc1d980ad030501d602680b701422f0c15c80930672122c2428bad177e44745e0404d816e0274572800701320ae4598807509ca013203ac1bf02a2026c286910316e2219c3e08865100a03744c7898b00ea01dc53b80a3046a2eb2051c4cf1466464489693230d12169a04cc09914ee0ae405b8151037e143443587ad01ee02a42f24099857202fc04e8361014202dc0a8850d10d61eb407d80d501ee2b940038099019205441b0850d10ca201404d8b3116e2) (q (ReplayFast.packedGroup 6 0xa5c62c4047a95200f2022c26f0079010e0028f488083085401e403b800a3cfa01bc0051db100d60028f468063001470c402d800a3cf2014c0051e9900860028f24802f00147a04013800a3d0a008d0ad0079002e7a280058022006c0f48005039e003c005848905b20f7c0a48029036249dc1f383d1066500460118007002200b41e983e5250e07a400281c900160b6408a9315000e22943eb87bb1fbe3bcc7fe9001283a3cd42689390802300840f48005002e002c16c8115262a0f8422c83dd0726004c349848d0021008601181e9000a005c00582d9022a4c5400388a50f9e1f8c1138343066e0d441a780390ed2008493b802d015202f41918149039e562c681814d14ba2b84912806925cd00b60f4800b05b204540038031005a01da018c00503d2002c16c8115262a008c00388a50fa6222c3e7882b0a9e383c6ff8e39273a38fc28783cf0e6a38ea016c00503d2002c16c8115262a008c00388a50fae1ff441387cf105651ec0b28fdf1de63fec0818f8b2d72082c1f780308043005c00581e906860d3c1a8800505b2045498a845907ba004424691131909004600b81e90021005e0f4800504a6000c0038017045607240f587d7104e00149f88e38802f008400b801b001e155c0ed8003006e08ac003802d03d500c615f8ea0805b1f5c3cc81e9000a092401b822b001610149dd803a804300dc11581e9000a002c16c8249000e07ac3eb8799006200849dd802d28a6416401a90668063002c0f482d9000a092401880210a9e00dc115800703d61f5c413879927765b4400b8ffb006b002c95290cf000a07a42e68258806308ac00393c51de600860f48020805b00140f48e9280170b4c0058003003d0086001800504a5007600d848d0019005e00281e904a5003600d800f0912370a005c2d300160f9c00b8007250e003200bc0170092005c00582b3000a013c19b834306a204e200bc007278a07a4002824903921bdc00381ef0fae1e640028ef3200e38e468d82051ff626bc8a64011931204da006c00503d2036a005c00d0016006c00280351fd5002e0f486f7000e00140c087d7104e002c06d93f504b608e483c400b8016003600392868017001c0f486f70302008c3e9888b0f9e20ac00390071de63a8400590010a1e0f3c39a8ffc800b00140088040800b005c1b88021002e120c0ab8005002200742448007001e07a4006803127ca143c135960906ae02540698ca6800b005c241834f08020d0c13d8073004200b400680051e1e143c05d81ae800b005c13d8343004200b400680050022124c3eb882700e607a402183e7008a064c1038ef0808b07a4008801704f600840168343001a010c0e7848300620f940ef84010002298403388d72c11010e04381df001e120c01893e508020d0c02183e3051a181c1e8938508e600040eb4043852a0fe44b2821904160584b73403185b210bc108402d8912005a010c48d002d00360028073268600340c940178022010400b80070036004400281e90d1e124c3e9888b004200c437e959d005a17ac2db8353050210fc064862b07de001c00d833b156245440d4868b00ad00c60108017050200c40238079087d00c60108017000a001c1208063019203ac3158281003600c48d181cd0e760cbc8a8812b07da04f423f89f302fa2ac4043834a8063005c0028021048203240038ab100c603ac04383a912c9008600b80210022030c00383470036008c0f486fd000a124c3e9888b0d1e17ac2db83a501c6567419d8ab104e63b9c0008fae8043005c0108141068a00ba010c017004219bc0038043002e00be0038de0804300140038011003607a4347801705b203240178021068a2ac4043808307520fdc4b2402183d20b64008801b0d1e001400b8007092600bc15580c9007a1f544008a6501fa00841b491a322f20c143ab82db0e4613cc018908080430b640038ced06ae1c8c163813123fe0bbc558401780420f840108017009a0d44022404d93de0902022c017009a004400d81e90d1e008405e82ef02160a0402a843503c9005e1a880210686032c0028b55004202f400882ef0216005c026801b03d21a3c02a84351b1655ccb40848e802f00f4026801103d200841a180cb000a01cc061869705a601147d0824b010655ccaa5856d002200840f48073000a032c1a1801b0186013434b81e5066e011412586872bae0b4c03a84850d7e001c24987d10f0e1a3c0c78047074a00b406486570822203c34f86670956005c044852718a6166c4f8404d83d20d4416c801100361a3c01080cb068602f4002802f05de2d52017c10b023e00ba022c18f13120112010c011004201069ac801e8043006c0f483510686008414a834f0022001402c826904ce01346b68007002201cc0ef808702f2085417782a305420c8c03882d50d3a010407a8147044a29fca08801503ad013600d829504ce0d0c1a880f5066e15ac16c805b1e1e0134120405b84ce077c17782c903cd016600d81e900420d0c1a7818f066e0d4414a800500e600f49d883ed019212f41f7804500ae05140a3845727ca09e202bc00705b21be48a6811f043100860f4834300360d3c19b8351052a0044002802b2bae0084169868700ae09a421b80b110a601640f38b5480b34b0c19540579f42063c00d829500e600f49d883ed019212f41968159008a) (ReplayFast.packedGroup 5 0x4594400580022d62001c0070006003c24684890906055c005400380060012005c001086201745988b47017e2cfc07c8b40800b0004003805d12d9000e000848d005d0006002801d0006033416b82d3068600b402f800100aa4c548898d6c800b0014148801d00060334011801f007a0d3c1a88343033602fc01c8945033a0ca42448196800b007400180cd008600a401682d9069e0d4419b83430d8a0acc0cd80bf007229445db400383ea002c08a800b000600540e4801d04ae004c1f2827b007600a401195e3006a0014006401580260f9c1f283d300160a2c16c801d02b6000c19b839b04f600ec1d280230112001405a40138016007400982590016004c001822b002a00dc01d8029002e046c01840158026007400582130a42247412b800304f601bc4d796b90756013c29d40138016045416c801d06860d440b78013001600740ad8003045600dc01d8021005a00a400b90cb103e1f6c029892e80270074001857b032a529cb4890ab07f608c414a846f07da04242548964801b006428e80b4801708ac013802d003a0d0c000813b066e4a0416d809b002a1844129808700e6077c0318201006e09ec39b8147001a00ec1d2893f004639241c5800b103e20a4411844f004a20ac401888b074e124418280570a5e004c1799481272a1b8c9744027805a010c01b8029003e1b1401d83a509ed0076028811500a20b5c0138051091a03242428693017e026c34a86870d2e007401185dd065a203c032802b07c20f7498a834f00b2295a032c03700760e9472496d1001620a404a86670f7a049c085803509a204b2028c351017e026c013834300720d3c2458051001207f49bc88ff091a121400d8b5500461774032815f026a072c2f683c900b6068c76d406581920fbc00d86bf29e61b3c95283ff079e019416f405189160d4405f8027068600e401b802905b2014419b82b3000600ec8ab84490ae629445d8405185b200a401b86bf003e24fc24283a51e5a10bc005402783ea00dc1a880bf004e000c01d802d068608ac35f86d30db604541a7802905b20cdcad690cb0c9a194441483590016200c403938100460b6c0028307089632c426b8050804f07d40138737003d009e021803704561afc01d893f074a5114b6894b10a3615bc40f8021002e211495289af08ba009c005406980125b02028c18f013602fc04b88a123ee462c4088813176620144538050807b0a3c0048d69050a400c7558efd1c82039c7dd4005800a46b200ac0150079019e095803c80c3090401e405f810a00f202dc5b10079016600295de80af0a5c04f4055852e0cfa027c0051eb50136879803c8093))) (q (ReplayFast.packedGroup 4 0x14c02c8005099e012c02b40058006026c003802d23461cec0e69179002600642ca83010086005c02490f88003000c04d8007068a014c19791a30e7a1cec00d8023068e45e40108047000200dc00f801d005e00e4018803f2a2e053c008886510d60954402889b2a7e0c6415b85b92e3a0e82000c003000e468c39d8021008e0d14029832f0e7a0734000800904360b4416b81f911fe016c0a48011008204f412a804505aa14dc209800522a644b4434803b02ee002a002c007002a005c002872d24b900060038003004207342c4834500a60cbc8d18739068e0324030800d009a000426789af08e211fc01a947f010e11e2006c0070019009e001800701360d14029832f23461cf48bc802b002644b401f825500210086001800704560d1402983470041009602a875b005600a401386e315a90086001805500b20034010800f004a00cc14c40018002019a02cc00101f9015e0008ab080ab000410f405380022992028c00115b5013e0008184809b0004026403d80022b0201dc001163100e60008b2e806f00045b2403180022c92017c00116cd00ae0008b2c805300045ad402780022c8a012c001127900860008938803f00044aa401d8002254200cc0011575005e0008b20802b0004595401380022d8a007c001050d00360008b428017) (q (ReplayFast.packedGroup 2 0x160018001065e468c39e800500160024034805b210e0134064400b8006001c04d8005004e00048bc80cd00ae165402140058006026c0038001068a014c02c832f23461d5c0e6917906be03543088005001201a40a48133027a0094005804f2d35002e0038059002a2e9c3a740058006026c0038001068a) (ReplayFast.packedGroup 1 0x41b880028003001c007800700060d1c1a2805300b2000400280370136001c0019179068e00bc01e8595019a03bc021806900a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35448 : (runProg 6 (evenMask 217) (s35448,get4 s35448 0) p35448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R (R Z7527 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4758 u36 36) u100 100),Z917,Z917⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5772 u36 36) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2794,Z6718,Z2794,Z2794⟩⟩,⟨⟨(R u76 Z172 76),Z3795,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1086,Z5147,Z1086,Z1086⟩,⟨(R u108 Z2274 108),(R (R Z6047 u24 24) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z2990 u26 26),Z6922,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u104 Z386 104),Z4142,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6204,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z713 94),Z4490,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,Z7294,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R (R Z7561 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z964,(R (R Z4828 u36 36) u100 100),Z964,Z964⟩,⟨Z2110,Z5819,Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6760,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z2326,Z6095,Z2326,Z2326⟩,⟨Z3018,(R (R Z6949 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z455 u74 74),Z4206,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 Z1481 94),Z5348,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2525 113),Z6255,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3222 94),(R Z7169 u74 74),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4546,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5635,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2682,(R Z6483 u92 92),Z2682,Z2682⟩,⟨Z3376,Z7356,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7648 u92 92),(R u1 Z43 1)⟩,⟨Z999,Z4887,Z999,Z999⟩,⟨Z2146,Z5863,Z2146,Z2146⟩,⟨(R u104 Z2891 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1264 90),Z5207,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2351,(R (R Z6124 u74 74) u92 92),Z2351,Z2351⟩,⟨Z3073,Z7000,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),Z4282,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1536 94),(R (R Z5376 u36 36) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨(R u127 Z3252 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4580 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),(R (R Z5711 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6571,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,(R Z7411 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,Z7756,(R u65 Z116 65)⟩,⟨Z1046,Z5072,Z1046,Z1046⟩,⟨(R Z2210 u44 44),Z5994,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2947 113),(R Z6897 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1349,Z5254,Z1349,Z1349⟩,⟨Z2381,(R Z6166 u74 74),Z2381,Z2381⟩,⟨(R u63 Z3127 63),(R Z7049 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5412,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),Z7256,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4658,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5744,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2768,Z6660,Z2768,Z2768⟩,⟨Z3506,(R (R Z7495 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R (R Z7535 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z935,Z4771,Z935,Z935⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5778 u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2799 102),Z6729,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u76 Z184 76),Z3810,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1109,(R (R Z5153 u36 36) u100 100),Z1109,Z1109⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6063,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2997,Z6931,Z2997,Z2997⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4152 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5308,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2477 u44 44),Z6218,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,(R (R Z7115 u74 74) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),Z4510,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5591,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨Z3321,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R (R Z7565 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z969,(R (R Z4849 u36 36) u100 100),Z969,Z969⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨(R u127 Z2850 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R Z1176 u88 88),Z5193,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2331,(R Z6103 u74 74),Z2331,Z2331⟩,⟨(R u63 Z3037 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4225,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1491,Z5357,Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z7186,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4558 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),Z5643,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,(R Z6492 u92 92),Z2691,Z2691⟩,⟨Z3393,Z7387,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R Z7665 u92 92),(R u65 Z64 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4898,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨(R u104 Z2902 104),(R Z6826 u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z292 102),Z3882,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 Z1271 90),Z5218,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2358,(R Z6136 u74 74),Z2358,Z2358⟩,⟨(R Z3092 u44 44),Z7023,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4298,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u94 Z1540 94),(R (R Z5381 u36 36) u100 100),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2545 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4587 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,(R (R Z5715 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6595,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z7451,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7767,(R u65 Z127 65)⟩,⟨Z1053,Z5091,Z1053,Z1053⟩,⟨(R u108 Z2217 108),Z6015,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2956 113),Z6902,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4012 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,Z5264,Z1361,Z1361⟩,⟨(R u102 Z2388 102),(R (R Z6178 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),(R Z7062 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,(R (R Z4430 u36 36) u100 100),Z669,Z669⟩,⟨Z1606,(R (R Z5433 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2577 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3273 63),Z7268,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨(R u102 Z1968 102),Z5749,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2777 u38 38),Z6672,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,(R (R Z7500 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7542 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z941,Z4780,Z941,Z941⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5782 u36 36) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6738 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1120 94),Z5165,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3003,Z6936,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5317 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6227,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u94 Z3213 94),(R Z7134 u74 74),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4516 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R (R Z5609 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2658,(R Z6459 u92 92),Z2658,Z2658⟩,⟨Z3326,(R (R Z7316 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7575 u92 92),Z35⟩,⟨Z974,(R (R Z4861 u36 36) u100 100),Z974,Z974⟩,⟨Z2134,Z5844,Z2134,Z2134⟩,⟨Z2860,(R (R Z6779 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨Z1181,(R (R Z5198 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2341,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3051 127),Z6961,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4250,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u94 Z1528 94),(R (R Z5363 u36 36) u100 100),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2533 113),Z6287,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),Z7193,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4568 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5665 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2697 u100 100),Z6547,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3399,(R (R Z7401 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7683 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5057,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2168,Z5964,Z2168,Z2168⟩,⟨(R u49 Z2920 49),Z6872,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3895,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5240,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2367,(R Z6148 u74 74),Z2367,Z2367⟩,⟨(R u108 Z3100 108),Z7032,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4309,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5399,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2549 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z7221,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4626,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5733,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),Z6607,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z7467,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z7839,Z139⟩,⟨Z1070,Z5120,Z1070,Z1070⟩,⟨(R u108 Z2224 108),Z6028,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2966,Z6908,Z2966,Z2966⟩⟩,⟨⟨Z354,Z4030,Z354,Z354⟩,⟨Z1382,(R (R Z5271 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2397,(R Z6187 u92 92),Z2397,Z2397⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4450,Z689,Z689⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5454 u36 36) u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),Z7282,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4694,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2001 u40 40),(R (R Z5763 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2782 102),Z6695,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3543,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z7553 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z952,Z4792,Z952,Z952⟩,⟨Z2104,(R (R Z5786 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R (R Z6750 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),Z5175,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2312,Z6086,Z2312,Z2312⟩,⟨(R u90 Z3009 90),Z6944,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),Z5340,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2511 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3218 94),(R Z7159 u74 74),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4530,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5615 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z6472 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3357,(R Z7320 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7627,(R u1 Z39 1)⟩,⟨Z984,(R (R Z4866 u36 36) u100 100),Z984,Z984⟩,⟨Z2142,Z5850,Z2142,Z2142⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6796 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨(R Z1256 u26 26),Z5203,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2345,(R Z6119 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3062 127),(R Z6978 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4273 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5370,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2537 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),Z7201,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4576 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R (R Z5671 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),Z6563,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3417,(R (R Z7407 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7739,(R u1 Z91 1)⟩,⟨Z1026,Z5066,Z1026,Z1026⟩,⟨(R u108 Z2176 108),Z5980,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2932 49),(R Z6884 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3951,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5246,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2377,(R Z6159 u74 74),Z2377,Z2377⟩,⟨(R u108 Z3111 108),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4330 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5404,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R Z7236 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4636,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),Z5737,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2755,Z6624,Z2755,Z2755⟩,⟨Z3496,Z7486,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1075,Z5141,Z1075,Z1075⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨Z2986,Z6915,Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4122,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1392 u92 92),(R (R Z5275 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6199,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4474 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5466 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),Z7290,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u90 Z905 90),Z4714,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z2009 104),(R (R Z5767 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2790,Z6712,Z2790,Z2790⟩,⟨Z3560,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,(R (R Z7528 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z922,Z4761,Z922,Z922⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5773 u36 36) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2795 102),Z6721,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u76 Z175 76),Z3797,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1095,(R (R Z5149 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6051,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z2991 u26 26),Z6926,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z390,Z4144,Z390,Z390⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨Z2454,Z6210,Z2454,Z2454⟩,⟨(R Z3199 u30 30),(R (R Z7108 u74 74) u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z717 94),Z4494,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5493,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,(R Z7295 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R (R Z7562 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z965,Z4834,Z965,Z965⟩,⟨Z2115,Z5821,Z2115,Z2115⟩,⟨(R u127 Z2846 127),Z6761,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z5187,Z1168,Z1168⟩,⟨Z2327,Z6096,Z2327,Z2327⟩,⟨(R u63 Z3024 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z466,Z4210,Z466,Z466⟩,⟨(R u94 Z1482 94),Z5350,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3223 94),Z7173,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4549,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨Z2684,(R Z6486 u92 92),Z2684,Z2684⟩,⟨Z3378,Z7360,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7649 u92 92),(R u1 Z44 1)⟩,⟨Z1000,Z4888,Z1000,Z1000⟩,⟨Z2153,Z5864,Z2153,Z2153⟩,⟨Z2896,(R (R Z6804 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z289 102),Z3879,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1265 90),Z5211,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,(R Z6131 u74 74),Z2352,Z2352⟩,⟨Z3080,Z7007,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),Z4286,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R Z5378 u36 36) u100 100),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2542 49),Z6328,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4584 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1901 102),(R (R Z5712 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),Z6580,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,(R Z7424 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7758,(R u65 Z117 65)⟩,⟨Z1048,Z5075,Z1048,Z1048⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6899 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R Z6168 u74 74),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),(R Z7052 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5413,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3270 63),Z7261,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4660,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5746,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2774 u38 38),Z6663,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R (R Z7497 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7537 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z937,Z4773,Z937,Z937⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5779 u36 36) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2801,Z6730,Z2801,Z2801⟩⟩,⟨⟨(R Z190 u100 100),Z3813,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u94 Z1110 94),(R (R Z5154 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6064,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u90 Z2998 90),(R (R Z6932 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,⟨(R (R Z1420 u12 12) u26 26),Z5309,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2478 u40 40),Z6219,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3209,(R (R Z7117 u74 74) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4513 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5598 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6448,Z2647,Z2647⟩,⟨Z3323,(R (R Z7310 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7566 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z970,Z4852,Z970,Z970⟩,⟨Z2130,Z5828,Z2130,Z2130⟩,⟨(R u127 Z2852 127),(R Z6767 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z3849,Z249,Z249⟩,⟨(R Z1177 u88 88),Z5195,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,(R Z6104 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3045 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4227,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1493,Z5359,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6279,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4560 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z5648,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z6535,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3394,Z7395,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R Z7674 u92 92),(R u65 Z65 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4899,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u108 Z2163 108),Z5954,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2907 u88 88),Z6852,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),Z3884,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1277,Z5235,Z1277,Z1277⟩,⟨Z2360,(R Z6139 u74 74),Z2360,Z2360⟩,⟨(R Z3094 u44 44),Z7025,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4300,Z618,Z618⟩,⟨(R u94 Z1541 94),Z5390,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2546 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4588 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1923,(R (R Z5716 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6596,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,Z7452,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7768,(R u65 Z128 65)⟩,⟨Z1059,(R (R Z5092 u36 36) u100 100),Z1059,Z1059⟩,⟨(R u108 Z2218 108),Z6019,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2958 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z5267,Z1366,Z1366⟩,⟨(R u102 Z2389 102),(R (R Z6179 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),(R Z7067 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R (R Z4431 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1627 u24 24) u30 30),Z5436,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2593,(R (R Z6390 u24 24) u88 88),Z2593,Z2593⟩,⟨(R u63 Z3274 63),Z7271,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4674,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1969 102),Z5751,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2778 u38 38),Z6690,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3538,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z7543 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z948,Z4782,Z948,Z948⟩,⟨Z2083,(R (R Z5783 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2820 63),(R Z6742 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1122 94),Z5168,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2300,Z6071,Z2300,Z2300⟩,⟨(R u90 Z3004 90),Z6937,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4170,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1468 u30 30),Z5320,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6228,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3214,(R Z7136 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4522,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1756 102),(R (R Z5610 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2660,(R Z6460 u92 92),Z2660,Z2660⟩,⟨Z3328,(R (R Z7317 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7591,(R u1 Z36 1)⟩,⟨Z978,(R (R Z4862 u36 36) u100 100),Z978,Z978⟩,⟨Z2135,Z5846,Z2135,Z2135⟩,⟨Z2870,Z6787,Z2870,Z2870⟩⟩,⟨⟨(R Z270 u38 38),Z3864,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1235,Z5200,Z1235,Z1235⟩,⟨Z2342,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3056 127),Z6969,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4262,Z512,Z512⟩,⟨(R u94 Z1529 94),Z5366,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2534 113),Z6288,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z7196,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4570 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R (R Z5668 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2698 u100 100),Z6548,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3412,(R (R Z7402 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3724,(R Z7684 u92 92),(R Z87 u74 74)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5060,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2170,Z5970,Z2170,Z2170⟩,⟨(R u49 Z2921 49),Z6873,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3911,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5241,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2369 u38 38),(R Z6154 u74 74),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3105 108),Z7033,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4310,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5400,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2550 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z7223,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4628,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5734,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z7478,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7849,Z141⟩,⟨Z1071,Z5125,Z1071,Z1071⟩,⟨Z2229,(R Z6031 u74 74),Z2229,Z2229⟩,⟨Z2971,Z6911,Z2971,Z2971⟩⟩,⟨⟨(R Z374 u24 24),Z4034,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1388 u92 92),(R (R Z5272 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6188 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4458,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u49 Z2608 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3294 127),Z7287,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z889 u26 26),Z4698,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2002 u40 40),(R (R Z5764 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2783,Z6698,Z2783,Z2783⟩,⟨Z3553,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R (R Z7554 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z960,Z4795,Z960,Z960⟩,⟨Z2105,(R (R Z5787 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6754,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z5176,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2317,Z6087,Z2317,Z2317⟩,⟨(R u90 Z3010 90),Z6945,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1478 94),Z5341,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3219 94),(R Z7160 u74 74),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4534,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R (R Z5616 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6478 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3359,Z7329,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7628,(R u1 Z40 1)⟩,⟨Z985,(R (R Z4867 u36 36) u100 100),Z985,Z985⟩,⟨Z2143,Z5851,Z2143,Z2143⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6798 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1259 u26 26),Z5204,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R Z6120 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3063 127),(R Z6980 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4274 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5371,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2538 113),Z6299,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4577 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5694,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,(R (R Z7408 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,Z7745,(R u1 Z92 1)⟩,⟨Z1031,Z5068,Z1031,Z1031⟩,⟨(R Z2187 u74 74),(R Z5983 u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2940 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3978,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨Z2378,(R Z6162 u74 74),Z2378,Z2378⟩,⟨(R u108 Z3114 108),(R (R Z7041 u74 74) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4331 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),Z7251,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4650,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),Z5740,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2757,Z6628,Z2757,Z2757⟩,⟨Z3498,Z7488,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3774,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1076,Z5143,Z1076,Z1076⟩,⟨(R u108 Z2269 108),Z6042,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2987 u26 26),Z6916,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4126,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5276 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6200,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4476 u36 36) u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5469 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6402 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3299 127),Z7291,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u90 Z907 90),Z4718,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z2010 104),(R (R Z5769 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2791 102),(R Z6713 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3575,(R (R Z7522 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R Z7529 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z925,Z4764,Z925,Z925⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5775 u36 36) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2796 102),Z6725,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u76 Z178 76),Z3799,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u94 Z1107 94),(R (R Z5150 u36 36) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6052,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2992,Z6929,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z392 104),Z4146,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5297,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6211,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3200 u30 30),(R (R Z7112 u74 74) u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z719 u74 74),Z4498,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6428,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3319,Z7305,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7563 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z966,Z4836,Z966,Z966⟩,⟨Z2116,Z5822,Z2116,Z2116⟩,⟨(R u127 Z2847 127),Z6762,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,Z5189,Z1171,Z1171⟩,⟨Z2328,Z6098,Z2328,Z2328⟩,⟨(R u63 Z3025 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z477,(R (R Z4214 u36 36) u100 100),Z477,Z477⟩,⟨(R u94 Z1483 94),Z5351,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),Z6260,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z7174 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),Z4550,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5637,Z1808,Z1808⟩,⟨Z2686,(R Z6487 u92 92),Z2686,Z2686⟩,⟨Z3380,Z7361,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z7650 u92 92),(R u1 Z45 1)⟩,⟨Z1006,Z4890,Z1006,Z1006⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨(R u104 Z2897 104),(R (R Z6805 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u90 Z1267 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2354,(R Z6132 u74 74),Z2354,Z2354⟩,⟨Z3086,Z7012,Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4290,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5379 u36 36) u100 100),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2543 49),Z6343,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4585 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),(R (R Z5713 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6587,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,(R Z7432 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7765,(R u65 Z118 65)⟩,⟨Z1051,(R (R Z5078 u36 36) u100 100),Z1051,Z1051⟩,⟨(R Z2212 u44 44),Z5999,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6900 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R (R Z5258 u36 36) u100 100),Z1356,Z1356⟩,⟨(R u102 Z2383 102),Z6171,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3136 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5414,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),Z7263,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4662,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5747,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2775,Z6667,Z2775,Z2775⟩,⟨Z3524,(R (R Z7498 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R (R Z7538 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z939,(R (R Z4774 u36 36) u100 100),Z939,Z939⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5780 u36 36) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2806,(R Z6731 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z194,Z3814,Z194,Z194⟩,⟨(R u94 Z1111 94),(R (R Z5155 u36 36) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6066,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u90 Z3001 90),Z6933,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),Z6222,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u94 Z3210 94),(R Z7131 u74 74),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4514 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),Z5601,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,(R Z6455 u92 92),Z2652,Z2652⟩,⟨Z3324,(R (R Z7311 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7572 u92 92),(R u65 Z32 65)⟩,⟨Z972,Z4855,Z972,Z972⟩,⟨Z2131,Z5840,Z2131,Z2131⟩,⟨Z2855,Z6775,Z2855,Z2855⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨(R Z1179 u88 88),Z5196,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,(R Z6107 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3049 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4238,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1499,Z5361,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),(R Z7190 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4562 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z5653 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,Z6536,Z2695,Z2695⟩,⟨Z3395,(R (R Z7398 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R Z7675 u92 92),(R u65 Z67 65)⟩,⟨(R Z1019 u88 88),Z4901,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 Z2164 108),(R Z5959 u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2912,Z6859,Z2912,Z2912⟩⟩,⟨⟨Z294,Z3885,Z294,Z294⟩,⟨Z1280,Z5236,Z1280,Z1280⟩,⟨Z2361,(R Z6146 u74 74),Z2361,Z2361⟩,⟨(R Z3096 u44 44),Z7026,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4302,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 Z1542 94),Z5393,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2547 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4622,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5726,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2739 113),Z6600,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7812,(R u65 Z129 65)⟩,⟨Z1064,Z5116,Z1064,Z1064⟩,⟨(R u108 Z2219 108),Z6022,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2961,(R Z6905 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z349,Z4024,Z349,Z349⟩,⟨Z1367,(R (R Z5269 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u102 Z2391 102),Z6184,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3153 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,(R (R Z4432 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1629 u30 30),(R (R Z5444 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2594,(R (R Z6392 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z7279,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4682,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1975 102),(R (R Z5761 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2779 u38 38),Z6691,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3540,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7544 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z950,Z4788,Z950,Z950⟩,⟨Z2084,(R (R Z5784 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R Z6744 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1125 u88 88),Z5173,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2303,Z6078,Z2303,Z2303⟩,⟨(R u90 Z3006 90),Z6942,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1469 u30 30),Z5323,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2509 49),Z6232,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R Z7148 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4526,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1757 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2665,(R Z6463 u92 92),Z2665,Z2665⟩,⟨Z3351,(R (R Z7318 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7595,(R u1 Z37 1)⟩,⟨Z979,(R (R Z4864 u36 36) u100 100),Z979,Z979⟩,⟨Z2136,Z5847,Z2136,Z2136⟩,⟨(R Z2880 u40 40),(R (R Z6793 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3866,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1247,Z5201,Z1247,Z1247⟩,⟨Z2343,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3057 127),(R Z6972 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4266,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1530 94),Z5367,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),Z7198,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z758,(R (R Z4572 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5669 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2699 u100 100),Z6555,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3413,(R (R Z7403 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7685 u92 92),Z88⟩,⟨Z1023,Z5062,Z1023,Z1023⟩,⟨(R u108 Z2173 108),(R (R Z5974 u24 24) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2927 49),Z6879,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3931,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1323 90),Z5243,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2370 u38 38),(R Z6155 u74 74),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3108,Z7034,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),Z4311,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1546 94),Z5401,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2551 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),Z7224,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4630,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1955 102),Z5735,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2750,Z6619,Z2750,Z2750⟩,⟨Z3493,Z7484,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3769,Z7852,Z147⟩,⟨Z1072,(R (R Z5128 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2230,(R Z6032 u74 74),Z2230,Z2230⟩,⟨Z2976,Z6913,Z2976,Z2976⟩⟩,⟨⟨(R Z375 u40 40),Z4038,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1389 u92 92),(R (R Z5273 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6195,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4466,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5461,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),Z7288,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 Z901 90),Z4706,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u104 Z2004 104),(R (R Z5765 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2787 102),Z6700,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z7555 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z961,Z4797,Z961,Z961⟩,⟨Z2107,(R (R Z5788 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6755,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z5177,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,Z6091,Z2318,Z2318⟩,⟨(R u90 Z3011 90),(R (R Z6946 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),(R (R Z5342 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),Z6244,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,(R Z7162 u74 74),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5633,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,(R Z6479 u92 92),Z2678,Z2678⟩,⟨Z3372,Z7330,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7630,(R u1 Z41 1)⟩,⟨Z986,Z4879,Z986,Z986⟩,⟨Z2144,Z5852,Z2144,Z2144⟩,⟨Z2886,(R (R Z6800 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1260 u26 26),Z5205,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R (R Z6122 u74 74) u92 92),Z2348,Z2348⟩,⟨Z3068,Z6995,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4275 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1534 94),(R (R Z5374 u36 36) u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2539 113),(R Z6303 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4578 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R (R Z5709 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,(R (R Z7409 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,Z7747,(R u1 Z104 1)⟩,⟨Z1032,Z5069,Z1032,Z1032⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u113 Z2943 113),(R Z6891 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R Z5248 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u102 Z2379 102),(R Z6163 u74 74),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3119 u92 92),(R Z7043 u74 74),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4332 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5408,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3267 63),Z7254,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4652,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5742,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2764,Z6658,Z2764,Z2764⟩,⟨Z3500,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3793,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1082,Z5144,Z1082,Z1082⟩,⟨(R u108 Z2271 108),Z6043,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2988 u26 26),Z6917,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4128,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1399,Z5293,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6202,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u94 Z707 94),Z4482,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5471 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6404 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3300 127),Z7292,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u90 Z908 90),Z4726,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 Z2013 104),(R (R Z5770 u36 36) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2792,Z6714,Z2792,Z2792⟩,⟨Z3579,(R (R Z7523 u24 24) u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z7530 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z926,Z4766,Z926,Z926⟩,⟨(R u104 Z2064 104),(R (R Z5776 u36 36) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2798 102),Z6727,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u76 Z181 76),Z3800,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1108,(R (R Z5152 u36 36) u100 100),Z1108,Z1108⟩,⟨(R u108 Z2280 108),(R Z6056 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u90 Z2995 90),Z6930,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4150 u36 36) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1416 u26 26),Z5303,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6212,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3201 u30 30),(R (R Z7114 u74 74) u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4502,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5588 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R (R Z7307 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7564 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z967,(R (R Z4839 u36 36) u100 100),Z967,Z967⟩,⟨Z2119,Z5824,Z2119,Z2119⟩,⟨(R u127 Z2849 127),Z6763,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨Z1174,Z5192,Z1174,Z1174⟩,⟨Z2329,Z6100,Z2329,Z2329⟩,⟨(R u63 Z3036 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4216 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1490,(R (R Z5353 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),Z7175,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4551,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),Z5639,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,(R Z6488 u92 92),Z2688,Z2688⟩,⟨Z3392,Z7386,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7651 u92 92),(R u65 Z62 65)⟩,⟨Z1012,Z4894,Z1012,Z1012⟩,⟨Z2155,Z5870,Z2155,Z2155⟩,⟨(R u104 Z2899 104),Z6814,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3881,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1268 90),Z5215,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2355,(R Z6135 u74 74),Z2355,Z2355⟩,⟨Z3089,Z7015,Z3089,Z3089⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4294,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5380 u36 36) u100 100),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2544 49),Z6348,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4586 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1906 102),(R (R Z5714 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),Z6591,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,Z7450,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7766,(R u65 Z126 65)⟩,⟨Z1052,Z5081,Z1052,Z1052⟩,⟨(R Z2214 u44 44),Z6008,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2955 113),Z6901,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4010 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,Z5261,Z1357,Z1357⟩,⟨Z2384,Z6172,Z2384,Z2384⟩,⟨(R u63 Z3140 63),(R Z7058 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4429 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5417,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3272 63),Z7264,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4664,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5748,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2776 u38 38),Z6668,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3525,(R (R Z7499 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R (R Z7540 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z940,Z4777,Z940,Z940⟩,⟨(R u104 Z2076 104),(R (R Z5781 u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1119 94),(R (R Z5156 u36 36) u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6068,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3002,(R Z6934 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,Z5316,Z1464,Z1464⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6223,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u94 Z3212 94),(R Z7133 u74 74),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4515 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),Z5604,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2654,(R Z6456 u92 92),Z2654,Z2654⟩,⟨Z3325,(R (R Z7312 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7574 u92 92),(R u65 Z34 65)⟩,⟨Z973,(R (R Z4860 u36 36) u100 100),Z973,Z973⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨Z2859,Z6776,Z2859,Z2859⟩⟩,⟨⟨Z261,Z3860,Z261,Z261⟩,⟨(R Z1180 u88 88),Z5197,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2340,(R Z6108 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3050 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4240,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5362,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2532 113),Z6283,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),Z7192,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4564 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨(R Z2696 u100 100),Z6539,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3397,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7677 u92 92),(R u65 Z68 65)⟩,⟨(R Z1020 u92 92),Z4903,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u108 Z2165 108),Z5963,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2917 49),Z6870,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1287,(R (R Z5237 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2364,(R Z6147 u74 74),Z2364,Z2364⟩,⟨Z3099,Z7031,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4306,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5398,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z7218,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4624,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5729,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2743 113),Z6606,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,Z7464,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7813,(R u65 Z130 65)⟩,⟨Z1065,(R (R Z5117 u36 36) u100 100),Z1065,Z1065⟩,⟨(R u108 Z2223 108),Z6023,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2965,Z6907,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,⟨Z1381,(R (R Z5270 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u102 Z2392 102),(R Z6186 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3154 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4444,Z682,Z682⟩,⟨(R (R Z1630 u24 24) u30 30),Z5447,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7281,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z887,Z4690,Z887,Z887⟩,⟨Z1977,(R (R Z5762 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2781,Z6694,Z2781,Z2781⟩,⟨Z3542,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R (R Z7545 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z951,(R (R Z4789 u36 36) u100 100),Z951,Z951⟩,⟨Z2090,(R (R Z5785 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u63 Z2824 63),(R Z6746 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z5174,Z1129,Z1129⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨(R u90 Z3007 90),Z6943,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),Z5325,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),Z6235,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3216 94),(R Z7150 u74 74),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4529,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R (R Z5614 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,(R Z6471 u92 92),Z2669,Z2669⟩,⟨Z3352,(R (R Z7319 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7620,(R u1 Z38 1)⟩,⟨Z980,(R (R Z4865 u36 36) u100 100),Z980,Z980⟩,⟨Z2141,Z5849,Z2141,Z2141⟩,⟨(R Z2881 u24 24),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1248,Z5202,Z1248,Z1248⟩,⟨Z2344,(R Z6118 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3061 127),(R Z6976 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4270,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5369,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),Z7199,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4574 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R (R Z5670 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6559,Z2700,Z2700⟩,⟨Z3415,(R (R Z7405 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z7686 u92 92),(R u1 Z90 1)⟩,⟨Z1025,(R (R Z5063 u36 36) u100 100),Z1025,Z1025⟩,⟨(R u108 Z2174 108),(R (R Z5975 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2929 49),Z6880,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3946,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5244,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u102 Z2376 102),(R Z6158 u74 74),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u108 Z3109 108),Z7036,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4329 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1550 94),Z5402,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2568 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,(R Z7234 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z811,Z4634,Z811,Z811⟩,⟨(R u102 Z1956 102),Z5736,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2753,Z6623,Z2753,Z2753⟩,⟨Z3495,Z7485,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3771,Z153,Z153⟩,⟨Z1074,(R (R Z5138 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z2977,Z6914,Z2977,Z2977⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4046,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R Z5274 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6196,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4470,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3297 127),Z7289,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 Z904 90),Z4710,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 Z2007 104),(R (R Z5766 u36 36) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u102 Z2789 102),Z6703,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3559,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R Z7556 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z962,(R (R Z4803 u36 36) u100 100),Z962,Z962⟩,⟨Z2108,Z5818,Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6758,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z5183,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z6094,Z2319,Z2319⟩,⟨Z3012,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z452 65),Z4190,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),Z5345,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2524 49),(R Z6248 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3221 94),(R Z7168 u74 74),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4542,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5634,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2680,(R Z6482 u92 92),Z2680,Z2680⟩,⟨Z3375,(R Z7341 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R Z7646 u92 92),(R u1 Z42 1)⟩,⟨Z990,Z4885,Z990,Z990⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨(R u104 Z2888 104),(R (R Z6802 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u102 Z286 102),Z3877,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1262 90),Z5206,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2349,(R (R Z6123 u74 74) u92 92),Z2349,Z2349⟩,⟨Z3071,Z6999,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4276 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1535 94),(R (R Z5375 u36 36) u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2540 113),Z6311,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4579 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),(R (R Z5710 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2717 49),Z6568,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3451,(R (R Z7410 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,Z7755,(R u65 Z115 65)⟩,⟨Z1038,Z5071,Z1038,Z1038⟩,⟨Z2209,Z5991,Z2209,Z2209⟩,⟨(R u113 Z2946 113),(R Z6895 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3986,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,Z5251,Z1344,Z1344⟩,⟨Z2380,(R Z6164 u74 74),Z2380,Z2380⟩,⟨Z3124,(R Z7047 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4344,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),Z7255,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4654,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5743,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2766,Z6659,Z2766,Z2766⟩,⟨Z3505,(R (R Z7491 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3794,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1083,Z5146,Z1083,Z1083⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6046 u24 24) u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2989 u26 26),(R (R Z6918 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1401,Z5294,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6203,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u94 Z711 94),Z4486,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5472 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,(R (R Z7293 u24 24) u88 88),Z3316,Z3316⟩⟩,⟨⟨Z913,Z4730,Z913,Z913⟩,⟨Z2029,(R (R Z5771 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2793 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3582,(R (R Z7525 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35448 ok35448)
