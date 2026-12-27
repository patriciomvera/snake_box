import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s20865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83565836828696) (lf 90117) (lf 90117)) (node (lf 1482931) (lf 122605479125012) (lf 1482931) (lf 1482931)) (node (lf 17248821469) (lf 81369766199308) (lf 17248821469) (lf 17248821469)) (lf 3326211)) (node (node (lf 1812111379) (lf 900805692213231644) (lf 1812111379) (lf 1812111379)) (node (lf 16845856939) (lf 1004411578487455764) (lf 16845856939) (lf 16845856939)) (node (lf 108807751488355205487820872) (lf 8707664924895688933396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227973)) (node (node (lf 14698127515) (lf 136347495530536) (lf 14698127515) (lf 14698127515)) (node (lf 48933166948361) (lf 1044957720505810986) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177961) (lf 1062940778773020710) (lf 16175177961) (lf 16175177961)) (lf 3473789)) (node (node (lf 22542605918217) (lf 9150404814656219037748) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832787605) (lf 120959097602136) (lf 14832787605) (lf 14832787605)) (node (lf 16980598971) (lf 8707854102468317904964) (lf 16980598971) (lf 16980598971)) (lf 981891933230809140))) (node (node (node (lf 7158066364012550996100) (lf 83567984345112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407757334) (lf 122608700391432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 882798990016725004) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 10182836931262867980292) (lf 123155771916316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 882810541331480612) (lf 532543) (lf 532543)) (node (lf 16040960235) (lf 7231889378995314442276) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 270363) (lf 1135043453861691432) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 1062954527366152242) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 1062942977796276266) (lf 16846315699) (lf 16846315699)) (lf 981891931351760920)) (node (node (lf 129204361715851) (lf 9150666023434607001652) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116066455) (lf 5905678344) (lf 135804116066455) (lf 135804116066455)) (lf 17249050861) (lf 1116999922454822970))) (node (node (node (lf 2617319431) (lf 7379535382582227583000) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 122605478772748) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 909834881834975244) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 5838921751) (lf 138546786959400) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 860280998456541222) (lf 1614019) (lf 1614019)) (node (lf 110016824868412175078228012) (lf 8707691955289546227748) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3514795)) (node (node (lf 352291) (lf 109955995140140) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1004411581708681284) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 7748524321546269409330) (lf 8121147507) (lf 8121147507)) (lf 13086752808)) (node (node (lf 16040452263) (lf 123159932780608) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 828753594659684360) (lf 121510733439179) (lf 121510733439179)) (lf 2056439) (lf 1080973874818842696))) (node (node (node (lf 5033271307) (lf 963853888912982040) (lf 5033271307) (lf 5033271307)) (node (lf 94300641436780481776877608) (lf 122609640030220) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16040927463) (lf 129749620555788) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 84628054252200188107210760) (lf 5100797992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 98531217821732469624815622) (lf 1062954526560845862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 1062939679261392932) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 131948912148524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131956429406408) (lf 1004423676470984774) (lf 131956429406408) (lf 131956429406408)) (node (lf 113643749955258445145505848) (lf 8707773031077955321912) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 109964249595948)) (node (node (lf 8929043885775664726162) (lf 123159127375948) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353243) (lf 990893079265738760) (lf 16980353243) (lf 16980353243)) (lf 8657969217) (lf 123159665205334)))) (node (node (node (node (lf 1138821) (lf 900803493189976088) (lf 1138821) (lf 1138821)) (node (lf 12416622757) (lf 122605478772744) (lf 12416622757) (lf 12416622757)) (node (lf 942181) (lf 882795691481792524) (lf 942181) (lf 942181)) (lf 3260681)) (node (node (lf 82814444134824463330082835) (lf 123155771621404) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227823600260169882) (lf 122605479329812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915977) (lf 882786896731209748) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 8043618171440365453450) (lf 1117005965339246632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147973) (lf 882803388063408178) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105585) (lf 7748434245155675324458) (lf 2105585) (lf 2105585)) (lf 3383707)) (node (node (lf 57727112241161) (lf 1116991671687970868) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810629) (lf 129755190755416) (lf 1810629) (lf 1810629)) (node (lf 16846119099) (lf 1062958370959065158) (lf 16846119099) (lf 16846119099)) (lf 878304194132918326))) (node (node (node (lf 4630585349) (lf 1116976278525018136) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 122609103093768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 1044928579017981964) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 86321931657349) (lf 9150666010240467468316) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564859) (lf 909832139095752740) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 8560054952304818077732) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 123156979630124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 891817741928415288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712097973) (lf 7453313365971596410930) (lf 16712097973) (lf 16712097973)) (lf 1116999920173121560)) (node (node (lf 1053944578863022218) (lf 1116992771199598646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553853078) (lf 882786895388639240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072797) (lf 113262784528448))) (node (node (node (lf 2617434119) (lf 963853888912883736) (lf 2617434119) (lf 2617434119)) (node (lf 66524279136297) (lf 122606686879756) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 1044942872669356044) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 14429659287) (lf 98961147199528) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 860288695038050342) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 882795692824231972) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309923)) (node (node (lf 1400995) (lf 136347495432236) (lf 1400995) (lf 1400995)) (node (lf 16040714443) (lf 1004418178778546244) (lf 16040714443) (lf 16040714443)) (node (lf 16712130803) (lf 8117513246216660074546) (lf 16712130803) (lf 16712130803)) (lf 13086851112)) (node (node (lf 1466419) (lf 123158724706376) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 828755793682972680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663) (lf 117660831105100))) (node (node (node (lf 13624369291) (lf 1116976278525280280) (lf 13624369291) (lf 13624369291)) (node (lf 136901614280857) (lf 127556167467020) (lf 136901614280857) (lf 136901614280857)) (node (lf 16040911047) (lf 6789140490831622602772) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 101165338640532) (lf 136347495432232) (lf 101165338640532) (lf 101165338640532)) (node (lf 7896134315035445444742) (lf 860288695306485802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 6789203551122010554406) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 30239724199943) (lf 123159664312364) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 1062972120894373958) (lf 63227757748243) (lf 63227757748243)) (node (lf 17249018041) (lf 8560280143281303289912) (lf 17249018041) (lf 17249018041)) (lf 131952334995500)) (node (node (lf 31339638579237) (lf 136354475212876) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101304989) (lf 1062957271447273480) (lf 15101304989) (lf 15101304989)) (lf 17249018097) (lf 1117012567442522202)))) (node (node (node (node (lf 1138823) (lf 123155503185944) (lf 1138823) (lf 1138823)) (node (lf 12416622757) (lf 122606686879752) (lf 12416622757) (lf 12416622757)) (node (lf 843811) (lf 90165859352588) (lf 843811) (lf 843811)) (lf 3244301)) (node (node (lf 12013756563) (lf 783712102170083356) (lf 12013756563) (lf 12013756563)) (node (lf 16980025501) (lf 860278799299035172) (lf 16980025501) (lf 16980025501)) (node (lf 1080992019110461640) (lf 6272640672762163413028) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663)) (node (node (lf 10477894764999764770828) (lf 123159932780584) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 891817741525762098) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 7305793452179133595690) (lf 8255332435) (lf 8255332435)) (lf 3539327)) (node (node (lf 57728185999369) (lf 123157382529076) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960373522580) (lf 1062977068226936936) (lf 120960373522580) (lf 120960373522580)) (node (lf 1711438235534573660) (lf 8707854105766852788298) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 123157517459510))) (node (node (node (lf 2483200005) (lf 7379508360984463310872) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 14965997576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990819) (lf 945853783786012684) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 10268876933) (lf 102258474057768) (lf 10268876933) (lf 10268876933)) (node (lf 1441222253865320504) (lf 105014367027236) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15772246187) (lf 7453286336677250744356) (lf 15772246187) (lf 15772246187)) (lf 3490135)) (node (node (lf 1564823) (lf 1116991671687872556) (lf 1564823) (lf 1564823)) (node (lf 59929625469003) (lf 1004418177973239864) (lf 59929625469003) (lf 59929625469003)) (node (lf 2040037) (lf 7305793456577180106802) (lf 2040037) (lf 2040037)) (lf 900827138327379996)) (node (node (lf 59926403964941) (lf 1117015865104990262) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882073) (lf 747687700647411720) (lf 66526426882073) (lf 66526426882073)) (lf 1007727) (lf 131954482479168))) (node (node (node (lf 13356032135) (lf 1134990677303099416) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 105015708942348) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906676901) (lf 1044943972181000204) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 1253401) (lf 837769590141796392) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 1004413778718703654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554573168868) (lf 8560181053094384680996) (lf 138554573168868) (lf 138554573168868)) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 981894675969933356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695945) (lf 1044942878508122180) (lf 1695945) (lf 1695945)) (node (lf 16577880279) (lf 7453367412465659838520) (lf 16577880279) (lf 16577880279)) (lf 131952334995496)) (node (node (lf 63225878454323) (lf 7896134315027861192776) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605901) (lf 1044928579017981960) (lf 68725718605901) (lf 68725718605901)) (lf 1827007) (lf 131954482479180))) (node (node (node (lf 9887652997285959254020) (lf 8043744270026546003992) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 136351858458776) (lf 860278798225293332) (lf 136351858458776) (lf 136351858458776)) (node (lf 15503777959) (lf 6567788569145960087572) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 3959660571) (lf 963880277192015912) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 891817740988891178) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323242088) (lf 828753596807315494) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473785)) (node (node (lf 88859811120682653817520134) (lf 136354475212844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512451469747699730) (lf 1004423676739420234) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056315) (lf 8707755023276515573828) (lf 2056315) (lf 2056315)) (lf 95668450983982)) (node (node (lf 11363446580124630417428) (lf 1008923978100293710) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1826911) (lf 1062960569982205960) (lf 1826911) (lf 1826911)) (lf 3162371) (lf 136354475565176)))) (node (node (node (node (lf 1204363) (lf 810731499300421656) (lf 1204363) (lf 1204363)) (node (lf 1482901) (lf 122607492284424) (lf 1482901) (lf 1482901)) (node (lf 1925349) (lf 765703198936973324) (lf 1925349) (lf 1925349)) (lf 3424531)) (node (node (lf 29139004497941) (lf 900805692481929244) (lf 29139004497941) (lf 29139004497941)) (node (lf 16912957596) (lf 860285396368900132) (lf 16912957596) (lf 16912957596)) (node (lf 1925227) (lf 747687704002871332) (lf 1925227) (lf 1925227)) (lf 3293515)) (node (node (lf 10478164982626875768844) (lf 136354475212840) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291179273090748661770) (lf 122607492595762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056435) (lf 8560181056392919564330) (lf 2056435) (lf 2056435)) (lf 900827138058944536)) (node (node (lf 90068884478223274941366282) (lf 9150566944242804670516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834326425623) (lf 93461307031560) (lf 47834326425623) (lf 47834326425623)) (lf 16980599005) (lf 107214866481210))) (node (node (node (lf 13221666949) (lf 819738699360550936) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 127558314950664) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 101160975794188) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 6641530511650192507012) (lf 117653515894824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 565315) (lf 1044940127917113380) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 7305739405685070168100) (lf 62129722466349) (lf 62129722466349)) (lf 3490139)) (node (node (lf 4362346525) (lf 963870381587218476) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 1044940129259290680) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072757) (lf 8117450195821876772914) (lf 2072757) (lf 2072757)) (lf 123158389817372)) (node (node (lf 61026049810471) (lf 1080973869248479296) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398278219) (lf 891802890870751240) (lf 51133398278219) (lf 51133398278219)) (lf 2105591) (lf 963880284506996808))) (node (node (node (lf 9740205152082650513412) (lf 8855337958876459368472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953443865) (lf 108864469516300) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892455) (lf 990902974870536204) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 48932092846101) (lf 1116992771199516712) (lf 48932092846101) (lf 48932092846101)) (node (lf 47834058006599) (lf 122606687289382) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194347) (lf 8707773020082839044132) (lf 16175194347) (lf 16175194347)) (lf 3285391)) (node (node (lf 98967120789636) (lf 1135017065582231596) (lf 98967120789636) (lf 98967120789636)) (node (lf 16175079625) (lf 909835989198389318) (lf 16175079625) (lf 16175079625)) (node (lf 2039929) (lf 891813887195267128) (lf 2039929) (lf 2039929)) (lf 107214463729708)) (node (node (lf 92484965266054652776169490) (lf 1080987069293920328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1567303803656044572) (lf 882806686598234120) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 8658067569) (lf 123159128072270))) (node (node (node (lf 5301723143) (lf 1117015863091724312) (lf 5301723143) (lf 5301723143)) (node (lf 12550824107) (lf 860288693830090772) (lf 12550824107) (lf 12550824107)) (node (lf 66528037642313) (lf 7231925398996240449556) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 6107389979) (lf 1117002666804314152) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745223) (lf 105014769680426) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657395039200706664) (lf 8560172046994641551398) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375485)) (node (node (lf 1035923583015338118) (lf 6715425586424339398702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309248211) (lf 122609640079442) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 8707773037675025088580) (lf 8255135803) (lf 8255135803)) (lf 1080959579020197934)) (node (node (lf 101716973740181) (lf 1117015867252473942) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843423) (lf 1062977062656868360) (lf 1843423) (lf 1843423)) (lf 3227907) (lf 1135043458626453624))))) (node (node (node (node (node (lf 155655) (lf 810731499300388888) (lf 155655) (lf 155655)) (node (lf 99517816152213) (lf 105014367084580) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589668572) (lf 747687700647411724) (lf 140752589668572) (lf 140752589668572)) (lf 3178761)) (node (node (lf 3422724115) (lf 85767007567900) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1004413777510744084) (lf 102816351084699) (lf 102816351084699)) (node (lf 108807456308923179341512744) (lf 8560117993903508357140) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260741)) (node (node (lf 12550627475) (lf 138546787221544) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 1062972119015325738) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974509) (lf 8707908129171172032550) (lf 1974509) (lf 1974509)) (lf 3506557)) (node (node (lf 57727112241189) (lf 9150422829054728552500) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728709) (lf 122610311200856) (lf 1728709) (lf 1728709)) (node (lf 16846315739) (lf 8707908145663846449220) (lf 16846315739) (lf 16846315739)) (lf 123158390014004))) (node (node (node (lf 872488965) (lf 963853888912719896) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 108864469516296) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 891806189405683724) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 86321931657363) (lf 1080949679992700956) (lf 86321931657363) (lf 86321931657363)) (node (lf 516155) (lf 1004410480049553444) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 7305676355290286866468) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 270359) (lf 810743593928343596) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 1062972119552196658) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 8707908131370195288106) (lf 16309182643) (lf 16309182643)) (lf 123156242300952)) (node (node (lf 837765199679471754) (lf 9298276004821570879540) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553951430) (lf 127550328242184) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249050845) (lf 109964249595968))) (node (node (node (lf 4764803079) (lf 7896044216647034552344) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 105014366601228) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 945863679390810124) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 10268893331) (lf 819754091852234792) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 1004396186532397094) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 7305793448880598712356) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)) (node (node (lf 417827) (lf 5100797996) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 909834889686761540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147479) (lf 8117459203021131530290) (lf 8121147479) (lf 8121147479)) (lf 109962102112296)) (node (node (lf 1071961176664260774) (lf 131956428636224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 91265370996744) (lf 138003542139083) (lf 138003542139083)) (lf 2056431) (lf 1117002671837872200))) (node (node (node (lf 2885902347) (lf 981868287690899480) (lf 2885902347) (lf 2885902347)) (node (lf 101717107974297) (lf 12818513932) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577798375) (lf 1062970465587003404) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 101715094462613) (lf 119852807749672) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821735768159698950) (lf 1062972118746890278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 8707854084876131860516) (lf 16040911023) (lf 16040911023)) (lf 3506545)) (node (node (lf 1368103) (lf 963883575726948396) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1044943978019749958) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 990893079266000952) (lf 16712130793) (lf 16712130793)) (lf 10939367468)) (node (node (lf 8929061900174174208146) (lf 123159664312396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832853149) (lf 1044936275599491080) (lf 14832853149) (lf 14832853149)) (lf 17249050873) (lf 1080981571400237142)))) (node (node (node (node (lf 1204357) (lf 83567984312344) (lf 1204357) (lf 1204357)) (node (lf 12416622741) (lf 105014366601224) (lf 12416622741) (lf 12416622741)) (node (lf 876647) (lf 891802890870751244) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 12013707411) (lf 1080949679992406044) (lf 12013707411) (lf 12013707411)) (node (lf 12550840477) (lf 1004423673115541524) (lf 12550840477) (lf 12550840477)) (node (lf 136904835899593) (lf 8560172037099036901396) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 1286173) (lf 123159664312360) (lf 1286173) (lf 1286173)) (node (lf 15638012103) (lf 882810542271004722) (lf 15638012103) (lf 15638012103)) (node (lf 1990771) (lf 828755795830571050) (lf 1990771) (lf 1990771)) (lf 3408255)) (node (node (lf 31338833158153) (lf 7896107282434980642868) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832672917) (lf 129757338239064) (lf 14832672917) (lf 14832672917)) (node (lf 9298289549712696230074) (lf 8707908146763358076998) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 900827140072210486))) (node (node (node (lf 1409392645) (lf 1134990677302935576) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669463) (lf 115461539381256) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925315) (lf 828760191729549324) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 99516339658901) (lf 95660598984744) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564855) (lf 1004413778584485924) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 1269911) (lf 819754091852234796) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 1004411580903374904) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980582629) (lf 7748461271151486107698) (lf 16980582629) (lf 16980582629)) (lf 1135014318682636312)) (node (node (lf 8633913991695749628042) (lf 9150485880549023481910) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 891794094777597960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980484317) (lf 119859854393408))) (node (node (node (lf 4765048839) (lf 123155503382552) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 122606955347980) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 1062957271447273484) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 14429642899) (lf 123157382332456) (lf 14429642899) (lf 14429642899)) (node (lf 11953940561512800755778) (lf 1004403883113906214) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 131957302051044) (lf 8560172045895129923620) (lf 131957302051044) (lf 131957302051044)) (lf 3342691)) (node (node (lf 1466531) (lf 138546787123244) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 107764958036036) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8707809056576439468082) (lf 16712130791) (lf 16712130791)) (lf 117660831105064)) (node (node (lf 32439284441139) (lf 1080973869248512072) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 882798990016725000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647) (lf 119859854393420))) (node (node (node (lf 13624500363) (lf 1134990677303197720) (lf 13624500363) (lf 13624500363)) (node (lf 101717040857240) (lf 127558314950668) (lf 101717040857240) (lf 101717040857240)) (node (lf 16040911015) (lf 7305649324896429572116) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 12349284502) (lf 138546787123240) (lf 12349284502) (lf 12349284502)) (node (lf 8486430125394151096454) (lf 1004403883382341674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856946281) (lf 7231925408891845099558) (lf 62129856946281) (lf 62129856946281)) (lf 3408249)) (node (node (lf 56628003266567) (lf 1117010363385823276) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026183699) (lf 1004418179181199434) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712016057) (lf 8707908139066776682552) (lf 16712016057) (lf 16712016057)) (lf 107214061174830)) (node (node (lf 31339638579221) (lf 138553498501196) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218653) (lf 108857557303304) (lf 139103322218653) (lf 139103322218653)) (lf 17249018081) (lf 1135026965952036954)))) (node (node (node (node (lf 1204359) (lf 1080947480969150488) (lf 1204359) (lf 1204359)) (node (lf 12416622741) (lf 105014769303560) (lf 12416622741) (lf 12416622741)) (node (lf 942187) (lf 990882084149297164) (lf 942187) (lf 942187)) (lf 3260685)) (node (node (lf 14161240211) (lf 9150395794262824747036) (lf 14161240211) (lf 14161240211)) (node (lf 12483723420) (lf 1004393987374891044) (lf 12483723420) (lf 12483723420)) (node (lf 1117020816129425608) (lf 6789149506826970382372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443)) (node (node (lf 10478164982626875818004) (lf 1080983764853276712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033081294923) (lf 1004411580500721714) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332403) (lf 7748515309948968140842) (lf 8255332403) (lf 8255332403)) (lf 878287699444989976)) (node (node (lf 10920940896786378440740) (lf 1116991671688069172) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1761367) (lf 1062977070374420584) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 1062977062656868440) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 123158390030390))) (node (node (node (lf 4630683653) (lf 810731500911099928) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 120959097602056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1597603) (lf 882806686598234124) (lf 1597603) (lf 1597603)) (lf 3522847)) (node (node (lf 12147957909) (lf 4295327784) (lf 12147957909) (lf 12147957909)) (node (lf 11806492703664705568800) (lf 122606553071652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 7748434241857140441124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145)) (node (node (lf 1826967) (lf 837769590141796396) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 105015709204536) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711983285) (lf 7453367409167124955186) (lf 16711983285) (lf 16711983285)) (lf 107212853313564)) (node (node (lf 59926403915789) (lf 123157785182266) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426767385) (lf 765702099425329160) (lf 66526426767385) (lf 66526426767385)) (lf 974959) (lf 138551552344128))) (node (node (node (lf 108862792450183) (lf 900803493458673688) (lf 108862792450183) (lf 108862792450183)) (node (lf 31339638497305) (lf 122607894986764) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876165) (lf 1062958370958917644) (lf 1876165) (lf 1876165)) (lf 3506479)) (node (node (lf 31338296188949) (lf 100059853537320) (lf 31338296188949) (lf 31338296188949)) (node (lf 11953940561512599404548) (lf 945860936248999974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 8707755005684329529380) (lf 7584211023) (lf 7584211023)) (lf 3178861)) (node (node (lf 88255274378863047984037892) (lf 123158724673580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16175079631) (lf 1044957722250641476) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 882806687940509752) (lf 16577880247) (lf 16577880247)) (lf 138551552344104)) (node (node (lf 32439284424723) (lf 8043744296414825070664) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398229021) (lf 1062942977795899400) (lf 51133398229021) (lf 51133398229021)) (lf 9445859000902036996286) (lf 136352529055820))) (node (node (node (lf 9887797121270128132100) (lf 1008923974476415000) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1531963) (lf 1004393986301149204) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 6567806583544469602324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961)) (node (node (lf 6107144219) (lf 981894675969933352) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964805) (lf 1004411579963850794) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662171752) (lf 8560118003799113007142) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539321)) (node (node (lf 100617059360903) (lf 138553498501164) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 1044957722653294666) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 7748542345840383574084) (lf 8389615707) (lf 8389615707)) (lf 107214061273134)) (node (node (lf 1387139475112869908) (lf 1117015866715603022) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 778331) (lf 115454627168264) (lf 778331) (lf 778331)) (lf 3187075) (lf 136354475827320)))) (node (node (node (node (lf 1335435) (lf 819738698689380376) (lf 1335435) (lf 1335435)) (node (lf 12148056213) (lf 105015708942344) (lf 12148056213) (lf 12148056213)) (node (lf 1990885) (lf 828753594659684364) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 83417800140907063963435012) (lf 1008916278163341340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138550948823196) (lf 1004400584444756004) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315742795) (lf 8560036937906308562980) (lf 7315742795) (lf 7315742795)) (lf 3342667)) (node (node (lf 10537361557) (lf 138553498501160) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233316286277107722) (lf 1004423675128807474) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990867) (lf 8707755008982864412714) (lf 1990867) (lf 1990867)) (lf 89620398833688)) (node (node (lf 90068884532266470469812234) (lf 1080987067951743028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038939215151126) (lf 101158827950088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827) (lf 900827140340645946))) (node (node (node (lf 13221798021) (lf 7379517368183718068248) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558581) (lf 129755190755336) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258181) (lf 1044936275599491084) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 1237015) (lf 15032746024) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1044957720103157796) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 7748461263454904713252) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 4362346521) (lf 123157516566572) (lf 4362346521) (lf 4362346521)) (node (lf 59928551661581) (lf 1044957721445335096) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876149) (lf 8560172053591711318066) (lf 1876149) (lf 1876149)) (lf 1116999920441557020)) (node (node (lf 11142328850567594819598) (lf 1117002666804314176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 90165859352584) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105583) (lf 981894683016511560))) (node (node (node (lf 79791760605869319544422404) (lf 9150485864056349065240) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524816023593) (lf 122608834625548) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274567) (lf 1062960569982205964) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 48930482233353) (lf 123157785034792) (lf 48930482233353) (lf 48930482233353)) (node (lf 47834057990151) (lf 1004423674323501094) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194343) (lf 945846087607533604) (lf 16175194343) (lf 16175194343)) (lf 3408241)) (node (node (lf 125356406513826) (lf 113254932774956) (lf 125356406513826) (lf 125356406513826)) (node (lf 1843401) (lf 1004413780866187334) (lf 1843401) (lf 1843401)) (node (lf 66527500640313) (lf 8560181064089500958776) (lf 66527500640313) (lf 66527500640313)) (lf 100060054863916)) (node (node (lf 102816619602099) (lf 1117015866312949832) (lf 102816619602099) (lf 102816619602099)) (node (lf 12839492372788972978204) (lf 891813885987192840) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8658067521) (lf 123159128334414))) (node (node (node (lf 5301985295) (lf 1135030261601239064) (lf 5301985295) (lf 5301985295)) (node (lf 12550824091) (lf 1004403881905946644) (lf 12550824091) (lf 12550824091)) (node (lf 66528037642281) (lf 7305712375291212873748) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 10537361555) (lf 1135017065582231592) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964745) (lf 122606955724842) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194345) (lf 8560181054193896308774) (lf 16175194345) (lf 16175194345)) (lf 3391869)) (node (node (lf 1035927981061849222) (lf 819750794793762862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 1004423677276291154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 8707809066472044118084) (lf 16980599027) (lf 16980599027)) (lf 900827139937992756)) (node (node (lf 12416622771) (lf 1117024664016584816) (lf 12416622771) (lf 12416622771)) (node (lf 1827035) (lf 801722100888010764) (lf 1827035) (lf 1827035)) (lf 3285391) (lf 702645107438092312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819738698689347608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170917) (lf 12818571352) (lf 12148170917) (lf 12148170917)) (node (lf 843877) (lf 801730896981164044) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 5570207763) (lf 963856087935942684) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 1004418175557320724) (lf 138001260109979) (lf 138001260109979)) (node (lf 108807751456828358694338600) (lf 8707691946493453205524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293509)) (node (node (lf 12550627467) (lf 123159127375912) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745161) (lf 860288695843356722) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248952553) (lf 6789203553321033809962) (lf 17248952553) (lf 17248952553)) (lf 3539325)) (node (node (lf 31338833174537) (lf 98961147297844) (lf 31338833174537) (lf 31338833174537)) (node (lf 14161584277) (lf 127556167467096) (lf 14161584277) (lf 14161584277)) (node (lf 16846315707) (lf 8707773038774536716358) (lf 16846315707) (lf 16846315707)) (lf 1080971125033140276))) (node (node (node (lf 1409359877) (lf 123155503218712) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957911) (lf 122608834625544) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 945849385739436044) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 99516071190675) (lf 1008923974744850460) (lf 99516071190675) (lf 99516071190675)) (node (lf 516151) (lf 891817740586237988) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 765702102512386084) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 270351) (lf 819750793317302316) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 882810542673657912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980582643) (lf 7231952437086679138354) (lf 16980582643) (lf 16980582643)) (lf 123158389784600)) (node (node (lf 1053944579064422562) (lf 837769591349788726) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999917328870719638) (lf 129749619933192) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980484317) (lf 10939367488))) (node (node (node (lf 2617368583) (lf 900803493190172696) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023607) (lf 122606552645644) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 107758045659148) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 10268893319) (lf 98960341893160) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 860285396503117862) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 7453367401470543560740) (lf 139104396091621) (lf 139104396091621)) (lf 3195235)) (node (node (lf 1351843) (lf 15032909868) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339913230) (lf 1004413780731969604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147447) (lf 7748542335944778924082) (lf 8121147447) (lf 8121147447)) (lf 109964249595944)) (node (node (lf 1974447) (lf 136354475212864) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 1044926379994693640) (lf 121510733373595) (lf 121510733373595)) (lf 2056415) (lf 1135017070347386952))) (node (node (node (lf 5033517067) (lf 123155503480856) (lf 5033517067) (lf 5033517067)) (node (lf 136901614297269) (lf 14965997580) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638257863) (lf 1062977062656868364) (lf 15638257863) (lf 15638257863)) (lf 3277113)) (node (node (lf 101165338640532) (lf 15032909864) (lf 101165338640532) (lf 101165338640532)) (node (lf 118211393167559) (lf 860285396771553322) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 8707908128071660404772) (lf 16040714415) (lf 16040714415)) (lf 3539313)) (node (node (lf 30239724216359) (lf 981897974504865836) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 1044957722384859206) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130745) (lf 1044936275599753272) (lf 16712130745) (lf 16712130745)) (lf 15033720876)) (node (node (lf 8929061901273685835922) (lf 123159932780620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 1062950674377408520) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865) (lf 1135024766928781398)))) (node (node (node (node (lf 1335429) (lf 963853888912687128) (lf 1335429) (lf 1335429)) (node (lf 1515701) (lf 122606552645640) (lf 1515701) (lf 1515701)) (node (lf 942183) (lf 909817289648668684) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 12013723795) (lf 1116978477548240924) (lf 12013723795) (lf 12013723795)) (node (lf 16980074677) (lf 1044957719029415956) (lf 16980074677) (lf 16980074677)) (node (lf 136905372803273) (lf 8560181044298291658772) (lf 136905372803273) (lf 136905372803273)) (lf 3260743)) (node (node (lf 18143888187405) (lf 1080981565829988392) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012101) (lf 882803389875388466) (lf 15638012101) (lf 15638012101)) (node (lf 7986896979) (lf 8560118005998136262698) (lf 7986896979) (lf 7986896979)) (lf 3473791)) (node (node (lf 57728185999397) (lf 1008916279773954100) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810581) (lf 1044957723861254236) (lf 1810581) (lf 1810581)) (node (lf 2072701) (lf 8707809069770579001418) (lf 2072701) (lf 2072701)) (lf 107214598144054))) (node (node (node (lf 2483134469) (lf 7895990173451506008088) (lf 2483134469) (lf 2483134469)) (node (lf 100617327796375) (lf 122609640030216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 882803388063301644) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 10537345173) (lf 98959536521256) (lf 10537345173) (lf 10537345173)) (node (lf 1564847) (lf 945860936114782244) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 7231925407792333471780) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 1564827) (lf 98960341893164) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 1004413779926663224) (lf 59928551710789) (lf 59928551710789)) (node (lf 2072825) (lf 8560118010396182773810) (lf 2072825) (lf 2072825)) (lf 878301993364799516)) (node (node (lf 24741897609229) (lf 123157516746806) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882121) (lf 1044916484389896200) (lf 66526426882121) (lf 66526426882121)) (lf 1056879) (lf 15033720896))) (node (node (node (lf 11208417415) (lf 1080947480969347096) (lf 11208417415) (lf 11208417415)) (node (lf 35737953542185) (lf 105015306240012) (lf 35737953542185) (lf 35737953542185)) (node (lf 1941733) (lf 909835981346619404) (lf 1941733) (lf 1941733)) (lf 3309867)) (node (node (lf 12282159239) (lf 1080962874132037672) (lf 12282159239) (lf 12282159239)) (node (lf 11953832472922519257092) (lf 1004410480183771174) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 138554573168874) (lf 8707745998485074772004) (lf 138554573168874) (lf 138554573168874)) (lf 3178857)) (node (node (lf 1351717) (lf 109956263641132) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 122608700555332) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130775) (lf 990889780731117618) (lf 16712130775) (lf 16712130775)) (lf 15033720872)) (node (node (lf 63225610018867) (lf 1117002666804346952) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956382669815962) (lf 891806189405683720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615) (lf 15033720908))) (node (node (node (lf 111062084173963) (lf 7896134288639582126104) (lf 111062084173963) (lf 111062084173963)) (node (lf 136351858475188) (lf 129757338238988) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781959) (lf 7748371182666264117268) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 12349284500) (lf 109956263641128) (lf 12349284500) (lf 12349284500)) (node (lf 8486466154191170060422) (lf 882810541734133802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186217) (lf 7748434242956652068902) (lf 70926084186217) (lf 70926084186217)) (lf 3424633)) (node (node (lf 56628540137479) (lf 123159932780588) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512453668972421186) (lf 111063492919370) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956185273) (lf 7453376426261984362564) (lf 141303956185273) (lf 141303956185273)) (lf 900815593925050414)) (node (node (lf 29140480991253) (lf 1117024657037197388) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353181) (lf 1062958370958917640) (lf 16980353181) (lf 16980353181)) (lf 17248952545) (lf 131956429054064)))) (node (node (node (node (lf 1335431) (lf 1116976278524985368) (lf 1335431) (lf 1335431)) (node (lf 12148056213) (lf 122606955347976) (lf 12148056213) (lf 12148056213)) (node (lf 106994141370981130044981282) (lf 1044925280483049484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 14161436819) (lf 819740899189112860) (lf 14161436819) (lf 14161436819)) (node (lf 16912957620) (lf 860280998322323492) (lf 16912957620) (lf 16912957620)) (node (lf 1117024664621465800) (lf 7231871364596804927524) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244363)) (node (node (lf 10478164982626875817996) (lf 1135026961187029032) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 43435877294091) (lf 1004413779524010034) (lf 43435877294091) (lf 43435877294091)) (node (lf 7718199347) (lf 8560172049193664806954) (lf 7718199347) (lf 7718199347)) (lf 878300893584719896)) (node (node (lf 32438747504683) (lf 1008923976355463220) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 81365202731016) (lf 48934106587207) (lf 48934106587207)) (lf 1711438235534458972) (lf 1116999922186387510))) (node (node (node (lf 4630814725) (lf 1008905282778464280) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 122610311200776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 891813885987192844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 12147990677) (lf 109955994976296) (lf 12147990677) (lf 12147990677)) (node (lf 1441222253865320480) (lf 990896932388569124) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930637) (lf 801730899531415588) (lf 68727060930637) (lf 68727060930637)) (lf 3391835)) (node (node (lf 122058542629014) (lf 100059853537324) (lf 122058542629014) (lf 122058542629014)) (node (lf 59928551710733) (lf 122607895248952) (lf 59928551710733) (lf 59928551710733)) (node (lf 2039989) (lf 7748515314347014651954) (lf 2039989) (lf 2039989)) (lf 963877533110681628)) (node (node (lf 1433647) (lf 1080987068354396218) (lf 1433647) (lf 1433647)) (node (lf 12691900403601495359512) (lf 828752495148040200) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 115457138689183988937637950) (lf 109964249628744))) (node (node (node (lf 40134926082057) (lf 7896107267041817853976) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279119913) (lf 107764957872140) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876133) (lf 945866977925742604) (lf 1876133) (lf 1876133)) (lf 3162419)) (node (node (lf 31337759285257) (lf 900819985864507432) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 1004418176765280294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 7748542328248197529636) (lf 7584210991) (lf 7584210991)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 1080973869248479276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1843407) (lf 1062957277017636932) (lf 1843407) (lf 1843407)) (node (lf 16577781975) (lf 8560172056890246201400) (lf 16577781975) (lf 16577781975)) (lf 95668450738220)) (node (node (lf 63225610002451) (lf 1008923977697640520) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725718605853) (lf 882803388063301640) (lf 68725718605853) (lf 68725718605853)) (lf 2105473) (lf 138551552344140))) (node (node (node (lf 81000834017453136196747268) (lf 1008926173499703320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104751532957909018) (lf 1004396185324437524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1908841) (lf 6789167512429386874900) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 3959644179) (lf 123158724673576) (lf 3959644179) (lf 3959644179)) (node (lf 57729259987013) (lf 1004413778987139114) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723052) (lf 8707691956389057855526) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3187075)) (node (node (lf 819750800901554310) (lf 1117024657037197356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 1062972121162809418) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 909834882774548548) (lf 8389615675) (lf 8389615675)) (lf 123156980588590)) (node (node (lf 1387139475112755220) (lf 1008926177660452950) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 778327) (lf 127550328864776) (lf 778327) (lf 778327)) (lf 3195139) (lf 138553499082876)))) (node (node (node (node (lf 1597579) (lf 83567179038744) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 122607894986760) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 91265370996748) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 10182728842672787832836) (lf 927827290380402716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16912908444) (lf 860288694903832612) (lf 16912908444) (lf 16912908444)) (node (lf 7315742763) (lf 8707610890496253411364) (lf 7315742763) (lf 7315742763)) (lf 3490125)) (node (node (lf 14832345237) (lf 1117024657037197352) (lf 14832345237) (lf 14832345237)) (node (lf 129207314800843) (lf 1044940128856637490) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990835) (lf 8707773023381373927466) (lf 1990835) (lf 1990835)) (lf 107212584878104)) (node (node (lf 102816082649227) (lf 1117015864970772532) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215052822) (lf 107756703023112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599021) (lf 963877535123947578))) (node (node (node (lf 107763146588293) (lf 1008906382290108440) (lf 107763146588293) (lf 107763146588293)) (node (lf 31339772813353) (lf 129757338238984) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258149) (lf 1062950674377408524) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 3691192343) (lf 131948911886376) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 1062954526426628132) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630988) (lf 828752497295687716) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277149)) (node (node (lf 303139) (lf 1116992771199516716) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 1062972119954849848) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461781422260) (lf 8707746006181656166450) (lf 1135043461781422260) (lf 1135043461781422260)) (lf 1135014318951071772)) (node (node (lf 11745452199) (lf 15033008192) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1044925280483049480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567) (lf 123158725419080))) (node (node (node (lf 1138699) (lf 9298059816646293913624) (lf 1138699) (lf 1138699)) (node (lf 66524816023577) (lf 122609103093772) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 1062964968028782604) (lf 7047274535) (lf 7047274535)) (lf 3408183)) (node (node (lf 48932092846089) (lf 1080966172666970152) (lf 48932092846089) (lf 48932092846089)) (node (lf 98530627489893313900199942) (lf 1044940128051331110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 990882084149723172) (lf 16040943823) (lf 16040943823)) (lf 3441009)) (node (node (lf 125355399856260) (lf 117653516156972) (lf 125355399856260) (lf 125355399856260)) (node (lf 1974473) (lf 1004418178912763974) (lf 1974473) (lf 1974473)) (node (lf 13872528070710259417144) (lf 909828285704781880) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086752812)) (node (node (lf 6863008549520194945170) (lf 1135030264822464584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101305051) (lf 909828284765110280) (lf 15101305051) (lf 15101305051)) (lf 8658034801) (lf 1117005970372755534))) (node (node (node (lf 1204243) (lf 9150666008041444212760) (lf 1204243) (lf 1204243)) (node (lf 16845856947) (lf 882810540257738772) (lf 16845856947) (lf 16845856947)) (node (lf 62129453998121) (lf 7748434233061047418900) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 10537361547) (lf 15033008168) (lf 10537361547) (lf 10537361547)) (node (lf 57729259986953) (lf 1004423674591936554) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974511) (lf 8707773021182350671910) (lf 1974511) (lf 1974511)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 6863008549512073887796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832787653) (lf 1044957723190165586) (lf 14832787653) (lf 14832787653)) (node (lf 16980599019) (lf 1044942872669519940) (lf 16980599019) (lf 16980599019)) (lf 107214463926324)) (node (node (lf 12148170917) (lf 1135039062526099568) (lf 12148170917) (lf 12148170917)) (node (lf 1827031) (lf 828743699054886924) (lf 1827031) (lf 1827031)) (lf 3293443) (lf 702645109854011416))))) (node (node (node (node (node (lf 1106053) (lf 83567179005976) (lf 1106053) (lf 1106053)) (node (lf 12148170901) (lf 14965374984) (lf 12148170901) (lf 12148170901)) (node (lf 876645) (lf 828752495148040204) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 5570453523) (lf 981870486713860124) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 105013293285396) (lf 138001260044443) (lf 138001260044443)) (node (lf 132506789404873) (lf 7305793440084505690132) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)) (node (node (lf 14698373275) (lf 1080977167783411752) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 1004403883919212594) (lf 13490512069) (lf 13490512069)) (node (lf 1974505) (lf 7231925411090868355114) (lf 1974505) (lf 1974505)) (lf 3359103)) (node (node (lf 57728185999399) (lf 123157382430772) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728661) (lf 127558314950744) (lf 1728661) (lf 1728661)) (node (lf 16846250171) (lf 1044943972181147718) (lf 16846250171) (lf 16846250171)) (lf 1135014320561684532))) (node (node (node (lf 2483101701) (lf 1080947480969183256) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 111063492804616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 93464394285068) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 10268876947) (lf 1080987066341130268) (lf 10268876947) (lf 10268876947)) (node (lf 516143) (lf 1004411579561197604) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 8117333094534983532580) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 221199) (lf 837765192095219756) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 1004410481391730744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2040051) (lf 7305739413381651562546) (lf 2040051) (lf 2040051)) (lf 1080971123154092056)) (node (node (lf 1053937981793255562) (lf 900819985864589366) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951382) (lf 738671705165299720) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072813) (lf 13086851136))) (node (node (node (lf 4764852231) (lf 83567984508952) (lf 4764852231) (lf 4764852231)) (node (lf 31339772715033) (lf 105014500835340) (lf 31339772715033) (lf 31339772715033)) (node (lf 1908965) (lf 990899676335603724) (lf 1908965) (lf 1908965)) (lf 3424553)) (node (node (lf 12282175639) (lf 900818886352863272) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 1004400584578973734) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 7748515306650433257508) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3228003)) (node (node (lf 1368227) (lf 131948912050220) (lf 1368227) (lf 1368227)) (node (lf 13893198023) (lf 945863686705791044) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 8117477217419641045042) (lf 7986667575) (lf 7986667575)) (lf 10939367464)) (node (node (lf 1966254) (lf 1117024657037197376) (lf 1966254) (lf 1966254)) (node (lf 8191345281055680184474) (lf 1062940778772611080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383) (lf 113262784528460))) (node (node (node (lf 11476885643) (lf 1080947480969445400) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297241) (lf 122610311200780) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257831) (lf 6567779561946705330196) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 10268885140) (lf 131948912050216) (lf 10268885140) (lf 10268885140)) (node (lf 8486466157489772093634) (lf 1004400584847409194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 8560054953404329705510) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 25841275035655) (lf 123159127375916) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033618214931) (lf 1062958376529264710) (lf 50033618214931) (lf 50033618214931)) (node (lf 17249018089) (lf 1062950674377670712) (lf 17249018089) (lf 17249018089)) (lf 15033983020)) (node (node (lf 1482805) (lf 131956428636236) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 107758045659144) (lf 16980386013) (lf 16980386013)) (lf 17249050849) (lf 123159933640794)))) (node (node (node (node (lf 1597573) (lf 981868287690604568) (lf 1597573) (lf 1597573)) (node (lf 101716973625493) (lf 105014500835336) (lf 101716973625493) (lf 101716973625493)) (node (lf 843843) (lf 945846087204503564) (lf 843843) (lf 843843)) (lf 3178765)) (node (node (lf 14161207443) (lf 1134992876326158364) (lf 14161207443) (lf 14161207443)) (node (lf 16980074653) (lf 1062972117538930708) (lf 16980074653) (lf 16980074653)) (node (lf 1117024664621465828) (lf 1062930883168370708) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511)) (node (node (lf 51129237020685) (lf 1135024762163740712) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556839325892) (lf 1004410480989077554) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986896947) (lf 8707691958588081111082) (lf 7986896947) (lf 7986896947)) (lf 3506559)) (node (node (lf 57727112224777) (lf 9150485879449511854132) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613973) (lf 1062972122370768988) (lf 1613973) (lf 1613973)) (node (lf 1711438235534573676) (lf 1062960569982320714) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 981891933365026870))) (node (node (node (lf 4630618117) (lf 810731500105793560) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 12818513928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 891810587452260364) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 99516071190661) (lf 100059182366760) (lf 99516071190661) (lf 99516071190661)) (node (lf 1441187619047669792) (lf 1004418176631062564) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16846250155) (lf 7305712384087305895972) (lf 16846250155) (lf 16846250155)) (lf 3424599)) (node (node (lf 1826971) (lf 123157382332460) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 945860937456959544) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980582581) (lf 8707691962986127622194) (lf 16980582581) (lf 16980582581)) (lf 107212853215260)) (node (node (lf 59926403964965) (lf 1080987068085960758) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106505241) (lf 1062930883167813640) (lf 48934106505241) (lf 48934106505241)) (lf 1007735) (lf 15033983040))) (node (node (node (lf 13355901063) (lf 1116976278525181976) (lf 13355901063) (lf 13355901063)) (node (lf 35737953542169) (lf 122607492284428) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906676933) (lf 945864778902454284) (lf 15906676933) (lf 15906676933)) (lf 3326251)) (node (node (lf 14429905047) (lf 1116991671687872552) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 1004411579695415334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138554371817700) (lf 891802892078989348) (lf 138554371817700) (lf 138554371817700)) (lf 3211625)) (node (node (lf 29140078370853) (lf 963880277192015916) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174932169) (lf 1004423676336767044) (lf 16174932169) (lf 16174932169)) (node (lf 16712130743) (lf 7305793459875714990136) (lf 16712130743) (lf 16712130743)) (lf 15033983016)) (node (node (lf 32439150206995) (lf 1135017065582264392) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 93464394285064) (lf 1810525) (lf 1810525)) (lf 1958079) (lf 15033983052))) (node (node (node (lf 42334217805837) (lf 9150512885654113337368) (lf 42334217805837) (lf 42334217805837)) (node (lf 136351858475160) (lf 1004392886789505044) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577781927) (lf 738671708655091732) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 1269787) (lf 927851479636181032) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1004410480452206634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 7231952430489609371686) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 131956428636204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470404365078690807826) (lf 122609103208522) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315186360) (lf 891820484265033796) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 900827139535339566)) (node (node (lf 31339638464533) (lf 1135043453861691468) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520860) (lf 1044946171204288520) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1157563659344281824) (lf 131956429316208)))) (node (node (node (node (lf 1597575) (lf 1134990677302902808) (lf 1597575) (lf 1597575)) (node (lf 1482917) (lf 105015306240008) (lf 1482917) (lf 1482917)) (node (lf 1892581) (lf 1062939679260966924) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 1220629) (lf 85767007764508) (lf 1220629) (lf 1220629)) (node (lf 138550948823196) (lf 1004396186398179364) (lf 138550948823196) (lf 138550948823196)) (node (lf 1117024664621449416) (lf 7305658340891777351716) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260747)) (node (node (lf 10478164980977407000588) (lf 131956428636200) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979639883) (lf 105015306551346) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023667) (lf 8707746001783609655338) (lf 2023667) (lf 2023667)) (lf 878301993096364056)) (node (node (lf 32438747488267) (lf 1008926175378751540) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106488855) (lf 90162369495048) (lf 48934106488855) (lf 48934106488855)) (lf 16980599021) (lf 1135014320695902262))) (node (node (node (lf 11074183301) (lf 9150395792063801491480) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 127556167467016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 909828284765110284) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 12147925125) (lf 5100634152) (lf 12147925125) (lf 12147925125)) (node (lf 1597507) (lf 1004423674189283364) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 7231952429390097743908) (lf 68727060930605) (lf 68727060930605)) (lf 3473755)) (node (node (lf 2214830105) (lf 900819985864507436) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 1004423675531460664) (lf 59929625468997) (lf 59929625468997)) (node (lf 2072805) (lf 882803389405626418) (lf 2072805) (lf 2072805)) (lf 981891931620196380)) (node (node (lf 25841409253391) (lf 123158724673600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 882795691481792520) (lf 1794139) (lf 1794139)) (lf 2105595) (lf 927851487487967304))) (node (node (node (lf 9740205143286557491204) (lf 1008916277894905880) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279119897) (lf 122608700391436) (lf 66524279119897) (lf 66524279119897)) (node (lf 15369543845) (lf 111056580591628) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 48929945329673) (lf 123157516566568) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 105014501244966) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 909817290588504100) (lf 7449731119) (lf 7449731119)) (lf 3342701)) (node (node (lf 88255274414894044026257412) (lf 1117002666804314156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974479) (lf 1062972120760156228) (lf 1974479) (lf 1974479)) (node (lf 16577650871) (lf 8707746009480191049784) (lf 16577650871) (lf 16577650871)) (lf 98960543219756)) (node (node (lf 63225878437907) (lf 1008926176720928840) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718491165) (lf 990889780730806280) (lf 68725718491165) (lf 68725718491165)) (lf 8658067577) (lf 963883583041880142))) (node (node (node (lf 5301723147) (lf 1080987066072694808) (lf 5301723147) (lf 5301723147)) (node (lf 11585104751532957843482) (lf 1004400583371014164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66527500754985) (lf 6789203541226405904404) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 6107127827) (lf 1080973869248479272) (lf 6107127827) (lf 6107127827)) (node (lf 40136939708425) (lf 1004418177033715754) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723048) (lf 7305793449980110340134) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3219847)) (node (node (lf 1035927981531652258) (lf 1135043453861691436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 115461539430482) (lf 14430134419) (lf 14430134419)) (node (lf 8255332443) (lf 8117477227315245695044) (lf 8255332443) (lf 8255332443)) (lf 123158389964846)) (node (node (lf 12416622771) (lf 1080987070233444438) (lf 12416622771) (lf 12416622771)) (node (lf 778319) (lf 129749620555784) (lf 778319) (lf 778319)) (lf 3219847) (lf 1117024662070427760)))) (node (node (node (node (lf 1597587) (lf 900803493190008856) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 107764957872136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 828755793682972684) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 10182836929063844724740) (lf 981870486714155036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 1004403882979688484) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 6789167521225479897124) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 120956816408724) (lf 1135039055815114792) (lf 120956816408724) (lf 120956816408724)) (node (lf 120410416439435) (lf 1044957721042681906) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 8707809052178392956970) (lf 16577880243) (lf 16577880243)) (lf 927848735823216664)) (node (node (lf 129205167055019) (lf 1135030263480287284) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 108856348868616) (lf 118211661586583) (lf 118211661586583)) (lf 2105597) (lf 123158390063162))) (node (node (node (lf 1105927) (lf 9150404799263056248856) (lf 1105927) (lf 1105927)) (node (lf 66524279136309) (lf 105013292728332) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693637) (lf 891820483057057804) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 5838675991) (lf 136347495268392) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 1062972118612672548) (lf 680003) (lf 680003)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163)) (node (node (lf 319523) (lf 123157785034796) (lf 319523) (lf 319523)) (node (lf 12249124504285601153036) (lf 891820491177246788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 7453376416366379712562) (lf 2023543) (lf 2023543)) (lf 10939105320)) (node (node (lf 16040452267) (lf 136347495530560) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 1062939679260966920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535) (lf 123158725681224))) (node (node (node (lf 2885787659) (lf 927825091357147160) (lf 2885787659) (lf 2885787659)) (node (lf 66524279021593) (lf 115461539381260) (lf 66524279021593) (lf 66524279021593)) (node (lf 6912794663) (lf 127550328864780) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 84628054252200188107210772) (lf 109955995140136) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217785703672605851654) (lf 1044957720237375526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 1044925280483475492) (lf 16040943791) (lf 16040943791)) (lf 3457393)) (node (node (lf 1026919682161262724) (lf 15033008172) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1974497) (lf 122608834773062) (lf 1974497) (lf 1974497)) (node (lf 13872528070710259286072) (lf 8560199078488010473528) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 109962102112300)) (node (node (lf 8929061901273753084066) (lf 9298239987019668127816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709890977949) (lf 101160975794184) (lf 123709890977949) (lf 123709890977949)) (lf 8658034753) (lf 981902379597906006))) (node (node (node (lf 1543675923) (lf 85766202261532) (lf 1543675923) (lf 1543675923)) (node (lf 12550758555) (lf 1004410478975811604) (lf 12550758555) (lf 12550758555)) (node (lf 66527500509225) (lf 8117369114535909539860) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 12550643867) (lf 131948912148520) (lf 12550643867) (lf 12550643867)) (node (lf 57730333745221) (lf 1044940128319766570) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177961) (lf 1044926379995103270) (lf 16175177961) (lf 16175177961)) (lf 3441021)) (node (node (lf 31338833174565) (lf 819754092523339828) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810643) (lf 1062972121699680338) (lf 1810643) (lf 1810643)) (node (lf 16980599003) (lf 1062957271447437380) (lf 16980599003) (lf 16980599003)) (lf 963877534721294388)) (node (node (lf 12148170901) (lf 9298276037806919712880) (lf 12148170901) (lf 12148170901)) (node (lf 1827023) (lf 891794094777597964) (lf 1827023) (lf 1827023)) (lf 3318163) (lf 1008892088638734360))))))
set_option maxRecDepth 524288 in
private def p20865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c34a46118dce1842318c6f50c610a8e37a82a28d4f1bd435345b58e1a16d2364c7110b691b1e38585b48d8b1c3c2da46c38e0e16d220ac6c7082918ce36284148c631b0c20a46198d961052300c6c9082904a631881288bfb18cc09440898c320222002c601000917e62fe80048beb17e400245f18bea0012151c5f1000909d6151827484ef0a8c13b43bd87e60ef21cdc3f507350e761fa839c868b0fdc1a2431b857a0c6a1b9c2bf06e536de1fd8db69c1b127c7064df58a4637d26e8c4411ba1379e1518de69b6b05146da4dd9857637626efc2c11bbd36861f28da083870ab40e1415b828a056a1a6c3ff0699068e0a481a2834f05240d341a58292069216ac2c105a90ca6162832886470b141914321858a0c820fcc14b03f108c61558230846b0aac11a4237855608da144c2a9051105ee0a3817a82ef051c0bb417d828e05f20d4c149035107760a581dc83c3052c0f0437b858e0dea0bac14702e90bb616182ec87570ff41d543a987fa0ea21d3c3fd074d08ce155823283cb052c0f241df8296077a0f1c14b03c506ae0a481aa85df0b0c17742eb85860baa173c2c305cd0ba616182e8864b0b141924327858a0c9a1d1c3fd07450e961fe83a488070fe420143cd87f60f321e4c3fb07910f1e1fd83c687970fec1e54e2b858638ba711c2671c5510ce2198e229c731154677415f828a057a6dec3fd1b7937760a58ddc9b8f0aac6e34db3828e36ca71bc4470a79188e37786229c6b367c0bd8467061d38ce05680e68c5f18bc0944e31810a2362358c447091e108c29e46478dde191a32fc6c10d611316377865e8987130c26284349c5f014423882ee85a30ae41684e2d801e10740ae4e2b8556153c06382329c530f9c2014e1f9c52387c404824311a9387e12c8e1e9c5321144d3824711bd234e20b815c907304e407881128c5b19ec31644db88ce124a26cc4db09b210d2117c2ab018e08ba376c6ef0dd9201641c88d3100e091440248d384ba092c469483984be092412d88389c4f119c2474e2588ae380a46cc2b90066027c70282d0907f236441f4e23884a005c0bd4e2187f2179c20149a9893a017c20a81990d96193e336864e91b326a412c824311b126a64748247135120fe41f88150482213a235c46f08d6174a70fc83b04822112305c6bf0c1538760a3846702ed38662eb859082c3051422a820502c131d663a8d6e9b0f10ec2424d7d89c6137c21a43b5872a0ed26b7c14100be066a631cc631afa0bf46b745f3836217ca631c30305ee361a62cc3b313a9276e1d883af13b52ff662c80dd01ae2ff262ccc3901aa30024ccc9a1133238044d14c4798b23864623832d18c5386662c8e190656312a70dc30308760b4270cc33118b3316c62c8337188131d66d6860e97932f2463a80d71a15385e01b80b89c2b17042db856e9c2717642c84d8186660cbc6c04e11805e0b4a707c12b01cd38360a0806503350b4e21f82d28be70cec21f849d0572050402f802f0be51a1635f86849c1704ac075415f88ae00ec0af4e0988aa14f26ddcdbb013d187e35f861e9c0f11342d3853c9c0b1a1c310c66d0c41380e01d815c8b171084211858a9b3f11c46cf4e018bb215cc25a83d10b2637fe27a8dfd8df61bf436d4dfb8bb60aca677c145043633ba273c4e70bc6174a6fcc2c307fe0ff417746558dea19526fbcdf7096e12e44f54df792be12d44b9420f828a083c677c03702bd3256677818b030a3252677ccef030232da6fac09506f5087e152821e9be700a416780571be3181433f462780520b3a2bec6fd0c4d15ee06480ea89cf15f42bd8434895312a42734179828e05e26cfc1471b3d37be223852d091d37b6223856b091d37ae07983be9bd3111425284ca9bcf15e407c82749bcb0aa42c384d90ba5378e1fc83e9080537861fd82a90b12174a6efc03905a93776291809503c1376e21e81549bb3117c02582e09b8b016437bc6370c0b1bdc30245ff8bfe37126ebc5810ba537560c78d969ba716ac26642cb85720b2a6e8c13d005a06cc0ab4dcf85720b4a6e6c2cf0982372634086d58dce1b522ffc5ff08aa32f42298d53006a10dc6e48d971b97063c5ef4dc988aa32f42268dc39b7e359a324c33b187117fe31e85ff0d0a115465e84531aa600d415c84471aca10dc6e182d08be7066c32485f30cfa0b4a6e3c557019e08ca6e2c4471ac9370e1818bde9b83365c23e84be9b7f06cc61c4153805e05040d6844302a536f62ab80cf074d36ee31d861d8db218726dcc5630ace174a6dbc57f079136d6225815a9b5f0b146d74db388ce089c026817a9b63126c19884c09b5f12c403583249b37052c1038d9a8c8b1914347c6bf0d1d1a4e37a86928d1317cc3444dad8dea1922355c0c9026917ee2fd86aa8d9f116c16f45f78bee1b3a345c5f70d1536ae225815c8c871bdc3214da98a0e12420acc14502b1369e160830705a91a662ff86989b4b17742af415d828a0572320c6f50c8113460a28160899b134420c84cc9b47031406180209b4315fc08083c89b3f01440bd42b585420ad20fcc1f9011607826cecd9d04a208ec12688d89b3b36744d4823d11d1367611f825511a5366e045851d03c1358606380ea9aa3366c6b0833b1aa1366e19a832f1aad366617a830305fe2faa6cbc13d02a536562df85bd009a04d2166c2b90599) (ReplayFast.packedGroup 6 0xe145238b2e832f050415482ad004a020c06b80051086065c4164e818bf61a3273fc1311cfb0e3c0734e7b96520e545974e79855639de137853504d539be15582ad000e05d2570c5f90c792b7615582ad08e201440be4ac985560ab470e4a71884200440be4195832a29c2562c0dd00b52a462838360941f0d1c6d74195958a39bc5488031032a079c5078add0c7a187c04f80d515912b765078e6f152200c473b8e6f15221104570843d15ba169c28084cc9cef39bc548819503ce05540c58ac9841a2b22569c2a905312b16042808315a62b1473ac2a90556025604a852303c929c65388219032939ce28081c68c7318e40394e7188aa0572737c217032939b64a482431279267615482ad133939ae02f80749cd300dc0ac46398c2218e2731c30105a1398615482949cbf0bf422d8043054d2b5e17a845b1b0d2b0628a8a47810e0dc24bcc0d9013d06560ca8e61158906567148a911cc60aac156819503d22b5c564826d141e397c46a835d038d065615582ad1cc625e4154897d1c522a444958195158206942538ae10366291a733c10b052d39962d382949cc70aac731826b02620aa407380ad0525398e5648e63152239940c58a0e9ccb399c73285bf11960e342014e679cca2b24733813101d1399e7338241048e20ba733c80304862312731ce65026238e45388a0f1cc6399c5644e6382620aac7314e6781ca03544018241105d2b5e7308ac5055607a4564826d0ad62b5c507830515b939967308ac505520aac7328a9103d207b45648a7104d609b4056852d052d39967308ac502620aac71c8a7103d62b24731c0e704d5398615482ab1cb9397e0c7856b15b9397628e81de87370ec41cd4521806a0b2c4c18d968a3f148428f45938aea164a72dc07b1bb5322619d8c889cb303240734e5785fe361a72ac1070b120f22729c3e904eb17ac20140f181e215d413a4e518a8e0304110439b817e150c1cd4e4f88860b42726c5610b6613ba6fbc5450496157262ccbe501ae32124fec9fd1bee25ba4fecdf713fa12ec4f349f993f221e442b83ad10e527e64ed8c5913f1392e4b88953076620926c8c4791241165625b85948757033c1d54d778a86157a49cc0bd017e24e2049cc470d9e35dc19d8d90811f024c04781349b1f363c630832f1afd25de25c84b512ed39261ba83a29c8f04ec2ed824f0565391615480ff0269263e060898e8407080c6134497894e069a24ac495082e125a053c0a701620082721c375074d05c602081709c8312bc0d44e3f813204dc08941dd81160772364c0cf0751198e33186c8878f0b1c16283c6931f151c10f46a5931e1a7a2fec5fd0d4938f630f864c9c77185c3434e358bee19fa717c0c701d138a622a815a822b0ad408a862b0ced03f64c182d081f703ec07e80209c3704d411681c29c2301d426086170dad37ce2a885d29bb7135c1a1451f8a3e174a613c03709a126a62fb86369347179c36f49a18b92070a4cec4a703491aae1fe86aa9333176c15a859313271b2c33840a38152028c010498f8d5e0e724c4c0ad01d9260e31f8686930315e418983be8c4b0acc31280e0926301ec1a248cf8b120f32449c80509e91bee25a85d907ae03cc2b983130b261bec1df427781f215e413b4837984e06cc690433f933a0d7c19f470f88a2056a1e5c10107950cfe4ce88cf13420cfc2ea89930bce26244d184b506b6263c23e84f30dca19e46f582b1027608e412088371ac2260237dc66d0e051a7637d86708b5b02b408f44f9820e16241e5433f9be60cfc27c8ddb112513e646789a1131e11f44c989891bf619d436c89a909e713e42d684f2867f26744c98df3131e233c4d0847d134612d42ec84f90dc61a7436d86cb067e224c38785930b6226641ef8402867f26844d184b50bb20f5c2c985710b6215d44cc8983020e24c4037833f06220f2c1ee899c9bf704e46f54df386b626726f5c5e10569376e1f5899c9b430ff41ba8da087d70fac2014dcd8546186c04f4d818db213da4d4c4b9126120fe26982d90689201633c86e48e230a8c33e470f879e100a312c6250ced1c3623e84d309ed1c2e2fd86828e1315cc1de4707888a123a094c1290d891bf62b983f28df71b2c2ca46f5828226a2377c2b91b991b9e0a38e348dc30ae46f946df87f238a2367c3351b011b0619d8e108d7f00a470d46b9900a20fa150c2a11bf50b4e15c82d28c4f0ae431343f387e637aa33dc2bb0d9d0b8609e8dda83b3050c0ec4151827a05420cdc141033506660a08198854f0aec1704221854a08820b8c13f02e105be09f816e83770a9c0dd4319857a0c620aac13d02a9055e09e815685670a8415942b185420ac2157c2a1055d0b3e15c82ce86e30afc1b842dd85760b7216fc2bb05bd0b8e15d82e286db0afc1b6436f857e0dba1ddc3f307750efe1f983be86870fdc1a145fd8cf617f233cc67b0cf1198e33d866282531b04094462b8d8218aa34ec6c10d391a8e36086a28cdb1b0435c46258d821892002c66d000918fe336863e8c2f19b430b460d8cda18322fcc6bf0bf1185635f86148db31b8436f46a18dc21a82328c6e10ca1022637780888cb31bbc32c46af8dde1aba365c6fd0df51ad637e86b48cd31bf433446578dfa195a361c7090d85199e38486668cb71c2432d46bd8db21af2359c6d90d65199636c86648d2b)) (q (ReplayFast.packedGroup 6 0xb2e3878e7f14d6399421d8ad70da21a141658e751cba0e345334e7f94d638e4522818f140d1c3e5208a6b0b7a172c38785590ade14d40198e6508760b4433f85f715ae1a1c3108e890b4e3a14522818314920a7408580a1013a07b40688a4f044609aa387ca410066399421d82d10cfe17dc3878ad71cfe294c106833f1c0e3a1428e8a451d1b07b4527470f948200cc732843b14ca0b4434386210ab6294c1068a6514823a247468e070a3a293c0f6870e9d1b0fe41fe809f1d170ec44ca4e8987fa0fec03e808501062984527852306f51c3e3878a449d0f0b1c6fa4e8588a23a0e104815a9cff06445034e7b94b638ac5244e7988a2309a677c45119dd39d61fd83ff1cdf12941904ad788760ff41ff8ad714b638ac524845d090a39961818a069cbb0cac6ebc33914b90fae2f383ea81c3150c05f85df04ba0acc33986230d5e1bb4070839d05fa158252fc49b087e297a6e4c5e90add37062f28dd69b7706f40bc4a5980c20ccc52c4bd3835a2f4a5c8c46505d5133e25384ce96cf129c2654497837a125a5b1c50309952d66252832496a312c41934b4b80c20cd40394b4384f2078a588c06109362c4259fc45b05fa010c16f4b2f893a06c46b74b29844605ea590c45b05fa121258ece8106dd2c4619a8318960b188404f4aed9b7637421d5c55707552a6620c8417068e0bac008832494a300d40ab4a4d805a009c5ce4a3782fa0aac0c1818104da15ac51b46438c8618da521c219055204745764a3f94aa290c0fd8b05088600d40be8a4d147e294404181ed02fe055454c863c960b083415482ab052a14b41364aff855208347324af1841a2c9208ac13902290dce043837295db16a414b43738a2a0dca574c32d09361302572c0d700b52b762268ac9894a133a55ec6790de52ad633c82b2955b177c1594aa982160a4a0fdc1fb154a290a54cc61f15312a9615482ab0a3a08140ef41fb839207ec221820103ad297e6e78dc9097d07fe168870b06e107ee0ff8a3f03f629540be803502fe07bc0aa863d0c3e39d452f80851533027c06c8a6283f7294415482ab0a3a07ec0ef41ff85520aac0ff81dc952b10a42674a7183fe29f2534c1b31b2d29661dc831a948f01d41ea8db0947729540d68aec9467116c2414a2b810a027a0cac15513060b3a0bec195159205f2513cdf105a1288e02f806115da2ba45a1467b80522ca4168417d832a19ec0be4a1f8d12285e33e82d09427064401486870cfe18342fb805b0496361a501c60d00b52696125825d126919ee15582ad02ea001c15582ad11a605da32fc00702b9186615482ab055a065e0d28a71034505f60cb817d0b9f173c21e843b1541173e5a88443157105f60cb819502fa0ab428181c68b8f13a42654513882e108426544b38086016a20ac4290a7907962d38e60839b00d40d5c0fd02a905f615482ab055a05f40e681ab082a004c0f2842302ed105615582ad02e906ae56e82ab055a2c2c5888a99164205d420a8421006a0aa415680110356285c572818f160a06bc6cb441585560ab40bb41d785520aac72e8b0a839b0aa41558b1d0a3a08040ef417d95ba0aa415582ad028605f45a88b6315722e4415c8a3705ee29a419d86270cfa1a1c31f8dd1039a05d40bb8011084211640d58631093a2bfa0eac05f00e505f60ea81d7143e28ec0be8a2715d2105424e8a12882b05f451384b30a2a00d456e82ab055a05d40bb8415002210845118a2b0d120c9c17a867d07820b3c19b8a32896705f415c84b3028618cc345841595ba0aac156817502ee00fc00884211446289c19282f5068219ea0bec035057212cc0a18311065a126c0be865f039a180430c84150d0a18fc36a8dc1059d12ce56e845b144505f62e382a90b9e0aac1568513084212cc0be80110345197e196803515ba055c31e8685059e0bd451141cd85520aac0e881cd1349144e15482ad035e069450941d7941607560a18add05520aac1568513031e05d40bb8aa1154a2af401f80110842116415c8029060606ac54a849d03aa2aa419283410cf61a24345867d0c66189c28a8ab51559075624e82b902860aa4155832d00ca0b3c33e86310546075c0ea89a48a272b742898b3f154a2d9c01a83030cbe2d6419682cf0d0e18fc6cb81b314b1197e181803515ba2ba457881af01fa365a289c29f165e2a845018abd0cbe144c554465f8052116c17e80430576050c196849b059e19f4343867f0d1218c43068a468a2700a4501845b05fa010c15d8143053e2ba454a849d16961b443008483090a1454289850f0bba13ac55686c50cbe2ad4167867d0d0e1a2430682a70736016a55ac33706fe2ad25a5c02905fa1a141684b0580522c12597c45b05fa010c0138b2f16aa39bc31a863d0c6e1a2430585f7054e016c24283b1169539be6cb81b314a92cbe01382fd00860aec35f8b298d0e183402c4b0585fa010c6e24ae985520ab453cc4b100d606aa523c5f70cf60a9c28a85130a1e016c241848509a60e6c2ee865f0d89065e0ca8197055a0aac20b8176905b20b44f14843800e0b52416c9e9076221921d4c4210649065e0ca8add02620aa42df82ab0b9a0ab473782d505e20c341d48e7f02ea05dc73c803f0022004c210842308b215bc0d581e50d722ba45828b2914362ccc1c18b2f1cf6145415d82a70d221a342fd819714f2) (q (ReplayFast.packedGroup 6 0xe1c04e836d00be05042de85cb08162dac5b78b45087600bc19c8dcf0cfa1a1c353863f132e104c51c8b150a3a081c6778e07155615bc0a9823903060b4a51cc38716d60afc5b783fd07fe021c1b88005072a2d6c7158ad1008228a24cbc6a71b5a0afc02f8141132e022c58a80870a2a0dc40028631072a00fc22c8df916b5265e1398d6f19de06b4555440b893e102c5a483b914b21a6c34b864f0bf60dcc587808b04e635bc67781ad1545102e24f833300be10ec0178dcf0cfa1a1c6d686930c2e29642058e39155e06b403a85a70432399a045c51d0116081c0f1440b84e635bc67781ad155d0db61fe83ff15de2bd457b8afb15fa10ec017832f07720bfc754867d0d0e19fc34086930d4e185c2fb86d514b20dcc43a840b08262b9c581836d0a3a081c1ca8af319de381c7158a970ab22b0c0c18d86813b0e1c1c783f907f60274354899716922d145a783b90d9e27924cbc99713e327c471c8ab693e32dc415c86c10d0e185c01781b31695265e15c86c10d021b5434386170cfa1a4c19d802f00ca10e41fe83ff10ea2dac5b782ff132e38e4555852103062b44715895d072a2d6a4cbc1b31c722aaa43ac0610936296418d870b036638e4557470b80c2291a354c3f907f62dd45c78b7f16ae0cbc1dc89e487b30bfc5c142d395a22cb458a821b8446366a032ca6b00ca1aa45468e39157606b40d98b0117260276253844d16c501961698a3916a629ac017806504362aec22183d9151a0e1c1c68b7d171a2e1c56f887b13e2148433e86870d4e18fc1b98a51163e094c6cd8b3b044602721ecc3d914722d4c10d8abb088629ac01780650132218431e8b870d0a27c416843d987b22a34354c6a900c9086e032821b07b22a34354c6a9170d0f661698a3916a629ac017838d171a2e1c56f89f1059a1a0c35e83d884370b4c51c8b5314d600bc03280d1021621d45468387071a086c70b8b7d171a2e1c0458adf13e22c7c166870b06e521d6169806507f20fec04c8217132d21862218a5085a70b4c5c68b8700ca0e3443042d394722d4c535802f10ea0b4c19782cd0d0e18841fe83fb07722df41638df5070e146c58f8a8d06f6020c087800b0142079c5a142d394d62dcc7508b0114722d4c0178e7517260cec16986870c2e017c01781b100e52d9610c80b890eb28e443a8b52968707b40ac8aba95bf28e45a9832b1d2128e65c38065071e218654686a981ae28e234ac04b08be0b7a04ecadf16ca28e2032c09d16fa309c5c68e9b16e60ee473e8b5310c200041b98b1f1b4e2a341038b4300ca2aea000c32d09361aa42fd86950d060c6c00082d29687369c71c8a8c80cb369c5468e7d16a6309c5c6809d16fa3a6c5b983b910c20cb424d803505a619f434986a706360dcc0328b1f160214740458b42813b309c5c688611d362dcc73e8b53065a0ff41fd82c71bea2c7c1c38a8d0066020c16986870c4202740878a6a9d2b0e340734b6583023a52430c86114d521d64f88b8690c32e4c73e8b53005e3a6c5b98c27171a0ccc1fe83fb10c22df41638df5070e2c7c5468b870106043c755809c90c321d46138e7d16a600bc74d8b73171a0ccc430813307fa172c1ff83b91d5a02cc5c3839516ca38ac4f882cd0cfa1a9c1b98b1f1b36147411a82671c0d3ab61b183909cfb21d40998e7c984f0e346134eab8c3a27c434182cc9d530cbc6e74ea780761342752cdcf13062942751c3fd07f60ffc1918321003210a41bd4e9b94d6369c5468e391576369c5468e7517263a6c19e833b171a0e2c5a94e9b90ea369c54680ad1cea2e4c0d984411d422c0424e8e9b0c1e185c30a8dad0dae18f459784c11ba209cc7494ea187f60ffc03584b106513a6e0168e75172606cc0ea4e9383ce163414b4da7812e309e43a813301cd27c61808a3890eb0fe4432887513e239d45b9838916a60cbc53549f190ea2e4c4f8838916a5115e01d84571b4d27c64f8832d16e521d674d8b8d07f20fec7498875184e2e4c0978a6b023e06cc74a4c27971a0fe41fd8e9310ea309c106844d1cf22aec53581ad099e2c0274fc9930b1d39e60978e79023d3a7610682949d370fe44124e939d262a345c6812f0b4e2e4c535811f021e0cf43fe4e9987fa0fec7434e9787fa0fec1ff82e705d2108400883289d273a4c74ace3915753a4e53583f90b4e2e4c0d9882490f70ce46e748758ffe21d41ea887a984f309c7498b3b0266172c100823307f2212c41e82450a6a21e2749c3f91069309e59d83f903ce309c55d81ef03d22a3458f851d011629ac0f18279160206b44124c27971a309c74981e71cd1309e0f3886107f21ffc74a8abb08aa29ac0878c2715193a5659d813307fa172c1ff81ef03d22a3458f8d9b170e0e1c11a8e2b16fa0e545b24e93825e047a748c9f116e53a3e702809c93e339d4535833b1725218643083fd07f60fe44fa486190c204cc1fc83fd07fe27c44f1831316e639d45358b93067a0cec5c68b530716039a73fcd810565399602086e090db1784158486187fa208c1ff83fd10da0fec43888611cca0c4c5358b9316e606c46d78b009b03360433a4e6587fe0ff443683fb10e239d4430831316e539761508ad79326164254ac3ad12151c3e18182fd169a2d7c17482e70da3001c20b82d4859729ac532870f059615642ad8a53042611342d38a951c0d) (ReplayFast.packedGroup 6 0x2acc017833d093a06c402f843905fe1bbc16785f30cfa1a1c13986a70c2e022c03a8a9b07aa0dcc1c38aae86333a8454b849d0362017c21c838b154600bc19d8ab305fe0c46377858d0d31085622e845b0825080e0328a8f040610ec1c78b568407019404e8a8f008e2afc1c38b7f1d422c0c188836507f60ffc1908499083208545ab802f142e0afc0a086310a2a080c5914215842a057a023c09d00ca1b144218047151e0d9418c8ea316fd0d961fe83ff08ba116c2a0431986ca3a84385843d027a0fec1ff831909320c821b2cea10e1600b431a860114790c6615f8dad0c6235bc28a827301162c8a188c2f11d2e2da417c8b8a808f210c04e8ea10d8a1c2c03284bf10ea011c1788e9706322a02023c3ff07fa0c445008697150a0d945398e2b1502017c01683f1008e063c5044047857e127421e813d1b2e18d431b8dad0d1218c42fb81990a22143424184eb09da16d432886a10376396c02382de86cb0afc24e805f005a10f409e83fd07e20fec1ff81831b2e18d431b8dad0c6217dc0cc85110a1a120c0db81b909da16d43508ddb12ca0d944b148759d46027225fc843093a027475086c50e1600b4032843d07f60ffc7518323064200442108df910f6265c5348601030621d41c78a21097e11f416786870c2e07524cbc63d0c2a075243dc33b071e00b421e813d168217ec5a482bb10f618d43008a2090f712746d68631165e1454139808b161d21d602f86d31b5a06640da81791421210e04e8ea10d8a29d47508b0300ca1c2c43a8997005a10f44f88afd108618f4342887b071e2bba4f8c065087a3a841fc83fb07fe0c841f78499071616345778afb05fe1bba4cbc33d06762bf41c58aee90eb042c0168ea107f60ffc08e8afd067a210c31e861500ea01741914843805a180450a470b836606b458146c59cea0272354ce3505a11a661fc83fb07de042c6e78e3b00e9193e1ca8b2a82df1174020818902dd180621e8dd48b4b0ff41ff8043008215065b48e2b15c50c5e1818a12813b02741c68316897b082c14e448188ba116c22bca931c562a9a18bc09d15060c5c544838914fe0cbc1fc83fd06fe2a14227c39513c50c6617c8a88862f2a0c04e806515021a6418b8a7f06322a3c227830707fa0ffc42182e886330ffc1fe8e2b14e62824020818900460df4542813f00c20af434b843909360c6431a8a6908ae29ba18cc2a306d618c218bc06515060cbc017843b013a1a646e783170b1a0c642d28a8e86331a0436a867d0d261a1454086c1065e10ec1ff83fd1c5629cc09f82bd0d2e126c58884bd0c0215dc354431795060cbc01780650876373c33f85f70cfa1a4c3428a810d82027434c83ff07fa38ac539813f00c20af434b8a0107e20c5c30083190aee1204547864f090a120c2ee84d30a81120604e8a830d320ffc1fe8a811c5629cc09f80650d2e0cbc017843b1b9e1a1415e86010aee1204360c303141112061ff83fd150238ac539813f0d2e0cbc017843b1b9e1a1415e86010a1619f43498061063219fc2fb86a914be120424181b30ab2061c5378a7b041a3822354c3ff07fa2a047158a730d2e28041f884eb09da15040c48a088a8319fc2fb867d0c8212142a086c50d460d1403c807b02dd193e0c381830c9d0c5e1978699062e1a6e1fc83ff13c11a661fc83fb071229fc19789e48d2f0ff41ff845d08b629cc7158a808c9f29ec7428a6e8bfb17f41a142db86ce0b6c15145fb87fa0ffc22e845b094f2b347158b40893f010c17a843b0cf5104e1fe83ff15b238ac5af440b87fa0ffc22e845b06db2b6c7158b6085c3010451a42d38b4e133a103c4a70991054e1d88484813b0194097809d15162a0c08f8153151e0b84169836d070629fc21d802f10f6081c33e436d95162a141dc83f907f625b2169c33303ce102c353821714de10f4016836d0c7a1a146e78a7f0706080454282d314ed102e0f3863506da085c537436d887a00b40ab42e1813a2a2c541812f023e054c547806506da18d420581e7042e08345378a7b005a0634170440b951604bc08f8153151e169c14e436d889a04bc08f8a831516169c103821714de06b42678a7485a70ee41b942078b4e1a9c34983330536081c54283b914b20dcc24f8a7704f229d2103c5a7089a17141fe812f07f60b1c6fa83830a360a2453f8a891c0e0524253843b005e373c17f8559086a132433f845909d217dc240415380c20ccc03283fd07f610e424d8153150a0e0c28d8a7f06f600bc6e7800b0cfa1a1c34086930c2e1b5418d870b036639c4537415389360af403283b914b21a6c34b86930c9e17ec33e86d306e61b0453b8a7f08a6081c53a81530366380c5374153887236c42c6827902a5081e032843903622cbc6d882730b1a054e1008296813b01941c78387013a0db40a986a903621274103808b04e635bc2f9864d16922d145a7869914b1081e24e843900be05041c3838f040e0cf41698b6b168a2c5428a802f1b9e19f434386a714710b4e1698b490772296434b85fb06e62c3a169c33d005e373c33e86870d021a4c30b86d510e9081e4f88b4e82a701941c78387013a0db402f814102a62e0c5bd8b71169e0afc24f843b005e0cbc6e7867d0d0e36b4353820701162c6c043851506e200143188395007e11646fc8b60840f09cc6b78cef035a2ada0a9c065071e)))) (q (q (ReplayFast.packedGroup 6 0x10fc574487381f22602377c4430ddd1b160d886c48c03009c3004871806a293235fc2b90d7d210e04b83188ddf00d416746c9852a0a7407f82888447110c11146c580be12740cc46c187820c9a354c5570d911a6623084630ba51a5e2338dba843f151410f465182020f2231bc04f05d1187e095811e8bf7128422284348a8311a4175452386060bdc67d451f82fa060c0bf8b388a3704bc096851f03c514562ac882c893f04ec43c444f839607ca21bc4b70bb213d216dc069078a0c9a111c0351d49027620282bb025e0fec1ff8475013a0e0c1118a6516f200ec01580970712047c5c1810f081610dc5b78ea1064639d457d805d171605040d8833d00ea227c44e82db0c1d10de1dc8333113d088e04e8383044610dc1c48b7a886f10141ca84750006101404e82f904460e241c7808b14ce00ac51a804301ae0a9e15384eb00ad088e202809d07f20ff409783fb079e088c1ca838f023e102c4f183d313e9102e1fc83fd1149088e1e7809d070604bc23a8a610076025c08f8097021e04cc1fc80e7081628b20ffc0d710e5027623a809d007629941118475013a022c1c383190076148c21d8405089e293c5308a450a2a021c1ca803503fd0c463538370844711d404e808b080a113c18c803b0a460c446cd822314ca10ec0018a4514a600d40c6855b0d52395a050c3fd07f6146c1bd409d8a461014227843b00660b44343863f0c42025c16b8475061e150424f83cf07220ff41fd82c71bea146c1bd800b014228c458c80d5166a027455981ed06c902861fd851b07fa0dec03e800b058e37d41fc80d901ae287450c809d141a07b40508437041a262a24fc541093e0dfc5c180d71469127e2a0840505ae11d41878523089e0fe41fe849f01ae115c516449f880a28c406a8b35093e063c23b8ab28a83025c09980e7080a0b5c23a830f089e0fe442b4523880a113c16b813307f211d45a68523012e288418780e701ae215a291c4750076295a253c51d0a79126622a821702b512062268b6688ef1154741445983de0552209c20d04e10c4656c8475062200ec52443118622101417c83f907fa104c56d837f15aa115e1ca89d48827101417c8311082510de4ed80990a6a2632209c3cf012e0fe40978a49023e043c44d4311880a0b5c23a830f06220e2456d431186222b441c78a11080a04cc1fe83fb08ea022c07380d707062b541ca83b910e10c4620282f908ea104c73a8ae308720e247508ac31cea2b8c24e8a490362017c01d802b159a0cec188441388ea292401d809715b604cc1fc812f1492047c0878a1101ce102e06b87fe880b101421d840f086e102c7018410880b102c2088e25081e18dc18184750816104418c84050826035c46c81e7081638a4208c3fd07fe115a205c40b0bf5103e1fe83ff094d102e2078412880b0214041840b0d32148c202440f8c6e035c0c780970266039c1fc881088170ff41fd807d010a0dec34c42158b4e13220afc08512f1000e22e845b0c6e000c0f3845b08ba11642e28133025e11d410a8305081e063c0c88477090217cc18c815f012e035c07384111bf2102c567830f02f2216c0de852d05120a52208c00702b1103e00181e708b6117422c840f080a10445678df9000e187c0f681590901104622e845b081e101410a83050006079c23a8411090207b424c441187fe0ff471581330632025c06b815f01ce0c3c404440f842a116c22e81330b7a0fe42e58475081e17cc075856f01ba156c43c440f8a3a117422d8e990d32187c042821501ae009400181e7081e104422c83fd07fe1a5c7158df90ca200fc00986030a820a8c0f1805f04f22b0a34bcacf044607840098b288c3f116c22e85fb88ea126601d8540881737e45948ace880b0ff41ff86c48007116c22e800308250d960c781548007116c22e840508b20ff41fd80030d320e1c1c1851b0d2e17ec1bd82ff00fa004c46c8df901ae2892001c45b08ba11d41b280030932035c31b41ab8a5a0a72001c1ab06ca114c0018ea70901000e22e845b0c6e0c142028475004e063c0aa863d0c3e182c02d8003093200c404f41ab841a06aa1b2c1ab080a10342fd82ff06ca0e3434b808500662364168867d0d0e1a9c310837101420ec4085820d07f20fec19f852d07dd0d962fd836303560fe423a840b0722025c109804706ca0cdc4c841ab88ba116c2f984750d820c64240818d0116104c20281ab071e17ea0d5c03505fe06aa362cb131c562b1a360c133012e03a422d845d082617cc06c85cb08ea16f42b7855b07f221e234cc3fd07fe2b547158b5c8ca30ff41ff82e71bf20bc401f805a8c6f0ff41ff8a251c5628422f9c3fd07fe2cac7158aca8a830ff41ff8e7a8a2310a45b1450d8c82180a276c183031e2842240c3fd07fe1202275c60d0d2112fe745883485970b2c52b4499871e022a023c08b0076011a227c2f905ea2d321f8ca4b1d42297218cce390115080e5ba83b916fd02761048158811700ec520404785960e3c52b403b813a39d40458a89013a022c032820300763a8453a849d0362017c21c838914fe00bc19d86c1062100ee023808b14de11541fe83fb00762a1428d837b0016057201dc20301162a2c19e804714de11541b1839100760fe41fe82d5060e113c540408b8406011c04e8ea100ca38e454b8319156e022c1c78aa28117) (q (ReplayFast.packedGroup 6 0xe762468dc8817f02fc1d8839c98c716cc27b45ab8b56047a610c2ab04de1ae428f8a9c970b05f4558818317092c061738b0117df11b42e94bd39c1e047a5a1c147038526864d082368ca717745a141bb89ae396c32981ba8dd71bac2c74873884e21ca570c6dd09ed2b5e2ed8ad71c8d194e35186529127027403243bf8bc2224c158434395c20542093c31309a6176425a83d10ae613bc371866d0d460efc0938342976702140418d3495eb0d246d74a69804a398a51cc44317a524c61028af4914b177451c40bd849602f22c1c4d712610d9601383648aff110445243798b060de21e5c57f079529262ab8a688bfb11c452443f787ee17f254ac2ad1c35269e12c89428a832ecc2a0824904b6269a4d5ca9511e915064d5824113750d2e1a585409403280441249bf97de318c61089be98c7096c12f884698c306cc64f439f873e0dea610c25910d1302660481b303623282604cc21035e30225b9cce516e63192628c91912160ec44084c4785ca1aa261bc12b07910656221803503292fe65c988f4906f20dc5fc4c3384b621e2613cb7d17892ece46f88f9048a23525c6c8df11f2097440444f589ea2c5255ac5e102762ad43724b7d970e2df45d98b8c983310f417e804302a9305e05980ec980722cc45f8245115d2f1e459880104ba22fa5dfcbc71982300c5df4bc7982e300c0bf8bc6982f2f940c08cf49807062c0c28c9c9803330461e81ad1a1d2df60d98b7c8a1b008c2864bb3836230025c3cbb3170d2df60c08b7c906f20dc65281b118212ece0d881b317652fe66908c61035a33825e2cbc51a0633940c08bf8978b2f145df8183178d2f160c78bc4973f13d46f54805973e0bd45d140e18276038227ac80509e9300660a8189180503f64308443006a03f25f7c80b120209744704bc5993a06246724bb18082010c64b498384b6092449a46ef90c2260c3774ba597de2e945de8bb1030e2ed25d2cba5031a05fc5e24ba5974a2f8a5f7cbef032206140c58c9a97df2fbc6498189197d2fbe0c7818119e52f4e21f843b19c92f0621e84410886360a5d2c18317810dce02186e0800300041b94b5d83022d725cccbdf197a06046784a95952a24625cbccf11aca06245ef4b9390220ecc48c49ed88fe11f44f64b8d971a06240c78c90971b32a40c08ce6970f2e640d78b9696fb06bc60c4b73835a348a5b5cba517a62efa5aec04102a920de0d7883696b731bc06a8cbc82ab009c6e2815495bf2b7c40e4b538bc236046fd46e995be1ba44144b4b9ad606cc65f4b4388f213da59dc13b10ad15e63c987db0e721f3c3cf87e70a8a0f4c2bc4b3988861482594c2f718a113c62f084f1100a37aa27ac5e109e91b3e095806d1b45024e62380930d9e0cf419c8d78957b12d42c94a15957a35da1a2c34514292c8e6ac8d6505ea354a58fcd6b18760cec6aa4b158bc20aca3dec3b30f7927de4fd8877076227da331c3f50cc52c4e28e81e09473177c4e14a378bbe28da1d3c5df14710dde1bb83a696071aa44fc4b0188d20b9a066c0cd00a52bde3f987e1075a1efa57ac51d1c1112ae25581a680cf019c09a40a59b4602940104af386062e82577c009034d2bb600882ea86f30f8c1bc455f8a8a157a3afc7610ebe10d2230c461092121ce00a82ea8d6b04e415940a5814a03922bcc3f710e615e435a4ae9849e0cfa573c233046203340bc46c78d8e08da4cbc5dd096a265c2ae46c782560a2235ac6b50d8d1946339865903e50de61bc86508c93359c3248d5295c70b1c16183a295bf269473647678eca1d9c21a483f8d4620fa4edc24513b52b66063826701d52b564b883ad12d12b4666882f719952b3e23c847f11792b366478c8918010d162d78e18818301ec06083448d3b175c09d869d1599189605f8624959b0974150411780de045a1a2c2d90a8e0d12563c52319f12b0e561825d04a22062561c81d04ae24b2331c5750cc50f2e1f283ca83b7076c6e346a5819e08da275c0431cbe13ac02c4663854a151c3318e50868b1a941a240bd817a087a55dc6050be10e762a1839c8dd71b2c3754221898a088250bcc63142d2a3618182fd1985045e04c811692d70ebc4b54a839b5e29d66a88c3d18660cb461b4a6b97f22fbc19a8ba294d3033c11a4a5f97f2360c17b8d8a940328044b84a5982720a82090c6b50ce1046608c8d7105f635fa08cc2f70602362208bc11702420462528c5df0c49213612f884c949f01340bd462582761892526cccd182e0cbc66c49cf896e12e44e74a4b820e0a22524c05102f127d602689f4920712dc25c8902948f01044ea4a39827628de1598abd0ac1285e5fa8d9917cd18a632c86288abf1bb42af4a158bae157a509c6730cb207d2508c24f116528061d8896893eb089c0bd46f38de627d45db82f3177127d617d830119851bce5dd8cc905ee333a374c2451035048e37486f30cb619e411081230565265e4cb86f093e30bf41818d7093b715142b049d5805201646f886268dbb1bb436e49978db213ba4c5c98b198a0cd4604498b86760cb4606450d8a1a01624c0c8bd11fe12ec48f49798022069a4b2c02d15d91bd60d886f492c700cc75440e1875a03822cac5d90b2917ee23085fa8a37024428d4365887a0d92452c02d14d111660188458842b113410a489f805e3aa243dc2a91b81084e1098a3690eb) (ReplayFast.packedGroup 6 0xaa409682930b560a52024c001171233bc022ca6300022e242d3804503ce3982022cab100022e244ce8af9035a110c01a81570c7a1a1444f85a7089a2b245b6400185920aa41558001162e2a940fd851d15620cec0ef81b303ce088a000c00115f2127421f82b902fa298c19d802f0362017c0228ab10092042c735860f0c2a36b431e8b2f0d8a01d40ab404980022be453180451562017c0d8802f0676127421f82b902fa01246d68b2f0d8a01d431c8dd080eb04fc0e881cf0c6205ac1514049855218d436981571d260b82022ca63005e0cec0008af9087e011408582a9042e0a4a022c1b1055239ac30b86d7042e0b842c6829480030ab41548a7916da0cb421f82b902fa04fc1558a63005e01840008a870106011456985a91702043c4488895113e05a43884045855a0aa453c8b6d02fa298c0008a8702da0cb45028131053e04b4085811f0b5222ac599821d109a01140d98295042e2ac2022c1eb043a020c030802f065a126c21f82b9027e01d430786130c2e195434986310546187433286d703b20c6c58885770a1e01240228167013621d407c84d701a6054409448ab8b520aa474e416d855a0aa453c8001150e020c5318b6d065a05f4455816d02d62132455c2ad055229e45b68061005e0cb421f82b902fa04fc00286871b9d213615582ad12f500065b68a4317020e1c5bb83b90001124e211841b09251e961fe8df2822b01bc08a42cd865e0b323adc5dd0ce619d437686d918c615823abc13101cd1c762ec8abc8cf70c0c33d46e982ee05d4210897880cf019c0d146978a9e15ba313c7a70f4a0082302c71d0e3600822fac6e915bd131e22284ff098d173e12d884c8a4321f412c89c68a3725dc4ba84bb13fd13fe2108419091d1306213841f091d0d0e215841d098d09860a48b4283bb36f46cf41d78d5217f452441d39812345c66681ad189505462ed85d704c1025624c8aa1098213fc04a8a55144600b40ee8a7d03ae05f415581ed02a2074c49541dd89322a8452a802d144613fc04a84c102fa0aa415581dd161605440e9892b03d22c9410988ae83a704fc0e981cb02ca05a43ab834282a30aac15689230396249204ac499012a086451f409583ce126455082ad005a02546e8815716aa39cc2e74095812a2c2c28d808314fa0aac0a88499154205f41058b2502fe22ba28dc63509322a840168a23055605443ad82ad124a05f409f82a302ce22ba0a8c095161605f410e8af0812b29c40f3809505560ab40e3835f127502560be82ad012a05940e3835f1251025615582a9012a2d1c15f8499154205f40fd802d1446021409f82ad02a218d4151816911551306260817d05520ab427f892702ca22c227fc4ff14a9130624c82a9055624cc27f81fb147e130458544ff89322a840d98a3b133a2d52260c2ab05521264550817d0982082c592817f11a1130615582a912661264550897d03d22c9452a8aff03662d521ecc507038d0db609f804101aa3732142c0c70556155c52485d3046e098c142851a8183135c06042e1893a1302169c0371b55086e1b68b4f09fe01941ec836d169e086c55b84ff063200cc032843b05a20b4c33e889306da2d3c1fd83ff05c201741918b71065e299a169c2d314690b861b68b4f04362adc27f83190066322415c813f05c20a8a169c2d306da2d3c27f80650876224c0c489d489ff086c55b8db50436085c55b436d8436389455b421b946a086c169c3fd07fe0104021836c8437299c016813d07f20ffc169821b16e20af4030832f066a2d3c5c7838f0a062a2c1b08c8917060bc418683070be2035c6488b610c0a12ca10dc02d07f60ffc73a83211d460c8c5c7842108322dec004805d0022110419d8df9057e086c5a78b610d220b541868b8300ca0e5472f42d394ce14845b88ea115fa017c27f8b4f07062dec15f82d28a43299c15e806109fe2d3c169c2d31912327a169c02d05a604f42fa861100e5086e169813d0c7e00146cb8c89010e06040c58a8b16362b6c10d8b3689ff0b4c2218ca1192e1482169c13d05a62d3c15c80350886329451a8add16e2327453384ff007601841978c890c4e1a5c3884c978302062c4498adb166e119c2838dec8d2f00fc02088930d2e2b6a56ecea115fa06bc64b8add171d13fe22381b3035a2e3c57e85a709fe081a652c2d3169e28d4650c2f107fa0ffc18182f700ca233c5b042d388a6299c0d981ad171e0b4c57e4c9f871e2a2a64ecafd035a299a64dc4450a02132264bc1af0b4e2e3a644c08501063222648c0650306224a644cb1b1d322dea590c0350066319a4d4c43d031e18044d48b20979715341d14bbd8a62149c21a4bb9855a138c2e94a338402371a467c46505cd1b362c782b58e0a19e415a46b3820e233a346ce8105b915462318551086911660de85fc83371acc34640f5831a1162031cdad00c6066c07a82a28c83008c02c41bb8c6a06ea18bc6910d1218fc0ddc6cd0c0212e4519417188ba010433e83170c8205c203dc07b03752ede155854f0ba52d460a784b7198111c60358b5080a301442384ad19a22345417e8bca951b2edc5468ad088e311c41754bb7977a2edc17a8bb898df0a047204c6588421064249451988ce05ea28bc5190a2e174a50ac5df142a0aca59ac58105112cce59a8b33026915f62be8671055d15262a585490869))) (q (ReplayFast.packedGroup 6 0x34c419a8d33067a34e403184b100d61b0469a804918f236bc1a082f100860e5416e86910c7e0d3c0698af500fe38e467581291959018e03a833b1a0e127402f81b1028201d419d804b061634c415d8bd50086008c69b82f116120cf469c83351a66054c30186071b5a1a2403182a30c221b14597807d00e206d4139810b011233ac0a884671c3a042416e86a915ce0e542a980811a69022634a8dd9036e06e472d8397072a0fdc34f810d0111042619d8075012a2c3c19e8d39066a34cc2338db3025a04220a9c33b00ea141c025830b1a622f5402180231a6e0bc404a8b0f067a34e419a8d3300b2015c06e80d71a4a31e40a98cad030233ac6d9815709fe0b6c09a415780ea0cec0258bd51a6e0c2c698804300460bc402b80dd1a4a016406b8c7902a632b40c08ceb08ce034402f81b102820aec587833d1a720cd4699856d02ae19346d686150bf218d4038807d1ba2042c0f380b9000e0024135817901a607045db415788ce0cec03a8507161e0cf469c83351a66055c0968e1d01a62edc1a484a882a7112c1074109826a0f14084408187820dea03fc095161e111c6dc8e2680bb0614562404b80ea0cec19a8d33010201a40088095161e0cf469c8135009634c41a3834b02da0bac1d0842106420f0c2e984010a120d82025c075067601746758bd51a6e012c19e8d3905ae0dfc69a839502d1017603a833b1a6e012c5ea8305066a34cc0408069012a2c3c09a800902c601fc69881bb195a01740c88d2511a627d202ec07506762f5419a8d3300fe34c40218d3700960c14011816708720174326864b0d1e182c2fb8e5f02a6016a02ec33b00ea012c19a8d33010201ac6838d3717aa01fc69880430576058c182802300d20254587813502ce12740a080190022017421c815102ae04b459f88ef02ea108c348868b063e033c1bd800502d618ca0ddc439031e0c5c0dd8b3f1b5a05420b6c3470c6d059e22e845b19d601fc698408180ea0cec5ea804b1a6e0c140b38ceb03120cd469980811a0e06c445a4169867601d41828189004613ac69840819b5e283c1a08d31010206d45ea8b3f0c8a05ba0b3c07506760cd4699807f1a62058c19e8d3901a6012c04a8b0f02ce108423582db064a0d0409a8d9517aa0bf40218b3f02d21a44326860d02ae19040ba8191044e34920b3c04b00ea0cec19a8d3300fe34c40b181670c9a2f540b4c68f08b60aec21c833d067601d469c83351a66008c0218b3f1cbe0d0403d8daf0646341c1e0814100be1bd469a83690bf1059e0b18335067601d4699815702f205dc01f801317aa05440b380811a0d059e03a833b066a34cc03f8d3100962cfc348863f0d16008c17e845b0576051c21c833d1a7205040d8805f093a18042f88633195a142c0b3816902d61aa41bd416b9a6a0eac1b4836b13a505a628582c5063a115421a416786460f0469a83ab06d227420a8c335067601d4699834100f636bc0a8415780ea0cec0da81bd02a31b14683404b867601d469d804b19d6119c2838447092104b619a833b00ea34cc008806b02f2341c0da86c481a712b41e1832680ff0d1c028404b80ea0cec0698c79067a34e419a8d33025a34c422f804b02a20d0403f8d07096201ac23886c1076e2ecc69a8d37072a2c74171408180d612c40d3407f867601d40a88341025a34c4025845f00fe1934347808080ff0cec03a833d1a72034c63c802b025a34c40a8834100be0cd4699815703622cbc36281b700fd055e025845f057604fc2f8868b01030b7c0408bd480ff2ecc1e08bd50682012c22f802b00fe01c4307868905be020617d8d3680ff01fc0408b09161a043431786691a6e379c17d895082a301d419d812d1a62012c22f82bb027e034c63c802b16120cd46998daf1a0e06c402f849d1a6e2f5406b82fb00ae180c3038dad0d12018c15186110d8a0b7c03f8071036e06e408683f6825b01d419d8d3b012a2c3c19e8d39066a34cc1a38b910022013c19183c5026904a60c0857e81f3141c24a40d3867601d419e838d1a7101d603a833d071e0e2463f409b95320d1c16a800700120ea4175408388a60b5203ac38900ea002419e845307060b545eb8d4d01a6352203ac38300ea0cf41c48d4880eb01d419e83891a9901d604180750832108419a833d01a60b54003804901360bac1a383891a8d012606b802b00860bec02440d381ae00ac17883070136010c024c39500921034153409b8712350a024c0d7010a00ac021839506e201243564083867a0e245eb407587120cf403a83831a9101d619a833d010a0e246a38327064a0edc1a0834717ae350c6a6804305f60e54346836e8093183402b40458d122cfa000ca6300922be402f8001156200b40418b89036601d4022863d0c2a01c2022c0011562020c5c4804502fa04c409682ab0afe05fc5c28b330ad609b2024c0831712000455881b3005a11040248075008a0aa41568a7916da0a5403083350b1a3842041c04503c901d602282a91551012615482ad093a126c57c8a7916d900060008e250129011610c8a63042e2ac40248b89133a2be40d680448093085c5588a63036601161068131025a0aac59980e90a6a17d2000c17d026204b415c8001171201144ce8af914c600bc02f8049150e01d40f3809b162e020c1048b3306da28ba04dcaa5008901d60008b890092) (q (ReplayFast.packedGroup 6 0x7c007810b013202e463b82530e9503d66158d29065e1cca04fc2c105860b1c69a83951a6100be1e7842f003e107416282c70b520e34100853d0f0e03d40f081e30d6609e43c08573005e08e413387150332176c09d8e5c805f0b1c16286b30f0209cc0db877f058600bc1ca8367013e03dc65c810918d503de0db877f072a0b0c07b8c3517fe042606c80ed0e2903de2a781b70efe0b0c0b38715075e1dec07e839d035a06cc2668d1a813f0b0416182c51a9e30fc6618d111ada321c06c802d035a027c71e8e0c805f0b1c16286b30f020b040178d131886331c0d68758805f1e1c2b9854f079e0b1416382650ef60e743c28e1302121c0c65d8c0f19aa31b433680d9005e0b341de868701ee2c12084c77b073a107421582c701fa042461284c9035e3172132c1b70efe0ebc0b387148213107421582c70ef603f41ce81ad0366132468f40f5821203d2100c20d040203d2084c42f083a0b0416282c7041a14f40db877f04ca0e5469a8c3102123512132c2c105860b1469f8d31185e0426197877c81eb10ac16082c7021209941ca829f195a30b463c8d25005a2ecc0af80d90c3618744b286a70c7634f41b8840901ea326c69d429f8212099400e8b2105e60a7c63b8c6717f603f403f81ad036605fc6398c81092e31c214fc2f3072a00741628085053e32ac6028cb102be3814166429f85e6110c07e82d111b219f434380d90d1218fc6158dd91ba206b46748d2f092e3412132c2c105860b1469f8d31195e31ec6178d271642110c4b18e0502bd042600e82c105860b1c69a8cb31a8230c463e8d2b05e6042407e817f035a06cc6768d09092e352a111c5a90a79087608e80b88423086414e420f8fea0f443f341f59b1e07d46ba83351889082671082750a7907d6196833b18ad07360e6841d0582109416181f51b52285a0fac1f5039a1074212820f086608746d482110e8a33fc0c281810412337a108c745031e06440c48cf10422326210ec1cd0e8a088c5e18bf50306061c5dd821117bd083e0e68745041e08741118bf5031a38b45dd4223839a10742128da8843b0b0c5f581cd058e0eac3dc8bf3073207d45ef826304ca066438c8a510f85083e0e682c3058e0eac3dc81f51c5a083c10e826304ca066438c87c30276285210ec1cd041e1d1420e8425197a063c6d48d64841f1d1420e8425031606446d48cde841308446b241fb8b520e420fac1cd03f61dec217801f058a0b1c1078cd719b607d43c581e1196a072c10483b919ba1efc1f383e9053907d60e6820f0ef607d40cc824d0e8907d60fd8cbd058e1dec217841d058206640fa8097072216a429e87bf1ca6099c39880990e3107d60fa86590ce621b43df835f0f81083e0e6877b0e8a053c3b041fb883a003c26841d989aa134c3b9816b0f8d07360e6841d085610bc212835b0ecd073616182c1061e003c6d58507044620dc00e842b034e06f41ad81cd0f9e12e43f741cd85820b146808bf719c2363c0c0874883331ebc0cc89a30f6506663d781990e5e0fa42c681cd0686083a0ccc58d0332140c1a141998f5e1e9c0cc835f0f6106660cc83550f510666093876b096a13542ec83d705820b1416386fb0f561acc3cc871d0e061c0435186d90b0613bc1ad87a305ea0be46bf412782d6049c0cc87a90e5e1ecc0e287b109a617640ec87990f4e0f5c25a8dff0e3907660cc81270f6607143d882c7058a1acc3d5872f002e003c00f801d02d61ea437d8626839f073c3fa4199833207143d841998332107421585c683331ebc1f3820e824f07143ae821d0f661ec40b587a9083a10ac26482c5058e1d0471681fb0d6603fc3d587a7033212dc21282c50626049c5ba8cd9031a06f40ec8c0083f71d743d987b10bb2134c3cc87a7086e380436d87ab0d9605a41e781fa843b0b141e587ab0eba05ac3d481c50f621d047168223043a1e9c0de84b90626336468e81ad18b5088e20e842b0995087616283cb0f561e9c25c831319fa33640c08bf0833338b43d8875d083a10ac3d984c9096e06643d583e302d106663a087b1003e005c00e800f178a11d40cc420f85820b1404987a684130b14163879b0d661eea0fdc4b70b250796056839083bb1fcc2ee87ee83b30ab44fa8134837710bc20e82c1058e06ec1c841d1803e0b0400782c7072214d405c41cf8e720f543f341cd8bda100a0ddc0b50a7906e616182c701920e920dbc54d15c50666093862682d7139416182c5069905a608083c682cf099c7174157931629320a9c25f04b621420a8c98d076620d20a0c141181a00bc6624141805a00d4620412d8942128c2e9412984ae2312086c419082904260f7807e81a715341bb408f8b9216ec2b74089978228e4666843919950206292852b086901fe22181cc80fb00bc02f80730c1e185c6d686870332101c16740758bfe123c6b24071849225fa031c0c7149d01762ab86a480970374259404980820172011c33b00ea2f54024804b067601d404a8b0f067a34e419a8d33004634d41e0808f061e0d1c191832100d210a41cf8134804701d4024804b061e01d419d82bf06c6008c0248d3b00960bc419e8d39066a34cc50783471a6e341c03181410362017c6758189008201c41518bb3071a31e2038c6030c6a016c30080d7195a38e463c406383ba38aa024c0750676012c5ea8d370616) (ReplayFast.packedGroup 6 0x1e0c16382c10722025c217801f058a1acc3cf81e31c461e4c0e580f10cd61964227823d0e9d00be00b802f000a0b0416380b3072100be00b802f00ee1e0a017c079010e150c00b80770e9e095404f87ef03ba00bc23d8ae10ab9027e1ae8af6810f005c03b87f280f3005c3f08077858e00141608391016610bc20e8208803b005c00282c1058e079200bc005002e1f8400e83eb04ea06ea00ec005003e0b0400782c716ca0e4200bc005003a074400b807707620ebc1ad87c280ef1ca41d6835b0e310076002801d002e0fac0dd401d833200140b48e530a6a14b439287e70f061fd42b98ad7041e1f3a00bc72507621fca002ce2d002e001400e841d0856132c00280170a060072017c4d309aa1f6c0b58776802f1f3c1ad8016803b0b0416182c7003a01dc0898335023a310a00ec2c3058e021c0f9832f18ba0e546294017800a005c017801d07ce07243da83ad07ea0f3c1ee87d30f961f5471185730f1a0a942a3835f06aa1f443e381d90bb20b6436185b50df21a842c187730212049a00ec00506be0f9c1ee834306aa00743dd87c50f8201e43db401d85820b0c04f807702260cd400e811d872a30fa089c2c105860b14163816680ef0cec1968076813f0b0c0f98087065e0bcc629408785820b0c1638d7b072a35c200ec2c105860b1c62782f31885005e1af835b07ce0f741a18017003a0ebc3dd87c50f8212d40f9831306aa1eda00ec7270e561c8425a81f306260d5438f4017803e005c00e800f0f6a0ebc3024079862612d40f9407785860b141638c4d072a3152002c201000a01dc08e87ce80ef0b0c57182c5058e0e9409585c1079a042c03b83ef0372007c00b801d001e18140db87d307660d6c3da407787ce1f3a002c2c304022b8c2e482c5058e0e941a6812b0b820f3404f82a5017606e40db83ab005e0f3c03b807903ba0a7c392810b07de1fcc09b810b058a0b1c1e682b705821f9c3ed87ef01e60c4c2698141000a15e435d828d0c5a38fc3c14079840206e403c8265036e088c1d9835b043901e61f38201005e01dc0a182c3058e0e9405d809f036e0f3c03c811306b6021a03cc35b00f1044e09b82a5056e0b04162831302820d6c00286b70d761a8433c8e5b052e0ecc12581130edd0a5e3fc86fb0fed050e1618ae30b920b1416383a5069a04ac2e083cd03721c8438f87270df60f9c395407786be01da043c2c3058e0e9409582c515c617041e681b70fd20ecc3dd407985862b8c2e482c5069a06dc3db83b30fb901de0178201052e0b0c57185c9058a0b1c1d2834d025617041e6809f03720f3c39280bb05820b143f387db0626050409b82a5056e001435b86a11cb607143bb400581e6050c1f983bb0b62021c56083f70d5a01dc03c8004852f0a5c14fc1b90e4a0f3c14f873907da1fd4217841d085610943b3819909761a7214fc1b70fe50a5e0dc81b706b2087411183b304cb0fa4389422387d21cea10ec3e90e6108062d487e50fc20fa41ee87350f921f7c1aa87d70df60d7c3f141f385860b141638d8d072a36120b3cd73072a35b208ec3e90e65044e556812681eb0c4c37e409f85860b1c0dc81b707561c5c3ca83b30f160d6c3c9402f805e079c04f81b70b5210bc20e853c813f00bc0f3842f083a027c2ac8222813f00bc0f383cf003e003c16282c7013e08e407a8097023a02e40cc811304ce1cec0b386770c5620e407b87a10d661fa20b3ca590d6a1fcc3fc85d50dbd044e0f3811d0332025c11c83cf02261cd409c857d058a0b1c41c80f70f3a1acc3ef411383320f3c16282c70226263c3968139055e19dc315883901ee1e24359878e822706641e786610cb618ac337811302ce03dc39e85db0561044e1e785a30dbe0f8439c87e701ef04e4079811281eb027c11c802f03ce10bc20e85a90a7a03d407b81f302cf06640b387df0fd61e3c4c7865b0cde29643f383e90e6d07ce017809f0b52079c217841d0a7a03d407b82390332080410e87e503e6263a10ec3cf02121bfc38284c50cf2263c52c87e107d21cd2100c3cf0f2e04243c9870507d219e452c872c83e70f3c32e865b0d9619bc08487f507d21cf409c82ae821315cc2ed859081ef08e40f383cf1c4606640b3810907d21f9c07b87f482cf0b1416386b307c60a5a07bc3cf076e15cc0848ad707d21c9207ac1e7085e10742d4853d04720f3c00f82c5058e07840f182670d66066408483e901ee1f9c07a87f48213042439e872b0fd6026407981f30c5238fa084c1090ae61cdc39080990ca22962084c5db15ae164438987050cf2296207ac57315ad027e017809f03ce16a414e409f813e00bc0f3842f083a04741f483ed0a7a03dc07a87e081ef10bc00f81e102ce1c9207ac2c3058e099407a81ef1a4e0e5469540f585860b1c6598395195d027e01781e7079e10bc20e85a90a7a03dc04f8e5307c61f9c08487f4813f0ebc0f380d10402087404f80f504cb0b0c1638c7d072a31ea07ac2c501b2026407a421d83ce10bc2d483cf003e0b1416381e30d66087404c873702121cf210ec1e7085e10742d4853d003e07842a782c1058a08743ea87c5073a0d0c3a9825314e908760cc8e47049e1942100c01f001e087207bc02f03ce0f3c217801f058a0b1c07b81e30a5a1acc3f287df021315cc56b819881ef00bc07b87351ca61f8207bc0d103ce))))) (q (q (q (ReplayFast.packedGroup 6 0x624506403b80b20fe4023803b0a72264202cc3f9008e00ec4c883cf025e006c162403b87f20fec02389e512be0f3c1fe83ff03ce00ec0508e8701e638e40b0805900120b144508323021e050a079c3fb07fa0284743803b07f203ca050c3cf025e028409f8387023d04fe1e781e70142016401d83f907f603ce02389e512be04fc0798ea10e162afc0d88a9681e7080c0d980f2827f29b45228a61035e0ee41f840a18076079c1fc83fb008e27944af83ff058a228429b813f1c721344087800900160c8c050814394ba0ee4530413f8b8a079c0978143027e3a8414482928287011c1fc88a1058a00ec4af8387021e050c522410f821e0a8a0a1ce8d148104fe1fc83fb008e279409f895e8077079c023803b079e113413282bd1cf2080428881e707f21f340a182c3135908062e2812f051e133c1444143889a17442e281330b7a172c119823702c60a14449820102850b0e1fc895f1366072c1668a9a84cb099415ec5a7058909961fd83fd1d0e0ffc73781e707f2011c4f2895f079e39e409fc2cd01e72aac1dc8aae80b304bc6da8843023d00ee023813f04ca016404b83f913ce134c1fc83fb13ca03cc4f389bd1bf604e433b862b022200ec23a8b5284cb04fc02383f9058609944f380ad099a025c1fc83ff13c226f44fe886509a604ec2788475007629b2132c2c3027e02b42c6813f008e0fec1ff82bd071e0e1c71c852d15662d345bc80350886373c34186bd07b60ee45b78e751d420c845c5826515f50af602383f907fa0af2161c04707f2228209fc2c3079e04bc08f804707f2228416281330a7204fc04c80e710c90b360a788fc858b011c1fc83fb13d627941ea88a085870fe416184cd13fa2a3a161c04702660fe41fe8a8901ce0af6296882c8547022c54781b30a7236d453741ff963207b4559413f808e0fe44c840598d36011e02c81ff059e011c18682c507f20ffc1b04059858a0fe41ff836106560ccc52b830d008f07fc166833305860b2c0ff82cd06660b1402383f907fe0d841838a5a808f07fc1668333140e0b0c0ff82cd066601944498047004a062409f82fd00860af402c86030d122cfc18a8e8905450b0e16181ff87f60ffc73a81ff06410b3e6eb8b44859b0f3c09983f9025e28a45b78a5d0076043c04b80d701ce047c3ff42c98082010c20242c58a060ffc1fd82c506420b0a163cb5f060e2d32162c50303fe0b0e1618a6d06662dd2161c33d066229720ffc42107f60ffc7518323002237e416183cf025e0e3c08f81ff17162a3c5bf8a6d16d20e54087840a83ff04cc1fc83fd067a296c5328a4114c20e5407381ff140d0b0e1618b57067a295a161c337067229b2160c18d031629aa15cc4e109ba0ae20ddc51f03750aee1068a32857314cc29481d8856f111c2b584a6855f0ec4312412187aa0482153c1cf0e990a960ee80e6809f013c09a429f891612240ec429789a612e45cf428582c611ac2338892824303cc384812114b109960d784410d0e1a0431f86d510c20b840f3858d0219052e09782848247177c0a582450a8a048a11ec3dd080508be0128ae4810311a45f74005800a0202111c00517790886002855081f7001407d421f800a152210ec0050d9d029600280a4841f00142fd40a3800a028a053c005014d08260028d7c8403001426141f3800a13620f2c00509cd07760028da28043001401041d9800a10d20e8c4bf067d073e0a28141801a06d40a081c6839b10fc3704145828a00340da83d8828b00340da81c7028a051c0a48b7d0a062f120ddc17d1572061c54e41b98a9a372207ac3d101e905c60c28170836f0314075409b860e026a0ccc23f0abd05ae12e83a682d3063c60c414b8bbe276a0a1c56b0a7905061af876482330884339400d801a1eb408c81c502d2003408c81410fb2052c0a387ed09a61d340a1813b0e4605ac1df8239048208bc3c8416b801a1fb425c87cc82871784006811902821f642698169028a051c0a48deb173e19d45be86d9028505a6006876482cf061464c414388ea13da05acb350525021e26984f4803702d408f400d823200340a140159836301c0c08b9a801b10b40a0801b064a0714130842d083e132c00a8145084e0524006835b06960b5424881f5010e1d0c39f875103a612e41808b6a810f05140ab8431083e10b40a3842702922f145be87690ebe11f45358181010d050e08c8145083e10b40a384270292071426587630e8e0d6c2488c268283139413041198eaa05043ba87710ef212e4216841f099605140a4800d06aa0d6c439876d05aa04645b5414186be1dd2093c41f085a2d8a092c5d9096e163a08ec4df038504560de81c68227277444d83d513ad03de22e843d03061212078c54b08e502e601980851d1e0b4204fc5e11cfd021e563852305fa33da03cc125107d01de2f186de805f2e1c5b5401f8606346200ec0f307a6045200bc13b1629003e129825f067d00160e682c3058e005c1d2800515c616e420180bb037206dc1d5801f0582003c39287f30f26092c1c88097003a1fd429c80b90f060a3c3cf81cb043e197432b844e803b001416382c1002e06dc1c8842f083a163410c853c802f001416082c7003a00bc13a8739072214b404b87f5002e073c3f380770c561c0c084819880ef03dc0cc4017800a005c01782750a5a1fd400e87390a6a) (ReplayFast.packedGroup 6 0x4d2015c5a704210096001804f05d500660b2807a801737440168638800700ec10d801900060e245104003804a00d400c800b146200ac001803b04360dfc5168e4f0d0e18840af805a80570bc400c800b047204cc2de83f907fa172c0758a3113f2011c2b74019805600ec10d80190712002c012818b000601fc5a6802b8076086c1bf800b004a062c013800300b205841c4807f00062d240158a7f0c1218740af402b8092012c2074025893200ec10d82bd0076086c1bf8499141a002c55980dd013a00c40328aa3004a025c02c8003155e0b0c0428e310056186c20482c5062100c6001803b04362a8c21d83031c620dfc557400b801600c451884991566000c0198b4d058e0c340b48064806700c41ae801914621264559802714ca00cc31e86851c9d00ce001803b043637446e98b8a80630064518849915660fe41ff803300060b240c7843d02a9006651883fd07fe0bc4023870f00c9002e00c80310015011e17880b8801700ec10d83891442011c179800a808f1264506800300fe0834023856b01c9011e24c8065008e224a018c01900620834072c0030076086c09983f907fa0cfc74a84be8117106c24740318ad6016424c808b01ae00ec10d837f00ca000c018838915462abc045843b1c6102e61fc83ff152101661fc83ff05e20c14019ca9100c9006609985bd07f20ff409785cb143a00cc04b80e500320bc459989f905f615bc1008b2a803304cc019809701ca287424c8a9f0076086c1fe812f00322ccc02c837f0062215459882010c9d00660998033143a126454f812f003201645994019804e000c05c8b270032182430e80e914562cc2074c03b06fa086a00cc027003217cc259818f061a019205cc0030076086c2218e3106fe2cc2019c16114f500c60018065112603a41b2402b8006012430186090d121874087815f01e62a02005c2f1017201941008a2506022d02001c00b03ce00ec10d85a9027e000c018809d00560adc032889301ee2acc551803308760b44343860d008e2834164822e81ef11dc005402b8056000c0058477153500c601d821b07120bc401d821b071a002c09983f907fa00c405c80650ad6039c4fc40b985fe050a018c03b043616a4005802b03ce2c645a682b700620192001c0b900ca0274001814305fe00c61818a30800702e44498065027e00c409e803b04360dfc1fd83ff021639bc165800314422d245a68b4501ae0b2415f808500c22aec00c4003817200ec10d813f00ca224c0858183087a000c01885a903ce0b4433f85f701ee120c2ac84e9021b043410a410b830610f40858171140e299406b8a691be200620b8c183087a05c451e85a50cf505c60d9833b1671042e5108a57169a2d5c06b857f01d31bdc00c40b98076086c005838d0335027601d83890435016e1c68a088033009c020818100b5002e0b8802b160e079c01d821b02660ff42e583fb07fe147404e80651126058c11a81df03c20064009800b153e16a413c818315d602e420b841908a611341778329164e2cf45958b2d065a06bc17a8b38817316f42e5856f094d002e0b8802b160e14740f385cb026602744498163046a002a04ec17100562c1c0f3803b0436111c04e85a9094d02760b883fb07fa00ac5838e871662058453d812f02662ccc01d821b071214b459381e9153e110c01d821b07f20fec50e8059060202e408583ee811700ec10d838d011500ae09f81ed039205c40f38133025e172c0f58233153e11540158065166602745658519000e134204ec171143a00ec10d837f166203cc59582fb054500ae0b8803b04360dfc59881ed153e04cc097809d00562cac0f78b32805705c4529802b08aa027423a81710076086c2d4809703ce04cc2de83f907fa04bc2e583ff01d22ccc2b7853d071227e42118b2705e20bbc21d82d1143a016401f86870312280a0f5c13f03da072401d821b03d6019423b889303fe28340238041060a08bc30686870d7e0e2455141ef85f20a8a0f5c097033504fe0b8813302c229ec09f808a833704cc09fc0e7027d05c60cd817103d3079c6da4171912608e42e5819b063207ac032803b043616f42b783890b5224c450c8b0f02e21afa0cdc16104ca058401d821b06fe0b340cd82cf058a07bc1fe83ff03d238ac542839515010b3e0c2817f14190b360cd824d04a608e409983fd02c203a442442c5955e0e5420842bd871a29ba0cdc19b0076086c1bf823902660ff41ff816101d207a471582bd15122a145408a09072a037440642bd8336058401d821b047204cc074837f07fa07bc5598aaf082201641ca880c83d329cc0f78a92833708e40f3803b043604cc2e58163046a05841bf819b03de07a40458a89150a29dc28e81e10712004c53f82bd088600d454082f3143e043a0cdc2390b9604cc0b1823502c200ec10d85a906fe079c5598aaf14de03640f58a9b0a3a0784009838915460b1422382bd094e2a9c2ac819a858b058411c85cb02662acc07485bd07f20ff42b78c5083370bcc087819b0769058601d838d0435002e0f0800b02c10b0e5578a2b14dd0af61fe83ff08ca0bba151c395021e3a045604265956607bc544420388ce1242100c3fd07fe233a0a1cb4d060a288209fc56b0825043e1ca8dd881e70ff41ff846506160b9a050c47908fa223202cc0d701b22872023c16309da)) (q (ReplayFast.packedGroup 6 0x52a07fc033000e07141338e33015a187c1f183570033257c49488bb1276259c00c896c806700cc20940f181fe0a52019c1d506ba001c1ab84fd0a0e00cc106812e806717a40a08565041a0a5413580490066089c31b80f10445052e494896709ae25cc4a28929117625a449d893f0bb6059433141458bb6163c4c98e4680e301c4422825b10b504be14a81ff04d5044e48883d31111043e1eb8888800f140c00340fb9a1a30ec0d68cbe812b003c04a824d04aa213a04ac33f04be096c417408980da03ec0828298809f36740274083835e06cc614407184be09644dd405197ee062c670404d83de076c0b840259866212a003c04d0a0e0094003835f06ba0d5c27e805100bb14d471440518bd2016c02885350a9e15bc2cd88f5052a0a746138227009101462f4805b0a6a00bc41b859b05f60a5414e812d04fa0124028805d0c6d013600380250bd2071427e821b00b500661898018800f0224714802506be0d741ab8089009a07142838083005e02540dd826b01a223d40a28c2700a205dc0ba82a30842001c0088071064a0a941c68092812b03cc46388df04762352041c5070bd2020c135802f106e0c040e98389071e2f4c0af4083805e20dc2b782fb0a961534173812c809b0224012835f06ba0d5c28381c509fa020c2f488f5009a09ac068821b1b5e072415486190eae0adc1228bc5042602545058bb102ae0732041c0890a0e13f40e280250bd20d741ab81130552043c041826a82270adc12282be8107072425781a7034a0024082802d0d5618dc04182be821f15bc2a5854d05ce0afc122838f071214b407f829c81e706440c58b73019f30540d88ca8811314d4012406785ce0ba420b865e80af084400f81b10335010e01b80b302b1009624c8024807f342c6b381b1187100961ab835d06be071428384fd0a12009401f8067019e03dc13180c701a200bc41b8e0f00ae0144114812d0d520bec4d5812f029e38cc021838b021e0a4c6f0804b0225010e044804303a5015e613814b1355010e41b8301005204b40218056819f20dc5818bf900a2309a033cd6100cd01c60e98089005e04b415f837280cf20dc0eb89f8807f00fc03382ab043609fc11740678556069403384af045500fe6b08daf007e05cc1228071019e27e40cb89bf02f203ca067c2ab019d03ce0cb838f034605c412880f28347068c401425197fa076e0d980b88347201c128881481e72eec0d98ba080e3079c0ed89f905ce065c4df8071097603cc0bcc2c102d3337c0c88bba81e70a3448d407197ee364c67081691b1100fe6d782ab007e01c4067c0cf01e6371a038c9f903ea26fc0cb403f9b5e0adc0d281a3160610840088179174a07d447e40258a0e07141af835d06ae0094038826f04da00fc05982a3184e0a1a151c1770da205d201fc1d3005e00a4044826f01a209b41518c2700a205d415f803f00af289c02b42a384160a1e72c89ab106d01c60dd8d9d050e013e027833f04b601c2143c1bb182e1ae20ddcc01037606c463041bb980e06bc60f40258a12141c0e2835f06ba0094136804d009e06ec2bd89ab032d06ee027826d17f2065e6b38dbf197900962848507038a0d7c1ae8357004901365d281bb0102065c143804c804b08340124245834a068c20c824482e7105c21082a2804b009410d8daf02e6020415e82c3007203b2161c53b05a90af615f82c281032e940dd82bc804b086c15b82a901020092161c54114ea23b2012c2b704fe009215fca8d033606cc108417384361ae40b98ba518420af6142817682e736bc5fc88fd14ea05cc00481a3051a246c25d8d6682e717fc16a402182e6008215bc1a50346108457641ff819e01220f7c1ff03dd0a8e57782d48287050c263429f8b0e161414f4283888a132a0a1c1430e0d09962ee8560814b02bc052424580120b5211bc09d0991086e257821a84671624525422f805a08ae115803084370a040d2400380060bb2026c04d02e90846108880506062ca20fbc235046e07dc13842158bc6016a0bdc28502f5084661f8c4905fa2e72100c7a50aaa07620b8c171175e03645fb41ff97fa2e5406c8ba083df2ff45cd41eb83d6322c5d682f7191907ae0f5830305ea2eaa0f5cba905fa321a0f4c1b5001a0ab40ce827f03ba00b20f2c1b5001a138c0efc4df04450756106829c839315942b48030835716742d080308337297c4f88be905ea2fb200fcad10336007c5e6419b85ea0bdc5e8418398be2bcc622417181ba0354647403b843e00ea0b0cc7503a903fe07f811e82bf14d40d5415585520a3414085ef00b105460a8833e8287167402c413f84420e8a005c1b3001504be097833e827b0a5400d8298825b04b409e8c53035a346a09ec1af0366308a09ac4fb08c104ce2b5820d04d904be4c683ad132904b66058cd30362328a087cca7182606c4671410b95aa254a07bc2ab018e00b2026c04d005903ce141802c81d303a44aa894d096a2562074c9cf139612ec4ef40b98172039607280dd01ae31a2072cbb501b22e9a05ccb5b1775013e6ce88c3067e091446240038006013a040c00301010276001812c80cf000c033408580062ee203dc0030a2d01960018b0080b7000c5db405980061a62025c00310f501260018e44808f000c54a403b8006079201ac0031b7100ce0018de48063000c2e9402d8006) (q (ReplayFast.packedGroup 6 0x4e01988cb0026009c04288111c520ebc48580cb0a4e14b41c4837f071a153448d8dbd1b92078448b8229096e374c17f8d568067004c0138e29010a099c5d2814f106a0ebc0198994802723d401383cf1c5201845d2838d0136004a019c37f00e5004e00380b9002621642f1884510ba2cec58a89930b29009e0138033013b392c0b28269043500ce0138095013a00cc0138e29024a04d60bc8134824b2fe40a8814f04cd0276013809d0402003c42d82551061027671480270066027413488f4813b27e45fc8151029e2e9403983870172215a039cdbd1b3e0e8c1d2846f149d00ce07c8027804e254c0038073004e0a34714803301fe23d2019c02711ea009c019809b829e2632019c0270136215a009c831045e3854047856f00f6016c0bd80330a9a20ec0bb8d9f002621540de8cb916260e546558cbb03960dec1198840813738a41468bb5004e036c06b89d9131a26dc2f08a13056501ce013828d00c3141c714809d088e124423388f5050e01840398859096e14b442e407388ca32e40728073070e115c65d407388ca0e1c5e5406183660052013c28d0ab238a409281ad004e017c0dc8206804f358c5ef8cbd1aca0c0c01386011352354c31e8d59013618546ae8c3900c20ccc0394207917625bc23e8be300aa20920d6c007088e04941468e290922119c23288bb1732017c5e58383025e0c041798bda824b001c0924179997a140c6e14125851a0214714813504ce04940a7899b08fa2f8c02a8834826b32f461c81b3035a359c2408d0a824b0a3404285310a5a099c7148125060a03ec61d8207036635aa092cbe117c60bfc17c8bd917b6026c5ee8b9b066623f2042ce29013a02142838e2904a6053c1098bb4813b158c2b38447000232f409a80351b7e359c280809c810b141c2238491010a11d42b8812511ca245c296813b123612dc0bc40858ac6159c04281c684a738a41298286851b0604142424d851a012c0c5818d049a2fd2146cbbb0322061466f8c99049b111c1014181849a0602143c14b088e159c2b18461092200c4233809d177d094e4cd84b70a5a267a126c24d04a6212a092c813024a14b440b4125896e04946fe84f2850b232c13ec811049e2392134c5ff02b603fc26d8b9884cf099c1828301197e38946aa4267976a2f8c71282ff17b1086e45f88b5000e2b3c24a8d648403080447c42138a0e0c0417d8cb7197211240f1c4650921059e0b38bba812302440f141298436084c09442639206260212dcb15056622944fd4257855a071a128c9bb08f626e20e3c007038d0916112827b0059050e27f8445028616842644243934a091c49e4091811a0242120c007047714e4266422f8b9a16fc2b741ff8bd61a5a08fc101023d07160e281fe823f0f8c08f4201918e095c404415984020562105c20b045e25ac414422f875a0ecc411422b916a255c23d89548453320c65f81ed1a5908561928a74813b113404e85970991068e0d18214843724b440c8259115908564198259130907360e689ed11fe11e4480421384a6093440e41818302261a0d1c253049a211a0b0c49d02c104a65088800812b02540d1812904ba2ba2094c12911d105ee02d817a8417253c40f83b112ad08061008d5505e6356a100c2f905fe353a0e2c47f038a271a0ffc1c511cd07ce2d88998818320844d388b680cf019c06041db928e209c12c88bc8393076c40981c911cd076e2e7852083ab108420c849082e705cc432406780ce24d4123881c8117108c04540a1814222a423f888a839b23b44e6847b1395072612e891c80e301c45c641c588fa11e447441a78bbe097415741a58bc21c32069c2ad0059032e06580d28067058c01940cd819a2f1a0c0c181049e09344084181906a096446540258302009412c825f13890606472891904ba20420bfc7f10f7a1c8a048c091005905f65ec833b17c905e62ed8e9f054105d62eb855c82e70ebc4f14165958620a4574894882b335946ac82fd17bd048e10080308103018c016406980d20c8a024c0490539017e4a9805f1049019e12c82411035017e1d789688033177c158400b80be002a003c00706be22ec03385070a120d7c1ae8019038a001c04081591ac2048a0acc57b0215019e283850906be0d741ab8019038a001c45d8081019a392c4a9812300ce17f407f8e25142d019e5d28a491c4a019c59140819b92385424c854f010102d605a829c829705f40a5818502fe282a0abc9831292090449e414b82fa286c0c08a9c825f32545ec40ff997a372c6b240cd819a252412c8828819b096c12f881c818322cc4008243115d012e0c5817f178500ce0be82848033006401985e5000e05040e2835f01fe0d5c1ae84fd01820a4c1548581009604bc06380f70aae08a4073810500ca0334053412f839209b2060c20b04d2098c72c810b018103fe01980070826050407f8e76803300cc148801904e209b406380e7023603da00cc03305220d7c1ab80070282071407f826b1c66038c30f83e5003103fe292859b0a5607cc10a4033800e00cc07f829d04c609a425e835d038a0d7c72c810b06ae03064a98929127625a4060896681ff0d7c07f412392a6251449488bb127625c40b2847f024503fe01980ff025e032472c80ab0093012414a412f8066001c0e28357025e0a5413680c7009104be11c82630516) (ReplayFast.packedGroup 6 0xc34025848d05e2004c012800103ce01d406081db0a5e014203ac649197a1bbc6a9405180a212d441582591295012e01280130096141c23a8467019a01d2025c013004a00a601f88ba8027009400080130a6a392a009c30d002600a46d580090896141c012814109fe2804247822108ca0e8c724895f064e0dfc04940298026141c0128495140222ec014830b0d52012a014c02514020e4c283849505e222ec27f800103ce0c2c35480290a3200441a8821512bd00a65df812f01fa10fc5da8c93197200a450f8dd88097090c4148249103500fe0258b98804b004c012402794920b9c31b846d0469009600080250476000410b802680672e5c05e80331785009e01f8025004e00040f38837032e035c0e481c7036a02dc043cd9317ee340467083650c8605ba01fc0250196009424a80d91c4a112c2478dab001213fc0138001007e0d4419281f5137d00fe043803e81b3009424a830d004a032c012849505e2009c00081e7106e035c06c804b01b603945fb8d011afe110c5ae40e5836611045d08b5d1839036e5dd8cc919c2304464c843f0676291a06cccbd0c92354c5cc8194804b000429a8001042e009205ec187030a2fd2019c191030a33fa007c0ff02d206340074025804e00940bc4027806602f4009802701b231445d280d701e5036605e802701b2039403980fb0a0602141c280da81f706f40eb80b881cb03941c780d881cb02f45d280270a06036e408805983de01640d980e481b303640138013017a036c05c8d9f061e2fe4079c503010b02140dd40db974a29245fc830f05ca140c06d86b90375036e47e8daf0d7229d206cc2bb0001035e0de81c6817b141c01340b9837a1ba205bc4b9137d01fe0a184470ac6159c2978236806f070c0e34027802600940138033842e0002013c03700662e9401380618b4e133201bc0130066000427f806100fe36ac2258009006e123c7138463040a08c405b80b910f2092441e40b788ea02dc43b8879107a17742a2855d0de21b6407984f28173097c12389b103fa08c205bc1ef00b206c45e4808782aa06a203fc03300c2004c2238e27177e27f429c800080c3004c065405f9ad62f940c78cc080b305c462c40338026314448c8811006601642ad824b01ba03645d6806111ad016648b881100262fe447e84b911ca0d4409d8087120900ce0098025002613fc48b874d102231445c98bf90002032c47e84b903ce2f9406b8c85016e36ac660807f1aae112405e40138a6a00060038e2900022094000896f0026017c0008165006603fc45d40338026017c0008165140222ec5d2807312e211ec5f180d719060e141c0895f1aaa35a419c8c3a802700044b7805f0002059445d801301b500765df830d025e0cec00a401380be000450081650026111c7134013949224ec4b885dd08ea251409d825b0ce61bb46fb400f83162fd2000c01d106a00744cd800100be003c00e833f08f6004c0a68db51cd200cc02c401380be007419f800108f6003c00980b91aca2e945f181d100e6035c6418385061e116407d40db8bfe389c5cc40b980be0004007805f0196000400e899109722efc013c11503750076000805f003a009c007825510f9009e714801d10ee007402f8001029e01644fb80b9004e2e9404ec38700e5009e02f8001029e007402c8bb5004e036c06b89f708ea270c12d86730c8e19640c981f102c629244d781cb136a0a3c4538c0700de279a00ec05f012a38a4000814f00b2007404e847b197e041c02f80ca820f3304079c4b910c902f61c28309027d0276000814f00b2007402f8013109e127c434829706a221ba02cc5ff02b632f200ec001017a11ec04e80bd000211ec00e814f00be2ed465f80db00b2032c66084b90a2a26f46d0825b13ca19bc1478667180e03cc4d940598002053c23d8cbf02960a4c2c08def0b3e016205ec001029e02f471480e4817b00040a7805f002639a45da80db017903ce0d88276819713fc14140bd938a0d444f4829713e50076000814f00be38a4358810d197e33045a8847b003902766da8e69006500764bb89ee8003017c04a88cb003a017c0e385ff02b632f40008919122e239404e85dd003219cc376819911ae35dc4858557149204540e08d0b035606bc6b3409d922e246c25b810d1acd007602f809500be3144009801d188e204448b88e5120a04ec14b88fc803b017c4658c511232204448b88e511ae177400c86730cee131431580bd0396236c04e8581051e222447e801d022e24441e78375020e0f2202dce15011e15bc02d854b043e293c0cf811c813b0274408405f80be232c02f88bb000e017c296827d00be204402f809d922e239448d84b7027605142d884f4813706fc255408d896a22da025c04b02cd0216079802e80c30e1c6de405f800e14b4714805f1c2a2e9408a80490d9202341168b1280bf38a40a58013039e071c24585270a5a082401a829f0529009e4fe84cd1981004e009809d002622ec0038027002604a42ff815b01fe080c5cc40278026017c2a680270a0e3722013c01300be009c714853106fe01cc5e581e3174900ce5f180d71905004e009803317f238a404a81348067004c04a8e290296004c013826913f205fc1bf8073174a125463284931c6e111c28284fb0b32048a009c033050a004a019c1810027004c2ff815b0269)))) (q (q (ReplayFast.packedGroup 6 0x3b407b88b91bbe02cc1d6804f0bfd003e45f80cd10020ecc6b240098082004c7128005174a002407680eb00c6105c6ef4009800a004c712800f174a0004003804100060334105805f00e6268c1be8355001203a401a851b067a11fc6b440138002004c076801d0026382c07b80030052055c60140298026001c00080eb0af60104002800306aa18dc0ac822b163e2532009c2570082001c0028003000200a42f581ff1c2a15bc1aa80670a7e153401a801300ca2c7c0ac88b512aa207c4a08937031224e408c801680530014003804100060004066802906aa00d40098b1f060a08aa009cbe317b22f7c5cd82ff02fa2532002c001002617ac0158001002617ac001804108ea071c28381d500660d542018039007600fc70580f7036e146402380ed0002394c002403f8a6a04a201dca75129a22dc4a1896112b600d40d284d30af61b8c04f807912b900e62f582571b5e0c94190803700220f0c0bd4035929a22dc4a189611042256c55a81a4802b22f404688c08007000c00080150bd6140c6e984028007000400a8003004b0e2413a40038006000400a80ed003b0e3413a4003802a017400a80010bd600742b7854d0a96010401a81c700060d5420182e7071a16a415f8809004a013402c8d66806b005400085eb003a15bc2a6854b03fe01041a982e7057e071c70f800303762a0c476402b8712100a00ec2570082000400a85eb038e141c0198403088e00d42d4849108ce070c140858b07be0a6200ac0010056005407580c51c1603dc0768e390af600fc01781bb106e010407c8085003a00ec18082ed02da074c213803904390076059801c80830d6c000403f8002005407681c7000a0fac05480ab03d20a52002c9a30009005600080150057140c013cdd30806179c26640158932004c00a8085005e06ec41b80dd102a156c5b9880b0972001c409402591ee12dc47d4015802600540cb8007038e04544df8095039206d40f384b9010d00560098001000e071c08a81b500060d541ad89a31b5e098c00a80250d720e2420185b903ee08c409582790279009661e8d6b19ea2f94020816f060a143200ac0150d7201c4013819a802b29d40e68b4b1875004e000850706b61252001c03f1749000600080ed000602b40154003800226240018013011e000407680eb038e098410c8293053a178c295805a8027004c45d800101d6031c0768e3900860052005c1e90525001605980b103d20a6a001c003088a141c00080ed1c1606dc5b38de9024e002a001c005000203b4169804b0026382c01280eb01920d44001805111e90096283802506c1014645d803b906e00bc17d812c804b00040128ad9036e1464002801309121d340e381df006d002e03680a6800b0004705804b00a200140018507006606dc07681490076002c1a6403b8a0e00141b0400b80d6029a002c001036e012c076802515b202e40a484890916071c0df80050156028c005819d00760a52002c0250002122424581b7038e06fc56c80b90292012c0768005015e02940f4800b00760a62028c57b0001012e09880ea804b000407682d30026141c04584c1038e06dc07580c70a3200940e1820f002a22ea012c0010a0e06dc0e384c101da02cc05680a7033a0a4a00ec8f911aa08fc4634013800226240e38013000203b40128e39174a06f470a808f04ae382c56c81b71b3605ec14485e30531004e00082571c16007400080ed0026011c0568042808f001c0198036808700040e380ed182e0a4c05881e8800711940014033888e1182012c00101da010c0008e0b04ae009401980070a260202019c033001e0094009800101da011c04e810a808f00cc0e38025007f06f40424025800200cc01280ec806703e4009c013028e095c00080ed1c16071c0de81b701d6020406384210dce00e41a8821d071602cc056838506423954149400980122e6a009c00101da004c012c043174900762338080800b0a4c14e819f0009005600e81ba8027004c00084671c16095c04040138002004c062830b00a5004e0008d61002a071c24480eb01da073c0094015861a005200ec0b3009d005600080ed05a6071c0e7825701a20094065801502ae00744af4015802a08640274015977e0bc4097801d002a10fc0d98c931cca2ed2012c447090e141427d807b03b2002c0534013818a088c05384df001706840e140099876063c6034001800214d400980070016009406688bb1aca17fc5ef800f006638940ae81c701ae354c0148009187206d4685830300fa0d44324832f16b23572014cbdf1aca354c181822a8027000429a8007004a392c50088bb12de257c0058025019a001c0098e25005211ec4b84029963e355461d845109960cbc2528d5e8027071c0058025019a00045d280d700e607041ba838306a20c3c6cf8dc7008e01a41208a748017002c00082570a0201fa005c013004a012c283800b1c4a112424884670051002e025850703aa125401281410026000401f82b900ea002c6d5844b0012124410f846708ca0d3401b83270352159c6f0400b80aa01440058bf717ce0cec5d04075804a22ea02ac80110420934324403f80962a42005c1e7007e014406b8bf717422eec0058bce80a3079c02a807504b201544a0404b80960b4c7128013004a20940f7895f0c922b340b880d506762f9a025c0251176) (q (ReplayFast.packedGroup 5 0x232a02dc007122e37ec33986af001220446db805b06c60dd41cd890a80bf0f3c710400b800e00a400588e680bb11e4489405b8a5a00ba02cc9a31111015e442803f110d015648a803f121d014e47a8003007e23ca028c0090826000201cc26f000100c609d8038805f00c4017404f83e62e7a018c9a3123100be4748007123a24644908009102a04ec48084b5173e134c1aa8908803f204c40a847910110066432801906b6214a00cc847000e219c1aa885f09a600bc00f8e5310d2194c3728679137e0062017c00710ce0d5442f84d3006221ac0178b5308f221a42f580270806218c1e7804e806314e4000871b038e00c4138404f8bb60ad4084404d896a1764027899709de16bc026404f8b6616c43758174809b37f42c7402d823600b2021c20d000100fe1ee803e8083010c020404b902e204c25a880a8063159401885250a560822023c153102e0974475401f800e22844518883112e178400487fd003e19d436c835b113206941aa889c8063167c2cd8030807f08f42dc85b7007d01162818060802b095c00a404384ae0912020c257012100c612b8030807f390c1ba8c36807b00fc0e288de80772c544f3403984ba2ab2017c1390012211a014c0070012204a009c01311f5007e09d801e804f0f7413a40238b861b1a010c00904d5007e12c82b2802f097400b401598de00a2008c1a311c2202c12788c8801f26f409d8864801b098c00a400b81c22432004c499001602b40048e3301da031c0994009801602b4076820d0072002c05680ed001e38cc063803d17a60fb413680c507d2047c00381c71ba60a540da81e504e607a400681c30dce367c0088341004e254c49780090de6066c0f5801f03da008a005c00b0001007e3798871003d002e010800b134612f2010c00b0166038c05882a7038e034c010815f04d9009e0e9803b005e04b401386be801711dc005401f80ae007c10881610335003e07380c70a3a003a005c20d01ce031c7078039007a0a740fd8ddd00150086149827f0206041413d80211341002e0e3800b016900b612b802c80230774031811508420c84008403f838a094201dcb73019e020c5b94039871e03b41c4838f1c1e16b4106829d071e14b470780f70a7209b201ac91711fa12d448d403393820f444de402b821e246a008c011011100a604d8030804f011433e402586c6048200ec47909e61b7413240178eb6005a009cd91123d003e0fc81e10186039a004c18300122e8c17f8b9c80130c041828c48800b176c366400391f220241d888f08003000400180270a06000e0098001004a004c00280030082001c00488b5117e2b3c007857b1c16) (ReplayFast.packedGroup 4 0xc0068998802f005c002802e802f005c147891e802f0a2c014825d0ab200244668e470ce619c437686cb11fe000c1a28109122e0ecc1ad8052800b0014000401381a200e2002c239122e0d5448388ff000a1aec2f58e530dbe009c445891f01ea244a002c029027619e415985db122e01dc48f40038056000c0008291001214b413840038006246c00180070012204448b803511ca04ec5cf85b10009000e004800700560d6c729802f0006247c40b88eb11f6004c00b40038056394c01783cf06b6002400383d10036007c01e825d003a00fc01886730dda011c47888f70006150c6d24047806219cc3578479121a069c17e80be803b0174479401b9ca600bc1ad8009000e006c4798913101e238c00bc3b3002d006e729802f06b60024003803f02020134023880d009620242a183ad003a006c04a401d803a00a2023c5d70062097402386730cea23c448686ed0db20ecc25a8e4c809b001c00488e7003600bc04a804c808f0ec42a1816a80570164015800700120d6c02383d107ae221c02b888b0ff621fc4408027075e028400b802e808f0164015835b0012001c447881711d60f4c09b891500aa009c01785430762011c0098a3680b3016402f83cf022600244088137000e245c47288bb1bf601bc33b862b00b603bc08880990a72))) (q (ReplayFast.packedGroup 3 0x1400389e7006612dc5cf85b102890036001801b12bd0016001804300362642001c0010086008400b8499000a001c00d89fd008a010c2a781c7000600341138bc50ada0a5400a8023006d00560ce8014801b010c02440058086002413582250091000e00d8009000e2394408891b000600340024013812e006c01680bb002500762968050803701442f58de302bd005e0048412802700240038019001e037c3118673007626f2006c13b009d002e02086c8800b239c006888b0052002448b800506b600bc0e488f70026002c4d1803f123e244c0128dbc801b00341f58916801b005c46e80290276247c2ba891f11fe) (q (ReplayFast.packedGroup 2 0x4021800900210006021829d0006006c0048007001e00041e789bd001a27aa000c04301e2000c00980430006006c0048015000a0de414a84f91caa16241ba817313920d4400080211b5e002a00ac003003627aa002c0090036000c0078007000a26f4006c9e713fa013a002c00d0012006c001800f0032) (ReplayFast.packedGroup 0 0x1d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20865 : (runProg 6 (evenMask 217) (s20865,get4 s20865 0) p20865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h48 h72 h84 h86 h88 h94 h96 h102 h104 h106 h108 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4921 u84 84) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u122 (R u94 Z1321 94) 122),Z5882,(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨(R u104 Z2494 104),(R (R Z6896 u70 70) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3327⟩,⟨⟨(R u1 Z411 1),(R Z5063 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1482 94),Z6136,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2668,Z7105,Z2668,Z2668⟩,Z3635⟩,⟨⟨(R u79 Z648 79),(R (R Z5283 u84 84) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1833,Z6340,Z1833,Z1833⟩,⟨(R u88 Z2898 88),(R Z7390 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3877⟩,⟨⟨Z973,Z5519,Z973,Z973⟩,⟨(R u106 Z2169 106),(R Z6674 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3154 127),Z7764,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4943 u86 86) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1366,(R Z5992 u68 68),Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R Z6936 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R Z484 u42 42),(R (R Z5161 u48 48) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6194,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2727 113),Z7192,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),(R Z5312 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z6442,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7481 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4104⟩,⟨⟨Z1065,Z5584,Z1065,Z1065⟩,⟨Z2235,(R (R (R Z6726 u68 68) u70 70) u108 108),Z2235,Z2235⟩,(R u94 Z3218 94),Z4508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4992,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R Z6032 u70 70),Z1399,Z1399⟩,⟨(R u49 Z2548 49),(R Z6993 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3498⟩,⟨⟨(R u15 Z531 15),(R (R Z5207 u84 84) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6234,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2778,Z7236,Z2778,Z2778⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5363 u86 86) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,⟨(R u63 Z3019 63),Z7599,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4212 u84 84) u96 96)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5743 u48 48) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2326,(R Z6767 u68 68),Z2326,Z2326⟩,(R u127 Z3253 127),Z4580⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5023 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1416,(R Z6080 u70 70),Z1416,Z1416⟩,⟨(R u113 Z2621 113),(R (R Z7029 u70 70) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨Z590,(R (R (R Z5259 u84 84) u96 96) u102 102),Z590,Z590⟩,⟨Z1789,Z6286,Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z7285 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R Z915 u86 86),(R (R Z5387 u86 86) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6588,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3096,Z7665,Z3096,Z3096⟩,(R Z4276 u86 86)⟩,⟨⟨Z1285,(R (R Z5792 u48 48) u102 102),Z1285,Z1285⟩,⟨(R u106 Z2380 106),(R Z6825 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3273 63),(R Z4680 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4927 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1325 94),(R Z5960 u68 68),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u49 Z2511 49),(R Z6907 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3355⟩,⟨⟨Z429,(R (R Z5069 u48 48) u84 84),Z429,Z429⟩,⟨Z1499,(R Z6152 u108 108),Z1499,Z1499⟩,⟨Z2681,(R Z7132 u108 108),Z2681,Z2681⟩,Z3642⟩,⟨⟨Z669,(R Z5290 u84 84),Z669,Z669⟩,⟨Z1847,Z6409,Z1847,Z1847⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7417,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3881⟩,⟨⟨Z980,(R Z5540 u96 96),Z980,Z980⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z6682 u108 108),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨(R u127 Z3166 127),(R Z7789 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4950 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,(R Z6000 u68 68),Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R Z6943 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨Z496,Z5190,Z496,Z496⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6202,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z7199,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),(R (R Z5323 u48 48) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6458,Z1923,Z1923⟩,⟨(R u122 Z2995 122),Z7570,(R u122 Z2995 122),(R u122 Z2995 122)⟩,Z4116⟩,⟨⟨(R Z1074 u86 86),(R Z5606 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2240 u108 108),(R Z6738 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u122 (R u94 Z3222 94) 122),(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5006 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1403,(R Z6040 u70 70),Z1403,Z1403⟩,⟨(R u113 Z2570 113),(R Z6998 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3517⟩,⟨⟨(R u79 Z545 79),(R (R Z5226 u84 84) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,Z6246,Z1712,Z1712⟩,⟨(R Z2801 u86 86),(R Z7252 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2006 104),Z6548,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3045 127),Z7619,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4220 u84 84) u102 102)⟩,⟨⟨Z1235,(R (R Z5757 u48 48) u102 102),Z1235,Z1235⟩,⟨Z2344,(R Z6781 u68 68),Z2344,Z2344⟩,(R u127 Z3257 127),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5027 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1436,(R Z6090 u70 70),Z1436,Z1436⟩,⟨(R u113 Z2632 113),Z7041,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5266 u84 84) u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨Z2859,Z7320,Z2859,Z2859⟩,Z3858⟩,⟨⟨Z934,(R (R Z5404 u48 48) u86 86),Z934,Z934⟩,⟨Z2099,Z6596,Z2099,Z2099⟩,⟨(R u122 Z3110 122),Z7682,(R u122 Z3110 122),(R u122 Z3110 122)⟩,(R Z4302 u86 86)⟩,⟨⟨Z1290,(R (R Z5812 u48 48) u102 102),Z1290,Z1290⟩,⟨(R u106 Z2387 106),(R Z6846 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3295 127),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4933 u48 48) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u122 Z1329 122),(R Z5968 u68 68),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u49 Z2517 49),(R (R Z6912 u70 70) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3375⟩,⟨⟨(R u65 Z449 65),(R Z5093 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1545 94),Z6170,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2696 u84 84),Z7173,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3651⟩,⟨⟨(R Z692 u30 30),(R (R Z5303 u48 48) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨(R u49 Z2929 49),Z7444,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3886⟩,⟨⟨Z990,(R (R Z5555 u48 48) u102 102),Z990,Z990⟩,⟨(R (R u106 Z2184 106) u108 108),Z6702,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3200 u30 30) u58 58),Z7813,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩,(R Z4454 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4969,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1389,(R (R Z6012 u68 68) u108 108),Z1389,Z1389⟩,⟨(R u113 Z2538 113),(R Z6965 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u106 Z500 106),(R (R Z5196 u84 84) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6214 u108 108),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2745 113),Z7219,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩,⟨⟨(R u79 Z752 79),(R Z5338 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1932,Z6472,Z1932,Z1932⟩,⟨(R u122 (R u106 Z3005 106) 122),Z7588,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,Z4152⟩,⟨⟨Z1086,(R Z5648 u48 48),Z1086,Z1086⟩,⟨Z2252,(R Z6748 u68 68),Z2252,Z2252⟩,(R u63 Z3238 63),(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5011 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z6054 u70 70),Z1407,Z1407⟩,⟨(R u113 Z2574 113),(R Z7006 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3540⟩,⟨⟨Z565,(R Z5235 u84 84),Z565,Z565⟩,⟨(R Z1736 u42 42),Z6264,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7262,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3799⟩,⟨⟨Z885,(R Z5377 u86 86),Z885,Z885⟩,⟨(R u104 (R u72 Z2063 72) 104),Z6558,(R u104 (R u72 Z2063 72) 104),(R u104 (R u72 Z2063 72) 104)⟩,⟨(R u127 Z3056 127),Z7644,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4242 u84 84)⟩,⟨⟨Z1242,Z5762,Z1242,Z1242⟩,⟨Z2356,(R Z6790 u68 68),Z2356,Z2356⟩,(R u127 Z3262 127),(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5042,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1446 u84 84) u96 96),Z6106,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2636 113),Z7055,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R Z5271 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1818,Z6314,Z1818,Z1818⟩,⟨(R Z2881 u24 24),(R Z7338 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3862⟩,⟨⟨Z941,(R (R Z5413 u48 48) u86 86),Z941,Z941⟩,⟨(R Z2107 u42 42),Z6616,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3124,Z7739,Z3124,Z3124⟩,(R Z4334 u102 102)⟩,⟨⟨(R Z1309 u30 30),(R Z5824 u48 48),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2401,(R Z6861 u68 68),Z2401,Z2401⟩,Z3317,(R Z4714 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4938 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R Z5980 u68 68),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨(R u113 Z2526 113),(R Z6917 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3405⟩,⟨⟨Z471,(R Z5148 u102 102),Z471,Z471⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z6182,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2700,(R Z7183 u108 108),Z2700,Z2700⟩,Z3668⟩,⟨⟨(R Z697 u30 30),(R (R Z5308 u48 48) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1894,(R Z6432 u108 108),Z1894,Z1894⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7458,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4084⟩,⟨⟨Z1046,Z5579,Z1046,Z1046⟩,⟨Z2204,(R (R Z6716 u68 68) u70 70),Z2204,Z2204⟩,(R u122 Z3209 122),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4980 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,(R Z6020 u68 68),Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R (R Z6977 u70 70) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨Z506,(R (R Z5202 u84 84) u86 86),Z506,Z506⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6222,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,Z7229,Z2769,Z2769⟩,Z3739⟩,⟨⟨(R u15 Z761 15),(R Z5346 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,Z6482,Z1942,Z1942⟩,⟨(R u122 (R u106 Z3010 106) 122),Z7593,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,(R Z4176 u48 48)⟩,⟨⟨Z1142,(R Z5714 u96 96),Z1142,Z1142⟩,⟨Z2300,(R Z6755 u68 68),Z2300,Z2300⟩,(R u127 Z3249 127),Z4568⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5018,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1411,(R Z6066 u70 70),Z1411,Z1411⟩,⟨Z2594,(R Z7012 u70 70),Z2594,Z2594⟩,Z3566⟩,⟨⟨Z581,(R Z5245 u84 84),Z581,Z581⟩,⟨Z1770,(R Z6276 u108 108),Z1770,Z1770⟩,⟨(R u127 Z2834 127),Z7270,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5381 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2073 104),Z6570,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3071,(R Z7655 u108 108),Z3071,Z3071⟩,(R Z4260 u86 86)⟩,⟨⟨Z1256,(R Z5783 u48 48),Z1256,Z1256⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6819 u68 68),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,(R u63 Z3266 63),(R Z4634 u48 48)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z5052 u48 48),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1478 94),Z6122,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2664,Z7097,Z2664,Z2664⟩,Z3619⟩,⟨⟨(R u15 Z634 15),(R Z5275 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1826,(R Z6330 u108 108),Z1826,Z1826⟩,⟨(R (R Z2885 u24 24) u40 40),Z7359,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3873⟩,⟨⟨(R Z966 u84 84),Z5418,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),(R Z6656 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),Z7746,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4358⟩,⟨⟨Z1317,(R Z5858 u48 48),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6881 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3321,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4923 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1322,Z5887,Z1322,Z1322⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6901 u70 70),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3351⟩,⟨⟨(R u1 Z414 1),(R (R Z5064 u84 84) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6140,Z1490,Z1490⟩,⟨Z2670,Z7115,Z2670,Z2670⟩,Z3637⟩,⟨⟨(R u79 Z656 79),(R (R Z5284 u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1834,Z6344,Z1834,Z1834⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7395,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3878⟩,⟨⟨Z974,Z5530,Z974,Z974⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6676 u108 108),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u127 Z3162 127),Z7766,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4408 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4946 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,(R Z5994 u68 68),Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6937 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3434⟩,⟨⟨Z486,(R Z5162 u102 102),Z486,Z486⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6196,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),Z7193,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),(R Z5313 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),Z6444,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),Z7486,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4106 u48 48)⟩,⟨⟨(R Z1070 u86 86),Z5586,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2236 u108 108),(R (R Z6728 u68 68) u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u94 Z3219 94),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4996,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,(R Z6034 u70 70),Z1400,Z1400⟩,⟨(R u49 Z2551 49),(R Z6995 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3500⟩,⟨⟨(R u79 Z539 79),(R Z5222 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,Z7248,Z2781,Z2781⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),Z6538,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3024 63),Z7601,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4214 u84 84)⟩,⟨⟨(R Z1181 u71 71),(R (R Z5747 u48 48) u96 96),(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨Z2329,(R (R Z6774 u68 68) u108 108),Z2329,Z2329⟩,(R u127 Z3254 127),Z4584⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5024 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1423,(R (R Z6082 u70 70) u108 108),Z1423,Z1423⟩,⟨(R u113 Z2622 113),(R Z7032 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨Z594,(R (R Z5263 u84 84) u96 96),Z594,Z594⟩,⟨Z1791,Z6288,Z1791,Z1791⟩,⟨(R u127 Z2850 127),Z7288,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩,⟨⟨Z917,(R Z5391 u86 86),Z917,Z917⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,⟨(R u122 Z3099 122),(R Z7678 u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨Z1286,(R (R Z5803 u48 48) u102 102),Z1286,Z1286⟩,⟨(R u106 Z2381 106),(R Z6826 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3291 127),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4928 u84 84) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1326 94),(R Z5962 u68 68),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u49 Z2514 49),(R Z6908 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨(R u65 Z440 65),(R Z5070 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1532 94),Z6156,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2687,Z7134,Z2687,Z2687⟩,Z3644⟩,⟨⟨Z671,(R (R Z5299 u48 48) u84 84),Z671,Z671⟩,⟨(R u104 Z1850 104),Z6410,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2912,(R Z7429 u108 108),Z2912,Z2912⟩,Z3882⟩,⟨⟨Z984,Z5545,Z984,Z984⟩,⟨(R u106 Z2180 106),(R Z6684 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3175,Z7794,Z3175,Z3175⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4951 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1377,(R Z6006 u68 68),Z1377,Z1377⟩,⟨(R u113 Z2535 113),(R Z6959 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨Z497,(R (R Z5193 u84 84) u86 86),Z497,Z497⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6204,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z7215,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R Z5327 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,Z6460,Z1929,Z1929⟩,⟨(R u122 Z3002 122),Z7572,(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z4120⟩,⟨⟨Z1075,Z5615,Z1075,Z1075⟩,⟨Z2241,(R Z6739 u68 68),Z2241,Z2241⟩,(R u94 Z3223 94),(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5008 u48 48) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R Z6044 u70 70),Z1404,Z1404⟩,⟨(R u113 Z2571 113),(R Z6999 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3519⟩,⟨⟨(R u79 Z551 79),(R (R Z5231 u48 48) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1733 u42 42),Z6248,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7254,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5372 u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z6550 u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),Z7621,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4232 u84 84)⟩,⟨⟨Z1236,(R Z5758 u102 102),Z1236,Z1236⟩,⟨Z2345,(R Z6783 u68 68),Z2345,Z2345⟩,(R u127 Z3258 127),(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5028 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6092 u70 70),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),Z7044,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5267 u84 84) u96 96),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1814,Z6304,Z1814,Z1814⟩,⟨Z2860,Z7322,Z2860,Z2860⟩,Z3859⟩,⟨⟨Z936,(R Z5406 u86 86),Z936,Z936⟩,⟨Z2102,Z6608,Z2102,Z2102⟩,⟨(R u122 Z3112 122),Z7685,(R u122 Z3112 122),(R u122 Z3112 122)⟩,(R Z4328 u96 96)⟩,⟨⟨Z1291,(R (R Z5813 u48 48) u102 102),Z1291,Z1291⟩,⟨Z2390,(R (R Z6851 u68 68) u108 108),Z2390,Z2390⟩,(R u127 Z3296 127),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4934 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u122 Z1330 122),(R Z5970 u68 68),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u49 Z2518 49),(R Z6913 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3376⟩,⟨⟨(R u65 Z450 65),Z5113,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z6172,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R Z2697 u84 84),Z7176,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3661⟩,⟨⟨(R Z694 u30 30),(R Z5304 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1873,Z6416,Z1873,Z1873⟩,⟨(R u49 Z2930 49),Z7447,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4052⟩,⟨⟨(R Z992 u24 24),(R Z5557 u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨(R Z3201 u30 30),(R Z7846 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4456 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4970 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R Z6014 u68 68),Z1390,Z1390⟩,⟨(R u113 Z2539 113),(R Z6972 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3467⟩,⟨⟨(R u106 Z501 106),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1629 u30 30),(R Z6216 u108 108),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2750,Z7221,Z2750,Z2750⟩,Z3729⟩,⟨⟨(R u79 Z753 79),(R Z5340 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,(R Z6474 u108 108),Z1933,Z1933⟩,⟨(R u122 Z3006 122),Z7589,(R u122 Z3006 122),(R u122 Z3006 122)⟩,(R Z4156 u102 102)⟩,⟨⟨Z1095,(R (R Z5676 u48 48) u102 102),Z1095,Z1095⟩,⟨Z2262,(R Z6749 u68 68),Z2262,Z2262⟩,(R u63 Z3241 63),(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5012 u102 102),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1408,(R Z6056 u70 70),Z1408,Z1408⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z7007 u70 70),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3542⟩,⟨⟨Z577,(R (R Z5236 u84 84) u96 96),Z577,Z577⟩,⟨(R Z1737 u42 42),Z6270,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2814 63),Z7263,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3810⟩,⟨⟨Z887,(R (R Z5378 u48 48) u86 86),Z887,Z887⟩,⟨(R u104 Z2064 104),Z6560,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R Z7647 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4252 u84 84)⟩,⟨⟨Z1247,Z5774,Z1247,Z1247⟩,⟨Z2357,(R Z6791 u68 68),Z2357,Z2357⟩,(R u127 Z3263 127),(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5043 u48 48),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1447,Z6108,Z1447,Z1447⟩,⟨Z2645,Z7069,Z2645,Z2645⟩,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z5272 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1820,Z6316,Z1820,Z1820⟩,⟨(R (R Z2882 u24 24) u40 40),Z7340,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3864⟩,⟨⟨Z960,(R (R Z5414 u48 48) u86 86),Z960,Z960⟩,⟨(R Z2108 u42 42),Z6620,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),Z7742,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4336 u102 102)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5833 u48 48),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6869 u68 68) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318,(R Z4716 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4939 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u122 Z1334 122),(R Z5982 u68 68),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u113 Z2527 113),(R Z6920 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3412⟩,⟨⟨Z480,(R Z5153 u48 48),Z480,Z480⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6184,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2706 49),Z7185,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3670⟩,⟨⟨(R u94 Z703 94),(R (R Z5309 u48 48) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1896,Z6436,Z1896,Z1896⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7459,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4086 u102 102)⟩,⟨⟨Z1048,(R Z5581 u48 48),Z1048,Z1048⟩,⟨Z2212,(R (R Z6719 u68 68) u70 70),Z2212,Z2212⟩,(R u122 (R u94 Z3210 94) 122),Z4476⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4981,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1395,(R Z6022 u68 68),Z1395,Z1395⟩,⟨(R u49 Z2544 49),(R Z6979 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3493⟩,⟨⟨Z512,(R (R (R Z5204 u48 48) u84 84) u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z7232,Z2773,Z2773⟩,Z3741⟩,⟨⟨(R u15 Z764 15),(R (R Z5348 u48 48) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1943,Z6484,Z1943,Z1943⟩,⟨(R u122 (R u106 Z3011 106) 122),Z7594,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,Z4184⟩,⟨⟨(R Z1154 u24 24),(R Z5715 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,(R (R Z6759 u68 68) u108 108),Z2317,Z2317⟩,(R u127 Z3250 127),Z4572⟩⟩,⟨⟨⟨Z165,Z5019,Z165,Z165⟩,⟨Z1412,(R Z6068 u70 70),Z1412,Z1412⟩,⟨(R u49 Z2597 49),(R Z7014 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨Z583,(R (R Z5254 u48 48) u84 84),Z583,Z583⟩,⟨Z1783,Z6280,Z1783,Z1783⟩,⟨(R u127 Z2837 127),(R Z7278 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5382 u86 86) u102 102),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6572,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z3091,Z7657,Z3091,Z3091⟩,(R Z4263 u86 86)⟩,⟨⟨Z1262,(R Z5784 u48 48),Z1262,Z1262⟩,⟨(R Z2373 u42 42),(R Z6820 u68 68),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3268 63),(R Z4636 u48 48)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5053 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1479 94),Z6124,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2665,Z7098,Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u79 Z645 79),(R Z5276 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1827,(R Z6332 u108 108),Z1827,Z1827⟩,⟨(R u88 Z2892 88),Z7367,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3874⟩,⟨⟨(R Z967 u84 84),(R Z5434 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z6660,Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z7757,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4384⟩,⟨⟨(R u122 Z1318 122),(R Z5869 u48 48),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6888 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324,(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4924 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u122 Z1323 122),(R Z5935 u108 108),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u49 Z2509 49),(R Z6904 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u1 Z415 1),(R Z5067 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,Z6148,Z1492,Z1492⟩,⟨Z2671,Z7116,Z2671,Z2671⟩,Z3639⟩,⟨⟨(R u79 Z658 79),(R (R Z5288 u48 48) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1838,Z6402,Z1838,Z1838⟩,⟨(R u88 Z2903 88),Z7411,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3879⟩,⟨⟨Z978,(R (R Z5533 u96 96) u102 102),Z978,Z978⟩,⟨(R u106 Z2171 106),(R Z6678 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3163 127),Z7774,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4412⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4948 u48 48) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1370,(R Z5996 u68 68),Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z6940 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩,⟨⟨Z488,(R Z5179 u48 48),Z488,Z488⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6198,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7197 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨(R u15 Z728 15),(R Z5314 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),Z6454,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 Z2992 122),Z7568,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4108 u48 48)⟩,⟨⟨(R Z1071 u86 86),(R Z5589 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2237 u108 108),(R (R Z6729 u68 68) u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u122 Z3220 122),(R (R Z4518 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5002 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,(R Z6036 u70 70),Z1401,Z1401⟩,⟨(R u113 Z2568 113),(R (R Z6996 u70 70) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3505⟩,⟨⟨(R u79 Z543 79),(R (R Z5224 u84 84) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,Z7249,Z2790,Z2790⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5369 u48 48) u86 86) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2002 u40 40),Z6540,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3025 63),Z7606,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4216 u84 84)⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),(R (R Z5748 u48 48) u96 96),(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,⟨Z2330,(R Z6776 u68 68),Z2330,Z2330⟩,(R u127 Z3255 127),Z4588⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5025 u48 48) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1424,(R (R Z6084 u70 70) u108 108),Z1424,Z1424⟩,⟨(R u113 Z2623 113),(R Z7034 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3585⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z5264 u48 48) u84 84) u96 96),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨(R u127 Z2852 127),Z7290,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩,⟨⟨Z922,(R Z5392 u86 86),Z922,Z922⟩,⟨Z2095,Z6592,Z2095,Z2095⟩,⟨(R u122 Z3101 122),(R Z7679 u108 108),(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R (R Z4298 u48 48) u86 86)⟩,⟨⟨Z1287,(R (R Z5807 u48 48) u102 102),Z1287,Z1287⟩,⟨Z2384,(R Z6827 u68 68),Z2384,Z2384⟩,(R u127 Z3292 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4931 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R Z5964 u68 68),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨(R u49 Z2515 49),(R Z6909 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u65 Z446 65),(R Z5071 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1533 94),Z6160,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2690,Z7142,Z2690,Z2690⟩,Z3647⟩,⟨⟨Z682,(R Z5300 u84 84),Z682,Z682⟩,⟨(R u104 Z1856 104),Z6411,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2926 49),Z7431,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3884⟩,⟨⟨Z985,(R Z5547 u48 48),Z985,Z985⟩,⟨(R u122 (R u106 Z2181 106) 122),Z6692,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3177,Z7806,Z3177,Z3177⟩,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4960,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1381,(R Z6008 u68 68),Z1381,Z1381⟩,⟨(R u113 Z2536 113),(R Z6961 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3458⟩,⟨⟨(R u106 Z498 106),(R (R Z5194 u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6210,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7217,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨(R u79 Z749 79),(R (R Z5329 u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,Z6464,Z1930,Z1930⟩,⟨(R u122 (R u106 Z3003 106) 122),Z7575,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,Z4140⟩,⟨⟨Z1082,(R (R Z5621 u48 48) u102 102),Z1082,Z1082⟩,⟨Z2250,(R Z6745 u68 68),Z2250,Z2250⟩,(R u63 Z3234 63),(R (R Z4538 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5009 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1405,(R Z6050 u70 70),Z1405,Z1405⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z7001 u70 70),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3524⟩,⟨⟨(R u79 Z555 79),(R Z5232 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1734 u42 42),Z6256,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7255,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3793⟩,⟨⟨Z864,(R (R Z5373 u86 86) u102 102),Z864,Z864⟩,⟨(R Z2029 u71 71),(R Z6552 u108 108),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u127 Z3050 127),(R Z7623 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4238 u48 48) u84 84)⟩,⟨⟨Z1239,(R Z5759 u102 102),Z1239,Z1239⟩,⟨Z2347,(R Z6784 u68 68),Z2347,Z2347⟩,(R u127 Z3259 127),(R (R Z4606 u48 48) u102 102)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5030,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6096 u70 70),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),Z7047,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5268 u84 84) u102 102),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1815,Z6310,Z1815,Z1815⟩,⟨Z2870,Z7326,Z2870,Z2870⟩,Z3860⟩,⟨⟨Z937,(R (R Z5408 u48 48) u86 86),Z937,Z937⟩,⟨(R Z2104 u42 42),(R Z6610 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3115,Z7733,Z3115,Z3115⟩,Z4330⟩,⟨⟨Z1296,(R Z5814 u102 102),Z1296,Z1296⟩,⟨(R u106 Z2393 106),(R Z6854 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3298 127),(R Z4710 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4935 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1331 94),(R Z5972 u68 68),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u49 Z2524 49),(R Z6914 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨(R u65 Z452 65),(R Z5118 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z6174,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R Z2698 u84 84),Z7178,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3665⟩,⟨⟨(R Z695 u30 30),(R Z5306 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1875,Z6420,Z1875,Z1875⟩,⟨(R u49 Z2932 49),Z7450,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4068⟩,⟨⟨Z1025,(R Z5573 u48 48),Z1025,Z1025⟩,⟨Z2191,(R (R Z6713 u68 68) u70 70),Z2191,Z2191⟩,(R (R Z3203 u30 30) u58 58),Z4464⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4975 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1392,(R Z6016 u68 68),Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R Z6973 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u106 Z504 106),(R (R Z5198 u84 84) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6218,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2767,(R Z7222 u108 108),Z2767,Z2767⟩,Z3735⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R Z5341 u86 86) u96 96),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨Z1934,(R Z6476 u108 108),Z1934,Z1934⟩,⟨(R u122 (R u106 Z3007 106) 122),Z7591,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,Z4168⟩,⟨⟨Z1129,(R Z5702 u48 48),Z1129,Z1129⟩,⟨(R Z2266 u42 42),(R Z6752 u68 68),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u63 Z3247 63),(R Z4556 u102 102)⟩⟩,⟨⟨⟨Z161,Z5015,Z161,Z161⟩,⟨Z1409,(R Z6062 u70 70),Z1409,Z1409⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z7010 u70 70),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3553⟩,⟨⟨Z579,(R Z5237 u84 84),Z579,Z579⟩,⟨(R Z1761 u102 102),Z6272,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2815 63),Z7266,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩,⟨⟨Z888,(R Z5379 u86 86),Z888,Z888⟩,⟨(R u104 (R u72 Z2065 72) 104),Z6562,(R u104 (R u72 Z2065 72) 104),(R u104 (R u72 Z2065 72) 104)⟩,⟨(R u127 Z3061 127),Z7649,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4254 u86 86)⟩,⟨⟨Z1251,(R Z5775 u48 48),Z1251,Z1251⟩,⟨Z2358,(R Z6808 u68 68),Z2358,Z2358⟩,Z3264,(R Z4620 u102 102)⟩⟩,⟨⟨⟨Z272,(R Z5047 u48 48),Z272,Z272⟩,⟨(R Z1470 u30 30),Z6112,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2647,Z7070,Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u15 Z630 15),(R (R Z5273 u48 48) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1821,Z6320,Z1821,Z1821⟩,⟨(R (R Z2883 u24 24) u40 40),Z7341,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3866⟩,⟨⟨(R Z964 u84 84),(R Z5415 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),Z6624,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R Z7743 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4354 u48 48)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z5853 u48 48),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6875 u68 68) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3319,(R Z4720 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4941 u86 86) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,(R Z5984 u68 68),Z1343,Z1343⟩,⟨(R u113 Z2528 113),(R (R Z6927 u70 70) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3417⟩,⟨⟨(R Z481 u42 42),(R Z5157 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z6186,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2707 49),Z7186,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3677⟩,⟨⟨(R u94 Z716 94),(R Z5310 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1911,Z6438,Z1911,Z1911⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7466,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z4088 u102 102)⟩,⟨⟨Z1063,(R Z5582 u48 48),Z1063,Z1063⟩,⟨Z2214,(R (R Z6721 u68 68) u70 70),Z2214,Z2214⟩,(R u94 Z3212 94),Z4492⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z4987 u48 48),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1396,(R Z6024 u68 68),Z1396,Z1396⟩,⟨(R u49 Z2545 49),(R Z6980 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3495⟩,⟨⟨(R u15 Z518 15),(R (R Z5205 u84 84) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6226,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,(R Z7233 u108 108),Z2774,Z2774⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,Z6488,Z1944,Z1944⟩,⟨(R u122 Z3013 122),Z7595,(R u122 Z3013 122),(R u122 Z3013 122)⟩,Z4188⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z5721 u48 48) u96 96) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,(R Z6761 u68 68),Z2318,Z2318⟩,(R u127 Z3251 127),(R Z4574 u48 48)⟩⟩,⟨⟨⟨Z194,Z5020,Z194,Z194⟩,⟨Z1413,(R Z6072 u70 70),Z1413,Z1413⟩,⟨(R u49 Z2598 49),(R Z7025 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3574⟩,⟨⟨Z585,(R Z5255 u84 84),Z585,Z585⟩,⟨Z1787,Z6282,Z1787,Z1787⟩,⟨(R u127 Z2846 127),(R Z7283 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5384 u86 86) u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 (R u72 Z2075 72) 104),Z6580,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R Z3093 u58 58),(R Z7662 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨Z1282,(R Z5785 u48 48),Z1282,Z1282⟩,⟨(R u106 Z2375 106),(R Z6821 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3269 63),Z4644⟩⟩,⟨⟨⟨Z406,Z5054,Z406,Z406⟩,⟨(R u94 Z1480 94),Z6130,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2666,Z7101,Z2666,Z2666⟩,Z3632⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5281 u48 48) u84 84) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1828,Z6336,Z1828,Z1828⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7375,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3875⟩,⟨⟨Z969,Z5509,Z969,Z969⟩,⟨(R u106 Z2167 106),Z6664,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3152 127),(R Z7760 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4388 u102 102)⟩,⟨⟨(R u94 Z1319 94),(R Z5870 u48 48),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6889 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325,(R Z4912 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4926 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u122 Z1324 122),(R (R Z5956 u68 68) u70 70),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u49 Z2510 49),(R Z6905 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨(R u1 Z426 1),(R Z5068 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,(R Z6150 u108 108),Z1493,Z1493⟩,⟨Z2679,Z7128,Z2679,Z2679⟩,Z3641⟩,⟨⟨(R u79 Z660 79),(R Z5289 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1845 104),Z6404,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7413,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3880⟩,⟨⟨Z979,(R (R Z5538 u48 48) u96 96),Z979,Z979⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z6680 u108 108),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u127 Z3165 127),(R Z7788 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4949 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R Z5998 u68 68),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R (R Z6941 u70 70) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u106 Z489 106),(R Z5187 u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6200,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),Z7198,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩,⟨⟨(R u15 Z732 15),(R Z5315 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),Z6456,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u106 Z2994 106) 122),Z7569,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,Z4112⟩,⟨⟨(R Z1072 u86 86),(R Z5598 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2238 u108 108),(R Z6731 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u122 (R u94 Z3221 94) 122),(R (R Z4520 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5003 u96 96) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1402,(R Z6038 u70 70),Z1402,Z1402⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6997 u70 70),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3510⟩,⟨⟨(R u79 Z544 79),(R Z5225 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),Z7251,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3769⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5370 u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2004 104),Z6546,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3037 63),Z7608,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5750 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2343,(R Z6777 u68 68),Z2343,Z2343⟩,(R u127 Z3256 127),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5026 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1430,(R Z6088 u70 70),Z1430,Z1430⟩,⟨(R u113 Z2624 113),Z7040,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5265 u84 84) u96 96),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨Z2855,Z7304,Z2855,Z2855⟩,Z3854⟩,⟨⟨Z923,(R (R Z5393 u48 48) u86 86),Z923,Z923⟩,⟨Z2096,Z6594,Z2096,Z2096⟩,⟨(R u122 Z3108 122),(R Z7680 u108 108),(R u122 Z3108 122),(R u122 Z3108 122)⟩,(R (R Z4300 u48 48) u86 86)⟩,⟨⟨Z1288,(R (R Z5811 u48 48) u102 102),Z1288,Z1288⟩,⟨(R u106 Z2386 106),(R (R Z6843 u68 68) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3293 127),(R Z4696 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4932 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1328,(R Z5966 u68 68),Z1328,Z1328⟩,⟨(R u49 Z2516 49),(R Z6911 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3372⟩,⟨⟨(R u65 Z447 65),(R Z5072 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1536 94),Z6164,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2695 u84 84),(R Z7165 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3649⟩,⟨⟨Z689,(R Z5302 u84 84),Z689,Z689⟩,⟨(R (R Z1868 u68 68) u108 108),Z6412,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2927 49),Z7432,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3885⟩,⟨⟨Z986,Z5549,Z986,Z986⟩,⟨(R u122 (R u106 Z2182 106) 122),Z6696,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z7810 u108 108),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4968 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1388,(R (R Z6010 u68 68) u108 108),Z1388,Z1388⟩,⟨(R u113 Z2537 113),(R Z6962 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462⟩,⟨⟨Z499,(R (R Z5195 u84 84) u86 86),Z499,Z499⟩,⟨(R (R Z1627 u24 24) u30 30),Z6212,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2744 113),Z7218,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩,⟨⟨(R u79 Z750 79),(R (R Z5336 u48 48) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z6470,Z1931,Z1931⟩,⟨(R u122 Z3004 122),Z7576,(R u122 Z3004 122),(R u122 Z3004 122)⟩,(R Z4148 u96 96)⟩,⟨⟨Z1083,(R Z5647 u48 48),Z1083,Z1083⟩,⟨Z2251,(R Z6746 u68 68),Z2251,Z2251⟩,(R u63 Z3237 63),(R (R Z4540 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5010 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1406,(R Z6052 u70 70),Z1406,Z1406⟩,⟨(R u113 Z2573 113),(R Z7003 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3525⟩,⟨⟨(R u79 Z557 79),(R Z5233 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1735,Z6260,Z1735,Z1735⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7260 u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3794⟩,⟨⟨Z875,(R Z5376 u86 86),Z875,Z875⟩,⟨(R u104 Z2062 104),Z6556,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3051 127),Z7643,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4240 u48 48) u84 84)⟩,⟨⟨Z1241,(R Z5760 u102 102),Z1241,Z1241⟩,⟨Z2348,(R (R Z6788 u68 68) u108 108),Z2348,Z2348⟩,(R u127 Z3261 127),(R (R Z4608 u48 48) u102 102)⟩⟩,⟨⟨⟨Z267,Z5034,Z267,Z267⟩,⟨(R (R Z1445 u84 84) u96 96),Z6104,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2635 113),(R Z7048 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨Z618,(R Z5269 u84 84),Z618,Z618⟩,⟨Z1817,Z6312,Z1817,Z1817⟩,⟨(R Z2880 u40 40),Z7333,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩,⟨⟨Z940,(R (R Z5412 u48 48) u86 86),Z940,Z940⟩,⟨(R Z2105 u42 42),(R Z6612 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3122 u108 108),(R Z7736 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4332⟩,⟨⟨Z1302,(R Z5816 u102 102),Z1302,Z1302⟩,⟨(R Z2398 u102 102),(R Z6860 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R Z3316 u96 96),(R Z4712 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4936 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R Z5978 u68 68),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨(R u113 Z2525 113),(R Z6915 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨Z459,(R (R Z5139 u96 96) u102 102),Z459,Z459⟩,⟨(R (R u94 Z1549 94) u96 96),Z6176,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R Z2699 u84 84),Z7179,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3666⟩,⟨⟨(R Z696 u30 30),(R (R Z5307 u48 48) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1885,(R Z6430 u108 108),Z1885,Z1885⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7451,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z4072⟩,⟨⟨Z1037,(R Z5577 u48 48),Z1037,Z1037⟩,⟨Z2198,(R (R Z6714 u68 68) u70 70),Z2198,Z2198⟩,(R u122 Z3208 122),Z4468⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4977,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,(R Z6018 u68 68),Z1393,Z1393⟩,⟨Z2541,(R Z6974 u70 70),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1659,Z6220,Z1659,Z1659⟩,⟨Z2768,Z7228,Z2768,Z2768⟩,Z3738⟩,⟨⟨(R u15 Z759 15),(R Z5342 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,Z6480,Z1941,Z1941⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z7592 u108 108),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,Z4172⟩,⟨⟨Z1141,(R (R Z5713 u48 48) u96 96),Z1141,Z1141⟩,⟨Z2295,(R Z6754 u68 68),Z2295,Z2295⟩,(R u127 Z3248 127),Z4560⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5017 u48 48),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1410,(R Z6064 u70 70),Z1410,Z1410⟩,⟨(R u113 Z2577 113),(R (R Z7011 u70 70) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3564⟩,⟨⟨Z580,(R (R Z5243 u48 48) u84 84),Z580,Z580⟩,⟨Z1765,(R Z6274 u108 108),Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z7267 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩,⟨⟨Z889,(R Z5380 u86 86),Z889,Z889⟩,⟨(R u104 (R u72 Z2066 72) 104),Z6564,(R u104 (R u72 Z2066 72) 104),(R u104 (R u72 Z2066 72) 104)⟩,⟨(R u127 Z3063 127),Z7650,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4259 u86 86)⟩,⟨⟨Z1254,(R Z5779 u48 48),Z1254,Z1254⟩,⟨Z2368,(R Z6814 u68 68),Z2368,Z2368⟩,(R u63 Z3265 63),Z4628⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5051 u48 48),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1471 u30 30),Z6120,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2656,Z7095,Z2656,Z2656⟩,Z3618⟩,⟨⟨(R u15 Z631 15),(R Z5274 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1822,Z6328,Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u40 40),Z7353,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3868⟩,⟨⟨(R Z965 u84 84),(R Z5417 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R Z6654 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3136 63),Z7744,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4356 u48 48)⟩,⟨⟨(R u94 Z1315 94),(R Z5857 u48 48),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6876 u68 68) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3320,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4942 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1364,(R Z5990 u68 68),Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z6934 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3418⟩,⟨⟨(R Z483 u42 42),(R Z5160 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z7190,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z5311 u84 84),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1912,Z6440,Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z7477,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4092⟩,⟨⟨Z1064,(R Z5583 u48 48),Z1064,Z1064⟩,⟨Z2230,(R (R Z6722 u68 68) u70 70),Z2230,Z2230⟩,(R u122 (R u94 Z3216 94) 122),(R Z4500 u48 48)⟩⟩,⟨⟨⟨Z88,Z4989,Z88,Z88⟩,⟨Z1398,(R Z6030 u70 70),Z1398,Z1398⟩,⟨(R u49 Z2547 49),(R Z6992 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u15 Z519 15),(R (R Z5206 u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2776,Z7235,Z2776,Z2776⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5359 u48 48) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1948 u40 40),Z6534,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3018,Z7597,Z3018,Z3018⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u88 Z1159 88),(R (R Z5723 u96 96) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2319,(R Z6762 u68 68),Z2319,Z2319⟩,(R u127 Z3252 127),(R Z4576 u48 48)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5021 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1414,(R Z6078 u70 70),Z1414,Z1414⟩,⟨(R u49 Z2610 49),(R (R Z7028 u70 70) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨Z588,(R (R Z5258 u84 84) u96 96),Z588,Z588⟩,⟨Z1788,Z6284,Z1788,Z1788⟩,⟨(R u127 Z2847 127),(R Z7284 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5386 u48 48) u86 86) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z6584 u108 108),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R Z3094 u58 58),Z7664,(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4274 u86 86)⟩,⟨⟨Z1283,Z5787,Z1283,Z1283⟩,⟨Z2378,(R (R Z6824 u68 68) u108 108),Z2378,Z2378⟩,(R u63 Z3271 63),Z4676⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5062 u84 84) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1481 94),Z6132,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2667,Z7103,Z2667,Z2667⟩,Z3633⟩,⟨⟨(R u79 Z647 79),(R (R Z5282 u84 84) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1832,Z6338,Z1832,Z1832⟩,⟨(R u104 Z2897 104),(R Z7389 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3876⟩,⟨⟨Z972,(R Z5510 u96 96),Z972,Z972⟩,⟨(R u122 (R u106 Z2168 106) 122),Z6668,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u127 Z3153 127),(R Z7761 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4400⟩,⟨⟨(R u94 Z1320 94),Z5872,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6892 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326,(R Z4917 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20865 ok20865)
