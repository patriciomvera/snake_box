import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8707836081472738623544) (lf 57349)) (node (lf 31338833174537) (lf 1080987066072694880) (lf 31338833174537) (lf 31338833174537)) (node (lf 1843401) (lf 74774576095240) (lf 1843401) (lf 1843401)) (node (lf 7449731119) (lf 972854491231715340) (lf 7449731119) (lf 7449731119))) (node (node (lf 900803498022609028) (lf 3457393) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93696104730989123407757334) (lf 95660598984744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441666201) (lf 1004421475300212774) (lf 119311441666201) (lf 119311441666201)) (node (lf 66528440393817) (lf 1044912087149379596) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422773267) (lf 1134990678645768208) (lf 3422773267) (lf 3422773267)) (node (lf 16980091067) (lf 117661166649388) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 1062957271447494724) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 127551134302228) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 1134992878205894684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107668906183) (lf 8265105220901695832128) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 972852292208459784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 909820591002435626) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3162451) (lf 7453376421863937851452) (lf 1204363)) (node (lf 128655344124075) (lf 783712100156801052) (lf 128655344124075) (lf 128655344124075)) (node (lf 14698602707) (lf 945832893937762316) (lf 14698602707) (lf 14698602707)) (node (lf 1657395039200723048) (lf 7231889365801174908940) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023593) (lf 1135007169977434152) (lf 66524816023593) (lf 66524816023593)) (node (lf 50033349713947) (lf 1004403883919212594) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956054201) (lf 1044928579017981972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268893319) (lf 1080943082922639376) (lf 10268893319) (lf 10268893319)) (node (lf 11806208975238779568160) (lf 1117012562409111596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 972888576562495562) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 7231952430489609371686) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 117657945423916) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 1080983770759037018) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9150666052579048063176) (lf 7969759126551875895304) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522847) (lf 7453331380370105925682) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 990895279899902012) (lf 2617319431)) (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 105015977410580) (lf 1761367) (lf 1761367)) (node (lf 8255332435) (lf 7231952416195958210572) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 131951596798019) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 1135020364117164072) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 1004410481391730744) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 972878680487821332) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878685320454294) (lf 8855274904083629555728) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1614019) (lf 900822192269770806) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1062968266563772504) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8560262118987189125158) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 109963646271546) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 8855419057754612645974) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 8560262125584258891826) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541129293829) (lf 3309923) (lf 990899677946413124) (lf 22541129293829)) (node (lf 12550856883) (lf 1117002669220626460) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 129757338238996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 7969876222341210996748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 1008923977362178134) (lf 1187983) (lf 1187983)) (node (lf 35738222026797) (lf 1080963973643681836) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 1044957721713770556) (lf 1843421) (lf 1843421)) (node (lf 68726792364093) (lf 1044942872669356052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 9150593946049359642640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 1117002671233892410) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 6567671468958578475016) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7748461266753439596586) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 136352864862328) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 630578720997998600) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314407980) (lf 909801899304763400) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522875) (lf 7453367412465659838520) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 990893080876646456) (lf 548869)) (node (lf 1333096278779019272) (lf 1135039057694261360) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1843345) (lf 860278797688422412) (lf 1843345) (lf 1843345)) (node (lf 16175194287) (lf 76973598736396) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3178869) (lf 5033385995) (lf 5033385995)) (node (lf 100617327796375) (lf 13422133288) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1044957720237375526) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077785) (lf 828753594659684372) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 6862891436130552741904) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472861) (lf 136352864600108) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313305) (lf 909835982755938374) (lf 70925010313305) (lf 70925010313305)) (node (lf 974959) (lf 7231889380094826070054) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 13423018024) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012101) (lf 963883583377424462) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 74774575480840) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 1044928579823796266) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 7969903270327254335548) (lf 1409359877)) (node (lf 59927477723179) (lf 109961632120860) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698569875) (lf 1044957718492545036) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 765688910251900940) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246859) (lf 3473789) (lf 10537246859) (lf 10537246859)) (node (lf 12416639129) (lf 109964048203816) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 1004410480989077554) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315055288) (lf 846774590507466772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642899) (lf 864770297587662864) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 1135030259721961516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 1062960569982378058) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8707691956389057855526) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 138548666662956) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1117015866312949856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 6936777487219280986120) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309863) (lf 8707709977384637136946) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 7453376426261984362564) (lf 4764917767)) (node (lf 16174817455) (lf 9150422815860589019164) (lf 16174817455) (lf 16174817455)) (node (lf 65426781003847) (lf 122608700391444) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 8560117989505461846028) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 4496654376) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 1135030259721961512) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1004421476508172344) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 101162854842388) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 8265006115321614434320) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1008916279908368438) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 1044926380800540710) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 109964048924736) (lf 6510092321) (lf 6510092321)) (node (lf 1810629) (lf 9298167937122211463254) (lf 1810629) (lf 1810629)) (node (lf 16846250187) (lf 7748479262460251439112) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 8707854092572713254962) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188972292462395396) (lf 3228009) (lf 8560262136579375169606) (lf 1188972292462395396)) (node (lf 16308986035) (lf 9150512887853136592924) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 1004396186532397094) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 882782500563746828) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715085) (lf 83572547715088) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860077) (lf 927843783054671916) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304989) (lf 891820484734795844) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 108859436351508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 9298275985030361579536) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 9298239979323086733370) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 7969624018563054534664) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 8707691958588081111082) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1080977170468044878) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1004400582565707784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484331) (lf 8707854069482969071624) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 8707746009480191049784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 7305793462074738245692) (lf 286739)) (node (lf 32438747504683) (lf 837755296490520604) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1004400582834143244) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 6936723446222775697420) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 136347495268392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 91267250511910) (lf 123709622395033) (lf 123709622395033)) (node (lf 66527500640313) (lf 1062940778772611092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 151734483853330) (lf 7895909104260166680592) (lf 151734483853330) (lf 151734483853330)) (node (lf 516155) (lf 1117005965339246636) (lf 516155) (lf 516155)) (node (lf 12986944728738600517664) (lf 1004423676470984774) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 123155503644712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595131529) (lf 1117005970708299854) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 7231871349203642138632) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473693) (lf 7748461271151486107698) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 8560235109484052758588) (lf 4630683653)) (node (lf 1351139265865949196) (lf 1008892084880769052) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14832787653) (lf 122604942688268) (lf 14832787653) (lf 14832787653)) (node (lf 2105585) (lf 7305712370893166362636) (lf 2105585) (lf 2105585))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 136901614297241) (lf 119860189937704) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003407855819) (lf 1004421476105519154) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 972875381952888852) (lf 8389615731) (lf 8389615731))) (node (node (lf 7896026202252887867526) (lf 1008885487811002384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526433) (lf 900822191732899886) (lf 12953526433) (lf 12953526433)) (node (lf 942147) (lf 990907373118521426) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 8560136018197622521894) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 109963377836086) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 1135043458961997944) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 801715508247674888) (lf 7315742763) (lf 7315742763)) (node (lf 3522857) (lf 8117450195821876772914) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 8560199085085080240196) (lf 11208302727)) (node (lf 16107552912) (lf 8265006121918684200988) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151126) (lf 122609640030228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 7305757406889440149516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9346855575561) (lf 131948912074796) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109995) (lf 837765192095219756) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 122607895478328) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 972880879511109652) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 1080973871396290576) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 9298276005921082507318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 7231925411090868355114) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 1080969473886650432) (lf 15100813469) (lf 15100813469)) (node (lf 1810573) (lf 9298276025712291807322) (lf 1810573) (lf 1810573)) (node (lf 68727060930667) (lf 8707709954294892953608) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 1062947376379822130) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 1062964968565866578) (lf 84122371432581)) (node (lf 1548467) (lf 8855401011470265925660) (lf 1548467) (lf 1548467)) (node (lf 189124053770326) (lf 1004403883113906214) (lf 189124053770326) (lf 189124053770326)) (node (lf 16577880279) (lf 909804098328018956) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 864774701003046928) (lf 1187977) (lf 1187977)) (node (lf 68723839311901) (lf 109964048203820) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 945863680263340100) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 115456506216468) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537050976269) (lf 864776900563173404) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 981894682815184960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 630578722407284744) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 8560136020396645777450) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 1008923974476496982) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714383) (lf 1004410478170505224) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399416036) (lf 1062924286635638792) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8707755016679445807160) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 8117450201319434911804) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1008892084880736284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512453668972421186) (lf 882782499154460684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242088) (lf 8560036924712169029644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1135002771930857512) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1004410480452206634) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 846770192460890132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 79167790317584) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1080981565829988396) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 108859436556358) (lf 15101305049) (lf 15101305049)) (node (lf 2056431) (lf 7231925408891845099558) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 100065759117356) (lf 270351) (lf 270351)) (node (lf 8560262138234951729288) (lf 1080981571735781462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 6789167505832317108232) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 8707691962986127622194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3293529) (lf 8707836083671761879100) (lf 1155205)) (node (lf 11745452199) (lf 900815593455075356) (lf 11745452199) (lf 11745452199)) (node (lf 14765719762) (lf 122607492284436) (lf 14765719762) (lf 14765719762)) (node (lf 7852679251) (lf 8560090967907697573900) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3539327) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184537) (lf 138551887888424) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 1062972119552196658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 846777889042399252) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307817394313) (lf 7895990169053459496976) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 1008916279371497518) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1062972121699680338) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 8707745999584586399782) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 1080963976328511542) (lf 1826959) (lf 1826959)) (node (lf 1941707) (lf 8265123242996786741326) (lf 1941707) (lf 1941707)) (node (lf 8255266859) (lf 7748461248061741924360) (lf 8255266859) (lf 8255266859)) (node (lf 3326251) (lf 891810590539431986) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 8707836088069808390212) (lf 11208417415)) (node (lf 1466419) (lf 963880281889751068) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 127558314950676) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675407238955417700) (lf 8707709956493916209164) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1224996691971784712) (lf 131954818023459) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227824150620029082) (lf 1135002771930857516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 1004418178241675324) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492541) (lf 103361878130708) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698111123) (lf 8265069165716397735952) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 9150449853951027707962) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908965) (lf 129757338304620) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 801734199945347114) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 117661167190102) (lf 12953329809) (lf 12953329809)) (node (lf 15906414733) (lf 9298276037806919712880) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930605) (lf 8117450172732132589576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326265) (lf 8117414170323392626744) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 8707908158857985982556) (lf 7379382255801213173892)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1004410480183771174) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 972854493111320588) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 981868291314892816) (lf 1812111379) (lf 1812111379)) (node (lf 12953559227) (lf 1080969471201902636) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 118755041148948) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127537679366701088780) (lf 981870490875019292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514274869385) (lf 1135017070146060352) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 828737101985120264) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8560172049193664806954) (lf 3326221) (lf 3326221))) (node (node (lf 126456052433063) (lf 1008926173499752538) (lf 126456052433063) (lf 126456052433063)) (node (lf 1974479) (lf 990866691188293640) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 828739301008375820) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 7969939296925250109496) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 972878682367131704) (lf 90117)) (node (lf 57728185999399) (lf 1117015863091724384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974473) (lf 122604674252808) (lf 1974473) (lf 1974473)) (node (lf 16175194347) (lf 990868890009632780) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 100059182366760) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043033) (lf 990883183862710310) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440393785) (lf 1062926485658894348) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 702640709391581200) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 119860189937708) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 1062972120760156228) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 129750157590548) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 10200907816) (lf 103914386186381) (lf 103914386186381)) (node (lf 119310502125705) (lf 9150566950839874437184) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 990866690986377224) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8560262121186212380714) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873778601320824964) (lf 3195219) (lf 8560181066288524214332) (lf 873778601320824964)) (node (lf 128654538793098) (lf 819740897712635932) (lf 128654538793098) (lf 128654538793098)) (node (lf 16309215443) (lf 1004418175020449804) (lf 16309215443) (lf 16309215443)) (node (lf 1657395039200706664) (lf 7453250294686092181516) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1405189058262908968) (lf 109963645501480) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 104576584825608357357961242) (lf 846774590708875314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 1062942977795899412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282175639) (lf 1116971880478474256) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705601592) (lf 1135026961187029036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 990902975072010314) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 7453313359374526644262) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 123155503644716) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 1117012567778066522) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 8560054936911655288840) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 7969840214434912895026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 8707908141265799938108) (lf 4764803079)) (node (lf 96218744414351) (lf 900822190524940316) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 103360468844564) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 7305739392490930634764) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 136352529318008) (lf 11745222795) (lf 11745222795)) (node (lf 67623924949035) (lf 1117012562409111592) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 1004411580903374904) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 990893079265738772) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878684850667656) (lf 9297996761853464100880) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 900825490804703286) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 122610042962008) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8707836071577133973542) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 963872585039921210) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 9298140915524447191126) (lf 15906611403) (lf 15906611403)) (node (lf 15906726059) (lf 828737106011947016) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 8707836078174203740210) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 8707908145663846449220) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 1135017067730141212) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 12818743316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 8117450174931155845132) (lf 7986896983) (lf 7986896983))) (node (node (lf 88520417976457) (lf 1117015860944044067) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738222026781) (lf 1116992771199516716) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 103361878155324) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 1062957271447273492) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 9298167898639304491024) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 1135017069743407162) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 7969822195638356869162) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 138551888117884) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 1004379691844468744) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590572) (lf 8560262102494514708488) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326269) (lf 7969876246530466807864) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 8707908139066776682552) (lf 90119)) (node (lf 1333122668064743462) (lf 1135043455740772472) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1974417) (lf 1004393985764278284) (lf 1974417) (lf 1974417)) (node (lf 16040943823) (lf 6272640659568023879692) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 117653515894824) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 1062954526560845862) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 846767993437601812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 7084252365015470014480) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 138551887888428) (lf 16980091037) (lf 16980091037)) (node (lf 53332555800609) (lf 1004418178912763974) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138689183988937637950) (lf 7453250308979743342630) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846764701413228684) (lf 113259898847272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495625) (lf 981897981886939214) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642281) (lf 6272640657369000624136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 1062942978333311018) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 8560199080687033729084) (lf 4630585349)) (node (lf 59926403964941) (lf 927827290380140572) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 1062926485121916940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 6789203536828359393292) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537279629) (lf 3506557) (lf 10537279629) (lf 10537279629)) (node (lf 16711622839) (lf 1116998268757737512) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 1004411580500721714) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531562716496056) (lf 882803388063301652) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12282159239) (lf 109960826814480) (lf 12282159239) (lf 12282159239)) (node (lf 12953559225) (lf 1117024657037197356) (lf 12953559225) (lf 12953559225)) (node (lf 942187) (lf 111058459811914) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 828753598686363686) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 864786796167823406) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 1135030264822464608) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621449416) (lf 7231925392399170682888) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326247) (lf 846774594265645106) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 8560181070686570725444) (lf 4765048839)) (node (lf 16174669969) (lf 9297996768450533867548) (lf 16174669969) (lf 16174669969)) (node (lf 47834326425623) (lf 122608834625556) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 13422133283) (lf 13892968591) (lf 13892968591)) (node (lf 103916399583387) (lf 1117024657037197352) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567320846489067610) (lf 990893079467360312) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 882808885621522452) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 963880281084444688) (lf 6107144219) (lf 6107144219)) (node (lf 178127595151426) (lf 1080973873946427446) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852597349) (lf 120954064461916) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 1062940779310055462) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813401) (lf 963875883574804544) (lf 10805813401) (lf 10805813401)) (node (lf 1941701) (lf 9298276023513268551766) (lf 1941701) (lf 1941701)) (node (lf 16846250155) (lf 7969840191345168711688) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 990889782341763122) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188972292932182022) (lf 3260777) (lf 972886378948526150) (lf 1188972292932182022)) (node (lf 1089973376620322962) (lf 9298086840443081441308) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769431) (lf 860285396503117862) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8560181039900245147660) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 83572547747856) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860061) (lf 1080966172666970156) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1004411581708681284) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 990902974870536212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537319477269) (lf 85772107841564) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093634) (lf 9298276008120105762874) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 8117197971152999383048) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 828755797709619242) (lf 3260681) (lf 3260681))) (node (node (lf 30239724216359) (lf 1117005967487074382) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 1004403881100640264) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091621) (lf 990866692597579784) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 882806689819557944) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 7453367414664683094076) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 864776894657396764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 63228026216531) (lf 1004403881369075724) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 7231871351402665394188) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3342709) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 138546786959400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 122606687518758) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445950943288) (lf 91267250044948) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 151734014066692) (lf 8855139796094808195088) (lf 151734014066692) (lf 151734014066692)) (node (lf 516151) (lf 1135020364117164076) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 1044943972181205062) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 765703203903062054) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651873420) (lf 131951596797992) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638143177) (lf 1135020369217814606) (lf 15638143177) (lf 15638143177)) (node (lf 13282196226605860044840) (lf 7969741112153366380552) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490077) (lf 7969822200036403380274) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 8707809062073997606972) (lf 9463472261)) (node (lf 1433647) (lf 1080949679992438812) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 105014500835348) (lf 14832836805) (lf 14832836805)) (node (lf 1990771) (lf 7748434228663000907788) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3441023) (lf 1140973579) (lf 1140973579)) (node (lf 12953526425) (lf 123158724870184) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 990889780932476978) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 1044932977064558612) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094462601) (lf 1080943082922672144) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248559289) (lf 9150449847353957941294) (lf 17248559289) (lf 17248559289)) (node (lf 942115) (lf 1004423677276291154) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 8707709970787567370278) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 963870386016665654) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 6936804508817045258248) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 8560172053591711318066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 8707773037675025088580) (lf 13355786375)) (node (lf 131954281660560) (lf 8855301932278463594524) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215052822) (lf 122610042732564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 7453331359479384997900) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143082815497) (lf 138546787147820) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260044443) (lf 864786790262095916) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1004410481660166204) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 990895278289027092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 1117002668415320080) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 900825491073138746) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 127551134302303) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 7453286339975785627690) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805780625) (lf 1116998270905679936) (lf 10805780625) (lf 10805780625)) (node (lf 1941645) (lf 9150666047623862812768) (lf 1941645) (lf 1941645)) (node (lf 62129722712109) (lf 846751504521461768) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424567) (lf 7231970454783723536440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370117) (lf 3260781) (lf 8707908156658962727000) (lf 110511187370117)) (node (lf 1548473) (lf 9298122869240100470812) (lf 1548473) (lf 1548473)) (node (lf 189124053827673) (lf 860290894061338662) (lf 189124053827673) (lf 189124053827673)) (node (lf 16577880247) (lf 8117540246923703418892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 109961364504592) (lf 1319057) (lf 1319057)) (node (lf 68723570745373) (lf 927847081589604396) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1004418178778546244) (lf 16980353181) (lf 16980353181)) (node (lf 139104127525053) (lf 990910671452045332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 109961633005596) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1008916280579457088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 747672307484491784) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 846770196219133994) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 1080981568514555990) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 747674506507747340) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 891813889074315320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 8560172059089269456956) (lf 1597573)) (node (lf 102816082649227) (lf 1080949679992406044) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 1004410478438940684) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323242088) (lf 8707610877302113878028) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 837769590141796392) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 1044957720505810986) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775325369) (lf 882798990016725012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838659603) (lf 837748699420753936) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 1117010363385823276) (lf 1564855) (lf 1564855)) (node (lf 17248821465) (lf 122608835002438) (lf 17248821465) (lf 17248821465)) (node (lf 2056415) (lf 7969795171841569341478) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 105563317338156) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1117010368754810966) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 6936741458422261956616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 828760195756130354) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1613957) (lf 3342681) (lf 972880881390387260) (lf 1613957)) (node (lf 11745452175) (lf 7895990175650529263644) (lf 11745452175) (lf 11745452175)) (node (lf 14497235140) (lf 101159298072596) (lf 14497235140) (lf 14497235140)) (node (lf 7852679219) (lf 8707664920497642422284) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 119859854901338) (lf 5301723147) (lf 5301723147)) (node (lf 1116998273120780440) (lf 963883575726948392) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8191345281055680184474) (lf 105015306780722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 882806686598234132) (lf 8255135803) (lf 8255135803))) (node (node (lf 119309428007049) (lf 900819990696345616) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 1080973873409556526) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 122609640308818) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 882796794214907942) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 1116992773347541046) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663117) (lf 9298140911126400680014) (lf 1663117) (lf 1663117)) (node (lf 7181262891) (lf 7969822176946659196936) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 8117477217419641045042) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 972885279436898372) (lf 13355901063)) (node (lf 11289920815357227327522) (lf 981894680399265820) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441649815) (lf 129749620350996) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675407239156768868) (lf 846753703544717324) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1224996691971768328) (lf 131954818023491) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150619963546) (lf 864791188308672556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1004421476776607804) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 891820483057057812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 9298086833846011674640) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 9298023806540972556346) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 630578715964833800) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 6936804527508742930474) (lf 3252619) (lf 3252619))) (node (node (lf 15101075617) (lf 119860190445658) (lf 15101075617) (lf 15101075617)) (node (lf 15906611341) (lf 14965792788) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314408036) (lf 8560172030501967134728) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 8560136028093227171896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 1044956067614490716) (lf 900799099506311300)) (node (lf 30239992635415) (lf 9150666010240467468316) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 1004411579695415334) (lf 14564384921) (lf 14564384921)) (node (lf 9150697582724241866934) (lf 8560280119092047478796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 1008889889079164944) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187741) (lf 1116998268757737516) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 1062970465587003412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 1008892088639291420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 7896134310629814681664) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 846751500763037704) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 882798993238163498) (lf 3375377) (lf 3375377))) (node (node (lf 126455515504774) (lf 1080983767537811546) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695889) (lf 1044909887320743944) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 846753699786293260) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 8560235107285029503032) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8560280143281303289912) (lf 155653)) (node (lf 57727112241161) (lf 1135030261601239136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646737) (lf 76972189450252) (lf 1646737) (lf 1646737)) (node (lf 16175194343) (lf 1044912086343385100) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 102258474057768) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1004423674323501094) (lf 15101272265) (lf 15101272265)) (node (lf 70926621122665) (lf 765703198936973332) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 702640709660016656) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 123158724870188) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 107759924928580) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 6789167522324991524902) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 100065759117352) (lf 121506572230797) (lf 121506572230797)) (node (lf 128106595147913) (lf 9150593972437638709312) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 1044909887320129544) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227925) (lf 8707836073776157229098) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3227987) (lf 8707755018878469062716) (lf 1089541)) (node (lf 128655344099466) (lf 837755296490553372) (lf 128655344099466) (lf 128655344099466)) (node (lf 14430134419) (lf 990868890211549196) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 7969759128750899150860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1405189058732695592) (lf 1116994970222805032) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 104576584825608357357895706) (lf 846774592856358962) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186392) (lf 93466273333268) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429659287) (lf 1134986279256391696) (lf 14429659287) (lf 14429659287)) (node (lf 96718788228421268288241696) (lf 1080987063388209196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 1044946171204460618) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 7969822193439333613606) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 131951596797996) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 1135026966287581274) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461640) (lf 8707628889501600137224) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211559) (lf 8117414167024857743410) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 1044938475428446268) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 8264979100320919928860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 122608163454996) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 7969822179145682452492) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 109961632047132) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1080987063388209192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1004418177973239864) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 1044936275599491092) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161576584) (lf 900825488254566416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 927851486615552054) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 1044956066809110620) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050817) (lf 972868786762481702) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 1008908581313708090) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 8855446079352376918102) (lf 14832722061) (lf 14832722061)) (node (lf 16040943819) (lf 7231970428395444469768) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 972875383832248370) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 1044942873474957380) (lf 1188959098322862084)) (node (lf 16308953267) (lf 7896134290838605381660) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 14966226964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8560172032700990390284) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 1135043458626453624) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311931) (lf 864793387331960876) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 103361878417468) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 107759924707348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 9150666003643397701648) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 9298086856935755857978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 6936606350433440595976) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 8117396148228301717546) (lf 3350935) (lf 3350935))) (node (node (lf 1876101) (lf 963883580156198990) (lf 1876101) (lf 1876101)) (node (lf 12322848423038629232654) (lf 122604673466376) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314358828) (lf 8707836055084459556872) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 8117450199120411656248) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 1044936276405190712) (lf 155655)) (node (lf 1333122668064743432) (lf 85764860084252) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16175079625) (lf 765688908842614796) (lf 16175079625) (lf 16175079625)) (node (lf 16040943791) (lf 6567788564747913576460) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3228021) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 123151745122344) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 1062972118746890278) (lf 14564270233) (lf 14564270233)) (node (lf 66528305946681) (lf 882796790993436692) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 900805697044971536) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730652) (lf 963883575726948396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70925010313249) (lf 1004421477447696454) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105595) (lf 7969759143044550311974) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 117657945423912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668906181) (lf 1008919579651211342) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860044900) (lf 6789149491433807593480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 7231952437086679138354) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 8707773033276978577468) (lf 1409392645)) (node (lf 59927477723149) (lf 963856087935975452) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832836819) (lf 1062972117002059788) (lf 14832836819) (lf 14832836819)) (node (lf 1974509) (lf 6936777489418304241676) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 106115288719513) (lf 113263120072744) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003542139083) (lf 1004413779524010034) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302006923448) (lf 909824986230177812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429642887) (lf 927820693310373904) (lf 14429642887) (lf 14429642887)) (node (lf 12953559201) (lf 1135039055815114796) (lf 12953559201) (lf 12953559201)) (node (lf 876611) (lf 122609103437898) (lf 876611) (lf 876611)) (node (lf 8658067569) (lf 7231970444888118886438) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 109962840965166) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 1117024662405972080) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 7969795155348894924808) (lf 1925227) (lf 1925227)) (node (lf 3375401) (lf 7453367409167124955186) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 12886327440) (lf 900825489059872796) (lf 12886327440) (lf 12886327440)) (node (lf 65426781003799) (lf 111057050353684) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 828739305035202572) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 13422321708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393259) (lf 1135039055815114792) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567305453124927516) (lf 1044957721445335096) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846119099) (lf 891816085010481172) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 981894679593959440) (lf 6107389979) (lf 6107389979)) (node (lf 178125514752004) (lf 1117002670965456950) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047258181) (lf 122610311397468) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 6789203553321033809962) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 981890282084319296) (lf 10805813393) (lf 10805813393)) (node (lf 1613965) (lf 9150593986731289870426) (lf 1613965) (lf 1613965)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 8707908135768241799218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188972292932182020) (lf 3309929) (lf 1044943972986585158) (lf 1188972292932182020)) (node (lf 12685090995) (lf 8043744272225569259548) (lf 12685090995) (lf 12685090995)) (node (lf 1549304248956297302) (lf 1004400584578973734) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130775) (lf 891789699818504204) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 819738704729260048) (lf 1187981) (lf 1187981)) (node (lf 35738221912093) (lf 1116994970222805036) (lf 35738221912093) (lf 35738221912093)) (node (lf 2072797) (lf 909834883244310596) (lf 2072797) (lf 2072797)) (node (lf 139105067180221) (lf 1062960569982205972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129505521685) (lf 85772107874332) (lf 51129505521685) (lf 51129505521685)) (node (lf 7896134315035445444742) (lf 927851487286640704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 8559919828922833928200) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 7453331375972059414570) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1135020365996589134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 1004406080123928584) (lf 16040714439) (lf 16040714439)) (node (lf 16980517101) (lf 8707908112678497615880) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 7969885253729721565240) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 7748515319844572790844) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 109961632088092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 846753702135431180) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 7305658327697637818380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 109962840096808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903761928345) (lf 1004400584847409194) (lf 136903761928345) (lf 136903761928345)) (node (lf 113643749955258445145505848) (lf 801734195516096532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 9150287701274697891856) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516143) (lf 981902372551442476) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 1044957722384859206) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 6789203551122010554406) (lf 2105535) (lf 2105535))) (node (node (lf 990895282853224588) (lf 136349643374632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14564270217) (lf 981902379933450326) (lf 14564270217) (lf 14564270217)) (node (lf 13282196226605860028456) (lf 8707610875103090622472) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522845) (lf 8117396152626348228658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3211609) (lf 8117540273311982485564) (lf 1122437)) (node (lf 11142328850567594852366) (lf 1116978477548273692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960776290500) (lf 122606686879764) (lf 120960776290500) (lf 120960776290500)) (node (lf 7986913395) (lf 7969795157547918180364) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973575) (lf 3473791) (lf 1140973575) (lf 1140973575)) (node (lf 16711688377) (lf 131954818023464) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 1004423675128807474) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 1062947375842476052) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307280507017) (lf 1116971880478507024) (lf 119307280507017) (lf 119307280507017)) (node (lf 17248559265) (lf 927851486078681134) (lf 17248559265) (lf 17248559265)) (node (lf 106994141370981130044981282) (lf 1044957723190165586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 846767997195878438) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 981884784526180406) (lf 1564823) (lf 1564823)) (node (lf 1663173) (lf 9150548944137946316878) (lf 1663173) (lf 1663173)) (node (lf 7449960491) (lf 7231952413996934955016) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 8707746006181656166450) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 909834884653596740) (lf 11208351879)) (node (lf 131954281660560) (lf 9298023790048298139676) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 120952655151124) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407239156768882) (lf 7969840193544191967244) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1224988445433233416) (lf 119860189937699) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010609527555859234970) (lf 109962840096812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 1004411581171810364) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 1044938474622779412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 1135017066924834832) (lf 14698127515) (lf 14698127515)) (node (lf 1646789) (lf 7600923351756606799930) (lf 1646789) (lf 1646789)) (node (lf 15906709733) (lf 127558315049064) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 8117369126630537445418) (lf 3162371) (lf 3162371))) (node (node (lf 12953329817) (lf 1135012669415194688) (lf 12953329817) (lf 12953329817)) (node (lf 15906611397) (lf 9298240000213807661152) (lf 15906611397) (lf 15906611397)) (node (lf 68726792478765) (lf 7453367386077380771848) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506487) (lf 7305757431078695960632) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 1044953868591235160) (lf 110511187435657)) (node (lf 12617973938) (lf 8265123215508996046876) (lf 12617973938) (lf 12617973938)) (node (lf 15101272279) (lf 1004406082137194534) (lf 15101272279) (lf 15101272279)) (node (lf 16577781975) (lf 8560262104693537964044) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 927825095786348560) (lf 1204243) (lf 1204243)) (node (lf 11658630518499585654812) (lf 963875879145439276) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1826911) (lf 972885278027612228) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 1044953867785797652) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569877) (lf 927827295346475036) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 1080973874617516096) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 765686706262409224) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 7453367404769078444074) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427527) (lf 1117010365533585494) (lf 127005338427527) (lf 127005338427527)) (node (lf 1695945) (lf 1004418174752014344) (lf 1695945) (lf 1695945)) (node (lf 7584211051) (lf 765688905285664780) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 7969903268128231079992) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 8707746011679214305340) (lf 1138823)) (node (lf 129205167055019) (lf 1116978477548240924) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 1004411577950584844) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657386792662171752) (lf 747674511742386188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 109963377033256) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978123) (lf 1062942977796333610) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185305) (lf 909820588183601172) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 109960826781712) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1008926169741606956) (lf 1564847) (lf 1564847)) (node (lf 15101272225) (lf 945866978798223434) (lf 15101272225) (lf 15101272225)) (node (lf 2056383) (lf 801732000922091558) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 13423018028) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 1135024767264325718) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 7231889363602151653384) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473695) (lf 7231970451485188653106) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8560280145480326545468) (lf 1105927)) (node (lf 16040452267) (lf 9297942725255005323292) (lf 16040452267) (lf 16040452267)) (node (lf 14765670596) (lf 122607894986772) (lf 14765670596) (lf 14765670596)) (node (lf 7986896979) (lf 801717707270930444) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 123158389784672) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 1008919572671741992) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 122607492825138) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 891813885987192852) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278472) (lf 900822189719633936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 614467) (lf 1117002670428586030) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 990910671653404760) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 7969885243834116915238) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 1135007171857055798) (lf 1318945) (lf 1318945)) (node (lf 14832722117) (lf 9298276019115222040654) (lf 14832722117) (lf 14832722117)) (node (lf 16040960235) (lf 8117396129536604045320) (lf 16040960235) (lf 16040960235)) (node (lf 3440941) (lf 909824989048946738) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 8560280149878373056580) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 1008916278163537948) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 129755190755348) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 7305793435686459179020) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956877) (lf 138551887888419) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 109963377033260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 990895278490615868) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 909834881834975252) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 1008916280176803898) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941733) (lf 6124949611188743929864) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 7231952432688632627242) (lf 3285391) (lf 3285391))) (node (node (lf 8265006124671490523280) (lf 123158725328992) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1062970471896088716) (lf 122606687084582) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 110016824881924623630630956) (lf 8707745983091911983112) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473723) (lf 8707709980683172020280) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900803497552822404) (lf 3408241) (lf 1062970466124005468) (lf 900803497552822404)) (node (lf 65424633258023) (lf 9298239962830412316700) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509721) (lf 1004413778718703654) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 990868891620835340) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 1080947483117223952) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472891) (lf 1135012667535654956) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 1044942872669577284) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 120954064437268) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127663781805736280076) (lf 1080949682677350428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012103) (lf 9298086860234290741312) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 882780298318872584) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8560199070791429079082) (lf 3457297) (lf 3457297))) (node (node (lf 126456052375686) (lf 1117012564556841050) (lf 126456052375686) (lf 126456052375686)) (node (lf 16174932169) (lf 1062924286098661384) (lf 16174932169) (lf 16174932169)) (node (lf 7449960527) (lf 882782497342128140) (lf 7449960527) (lf 7449960527)) (node (lf 3293509) (lf 8117540271112959230008) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8707854095871248138296) (lf 286725)) (node (lf 57728185999369) (lf 1117024659184746608) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974497) (lf 122604941901836) (lf 1974497) (lf 1974497)) (node (lf 16175194319) (lf 1062926485121302540) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 105557411594280) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 1044940128051331110) (lf 16711950553) (lf 16711950553)) (node (lf 70926621122649) (lf 801731996492808212) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 131954818023468) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 122608700784708) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 6936741474914936373286) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 105563317338152) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564270277) (lf 9298167925027583557696) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 1062924286098046984) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 8707908131370195288106) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3277139) (lf 891816088097570876) (lf 872488965)) (node (lf 33538124898317) (lf 864776894657429532) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309248211) (lf 1004423672578670604) (lf 16309248211) (lf 16309248211)) (node (lf 1974511) (lf 8560054939110678544396) (lf 1974511) (lf 1974511))) (node (node (lf 9887652997285959254020) (lf 3441021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526455) (lf 1135009369000722472) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 1004406082942500914) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 828760191729549332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 1117015860944044076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 1044957722653294666) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 8117396146029278461990) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 136349643374636) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 1080987069293920352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117020816129425608) (lf 6789203534629336137736) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260711) (lf 8560136024794692288562) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3244381) (lf 1062952873937961020) (lf 2617434119)) (node (lf 12953444497) (lf 8855274910680699322396) (lf 12953444497) (lf 12953444497)) (node (lf 48934106488855) (lf 107758515421204) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 2953117731) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 1117015860944044072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 972882535221231672) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 1062950674377408532) (lf 16846315707) (lf 16846315707))) (node (node (lf 972878685320454280) (lf 7896071233846752313360) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1728707) (lf 963880283634581558) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1044957723861254236) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 8707908129171172032550) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 1080966175351767098) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 9150593984532266614870) (lf 15906463885) (lf 15906463885)) (node (lf 16040943787) (lf 7453331357280361742344) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 8560280139982768406578) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 1062957271984472132) (lf 9740061023700435124228)) (node (lf 12550824083) (lf 8265069172313467502620) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8707745985290935238668) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 702645114417414160) (lf 9731940489) (lf 9731940489)) (node (lf 33539064438813) (lf 109963645501484) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 122608163913788) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 1062958370958917652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 9298239956233342550032) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393167559) (lf 9298167921729048674362) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 7231754255613330292744) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 8560118005998136262698) (lf 3178761) (lf 3178761))) (node (node (lf 1867908) (lf 1008919576429985870) (lf 1867908) (lf 1867908)) (node (lf 12322920488879339945998) (lf 1004393985495842824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 972852294088065032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 8560172056890246201400) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 1062950674914705464) (lf 155659)) (node (lf 1400875) (lf 819740897712603164) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 801717705861644300) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040911023) (lf 6789149493632830849036) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 131948911886376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 105014501474342) (lf 16711884953) (lf 16711884953)) (node (lf 70926621024345) (lf 972868784883023892) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1243008891726479364) (lf 7600761199080276983824) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 532543) (lf 1008919572671741996) (lf 532543) (lf 532543)) (node (lf 12987084341976450695256) (lf 990900776048754758) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 8560054953404329705510) (lf 2105591) (lf 2105591))) (node (node (lf 990895282853224602) (lf 119856968712232) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119310502109321) (lf 1080977173689270350) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040680) (lf 6936723444023752441864) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 7453313365971596410930) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 909830486607085628) (lf 4630618117)) (node (lf 1351139265865949226) (lf 981870486713892892) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14564352197) (lf 76973599350796) (lf 14564352197) (lf 14564352197)) (node (lf 1974505) (lf 7231925394598193938444) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 3359103) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 136902151184567) (lf 117661166649384) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139035) (lf 1004418177570586674) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058409375531192) (lf 945853783786012692) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14429905047) (lf 963849490866208784) (lf 14429905047) (lf 14429905047)) (node (lf 17248559293) (lf 1135043453861691436) (lf 17248559293) (lf 17248559293)) (node (lf 876579) (lf 1004421478253002834) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 7969840207837843128358) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 864791194214334518) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 1135039060915486832) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 8707664918298619166728) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 7969876243231931924530) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 8117477227315245695044) (lf 10134560903)) (node (lf 16107700398) (lf 7896071240443822080028) (lf 16107700398) (lf 16107700398)) (node (lf 103367511432038939215151174) (lf 122609103093780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035163082014898) (lf 7231970430594467725324) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1187857) (lf 131948911886371) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 1135043453861691432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846489067548) (lf 101162855161912) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9298289549712696230074) (lf 909830483788398612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 1008916277358231568) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 1135017069474971702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 1062977062656868447) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 6936777505910978658346) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 1008911879848591424) (lf 12953329821) (lf 12953329821)) (node (lf 1941725) (lf 9298167939321234718810) (lf 1941725) (lf 1941725)) (node (lf 1941613) (lf 8560136001704948105224) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 1044932977870307378) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 8707908153360427843666) (lf 110511187370119)) (node (lf 1515699) (lf 8265105201110486532124) (lf 1515699) (lf 1515699)) (node (lf 189122443157590) (lf 860288695038050342) (lf 189122443157590) (lf 189122443157590)) (node (lf 16712130743) (lf 7969903243938975268876) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 837753103238774800) (lf 10805715081) (lf 10805715081)) (node (lf 68723839311917) (lf 1135009369000722476) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810589) (lf 1004413780731969604) (lf 1810589) (lf 1810589)) (node (lf 141304224653533) (lf 111058459639828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521677) (lf 837755302798901276) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486430125394151096454) (lf 963880284305670208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 7969840210036866383914) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 981902376712224854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165199) (lf 882780300131205128) (lf 13893165199) (lf 13893165199)) (node (lf 16980484325) (lf 1044909888126124040) (lf 16980484325) (lf 16980484325)) (node (lf 3506497) (lf 8117459206319666413624) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 7969876248729490063420) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 927827290380107804) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026183699) (lf 1004406080392364044) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926084186217) (lf 7969741114352389636108) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 1116988373152940072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843141784) (lf 882798991828877354) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 828755793682972692) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 151734483853316) (lf 9297861653864642740240) (lf 151734483853316) (lf 151734483853316)) (node (lf 1581247) (lf 1008923970718318636) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450662432) (lf 1062958370959122502) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 6936777503711955402790) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 138548666662952) (lf 270363) (lf 270363)) (node (lf 15638012041) (lf 1008923977697722454) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803303) (lf 747672312719130632) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 8560118010396182773810) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 8560262131081817030716) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1134992876326191132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960776290500) (lf 122606955347988) (lf 120960776290500) (lf 120960776290500)) (node (lf 8255348851) (lf 8117369110137863028748) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 136352864600104) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 1044957721042681906) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 97864319909908) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 1134986279256424464) (lf 101715631349897) (lf 101715631349897)) (node (lf 9445602264933595545760) (lf 963880283097710638) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 1062964968028889170) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 7969876236634862157862) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 1008906382290452534) (lf 1826967) (lf 1826967)) (node (lf 1810635) (lf 9298122896727891165262) (lf 1810635) (lf 1810635)) (node (lf 8255266891) (lf 7453313342881852227592) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 882803391284674610) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8560262135479863541828) (lf 13355835527)) (node (lf 16107700368) (lf 927851484870721564) (lf 16107700368) (lf 16107700368)) (node (lf 135804250415315) (lf 122610311200788) (lf 135804250415315) (lf 135804250415315)) (node (lf 1675405039932162148) (lf 8560136003903971360780) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1224996691971784716) (lf 123158724870179) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227824150620029098) (lf 963865983540641836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 1004413780195098684) (lf 1810651) (lf 1810651)) (node (lf 70926889492573) (lf 1062952873400696852) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 7896134284241535614992) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 129750157590623) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 8560090984400371990570) (lf 3187075) (lf 3187075))) (node (node (lf 15100813465) (lf 113263120678990) (lf 15100813465) (lf 15100813465)) (node (lf 14832672909) (lf 9298276029010826690656) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930661) (lf 7969876220142187741192) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178809) (lf 7969840217733447778360) (lf 3178809) (lf 3178809)))) (node (node (node (lf 684626317392527492) (lf 3342701) (lf 1062968267100749912) (lf 684626317392527492)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 882810541465698342) (lf 14564384969) (lf 14564384969)) (node (lf 16577781943) (lf 8707836057283482812428) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 963853892805378064) (lf 1543675923) (lf 1543675923)) (node (lf 11658900736126696652828) (lf 1008911876090232876) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 794719) (lf 1004421477313478724) (lf 794719) (lf 794719)) (node (lf 1153060609606910140) (lf 1062968266563715092) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51131384569869) (lf 963856092365504540) (lf 51131384569869) (lf 51131384569869)) (node (lf 119310502125765) (lf 1117002671636545600) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 801715503818244104) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 8117450191423830261802) (lf 3293453) (lf 3293453))) (node (node (lf 100067236438150) (lf 1135024764043100246) (lf 100067236438150) (lf 100067236438150)) (node (lf 1843407) (lf 1004421473286946824) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 801717702841499660) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 8560199078488010473528) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 882808888842813500) (lf 1204359)) (node (lf 102266259726474) (lf 1134992876326158364) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668770955282) (lf 909804096918732812) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200723052) (lf 6789167508031340363788) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 66524279136297) (lf 1008906378532012072) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398212635) (lf 122606955954218) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 990885382684229652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893331) (lf 1008885487810969616) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 1080983764853276716) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191840) (lf 1004418179181199434) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 6936804525309719674918) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 113259898847276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829174300683) (lf 1008926176720978010) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803273) (lf 7453250292487068925960) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 7305757427780161077298) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 8707854098070271393852) (lf 1543577607)) (node (lf 11745419407) (lf 900819991501651996) (lf 11745419407) (lf 11745419407)) (node (lf 14765719748) (lf 103358321360916) (lf 14765719748) (lf 14765719748)) (node (lf 7986896947) (lf 6936804511016068513804) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 131951596797987) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 1117005965339246632) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 882806688410271800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 909828284765110292) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490711134344) (lf 7600896307069098344464) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 680003) (lf 1135017068938100782) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1044957723592818776) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8707755006783841157158) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 864793393237590074) (lf 2214830097) (lf 2214830097)) (node (lf 15906463941) (lf 8265123247394833252438) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 8560117987306438590472) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 945853786067976242) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3260771) (lf 8707854102468317904964) (lf 1122313)) (node (lf 11289920815357025861650) (lf 1080973872201596956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571270) (lf 129749620613140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 138551887888451) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 963870381587218476) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 1044938474622804028) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 990899676335603732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 8855446040869469945872) (lf 14698373275) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 1080973874214862906) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876165) (lf 6272523563778688778248) (lf 1876165) (lf 1876165)) (node (lf 3293443) (lf 7453313361573549899818) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 131954818351216) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 127558314950719) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 882780301540491272) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506491) (lf 846777892800528440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900803498022609030) (lf 3441009) (lf 1062977063193772136) (lf 900803498022609030)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 1004418176765280294) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440393833) (lf 8707908114877520871436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422740499) (lf 1116976280136253456) (lf 3422740499) (lf 3422740499)) (node (lf 12685107357) (lf 113263120072748) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 1044957722250641476) (lf 1843423) (lf 1843423)) (node (lf 1153060608667254972) (lf 1062977062656868372) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 85837127663780156267462668) (lf 1116978479696379932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512009) (lf 8043744292016778559552) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 909801896485748744) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 8707773023381373927466) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981531652230) (lf 1135026963066355802) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181585) (lf 1062972116733624328) (lf 13893181585) (lf 13893181585)) (node (lf 7449927727) (lf 909804095509004300) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 8560262128882793775160) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe43ad88710f4616bc29e853903ca09c47eb86dd0bb643d432c865b045208b429485330b163d8c72280910446429401182331e4a00f40f650db81ea43fc086841d1ff11abe1338dbb0abe3f8c40685311fea0cf42a3855d20020d3c3fa875710ba400c29b8cc71f2643940f1863b2202159c2b48fed210a3c92355c6af0e1e1aaa406c02b21d914c629883b51fc514c61db8349087d0d2e36d85e284cf43b4406853104ce151c1a587f90eb621c486d8e4501223d8c2ae90e2a1ef42ec3fa50e3a006203431d8f930a564004871822921ed438e2a390e2a1b7400c406863b1f2614cc298852b0a52157486d9000a1c7178c36e90f6a1b700bc87c8271045a3f5a406d0e304ce020c2a3855f1fc60ce488387f50ff21d5c3ad885d101a1dcc7fa809b01263d8c72281e10b6200bc11580a50a6a033c2b390db06fe3fb2883c339069520362d782670abe3f8c19c8083003a400c2a3880d10ba0e941ef910b1fda159c29a910703c244247b18fd70dba02442f1822d1c89442e29e853706fe0dba884c1e304e23e4a883c3390a8e21c43ad87f90695441629a910390de227c42e5101867a16bc29a50ff8c7218ec7fc810d1f25200636d86588f6716bc2ef43c582c60452133c3c50abe3f8c2a387b31c8a00bc400826721fb0ce41a942678aba400429e8035004603d480185470a721fd43fc87570eb61f1c438826704e23e4c0f1863b04be0af41128f6321f716c411585de84cf157480090031fae099c36e852290030f1429e80350c2603c403b8257211207540a047b3878a14f401a80e7015e01dc84484a783960502133cfd70a7a00d4011855d200214e41148f63044a099c13a43c5878a157c7f180311d810f1680185470a72331c664855f1fc6157480087b31ec6129c7228223044a08cc4008fd70dba014c7f680511e4a077c2b3833b007a0d3c76087f50ff21fec3ab875b0eba0f143d18871111e176c0f6858b0cb52006027804d002a038c16581ba894f1ecc7b180511e4a157c7f1855d2002014c7f681df0ace0cec01e90030a8e14e41a787f50eae1f1c400836107be129c11682251fae0af41388f930c76097c07d8ec0894f151c2ae9001069e077c801853d0a7243e429585af1fea0ecc3fd875d0aba40042a384a6a1f3151c1a787f50eae21742ae90010a6a43d431d86dd1f2643de1388fd68f67157c7f1855d200216c40298fed0676400c2a387b31fae08a436e90f5869e178c878c7f921df225443847b380a23c942af8fe30aba40042d880531fda077c19d854721e243bc7228085069e1fd43fc87570eb61ecc3b98871042a02942ef90f38466033c3098250a1df013c0268015198e332487740e3830e038c05750f1809e013400a8cc7199208ac72290ef81ca02bc0c38183037543b62af8fe2904f14e411144a7894e3b02296c6dd0cb1129e413888f094e196436d8ffc878b16bc7fa852d0a560f1486c8ffd0ff61b6c875c75d111e1962874c2170f661d5c873c7f506a5439633c812f0525438e2ae9000a1c315647ff50df81e201ea86ec80d113e1fd286dc55d200216c42af8fe30672400c1a787f921b61d6c7fa88710bc61b6c1db8ffca1b71fd43ab880d010616ec1d283df0ff21d6c438855d200640042f185df0db6184c7fe84e1081d43662a9803106a5435e07e8114a1ab19e40978462a1a7070c0cf85130f2e22c442744a78932129c7fc90d1867e18e407e841e8f0f21e43c350cf833e20fc4528798a19b1b0425e4081812202ba03fc081002a01fa865c6970d3a1c9a2f2c2850bc301640fe45238bca148c2f050c98b5e178a863ced904e63b2285ec2711d6d429e36582d6a14b024411c822280c3018485290a7005600a41e98ee2a16b1f1c44f8888a16342d43d150a5a14e00ac01380251cce0a8e2ae81e680c302dc03080b9019e0a8c85e46ff8a0a18441f946fd8dfa1c3437f480380b6008a3d5c37d0b490a8e3d590a705451e96004800321490a8e0158029004a0024003800500060eec76e85af074a203c40887590eb61e9440187c9217242c41518e8d1db602a41a1805d0afe008c0fe826304ee3b94755863b04b9431609182a902791f5e11487d68f57429c86247658eca1eaa404c84d1011431601280290056428477050bda14e42f284fd09f0f65430e3858621115e4306458887aa17f227c40650bd8056009c0148dfca1771d5c40050b9800e00042b481eca157001c00290aaa16f200485ac89f10c9205644f87b28faf001c00185b104291d8609281ba854700ac01480250012000c057801d0122024c74d8e8d1dba0f4c2dd83a51dc6079c40685490a6e1d5c0fe8ee50ec21f5c13b8ecb04e63aec34582a28fb31d943ec47618012001c0018229042a1ecc3db87570ec221bc40a85e3074a1b7482a50b38eba209a858c009000242be2b38360a14f009485350ad8eb2219a855c2bf0c76097a3e5c75d0f9542a63ac8802a14f157c0f350a58b5e0e92851c811112a2092850c55903cd427e44f886ea13b15642af855d20c5426e31785a4a1331d8440a5097913e1e8a3dac8950f6942562b48590a12715642af8e64a123036c847c8550efb220c3be508d825204b4011508b8256049c01150898242047c0115087816e0362842c05d03f90c9e18783268487090c10f508386e20fd41b9434d86720d32840c1c90649) (ReplayFast.packedGroup 6 0x1e4e42c8792903b216440e47e590b2210a3bfc8590efd004e3f280128fc71f943f147798fca1de23b7c7e50edd1f3e3f287ce8ebf21343af4839909a20e23bbc84d0eed220644188809037220c40d47c191061f02416c89b1059223e45288a2907f229441f47bb914a1eea42fc8b110bd1d8e4588762907b22c441e482b916220aa40cc8b110311f6e45887da8fa322c43e8487990f2223a424c879109120de43c8836908f22544234811912a20423b9c8950ee520d6450883490bb227c42e4755913e1d52410c89f10411c2e45a870a915f22e43854863916e1c2a430c8b30e15217e457870a8a6b217c29a485d90ba14d23d0c8630a691e7e4308534833f1e7c0cf479d8f3a067a3cdc7a1033d1e5e3cd819e8ec71e5c0cf40138ec6004a3afc75f00251d563aa8012858b0c4416242c786220b1a251c4f90945113e27d844e88a313ec228445389f6114a1f2c4fd07c90fa627e83e887470cf41d143a7867a0e9a1d0c33d0741107e19f841e8a2713dc289450f89ee143a288c4f70a2145d60e49174a2cb0c648b250cd8a0243328a3c317228d44ce2819132a2930c648a447bf85661efa879c57f21e546660e39112a32f1cf43b4512d8b7644b2881c64d2205436619c90d8832b07440ca46cb86221b2a3abc33b0ead429e18c90a6848b0c7412243f38a0a0fca25cc50109710ece1a283b285230c6c148429586360a5214bc31b052d0b7618c82dc85af0c6416b42d586320b52121c095048510ae1a3842a86e30d0c1b844678a06119a232c50308c9118e2818462851f0c6c147429386360a4a1b9c34306e50dbe1a1836e86d70d0c1b5436d86860db222fc50308bd11862818460866f0c5c19b451f89fe147a25ec501097912ee28084ba897f140425f40c78686031a8bbc2b122ed46562ae880ca1ab140c86a50e5863643928c9c0fb04ba443c08a5191a10a07f42ba83988f331e640cf518f806243f28c6c1152317449c87e518981fa0d423d7c89b0f5d1f563ea882f90b220ba3e9c89b0fa5461e246813ea30b00c48c1c657230343f48bfc7fd112145f607d8350a2f708ec04a8222a2f31e2444845eb8afa15d435345e78bce17ac2a2453d80a201741cc40c780ba15fc1b940c3818e030c011401b803614f40f35177863619bc0918292a2eb13dc39e8512a28b45144c45173806a453c8b8c53703cd45be2ba90a122db00540fe516b829205ea8b4c5550b4d1e563f98794a2cf074c09e51658d860b5a0bcc0a121c205e228bc4f70a2d458e2ba85a6a2c33a3c79781711c2d457618d8123051d360e4298899913622624d7c9af130e0a744c249af853e0a844d74d6ba2ba35ac0ba81771ab535ae6c181711ad5457e2ba85a2a2bb35ec6b281731b9944962af9124a2b71c3c38b86f486a30ce40188113224e0d421b4c5030cea0da423242d986320b628acc1a1035604f28abc03500a201da8aac5b1010a14d410a88630f731f943dc49d3835206dc09e49bb9376265414d89d2a2a7452c0e581ab031d454600f8076a29f01440fe514d8afa15e4393425d83c609728a5c1cb0279452636182d8a28f1d1419b514593620a6c4e451438ace010c2c88069228321b43b6c84d0ed943062ba81f88f7f0c5c0ea8307066d18fe86087be8ad702dc11b427d8ad618fc13e853503de1d9443142db86320b6a89fc153032144f62e6809b044944ee2a68590a27307840428216a26f0e641f68372a1d308ac8744a77a1060e624b0c961014229da89ac97f11fe02844d35133824a118a898c02f06a544be0d081ab027d44b60f0808b042d0d4e2a88352a1d315442d8833903c2021401790e88ffb21343fe4145834206ac0a24789909a1e22895c33902e64364894c759224f1ffc3c5c7e50f15449601d81e6a24714fc2a086cea24314e429d86cea10b15fc842511f8aaa15d435e511d862e1d440ed8336a2371d1437d51198bf60c5405b8234a22f17ec2ec861ea22b1cc4192511389ee1ce428a51118a9e1b742f1510f828e1e0a886c6bd0e7e1c9a885c3430a0a140c1b951098d321a7c39350b5811608523e3c63b01f6196485a825e828f227c3e341438286068c0a35103821a10aa13fc31304fd0d3e015834f00ca14ce29987f68ed30c3c3b4510180560d3a87fc34300ae032c1b950f9848207ea879c283210943b645887bea1c721443c7c8a50f1d1d76330875c8d7f1ce427b85f907d2188486088188d7b1afc35e8544a1c3066c06b4ad7925e091c56b50db829612927fcc5fb0c413fd62fd81eb046d3fb627b81c90ed21454438c7ef10af216442b48678ab2203601c81e68f470c4c14d876983920ca23aec31303d617ec11b819d05011b2e35d814d0589180e18c86cb0c061c9a0cac4ff09ca147a0c9c193034206523adc5352206178a3acc0fb02291d5e2b6804b06c514ce45087688a63039c1cb807a84cf43841338dbb101a14c47fa833d0a8e157c2ae8fe320020d3c3fa87f70eae1d643d1885d0ed2219c299875b1e4a1d747fc8fed0ace21c48804ff98a7a14dc02e908290e314e429b81e103c63d8c7c98239044209840fc475d8abe400c29e853b0c7243fc7fc842b09ae10fa3adc1df0ad2081402081ed00ce43cc2c746af819e0942299d00304ce36ec40685311fea0cf42af8fe30a8e1574800834f0fea1d5c41084410d5e436c3fd875d111e)) (q (ReplayFast.packedGroup 6 0x487295bc4c902f91c2e30c88810e154ad617484c3207d4ace4cb85d913254ac642988551132220434a87090c314abe845802304c60a4a956c5f90c3d47460e1814b098a474428942c783860b1a955d2ab20161a3483f52ab8d121a448074e0182ea05dc70052a9a5522c8c2628a36a553130c2648a2ea373162c8dc52a789862602952c6b523354a8e4ec846b13c1041e0858107037544fe210845e82a3064489f815104494a861cb85a8a53f0acc09e529d82a60bfc0c5529b8632054c0dd52739416130c4fe5269a4d243f2924c5c3044547660e491d8894b1aec25248ada4f2057c45682da858f052435d84c5058e49cc0be45ab90be49222d4c5a90a6e16aa910c5fb016e1e343c890ed0efa220491050e1837e1dfc3c990e0a5330ecc1ee5297817206fc912d225252b423c06b521b8e72071c90d5293a166107a948c79d01ad118e2108462a51f01040f7528d8b960892945c1c324494a2635a86e8a50f49cc0bd528587ce206e40d8854a50704bc2325281824a11928c1c51323061b9a93fc42b0879466e397919aa4fb460c28a527b82a6063a857c4ef0356048408f91e5241642ba93cc3b102ba12fa873c0a121cd49de02f80d8a4eb11ec23251a381b2468c0bd52738f261f7a3ccc79902f549c602085690ebd49be21090d4a4db0294935c7790ffd49a62c89267a15a1fda932d11500ed498e8c18512a4c30bb4929525f882210ea92ec78f02f9496e0918140915b088c10f85cd115949664168852a4af20fc4285255a3b6465a929c32702fa1e4c3f752518172035a90dc5f90172439a7fac149243518fe2fd8ff50c7e187a927c14f02a2008a90dc2eb243549360aa8190a49706ec14482448f3b1df43ce524990f6187a923d0ed247149160a7818ea46b437487e51198bf602dc427885521da1df44409119246a035a921c70f0e2e1bea920c77910ed48fe39882e523f548f63388726a47718041f346478c8e1c9a91cc601046948de0e7913ea46b08ac30f52338c762172918c7ef10ae145a917c02f014d48b621084bd0e2e118a915c0b70bf6439a8f8c2f123e148a60df92250bff0bac2ff5227816e035a912c4c90e5e1452911c85511021df442790ed016e17ec910cff90ad6081406c521f85e23fb290ec14924371adc16352198b8608823b0c5030ec1485e39883270dd2223c3f4521584220b1a909c81d10c5479e0aa91e6a4230724895520f83920b7c895520da37e187a905c0ad031948268478516a40f43b43bd5205836604f2901d08b0529480605f83e8a3ff176487351d3899219927f6c1c1099244aa332c1c3014246648e9885503361df406b45ff8d6e052418884c90e5e070c27b884f10a21f6c3c7888f058e0b140bd817d0dd21b9c7f680850b6218ec07d85df10de20540a3885d042a097433285ff10bd47f60918292a39717e48e551fb864e476c06b48ad82be12fa3ccc78f0f311e563ca88ac829b053435d82c6a3f305f48d180d6894b053425251f782460a528fac05103f5466e8cd8514a3e7476c19351f18e620c9a8f7c155097d47b62bf8370a3d7052c26391e98d6a1292455c7e51155479e1d584bea3a7070c8e951e5839606328ebd1d707cd46f635b88b30bf6084443d90ed0fb646f411a51e387561c0e0af86cd097d188e38f84648c3b188c381861ca3c3070c28a51df8382477639d8326a3b71dfc3f751d98e7a0c9a8ebc39b07b947562f786f4a3a746648e8d0e302f9473e3aa91cd8f06044a895c73d2255472e05c83e6a393220431051c7829205f28e2d10722fe196a8e1c7f1110d47063aa87f4a37f46d428b51bd83360b1a8ddd11500f546e62fc8620a36f14548dac857110946ce40c877aa363138428f51af81e201fa8d6c4890a3d46ae3008236a35315d48a751a781b21e063c08620a34b05f406d91a38efa1e428d0d0b30ff5467e35a84a2a33b144c8cdc6e92307223c4285155a332423c06c512ba2560c9a192c32522571fbc42b8514a22f1ff43cf47b98f721e8288ac04d009e06ea3afc75f0f3d44062aa85a2a1c343840be5091a122466287ac19f10c5439e06b861f0f031e0444350db806602bc869c01d00ed42d62a99182a15f02a4011508786ce1192841c0b901b1420639784c90a251f863f0885a9fdb1b9c2a786e89377154c8734179837e05e24d7c1e122a922e627b90d2916f0ce487a427d83be09f23e3c1e30f8d0d3e19c834e8ebb0a7c3ae48b58052044a459c72d222d20062a788008697153c1a5430f861e3fb22b5c3150ad522c64d789ba914b0c3c88a435386720d4a451c33922012286018912a913f16ec85a489b89f2436a44ac33b215d1e8e39e87a281c700cc071475980621d62298c0330a61220e39f86f886530c3c1944235862a08d210bc1e1042d08660f08218842b078410a43a9867a0ea242cc1c5210d145627b851486bb0cec1ae436386760d8a140c313050107be0ef81ee83db077c0f64237862a08da1d2c33d0749084e0f0821284bf078c12f425b83c6096a426c30f21010c96187832486470c3c1914321861e0c82421c34321051fce018834c883b0cfc20e435f86760d7a1b0c33b06c10d9619d836488330cfc20c441b867e106a252c4f909490f9e27e83e68f371fcc3cd47f18fe61fc23f0c7f30fc11f163f987c48f631fcc3d847818fe61e020cfc859033d) (ReplayFast.packedGroup 6 0x257458d8d510a022efc4708d47162e02741e683bb19fe349c24d8d35220632dc1908c59006203ec1a98bc5a24e043a190c50509fe140c5d980b90a022efc14c871b0e2606fc26380d717921df437d87ed05be0cac1908b80962f13fc28181b1162d2c6e27f850303620f4c1e78b17962e30a48f280a114dd2c562378b0d906a1fda57ac40b03212b7e0db81a9230d2b5e8e4832895171ce48cc8887a36a18820c8c9f305322f7c27f850309ea1404282819116322c5c58a8b0d0e7217e4310887f110a21ec44387d310ae207487687f1232e2bd415682b915162b7c58d86610eba217c56b80b9233212741f34bc180820d3a0c8c9f3032235443b48c2901da2dfe15982568ed308b41398ce083230a6427f8503036214042e783d3079e351c159819105be1da45e28bc1098a4794538476989fe140c30e88870fe21da45c0873b06451da628181b10a02465c5bf84c523ca293a0c8cd47185213fc28181a903621414670819102ee29bc5328a4f14e21cf43b485f9238618624f9c29909fe140c0d481b10a0214144f789e513e226849b789f30bf21ce431088870fe2465c4e5832b26e20f4c1e7819126d94dc667085030e361c4c6a885d9045a27dc61483d10df54dbe281840313b147268e487eca6db351c2628976a6cf033c20753658ffe1dbc979536190da4c763fe9106a12b03c403b4c13a6c230a49b6854d263a304c87e87f7215a4d9484a531da6ce305c2a6931ca6db4d9c60b854d26da304c98ec26f180e30c460880310c7603ec87e87f50ffe1fec0a3878b26394da61a39102a6cf4da49b3936d840e2f8c9b5c03505454da69b0854d21fa1fdc856909526ca4d9e1398c12a6cb1a2c6185363983a031c60553618062301a96cc05306d942562a685030a0a4b6460e80c7212a302a9afc07504ad4d76366815f05b526fe17882eb137d4d6e2d793598aa24c228f6c05d23d94a9e180914892f325e4953897aa6af1d1c356510f81f618ec089910f04bd4d56933858ea6a715349a8c69104061642851d0a326014d3e2a58c32a69b0af4112534b809607b29a4c23903f54c060439300a68f14ac20f53458ae60dba9a1c7870ee94d0620e933f801a0d8a99ec17121ad4cee36084b8a673170c1808224a66f08e492453358d121632999c53f03f54cc63688522a65f021c052532b810e4caa996c56700860d82995c5af07494ca6296817111221e2486b53278b6208ac89c5325850607f2991c6c30ded4a3e2b4928ea643159c2c8482990524c7e3c58112a63b21e498dc25f0eb20bac32c52538382494a98cc00f04bd4c5e43c8872a62b097c3e787a095df0bc457753138936107a91fc1c5247d4c463b287fea61f1d543c1530da12e07b2985c5b10bbd4c2687e90f10bbd018e0208062a60f16c42f182eb225914b631c852ca60b16c42ee53038d16195a604c019003e30221a5c5b106954c0624d83a6a5ff0c7418b8252a2e3157c40647b78ace163a3bbd2df0f6e1ddc97049aba2e226aa97ec02b21fa14cc03352fb840e00ac3ff92f98ede01a28b8c31b063a07dc00a831b063a45c40fc52f7802a079a0ffc22103fe087a97ac63b0dbe196238ac7150e461a9a979c04300d14bc604280a4a5db1ff445152e78b6221728a1c5bb0749321e2a58c86991f42cc4034c8b8a961a248a14c878c7630ca63bc59f0d4907fe29f801d03fd31ce368865898df159c1ae4c6b80a60dc2633c08b0b760e9a619c6890cad2b961758ae4981303c403c4b33821a193413548af90f618823e2c7c5115d26ae5998867186626ac64392ed18de1c543918c8f0d4e152c3458c8f16662d6463392ed18de1c7438a9125232a31dc645803125ce31ac1388c730dee08a436e8b2e93572ccc18e83171356039412649ab96662d6463392ed036a0c640d3831d062e04f44df89ab0422266a5acc319063a4b72599d2ed18de0c6438a8723063a0c5c64792f325e2302464386a70d162d64599821118ce4bbe110821f0a72005c0f34c09a5e230249778c33005a323c1388c6b25da31bc0da81a7062e44948508c77006a154c09e92e5130d4bc660492ef186600b4647827118d64bb463792f125cd4bce60492ef186600b41388c6b191e4bb4637831725e24b9c9728a86a5e3323c2a992f2a5df302463992ef25da31bc0d381af06360c5c619818b02e2288c513829b14194bbe116822725dd4bb6139826f18e6323c6358c3325da302497892f3a24a31da978c1710c7603ec19c87590f061e1c0a387fb04be44c415f92ef99164bac63352ed863a0c5c076824ca5d70c6418e9218a5cf18ec07d92e7053a4b8a974d17902254b9631d80fb25ca4b9e12e87cd0f12044a972c29f25c7044c8bc8656a5c3021405352df857e16c489c52dd8122087a96dc56700860d8a96cc56722754b5e321810308394b5631d86568fab1f5422952d3891e1aa2968c2b702814b3e02881f6a59b0c4435b885ea59707148fd46478c96191a964c6b70dd149de2c19277073148ee05f923aa4fb049409f46e3a4fa1b8a942c1c701724a1428b52c7808200ac03485330699200e0dd8107100512f60af86cd09794b1639f86a8a3071cbc8c152c3a3b60ca2960c149058b1adc16252bf8e5e130c28a51b18e9246c295ec73d257149460e39250a5770d5421e52b9838e145a140c667023a0a0290ec2f30422))) (q (q (ReplayFast.packedGroup 6 0x1e2c08a4c898032454262cc173022930a60b990d6979308ac970926b06a52f0e073807693ff18e445d90d6889311a421d43bd8c7242d2038c3bd1a4e11242d7807119fe27fc6a38bc31a6a126c5e48d550c72107c0078005074e2f7e86e8352979316bc41290b310221fec1d3800306a52f0e224807119fe140c2808347220632dc62c803101f628ec1a94a6d8a7208924ffca6d0ffe1e2c0388cff18b200c45e189ff08752f0e0388cff006229b43ff878b0a0614041a3910314e232da58dc053221529b6224807119fe1e962a8910687ab01043aa40719aaa1e9469a8639077a349c038843307aa351c62c8813093603f494943d58f4a34d41de8d27089216bc2198d4726020f3461440718f4a34d41ea8071036e06a469f813f0886275468a47a5889235542a78341077a349c2d7833d07aa01c40db8503035214048818cb718b2078c31d80fb086210bc6a3813f1002275444488911a2a42fc42e878906b21e9408949d58a0614145364449889227546144b17a1d61fea538c0fb022529b6029837906d911266a88449079e351a4ffc42d1a6a228607e811288933544224802f079633fa224cd5518b211248928cfe889305cc45090d9196e1ffc539878b21ae34d21dec3bd18b10d2e115834a878f150c21543bd878e30a42818501068a112469a9103196e0ef46a883bf078633fc6a388a11aa90ef61e38c29005a1a0c64d80850a0614041a284491a6a440c65b80fb045627fc67f83bd1a8e05cc05387750f0e043a4ffc339078e30a401685030a020d142248d35220632dc07d8a3b22610f1e2818501068a112469a9103196e03ec1e38d51078233fc45ec55106a1112622483bb185111262248c588d071404282844b813617341d9444988920ee46a844498892112c1da8cfe889700b407e833f178a44c2224c173076e351a1eac68307aa34fc219842d18b229c467f4413889611241f183e121e90f5e00e80ae87ab11a434180710a06141445e834108620f5c1ea83bd06aa31646aa89ff1a6a30a46a88d2708260cfc20a8443005a021c2d7854f1a2a031c1b5836d1912158401e81df0ebd22f623480710e261c8467f8d5513fe1a942a988bd08d6230c88387fb10f2195c209c5030a02104c31d8d35220632da45eccff1aaa154c23484ff0a06140445e8c5908760d448818a6c817702ec05e875493ff13fc28089f900e21c4c3908d3f0d4a27fa4eac3d31aa11a0e6a384ff0a0227540c88683035206c4139818e94e7140c280936893ff11ac4fe49d58d061c6c38989cd84e61be24dac113117745e432c470b835206c428089fd098a25fc185818e8d07351c38d87130e42140466686a711761be41858307136a1a0c4fe84c512fd1a0e6a38ccd0e261c8435388bb0e361bd437c830b060e26d41808d5517be140439a86830e162734150898e8e17173c27a8505098a25d44b786bb0bda1c2c4be49b589fe25e650189cf05422642385c5f90e1522ee6a384ff0a02064438987210d4e355466681b70a0622ec4a38a05117a280c36f868d19c234fc18284972576273c881829d052626da4a3c4ff0a0206440d481b10a0a130c93989ed0e6a06340c7809d01560b7c182890113aa071c05c91fa9177351c27f850103221c4c39086a71aaa33340db8503117627fc4fe86df0d1a338469f8305092e4aec4e69103053a0a4c4da419192f206444fc84c913fd064626284c7140901c627f85030a0201c44f789f10322351c26284c312ee27dc38d871306161be20c8c94719fe06442168c5914e334d46aa8a6f81fa20a62a983508323140c0388191199a1c4c3908828949f1fcc51dd31f0ffd251e0388191199a1c4c2818721086620a66aa86a71a7e1a344fa4071832206dc0d48071128e33fc62c8141006210b469a8d550c7203f4414841c928f06dc0d48433028124e653980a70bb229c23b4c5af067244c43fa90bf010e0e9c99587f921de1ffc3bc8551005e140c309840b26b6176c115822d0ed2484449c80a3149e071c05c8249257e28ec923884e9273070c05092bf128e213c12490ed1272238605f92388ed313fc2818a6f01422572038c4ff0a0614046a38769177e238453784c700e22f22470c5030a0213fc3b48bbf11c231646a381b102c647941e983cd0776354467f8d270062154487e849b0ffe34d43c59103021e29b607d8cb68ed306dc0d481910282123462c8d4703621da48f2816309fe1414055840f07a60f341dd86131aa233fc69380310aa243f42d787f50ffe1fe485f878b21de043c2ed800f09860e9a3b4cd470ed201c60c889d3036e06a40a0848d0e361c4c37a8a6d00e247540f34af5a6d210f2536c4ff0a0a27ce2f6840e8ed329b4281850115e90e0e1c192d88643070c4438514832306444f9850303621404190876907a60f3c2f691e51a8e29b457acbc3098a29ca3b4c3210322184c4f98d5115ea351c3b483cd077633fc69385510b5e2c5c1a987f50ffe1fe485f878b21de176c26184c9074e003c0878c58962f00c462c47699a8e1c4c6a8871b0a0606c42808c2923ca1da45368b17098a1bd45e14b178a0628b2536c5030a02130c2648a6c95eb0edc1e483d11a4e33fc614802f0ed24d6a190caf50322184c4f984ff0a06257458d8d5106420edc1e483d109de349c67f8c2914de00bc050935a864327cc57a84ff0a06) (ReplayFast.packedGroup 6 0x140428281411186311407e80fb189e440c638ccab018e31b2622c1b703522fcc0a085670ad234345ed87210b061c4c356869113c214841a883551a4d304e9748c3297e715a42b38bdb17e629cc6098be7186e00a462780fd1889313e281850518fe031c6854c378b060d12609cbf314e6159c1c18d0b2392304c07e8569186e2f6a609c583068a00c48928d2697e715a42b38561036e1c8414991c9182631ec6278029229e2fca627d1c90ace15a45ed8c13195603ec622c5670ad230de290852902261e2444893031a21304e2b485210ac2140c28280c706d631b41bb80fb06a2349a5f3c5030a0a2fcc0638be697b7140c2828cc3018e31c25e8c5030a0a4d8a5e5d0970ecd2d460488222964742ec99f4a658a06141496c48e58a02141404983b2905f31449b48c38868b0d141e880bd180d1b660e39090893f07842a492e6868b315c1a28c6118ca1b6c38d87130dea02f4603803917b601c40db850309ea1c8428085050db220bc53284c5164602ac1398c3d0d4e1a2c5de8bcb12d2239405c81c707760f34627843d093e440c9488293023a2d42591c27318ca01c43898721187a1a9c3458a7e94cb09cc63280710e261c842808c3d0d4e1a2c5e8482f84e63194038871309fe1c8461e86a70d162f5a36ccc5718c202f460381a90362063c62286d9045230dc07680808db313fc280882f146d0d1605e83d318260f2c60d40bd817a0ee41a24509844e05dc0534345817a1a0c0388c610a92472461b81e10b620d146298509085a10cc6288c6518920cfc5914509868a314c05e8683186e31840388c572392152463285b10456078443086db189210bc628833f14c90d1663080bd013a01c438984ff035206c4390846918ca1a94344834518ae0634885843e868b319434484690d0630dc2d881e1239215241a286d90862314419f86390a111b662818501189210ec19c913122061b643fa4b238c72445c8984a658c721d6a430c339069643c489848318c72195a417cb29098a2c8a3cfd26721f91e7687e926b014d1da60df91a28cbb15a4020820503d916de2a690fc882f0c4c330885e8237170c11240bd8236313c05e8417189200bc038854d21fa1fd419e91c909820f3c63085af09da13bc32e8c3914e6314401780710a9a43f43fa90bf010e31842d783a7094247243ff876f0ef24cac2db87f921de0cf45ed879f0ed234fc0ef81e1186a30dc11c82510c26100c2ef80a111891da601780710a9a43f43fa90bf26560f8c3ff87792176021c28184f506c61da40218049127206fc3ce80d88f3f02941168c4504e21b6661c865d98ca078c91945b7819e03c45f2804300c916ce19582568a5f0c1412b450d89fe140c1ca844f8276125a20bc0710e261c84632843318a61a94344843119fe110c62840bd823602f41e48c4886b71d5420b885c817b313c01780710a9a43f43ff87790fea42fc3fe8c4b02360d6c2828503018e30d40ef8087067a47245ed84ff09ea113c62283cf18c216bc995822d0f3e029445b935b0d72033c36c86130c2a103c05e837f040a2f92227cc4f005e01c42a690fd0fee42b43fa90bf0ffa312c08d835b0a0a140c0638c3503be021c19e91c917b613d4227879f074a1ae428685910b1e1ccc2fc80bd8fee42b43fa90970b221974431881d07d202f405f81ec8a1b080c8c3435b989601c40db871303521c84280835b18a6143462489d5027e3194352868913f9143603880870a9a00bc87e87f5217e0e9c227c5af079e31821adc5050a06312c0638c3523922f6c27a838317ca10cc6248c650a9601041028027010e43f43fa87f7212e42fc85681ef03da0e9c1d185910b1e198405f85fb0b6e1a1490983e8823702740388503035206c42828c57189e0634632854b21ae312401790fd0ffe1dbc21f811b1896031c1c18c3517ca05be020820500d1046e6328c571892152c01790fd0fea42fc043809d035206c40c68469089e0e9c2db85b30a5e14ac1d191c921760cf4281850107c605bc08d8363172a010c1ca8be48237152c01790fd0fea0d6c08d875482df104421e411b8236152c01790fd0ff6212443c8bdb0a0613d42808c51068e440c61c810102de197c32b416f88a220c4416879b10c205bc28684cc889f47242a5802f21fa1fec43c87f521760cf45ed850309ea140424d849d18a20d1c8818c3903c618ec96a867f0d0a21742d9839d10c620bc532844f08a201241b04a6589fe140c2828bb3098a29928e4c5030a0a15a42b38c35018e312a8c3c2731879435e63280710e2613fc39090d718a61a94344910ba2160d548a8ca61098a2ea2885c50106aa2e8a86bc54b085e314431c83872216312c2b390d6a217140c282836b0ac2435e00883cb0b5e318284cd0990d161a2466450999a861a446684d55872a46ba6a8c0d101a643d26a3c52b0a4e4d0269fc41506b61d521c1c5030a0a0e0a69ac0b9038e482406c401189360cf49808813213242cc3cf8011083d349e28185050ad2159c285cc79018e33aa284c85d1112195a222c4ff0a0613d4280850517222ea45d18b9b07c60f842858509093e1274223844521e9345606792fc9a1b140c2828c81018e343203ec05100f9344628185051926031c68d4cff8a060d545cd4ce18a0614142b48567190a031c6884ccd8b8617c265bc48b081d2f165e2834c9937)) (q (ReplayFast.packedGroup 6 0x1cf4918884c890f121c65b529f8d1641da949c10708554a3e3308694870b0e140299344a5070e5c03f52738a66228a30cc8810c3149a62028b0aa4cf4c3c08a52618056010432e8bcb00cd491e0e6818aa47300c4909c63b2169482e119865ca41318ec07d825ea3f74d5487e51f198d2479e988865ca3ab00bc9ad51d38dbe37a28e4c0fb04b946f600e822293770ce44dd51b18a9a49a28d1c54d06a1461e24391b08eef08b43bb49af845626ba45bc551116d46162a593028a13021428440638402018a898c54f265144ae26192a4a217070c95b48ad8d9a22b2857c1a3215d440e17491bc97bb15bc5ee450b898a142a86bc54d231d42462b493529a8f00b499e4d3f805e43f2693c5512191344624792d09a1b08a496f4d0b83aa4a7a67fc4ef2415338627691d499ab0bcc8e94c8d838e44aa10ac22b0429321617691de98ff08149474c7d85d64b0263dc1c123e1137e26f91e698eb0ce4898489f83c2227a426c73d109931c601a90a08f7f1d143df4c698a9a228a10ac0850b62085262cc55321f9313e33c9282988b15bc2b88726986f15d49a44c138cc209fa40dc51510360fa2605c1cb027d2fce02d836c97cf06ac0d1818c97bb16f42aa8544978715dc1b749ff80ae06ea1f2c0b907c924e62b481ec912f211c412482b83861cf4930430f8e7a0c3a411c5d90e5a187a3eac0b90bf20fa236bc1db0ea2147a35cc09104491a3e39f86a48c87073c19b464189161aaa31ec5f91515142e0a584448943071c95f4445838605f221bcd2d0d06327a12ec63b04b9107e27f8501173e296c2648ba4883b03f4989441b80a2104e078803500f50f0e07e80fb195d0e3e078915682db03d4215410f9056225a044c03300a22f0a008c583068a00446468089079e3212008c38f18fe01f40088c790b0601242a690fd0fea02246428c930c72043c63e87ff0f160cec1bb85af10ba078c63683d118164cf41388c74821f01f419d83770d060f0c634849f1919022603e801118f2160c024854d21fa1fe487787ff0f161fd441090bf071e31fc20e8bdd09ea10dc2228c7d0936106c20f852b0c820e9c1d0808907a63234087816d0826185c36b85da888b00442c18c790092153487e87ff0f160eec21bc41d18b2302a022c49b268e4c02008c38f18fe011464083770866324c642854b0c720f3460583b5079631f464685af00210e3e0228c81071e10bc63c438f8a9a10741a840458b06011421b8c79071e02f41e68c0a886f160c024854d069211a487e87fb10f210ec2818501068e440c321441d8a06140407e80fb18fe4da4636435d88d210fa022c5030a02160c1aa8c790a9a01141a3910318da012487e87fb10f2142a0cfc021003202ba024c031068901161aa8c790a9a01f41bb8c7f0886011441190b321521fec1b1800121f9011603e8c7f08860d5463c854d0b0611a42228c7d17ba0ddc28184f50faa302c05e802d010e43f407e87f50ffe1fdc21b841d083642ec3bc90ad0c7a1ae4250836306ba012402283e109da13bc20183cf191a24e40b4819f10c61a3c30b858c8fab01f41aa844318f215342228c7d06ee441c3fa90bb217e0d8c6a3800b074e126c1e88c848c8731b4285cc87192511161db8469076a10fa1c7c4690e2613fc28181a903621c842808583071e32142228c7d0782302c0c6817314b2297452d846b0d4a45421c7c07d08d21c4c28187210b061a941c78b9b0862110c63f444580fa2f746428c9308d21c4c39085830d121a94222438f99261a24640428180524bca03ec07d0a96344203ec50b0c8634342178c4f068234444ff8583068a2fcc03e8be70052044c3c18789028e2084448841d0cae1a2c5ed826f071e097408e82808c87142c1a08d1113fe160c1a28bf300fa2f9c0148c128a17142c2c1834517e60d42285c5030a0a142a140c64304ba107414086670fa92fce07e80fb17e6313c326838e986713bc0c64bf38a06140407a80fd0856313a58dc37f14c927fe28185010c7218ec6279103071d01f603e8537128f00d40f3407d8b062c6c03e838f14e6251c6278bdb068a344434589ff224a33aa4ffc6390a9a461203ecb1b18f601440db872104b201f414981fc8507051c0f1885d04be16b49a6407d963631ec8a78c371a22152c63d863b05061f340a387fd111230cc686807d231e33aa4fec03301ca01ea4a3cb1b1889230e215843a8e1705c44b5438f8a06141463843778ace15a42b0858311861c2c68689fd1a4e0ddc63d807d17ce251c1a2407d82760e3c01b807c928f00a42b385690e1634344fe8d27085e313c2b48567118627f469385610e1634341bb89471a2214844ff843319c10dde281850506ee0daa4ffc1750dbe27fa141c277050632ac07d825c97a304ec01a807c93fb30dc2b385690e16343446185210ac2140c28289fd18f60dec1b549fd8a061414063917d13ab09bc655494784e63352385c5670ad2160c688870b1a4e2fcc1a2470b8b060d142b385691a221a2423487210b061c4c35288c30ac22f444ea84310a0227f427f8a0319c21c2c4a349d5836e06a409f82a913aa453c63d4bd18ace15a468886890a4214a432b88910f12313c07e8113005a157c4068bd0988b31ec028932497e71a2429085292309230e2c183450ad2159c5ed8bf31a1a1a4439085830e261ab40db85030352) (ReplayFast.packedGroup 6 0x1664a0854138e724ae2a08c59d0d79503e384862080db19b4232406b80da0004035540d8aa61d6431d88baa8172bc41508b08a81317041d9540786d64ea43a4c57b0e4d124e3a484930a3d501689e8244a807102412b405780ae0db291dc1c5064d045e300923b022e08da3e2c4fd062a18043e28236a7cb4b0c06b53cd824604f28f9d1f301b54eb629b853f0be14c4e029807a8f8716fc2f8459b89e21bf2271c4e32625165e2cd85970d79045e40e87c28223045c0028110a6e3155429f85bf2212168a190c73906410d0e1a1940280c700a4031452d8a9e14b2898c02d22614d1e36193aca67b15749b8531583ae4d1a900c60124014c460158c58a60f19cc98844238ce2108a968c67926790d6e2bf92d0867f0cfc1ad48038686200a925c1e3262944de11493068c7f0c5431f4a77863a492a1a0c34114ed2f0e1a09136969b4f345a1cb4d053e0a845a14b4d969a0a6c5bb43ed87da2f0a312c62527c926864d089a6a80715dc2a254018bb64ffe8789106a7fb12ac0b053fb826606ea9f8c05127e1211e42387f8a7cf02642598160a7bb05cc08a800f014546062a980312302196a5a5c627169515e62bc81f8a36f1ce48db861ea79b2aa455b829d153926364ca846b13194e462b793898ab216926d1c5af0b623d7a5a5cb4b2721362e578830f160935b6554830f156535766d182031b152a1e6b682031ab92a0e5438a91053a2a0a6f6cf471bda080c6ca4f47840e08047a352619b823ca47f49261201548362ac938896972d2c90653c99b663c7c1028fda96970f2c5a586f3087d4e2e00a82a296972d2c906c7190e224ff28eecaa915120bb450a4b4b88122d2a8e1d1c323b92d2e185840527ca4e2c9e793f527ba11a42e782df0be61c7c90693e7279a09c41488b4b279207249fd53fd879e1be29c5c27327154f9e9f385f3279a4f2465b93fb838629329e4c5f327a24f328e1d1c32791450e0459142a7f34f2c57c53f784f226129fac1d9060e451a3afc04b0ebd4f762bc93dd048207641274adb85420a7c56d53f38056484a9f8c57903f543e62bc90f8a7df0c1c37c53ed805642d2930c20524c14fae0068350a7d31fd485f83a6a7cf2e9c65b8b74888b070c22253e58ade4f8e2aa85a4a7c32adc559846b155d09b615d826d26c54f7e7928fff040a36ea9e6cb7317522e9c9e68a5ca41b2adc5548ab515661cdc0e4920ca79b07042c593cca7bb090412781f9060e0a9c8a353db8a92154482b53d98e221c7c35452c1914600ac9604e158086010470a4f3f8086010479f53d7806242d29c8c7190e224e429e3d3d7149a2bc41738b52939f4f1c4e753d7a7ae0bb41718ae6a7af28a41708a42a75b0c0416d47dd8fba1f0447049cfa75a273a9e5d3cb14660b8452353d58e760ca29a4d34927a746d430e5231a462465a9e8c739241921c60e4873d0a2e21c48ec53cf8e221c7c35353cd8e76186c8e191dca7970bb41718aeaa7931cec30f434186860d041cc53c7a75a07044bd53c5884a125a3cac6b702921e5437447e1a5161f847fa53c382aa47929e0c4c107b94efe22c813083df012c0f753bd890a1b5a9ddc477210d4ee623e8140a35b075c8d653b78392145a9dac18703b9134e26986f4a217098488582d886cb012c1b253b3806601e2461c4d71185498e2649262a7630b9452153af8aee0dca9d6c1c9038625c2966c4fb25994eae62792a2a75315dc1b552a3a546277279ec5691e794e9e39b873b175944de89b857707312cde2358b36a74b11ac5b753a38aa24bf29d0c08f011a06ea066c015002e03322e3c5c704454e7e04b81baa73b1204940539b975a2e662358b98a73309c416e48b988d6047445c510b83560a4a45cc4c5029622e2289c4c90a26442a9cbc5c704414e5601c8080a7271c4438f848b18ed4e062b785a4a6230aa49c04797a6221e5a9c8c4ed0de94b3632f92cca19b06ac86647cd86aa10fa3b6c76d0f994e3e2de85f0a71b13bc0c9538b8e321c4427686f8a71315bc2d1538798fa0bac0a49286884711ec211538594660bc45965383868e19342a2538184ca47f29bfc64d0875108e2119132a6fb05540c6490b8386242a9bdc4dd097d49d60929274a6f3049423d8462888b111428853778356119a9bac6b502961b9c3cac79502f5498e93192c8a6e70bc451853718abe419a9b7c2c904414db639a8516a6c704bc14b5361823a11429adc2af0d4d144e8718512a6ab1cd45654445a1c61112404c8092651213626482f110994d4e13092a6a69b070c8e3c2e7238d0c9639e8324a6971ce428b53498e72143a9a3c48909c6147a5a5cb4b16ea0a745d653458dc21b7480453418da6217a99fc421092d0d962b68364a67b04bc14a51ad89c246b2181c3030df54ca62b6934aa3af215c40e850f0a2e13040cc91d6914b070417888a4907f20fc3f4419789de47920c0c6a30b5105fe0bf819703014c96244931f89c21b5a989c4750dad4c463e98c12a2774d8489d530389de0f72980c6a7092d4ba624b842d08cd4b9e15c807e8307023c0c152df89ba1bd2968c05d03f54b06299806ca16315a432e90b10b1d10d626b842108694ade2c790b103dd0f5e00a83d69343268c23589a08307060c05748098f5220243ab4cb7839232da952c7f521760d8a8bac2cb044906562448194909b45d4438884c996f)))) (q (q (q (ReplayFast.packedGroup 6 0x542627686fca86b0494a1a47818e7217e43c09250aa0f160c310550586aa0f72a13c731284d4b0e05c92c2a9ff02e4a7f53d5838a4f5291dc2e52475540e27787ccaa0317e40e491c2a5931cb4964460d8c1a0912a7fc737258552e61539414a57b1c5c38782f929720b6242cc85925794a3e39a928ea9fb11548f654fb8062154c97254118036122c38b94110d1d1cee0e485f90e7501b623c806c849f08e412754f9975629742638b9e98d731ac8fb54f78e3e1c4435254f5806e01ea974c4c9061d1d7e2b6875e9293070c0e081bf12912b5e097867925d2313a39dc73b15ad53ce0788256a457071c9154c778e8e31daa78c66f235553be1f9840ea9db1c6437c4859a11e2162a75c6c3060213b444154e98cde0a52939c02b24e5539e38b86f8a16f42dc99051178a9a435c2b39116a9cb17ec1905471838e51c2a10c72f2842509aa71c2110fc153863a79414a4f70bfc93d516b85d645aaa6fc1a105b553760e5818b29b706ac0a04b0d961a0d32a6cc58b2185535e0e0814b02f5535635a87310dcd494e0509252a9a706c439354d18c5a095aa67c66f0521437686e932aa99b154c2a79058a99743bc693459f8b3e1902289c72f0a2552061308291051e1c5ca4054c99c2e08b479754c78aa2228a2efc5510456177c87888a2a4e749cc03454c58e2e1c34354449b8936319a0f7c56d03dd4fa604585bb27d1530e2028256a9831c5c37b54bf838e035a94ac1c7252a1452867d0cf0945469e39980b90bf2162c8d354bd850e07f2a5dc1c7236d4b262ec92c8a973068419b54b7839e0c248a354b581424a5aa59c5f927a152c618386fca95f17fc94554ad90aa1df4928449383ae124a98ac743262952ae0d581a3031d52a60d28244a40f0844928920711c11bfe06586fea94f072c0c750f9855e19bc18d8293052206dc09590f90e4d52960e78305031d1bbe0e5929a8dd71bbc3758726a947115421e4c6b8af619e4635513388f644caa50c43d26d209d28cdc4c90386466aa4fc73f0d4d527604c83b2a93715ec3368c6a896312c421e45bf8b7a16fc393549985b2089294fd29f20e526364c68990a6471d14991526d98ea00bc93654978aa6153480654958c76097aa49c02f292315342b491faa6330afc98c8216a31b00c48c652578296495aa47c1c3098a14529b6c1c726d9523609185e0a317462c08853638cf24d8aa45c1d5279951e680794791c994d462b49350a90f0104a435489802e4282a43c20100d117361f5942a8137026c2e68222a90b18bc2d4509b8aea426a8f9c1c505da02848f951dba3b60352a41c26122ed427e11485e3213e44b2999c14905d605f2843c74b210d495e0e184c52226495c25145a78a8214ec2d3523d8a0648f2971c64704d510a631c80fd25c505660ac84290975066611f81fa81b708e499990a481ab03540cc80daa90306ac16c547f81721afa45cc735117151f6361911aa8f74eb488051bd83f207dc29f91bca7a74f4c8cc547984563daaa3bd04704563dca9cfc21f012a4e7aa3ac2a1232d51ce31d82bf04b5221e39c8887282551c639c911928254fc638f93f1052951be3458e6ca4d749ac051546d8aa215342a9907ea8d71a2485a54698a7e14e42d15467989e0d6c96854658cde0a4aa31c263051d517e927818a9a9b0c5c18e824d849e102c1264cfb805a05c405348778ef221dc8884cb58ad2163a62bc5b10bc528ee51d8345196a01c489291a319f5309e050834e9477449467d8c2718ae32d46a68a3b21b1309e2ac912519f600bc4068c26a6874d0c089475f83be1d7a073c4ff0a0a039c1cb945ea8c349b4451545f8c5e103a699c5550c5617c265ac0fd01f632d45398d328c371b94383861aa52302dc948545d8cda117a307c31d0c1e1c9aa2dc57306d5516626e9278a8af0574a2b415f82be1b3416c50878572075419b447f8cda11fc843545782b2008aa2ac2b70285514e39f9381856e1aa2364c60727011b1636286c90a8934fe2a98d3e8ce315c43388544a8a308e41ad544f807202baa26c1731026512e42484cca89310b46a45235805e48d4a1e5447906a222a1d4c4fd09f2022c2dd83a8977f13f427c84fb09ee2efc1b38bb8908b50fc42284caa88b31bc85d89baa87b13f427c943ca88708cc12851a1a1fa468420cc63909f213ec20c489789f213ec31c84cb112e1062265c4f909ee132aa20c4f909f618e4a20835289971b6c2655441a3421062403c837100d50fe27e84f90b5e0e82637c4fd09f631baa1ec087074550ee0b984cc908b42fc4225439a1764b6aa1bc5af074d4bee02092faa86b120c0365259a696496422945dd8dba153c2ee4117817e045a192c1c906491e5e07c80f701f61e5a44ec03500a201ea3d8c1eb251e082c3d8889ca8670c6c3378726a8570174a15543186161bf2a17c66d0d4d50b626884890dad50ae2bf836ea51b19d42324347868e10940615287859a4a327fac149250e3fd2322c6490c8a1c9a233c6710e4e19242335429837e0bcc050817ca84f0714a12c2ef064d439e0df90e6a357123c9624cc9817e46aa663ccc9198e06eaa11c60103d615aa918c73d246150863f78857257148c60e49230a83f19ac3348544a83b170c35c541b8e960ad4a0a54198e8e179c33486a6a58707149615417856e16a2961d2c301b150561828642a823) (ReplayFast.packedGroup 6 0x32640db80db098210f453988c50a0606a4280813d192a293c61e8c6517ca30e42a9863b21fa485485a87f50ffe1fec63081470ede21e432c86d118e6097407a842b0a8634ca639c29f25e5293e53984ff0a06140452780f501f610ac65e86330aa643648c587fb02c621e46398190917b22f46ac4c99836e036c39084c1087a29cc14988c5067614042828c491a0e32a40f180fb0c76327c6558bf10086443c08982bd0f061e243aa889101062004681940919de021c0458c1b283a3262655c63b01f6036c66091a918f209e412e8147111220049b58d02993f312401688671835325664a803100562f9264acc4900522fc2625c3930b512316462945b19d6130468d843d189629cc655882981f620a2647c5030a0a323a5e8c031149d23165e883551189323e2b98372982303c49414bd181b61c8438986a92909276e221954d191e4b5a4e6c9db13ba130c4f148e58612095a46bc6290b4923562ba85a4886f10dc8b140dba24a036c462c4c1087d1a0e1bb9334886f100c8af40db81b6130420281a90362100c2d9818f09fe1c6c38986f90a0212340c843c7878e0eca0f2c62b2201036e0f28bd101b6107e1e684c10e361c4c0d481b1031a335c20f40dbaaaa01c426091cd0a9a036c60184372aae10f45398be8886f55541a240dbaaaa0d1401581e503d201c403e80430a9a441c3fa833b09821c6c3898503035206c4280843d082229cc06d84370d061d5407a842b0c66150c88b88c5031a273420f48c591ca465465685af19711a0e260871b0e2613fc0d481b10a02078446a88d7192a130c26288dd118a1bd40c680a9266d10de0418437195a022c0438c951822203429c90a4886f32f428085050d0650241d98c95197214e4430880d1821036e03881e503d201f42a691070fea42ec996802b00860cec1bb85030a02078c07d87552aae556442e86330856007c06d8d2d086e02141dd8c3081b7022c0438c9f01b630c2aacc0830a0214142d6839f076634b2aabd1070ff621e43ff878b0c761d6432c81630da2107a8e6d55500e207940f4807d1a0e2fc42a58043068a09bc0148ca903c603ec31d91cd06760ddc280850521761d5442e8895010616b41cf83b319dd55563178180aaa70f340c65151a2a22e8a894d107006244a2aa8c54d2a9f00c48c54bc580622f12aa6c4430ead107e27f850129f2107c26284c314c5552e1228250a8b7140c282838128b5552667786831931551628195452a8f11ac5ce554589fe2eaaaa1c5030a0a15cc1be836aaa7f18ec90a4d1f81ea20a2656c5030a0232b49b48d1e9973140c2808cb926d234e297ac6590a56444266bc3cb0de90796139826f03c926fe4df8a6283cb54fc38d871309821be40d481b1031e13fc28081e5091e06420f2d53f03ca0d14038850d19ae05d408887870f121fec44891252a7a435c683854b25e954f65f48c691951335e6738ca717da03ec01488290226334c3c1842f076a0f3485f882119b2335c0228c1683cb13040f286a32a79079639081b704de0a5c0f282bb224a13042818501087e10f424685a70856550600c90a0a5330e4c24b47258c5651ea0f2c4c10e3613fc28185010a0a4fbc15a8273056609bca9f849706aa4aec3928017003200e40f2842b0a86100c2f892988e4b130495d83550e3606c416c87250372140c28085050546100c0f385390a7610ac0108225076609141ee80ed04a154fe260953da24a10fa97dd2fb18d147fe05c85f923fd536632f873329b1543e020807ca763007403d53618c7218ec95eccf314e632a2258c4ed22b512b625684b0937f4ec4526496f937e25bc17289708ccf199c9b0510b854e4af488582930e1a543aa9dc74b2a1e5192a9cc50116961cfc36086f50e4e54de2f485ef283d54d615a93f4a7f7005c00e809700ee04dc9fd5533806649924f2c9eb08d62792a98c63b0a9e1b742d88659111220540a39318a16f4b6c10390b6a42b154c36d8b17962e0d4a11ac2350e0e4852912c0a1244954be24786aaa3cb072ca6d91e4aa5b1ce4310552b898e20faa94c42108c148763c794288fbb08443ee921c93ff15542f8405b80b627faa93c59d0b3215128f0c73923c1549605092caa7df1d149f75523839645640c555218192008a92dc2a924b5547e1769210aa3b136c0aa94a6a48f02ac92350cd8842118c26c90cc907f052c8cf883f1149546e02994f4a2ab071c8aa47498002003408945958d821bda2c9c5950a42164a2bbc5770e911b168ca81928037006c3624671803619c2a2bc01b28ad517e00d945ea49f006c92745978036165aa0cc01b2831507e00d941ea407006c9014bdd80362f72957c01b255d42be00d90ae8bcf006c2f3511f8036447a886c01b22191af600d86bca117006c845508980364222846c01b2119008e00d80228a8b006c2a246498c9212a421555198aa20d3aa8bc47b0cf520ae262882aaa2b03ec31d924aa9a700bc1a6548b835e534a931c1c324c5144e0e18512a4771cc491d52c985d24b2287cc74b21f14b7e36092dea76f1cf49db537b8d824deaa31c2ad2915049e09394628187006c06153dd805a4f72461c8c3087d1e561758794a4c71cbc9315375898e4dd2a89c5510bb548ae39c922aaa2319bc347489b898a226a970c02f25c1543e0d18336a49b073c926550d83aa451aa85c62f0b45)) (q (ReplayFast.packedGroup 6 0xe7668380490d120e5c03843598d0613fc28289e70d0611a468393610092004451d871309fe1c84280839706fe01c43528ceb0a961a244718359179a0e741db8cee86b30cec32b88891122217441c835908d91a0e23480490e261c8434183970d491a0e02483970d051ab6281850513c91a0e68393610a0a01c42a586890cae222c85686830d5a27ac68380710d12012438d80f111fd1c6e024805f002217aa356cd070a961a241bb93610cae22443c48889217611a40248011147606dc0d48501087631240a084110e920a64159837f257a107c67583b703c60c3c42e889519de0e745c145eb817245522afc56d10b910e61cb80488853021c0429548877b14ec2d1425d8a06140441741b9856e0ad44e44049809209741de8cd1002228ec5398431187a32844148cc0809309741de8beb0d5a06e40db871309fe140c0d481b10e42331421486a9198e2634024843917b6330c102954300e110e6390825d0e260ef466284290d5206c40dc81b70352331c3568503088627d2024c25d077a331421486ad009242640388389087510de00a90a0885309741de8cd1002228ec2198cc114de30f2024ccd1002228ec27f8503009210b424b8cc5187a10cc33e863927ae3302024c1b9036e1c4c27f8503035206c439086a900910ef612e801114761c4c3908439086e10cc2168c950abe1a9c24585590e3608041de8d071a76319464980fd0bd6235c45e43bd8cfa10a462483bd18a110a610087210e261a9c2ac867d118a31e467985eb085216942a7862b1a0523162a994fb085232bc4068c2323161cee138817119b11c6e21b855f09161ab44c4455f802228ec21b843308721ab42af8071068a081c46289950ede1a2c3ff8c691a0d157e39d84378e361c8412e87130d5210e435681b7035210dc14a8c811162080419b898504e209e4658443784ba1ab421c855f0ab21c8438986a9086d1c6e38d825d0d5a10e42af85590e421c4c35484ff0a061a344c68201086e324a38dc50309fe1ab4390825d0e261aa438d92a308722654100855f0ab20e24317843b22be29cc6498c6d186a53ec63c471b88721ab4390825d0e261aa44ca82010abe156421b8c808abf1c8438986a900e2081c84c899488731ab412e871309fe140c3908c0312de01c4353868b08722fdc38d92a3131a157c101839906ae01f221ccc03002228ec219842d192a2fd431c843892df300c0088a3b0ab21c6c2168bf50c7210cc5f885530d5a13fc281880d17c625bc24b867d0cae22441e787fd149d25be2ac83930e37300c12e87130e421aa45fb868d101a1c6c5f4863b224a325421c471b97c6300c34686ad035206c41388be503162fb40b8897e8d5b274c12ec96f04ba1ab447b8273002228ec219842d0e36341a356c8f70d5925c604391c08d5b1ab4038825d12de004451d842d12e22f8c6188c2d184631a43fd88790a5a09cc60b4a4f98ea2ffa4b8c6ad068a01c412e896f002228ec2168273006225c463487ff0f161de45278171022a003c07e8cfb045a34e2527c031114233624b8cbed17ea351c89390d692df09cc35687130e421a9447b81a9224a32540db813f0d5a0d14281843b14e625bc46185410a764bdc527496f80e213fc28180f512e22634951839906ae01f41028bed12de2fc2532c68927ad293e27f850306824a8c66d8cf7196203ec4b7497199b625bc67b48f780220f4451d46ada24a1ab42ac850311ee550446185412a1525be1a68bc50ffe05c43c588b517c523de356873b89fe140c94c8adf29091c6e6698c491836340c8988cf28d5b449413981a903621564406818b056a0adc351867d0e3609bc16c85830532325439d8ca719ce18ec356473b992a19f439d852511ee43f43fd887912de32f48be8c6492df14944b7865a91ef341c31d8ca88e77325433e84ff0e42141447b8c49183605c44b9897112f625d463b873b12f923de00884ff216a3194618817112e20c3c4bd46ad99a642d4673443997e242d4601441f86720cec675425d80220f3c51d41ef80220f2451d41918042089206dc8fb11ee11ac47f4049a546331a008c25d0322036c0db871309fe140c0d48721002201245f8813d06aa4c040c880db0e2613fc28187210d5a4a8c5fb404983220d14008807101b613040db872103de330421e8d0714e60a4c654863b230a22240a3804883df0d5420f4049a39209e421c401183220124527819100e2153487e87ff0f160d2412e80db098206dc390834503de004421e8a7114e62fa4149917283df06441a280710a9a43f43ff878b0692036c260871309fe140c39086a7087a10fc24b8a7313a629945388ca10fee42b43fa909706ee080c2c8868b197a346c13c81ee949f06441a284c125761f342468a4e887345cc008425d83220d140c880db0e261c8412e86a70871097612e8a73032201c406d835518723304650854d22f930e61aa825d14e600a402f819100e223143b5876f0f0e1ffc538953c918b081c01480690502543a21cc25d14e606a40db805f01b604f4014819100e206e427f85030362125c9518cb1198e03ec08987891122350c31d918484bb06a40db805f01b604f40c880db09821c4c27f85030e421a9c21c92bb092d064612e83cb04ba1c4c38d84c10dea06a40db80db18e204f427f81b10a02554c0c84045a17e2084022425d98e2) (ReplayFast.packedGroup 6 0xf2460880f10c5e225420748bd83c603ec98748ab803612fa452c5af067a153c31c91050f65225620384930b51107631c841c911700b49a1932e907f0ae43a586a89073055c073483581be039a1d8c3b109751b267ca80fb1d85155e5848b0108d62c120adc4c90986296a0abc15b02ae008a064c55707221b2401b83b507f60fcc064807a905f0b844384803834a48123acc31b0246039a39dc2b129e11c9e24794550e4331c4355471b8552452a389c26105f2442a25ec42109ae12f2377c14b0e5a0bcc26392891156467a375c1d7024a4ee2356c0c304891a0e11c809a8c8f0fac063464586f653f202cc05900aa039a1e0ced7204a3744322876f0ffe0f0486b901c8783081c01483c12072322c82346458086081c32243c18c8e37442178433208e40cc81f863907823964341878911221ab21e0c6471ba2411c21790330c7210cc81f83c1205a107441088890d5b461463890428d0700b461446478c8e1e0c410842f0866411c819903f0c7210741da902c8c8f00a4217811301fa40ca322c02900d1183e3ac912718b1180e36182fd0df116fe245843e8b4f025c07345778cde4d6a286c1cf02a60bec0c545058aaa447c3e1450386fe0e54232405b8172071c3be888124ee54b2008c01100b51406008926489ff0044a9944f5802215da239c01127f5119e00885be889f0044377444980221baa221c011219510e6008939e88530044971441f8022183a20bc01108cd0f8600893a08787004432243838022501a1bbc01123750d66008937086a30044a19434580223112192c0110c8d097600888028497004494d41078022041a0f7c01114ed06ee0089114837300448a641b7802244220d8c011221906a6008860281f3004439340e7802206ea05ec0110c8a4a4a03ec30b00eb13c436286fc80e3003c00280a4809303e40b28114802301d4008804903de34ba024c075002206e4629401180220e54024401181ce02f40088a3b11ee01f421681a900e2308c5378c3080e302f401781a9002228ec21681b100e215348c4835123161cec1e141a9809231c41a2407d835206dc0a0807c81cf039c03a825d0496314a12ec04909fe140c227424b81ce01d4024850d03de06e469741ef817a0d2492f41b9817a29cc6a188291961039e03e82b700fa1c4c39092d280fb46bc0244075809207bc60881ef00fa01d4221824b01ce06e405e8049072e140c28092a10b4e18a421580f506a215442a98d5881cf02f40738049072e13fc2818c0718ca0974017863b216a19f434692a3187a18bca0b424b817a0d2422440e781ce01220f7c07100fa01d422180bd068a435c3ff878b017a0d14018807103de34ec5398a71197907be05e83490a9a11a434493d70c6610ec05e85030a0210ac07a835080fb004451d807d03de0f4460e41ef9636012203ec1b100922c6c038807d017a153401790fd0fee42b48488cc30ff621e468d8c8713a906c6638804880eb012427f850300ea092c0d88b97072e004451d83b700e211a438984ff0a061c843528d2d0d122f1a0d8c1b10a0613fc0f7832508724a8a192c04903620e5c0d481b708d2050414c80110a060acc1878b6e836301c41a280bd0a9a0ddc86b835116461fd203ac46900221c4c27f85030e4214145d98b8900ea1aa414c82b5061e2dea03ac5030a0a13fc5d98469009200440db81a9176a06c439a807512ae2aec0e381410a2a0acc42d8b7b0fe251d2125c0111476140c27a850107c207bc12584ed09de0c944fb872f12ee0e0c945884f0fb627d44f786b506b206dc2818721052609641308c7d13850e0e14c850309ea1404397928b109e216c3f888a513ea27bc4e586b5054e0d6620b89b2864b13fc28189f0849711a402481b709fe140c0d4824b178e2e5c03a895d0282012402f84ff0a060a6415994ff1701092e2348011147606dc28181a904962e6c27784ed2a8a050452c829905662dbc1788324849702f4024839700e20ddc2a691070fea1ffc3fd90bb0f1620dc1b184710e921a2463241ef837211a402487130e42304435241b9836e06a468840bd83de02f20d8c4ff0a0614143568bb2817b012407881b119ee23dc60d842900920e541c18ceb083e341c9b08011147613fc282840f113a0edc1e7861318f233bc68181df0ada153c2d7885d10de1ecc1168c7119a602f4138802d195203ec3af41b188d21c4c27f85030e420d640d892a30d5206e423487130e42140c27f835903624a8c35280490d520aac8d48c79181201fc28292d919d614045cb8b491566110c0f58cf3167210ac125839d8a8214ec2d241b98532004418781b88363341c0d8868d19820aa468381b100921a24038835908d210ec28085030cfa169c2158019003e01ec27f93e10b5246a463c824b073a2d240f58b38873b11ac59b81eb168d06c623481b703520504234843b08224af4624829906b20e746839361002206dc0d481b10a0234441598ba316ee11cc32b86550a9e20fc6818a6104e646540c5447381f600444448891028e1e2412f811105c60c921cec71309fe1c849c08ba886b3341c9b080490d060d64037839d19d6323c038854b0d12195ca238472873b0d6434184691a0e4d843898721073a11cc41d88350f16222c32a938108d200440db84ff0a0606a42808bc7179a110c624814105320acc088883f1709))) (q (q (ReplayFast.packedGroup 6 0xbc45a94b6f8a7617c24a0ca0d151a2a4c8658a849227244c5b782eb1281470650489c70fc225f28ddcd47131146e621f843b09a210aa639cc7321032d2c5f14bcd8346062a5e4c2ed2a491cae2058bcc8c1f00c43074049805a0122363c02f17910b5e36382d687631ccc395439183864202064c0c9072105760ae83b08e37048c38d46038e8a180a8d4c2af2a7546761bc951a837307a40dc5175805651823d8c29f0f611e5e39992b08bbf16c42ef431386261e5a8b1c73323713fd617692528b7b0bac7fa43598b7a0d62858c2052161434e00b90d29c4f389c4c1514da0ee3f0c4148ef6935f18ec4d75131887609d4599935d26d111ce04a8472a24f005c9d8511f8a7e00740fd41098212039a16bc26905ad445650a8ab905e22aa2886c7470d4d442e1718b62a21316540b051058b2e1bda3e2c0bf0f891926324843e8dc71cbc371483596122bc414e8adc81df03bc41a46758cea03e2865c2eb24c521365148b0b160a21345784f699ed22bda658c1f9196207da85bcb0524622bc2852c05903f53d6e7ad899a8f8b1adc3e2509f8d86046a84cc29b1331422e1ab920095df0b8c577503f856e1c9a819c6c30ded40b636080f8a04b48c459350218cde1a9a7cad2311345382e38c86fa968f382c5a34f69a6e62ca27adc9a905e225b2783cb0b05e228a2571cae31b9e08047984ae3840e080c6c74adb95b62bec14d8ae29c4f269c150899a9c3f2bc44388b049c175064335949e935707a40fc81b9935606e26accaf1196e2c120d4c53f0a8619ec0d445c981f20f0c25685c89a8f272415089e09a87406c76a904510523e9a69dc00f178934e679082051b6934cea7c815b14c613145d24d2f95722acc2648a149a5b00bc93594d29a372ae41778aa89a0f3f5c72282271ec512be257843c9a0702fc3e24cf78e5e4672679c54d0f3e1632212c2611871105e20b928d0a8904a60948424852f0a541378296904f005400e882703cd041e083843a85bb0c3413082dc99df08147834ceb808654625adce1f045238fa52ac5510db650022e4c5c90d9d292e2e5822094832d6c5258a4105d22952673c2291c41336e7f48e4104563d723afc33b0ebd33662e580f899af2aa44388ab299a72aa49188ab2905f2aa4559882f154510e610f80210871116e008845b01cd0e0e4fb942f0705334633c812f052a09bc9b14cc39986411a663ce7f1ade081470d4cc5845a08a465e8d5f040a382a661d01d1dae33064148fa8997b08b41148e2699730dac1b68cb18a6e4bda657cf331ba208148214cad995a08b41138f68995b3f741158f5a99573d8c800822b1c8932a69518c3528564d8a653c47b24f9328613882730525327e169948a8c93192421d4a4b85c20bbc5254b5b85da0bcc1738b5a8def1d0437b4c99a7320c320dac2730369325604b9174836b31c40a141a7834e06d409e4c93812e0892212c42508c1255e4ab947a97ab155463e495792ae440234ac7330d291cae39a872b17a9323e1e1843a8ddf17643774c8b8ae64a32640c723036a1192165c2cb087131f623385f0859b172c1664c79966610f222bc457092d31de019818309fd16062c0854498e717bc2f48c028043007401042cd859a0882636c477087d319673a868b1cf115de3a5857698c301640fb40dd81ba0f840b04c5388ee04c2628cb4b061931269ca880d05fe2fb2622c66f0556527a61ec73f06a11b5e1e786d698730aa48fe4c3588d24eaa618c1b903f930b60e181bf123d2f2e07c81b9180607f2143c28701f119d691e86750a8925be4a2896f196e253a22bc457087901a65e5806891730c4c05c88b898530ff40634c23878610f260ec68b216d2fc6112853f17e1306e955929e982f39a43458e64981313b41ee4c079c8a1a247244c038cee19cc2a244bfa8ae12fa5ffc4770cf52fde112854304d52fd62e480f897e3150c33d4bed8a721ae25f5c7330e6a2e9a5f4c67b01f10086010813085970b2c0734be5863a1bc42f485ef078615125f1c6ed0de203e234dc69b0d4203e25edcb510a722032325c64b0d9d2f365a5938e978f4f1421e4b5794a60b9c5ab4b8197022f1c822868d206d2f1e345869120752ed601789d29737528c24b48bb917604525cbc48902810f061e08fdc970b507c3534b83814229325c0cfdf1fb61a247eb4b7b8d123d9a37cc6f90e2e160435e4b6f922625044af926312cd2d1e52d8717293d2cde04780ae96470cec19e9020963719ec2334adf835a06940c54abb8aba333253bc53703f929ce2be94bc930b261472b49e593ca17c2192c1e913560c9414584670a890f061e0904294e319e409783e1255d296e39f86f6949f07f4927908b01cd28ee0d681a5031d27de38b870d0d4d27564fb89d5149927de17782ed14c527d60c4818501cd14ce23b927e8a4300ac020852080d71fcc299806a8ecf297c1768b748a43019c97e87670a424c324f7c1cb0ec12796a0f81b093ab0bcc5bc445b88b60db24e9c54d23f5272e09b813307c1270e09b813301cd26ce09a813901cd26163458e5a81d3493c07340dd81d203740734977a112129a4b7c93b12a60a744a2495d86320c0416687530689255e37683448037006c25c4807900e11b247bc83708d9238e0d7801f003a53aca9c8160896f12dc46bc5c90765231625a948a912b16c484f43918722) (ReplayFast.packedGroup 6 0x53140d88c3d0cda44c218dc5c30e960cdc18d94df08514e0e0158064a60315541aa8f06a32f48f46a693010211107e2a685512015090e121806b083e44944fc941d0d564dcca369361232e0e644f093c525562e041168e48a6c300ac0188d78a32f2d6c87e87ff0f1651447ead409270608b49e44e0f9b66081478f445d87761c0a20fc24310ce11745ad90a1002e15642c186ef1c1e16a48fd85a5298a4b14a0f8223083e1d2c4e489df232e278a707c2432142005c433845d16b6171c00a8c37004a00642ac912504ea35349b094690b4608942b8857304c20b4416780f916b645ec9b994c3066a039c0988441069a1fd43ff90bb0f16383c9c1822d1e3e1d5c7ea53839d8e3f749bfc1710221383e70787571c854dce7208fd3045a3fa29b0c2432142005c433845d16b6171c00a8c370032156489282751a9a1664a62843b27064d843a581d906a210a410e8250a6c34dfc21d824d043a511c599445d8ab21174783c5a923f63c1c4ff445d848615648928d4d08ba112690685a328f615c4224843e88bb15646a694c527b216644f285c308ba47043a581d9066e09440d2860ca38309349b9825688bb3534850801526c2188a121c06b1a9a090c89282710d564a6c9e28399238203b401c880d04ae060c29b8305065a10ec008944f068211741f051c18dde090c035912504e227e49f9948b224a09c494d820f0d564f1421f84ed29860be418292ef048e44d42c591c0a78b277c2c589e0a5373b147f3900d10523e5a121c9f9224a4284433855904e2005ca45824328d24f142d14243a7b242844fc912510ce09c4a458019002a35340ff94cf2962090c3a582f9065a10ec35483c325de19b411d8131253552c64fc912510ce09c485080250cfa522c00b91fb044a0af41ce94b1297a15444c790fd08821fec41b8470848744944fc886704e24284012948b0ab2090c33e94b1049a53ac9c0830ca9d719f415e821d2a4e18cca5e8551216a3b248be8f9aa97b3fac75d910f1f1952c68078f9924263fa2a45ccdb28f2515ca30c82928b73b1c74b822b1bf1515e7cc8f4d045638aaa23d2d1118550ce2ec8a0aa83b0f4421f5301a7b20e2498054199ece36641028f04a7e739247268d631c8238ac34493f2a81339246b182051c1d2d6e6568b5b1c954b1652d871725894fee4ef85d913c54e5e89e8c0884870c1c7838257080a47ea0ffc24f04720be4197832d059a07fc9cb824301f20a3416553b1820a09aa613c9690bb225924bcc25727f60932377c06b0dde309c4fc940912f2280c14f89b70e262714a0c93b12555506618394b712f60b9c5c0540993f2309c377806b224a2804501858b20164f2c9d85375a55637047f49375201d501e9d68340a80344949e553fb81c209129fcc39921ca421247bc7fb0d1223da7f8c25707fe031a613c6ef224a15648af90a100320ef40358c2714060a7c4db8cd11185309e37791250ab2168c2b9915f10ce27e450193cb27622814794900f1c963b1c7f88dc11fd2012c3288c272a9d4f2e276843ea78b08944aec2f912b94ec650085d914094e661839508a6e3530c2d449f9a24a48f2377c6ab13ba4dc45028a01224a10ec21f84112a06135c4bd86ef13f14e06a0d94c2a6eb4fb431d8f98a6e34b1433593712711196e2ec8baa8cab19b44c745258cb6149432a5371a58a19a49b89526931f5504461406ba70226244c6899113261ce4035937509da10144c782570b9e52c29bad38100d626444c98739131a26244cb85d9131f0d549cc839910320d9c43d92ad131501ae9c0899113124f149d889950d1a264c4c6898928f6265c1aa85d90e7237c4a81843520ce25ac4c781c319aa0bcc0359374a78b26249d8938113262624a3d89970bb237041aa8fe9258e3ca49dcc55922bd4ec627687cca7031aac4c989890b3a4ec49c092c4930f25aca0d8986a763264420288e9132e3354a81896aa5f32f443ff800d25f1301e6038e4ca2ab130c95f9155109e066c41e919ea757091c1ff946706e54e86a5b8256a73f0ffc1b9539986aa10141cc88e907ea0d5c3ea898a8b8f08f42e35381a6e2507a9b9c0c10c194dc62f484b0a32f465c9b1c7ed11024cda9b0c74b29851786317935688c34354842845f08c215f42f0535b879637029a1c66f26ad4cde2ec861c825b519c0fb835b03f204b494653358bf64f42971c74b25c54c3e6de86db1b814c362b985a4a60347ec2aa85f10b4a15c45f152f7937217644de52e38e8e095a321c74b0c8507660ec874b066d4b5e6b48dcb044e3682969c62f0d554af6078807f2563100c12b4b6f8a862dba94fcb770b162dd294dd21701cd4a6652e8b9f2a562eaa949c2d702c133de1748cf6a4ef051c8e4526b8bda095a932c1071185498e92f8e6302ea37f292fc17702e23b7a5e6c1ab1799485e21f92170875255e4ea884c821351a42aa89570de217c2082c10502112d5e9e58b5727f1494e5448b090b162c1a91ec3cf087d485e255842aa05b1d148164bf58b8a2fd2311c35118610c6e18d866f08cd13462688160882f188c20b52058e0e485a8fec73f17093c1ea0f92c49de73c1c5784e739ce605c4779499b9336260a8fdc53f0a72169284cd37f1185266e84c899a9f2b3e544cd46a58e2e1c3435251cd82e2183a588cb110bd62c9a1dec5410779109e213801a96a7)) (q (ReplayFast.packedGroup 6 0x39841169016950f35a41168dca937339d4116903692bb26544c888e912d6262c9b680a1295923b66dd8fff1fc647c4792452184c608844dc8cab040e30dc5bd4263a7be30a45dd8d92821301ac6a685a9241a42842ac801722be168c131810928f610141288257228e1d140d28345213e0912131c06b0b521014032806b28d2219c85080170ab2168c4ae915f241a449412882570466148453889b9048a23b4182830701960804131452180ca089417c850d1916148481c8ef70e1639da290c06519162a1c11690171b963cbc29080a112d52a1e6b48a871c2d322e6458d39045a37941008f429a73372c1008f2e991735a41008e1692bb39148008cab045a08944ae8fd6825b18440964291a6524bb43d4406ba5a60194892862f08be01ac110862d137229c41388291195626244f08207183630de73a822b1f050a469fc829080d718b40354c29840608046f14bbb840e08047a0406b88be18bc892861300ca100c5dd806b11da26e4100898880d7184c892806b1775300e1248bc385f24bba035c40b23761d3c124941525de1c4c4c4806b0ddd2eee6dd8f251ffe39147f1820529252dee83982071bc90dbe20583d707f20dba586d14d20b12a1e9638e6094e329c45438f85044e40e2543c22d04563dba538ce251cee08a472a49b99bca35a41158da091db3c347a1822b1c2d12a65c88bb11752254c94b8a6084872acc54a8aa31572538c50a412d81960912093ca15123a2acc55c9297155901960938065095223b44c492a3025a09246a3806508163534254812711da4a8c09682491372088489282430c5a2d6c66d947904e24d849f9945726ea484c1158b7a9373449440680390a6e26e40fe8a71087e06240ee49b9864a0f5a254c243024e0194205845f11da262495186ef25a212a4458874f282a01ae0359134895301943168243024e23b4951845f1312449403284a913722724377840b07f20c9421a844b181234cc18789e5929e028452e49b9a24a12a4377824925de0be49b9802f069a1ffc3c58fd491db100c03246efa81219ce543820704023862254cb5b28125064138822b26e9117e892941c864b13bc21f4221847204a412687130442447c10f429198520e62147c1f30649098e4c888e912d6265ca5a898a848718bc03241b19a723f9a093d2d300c901ae14f89b080cb049c0358275224a098c03292d121310196892843f09de50041478127224a10fc13a806b00ca1aac12186ef1a9a06c46279467048e0f3c148868d0d222e04955945104523e22148ca0b140e25fc66a88fe83634494144828b04c6099435592a3242e06c41cc835b0afe43fc19a80e6851f01943558243298646ea0d8d2a30c9214f45e180f880d7049c032824300d60a3c89293cb224a1aac21f83cf09de26e40d892ab195e25fc1798a0a851f01ac12180650d5626e44588127210a09d4892839925461184599828f025204aa147c83b0362117a095d14703424d1a094c2392379049e094912504e204ac9688127052219cc461412b8252090c032806b04e24494355812b060e0a3c25446778aba31f2254c6ab137206c491e845fa5562782224c9b1053e2782147c06500d604a489283990dde090c35589b904e204ac196832f060a0be41838d4d087610fc1e7828f089210144768691040e080c6ca8d911ae6365c2ec9180889344941cc8bc30786112432484a9003244840f3444981f213d433d428f803a007c9fe8010825722c412b92d105220a3c951867702564e7c1cc412980ca1aac1218d4d224a09c422f830705f20c1409490e525460e6429e857f068104a621d86ab210a0e64951812908420cbc1968449131f00740b0805890774eb48b682a288bf22c487292a31fe20e62224c1fd224630c20d8c5d916190196433844900ca0ef4121883b131e42842ac80190b4609d42b881b10a1a073c0c5826b03560a520d8c06b048606c4224883b224a01942d485590b4615cc2b882752142006400b8015241a263ca3485830dde35344f2917b044a088c1689481059e4c8c12380f9066a039c098845f11da26e2586d2f7053e282a476c411087e108426083f511d926e6503829f137123b647685d913020c8438385f924ae2eea476d3d311fe0a7c47649e580ca112441d85590b46428400c920d224a16a41de94472262322c0d984052a95263ea3488b1290242849068017044a25e241dc0651a9a20ec18382f9065e449485085590032168c2b88573068a448c89f8648907701949b8466998060a42224d3b900cb219c032431b888207fe586847080cb01940ff90a1003215646a694c527b209d418d84490e960764354835104a2507c10e8428889307fc03293d90636090c13a90a1002e095c20291fb044a09848a2431b92f21d2c0ec833729520942032c1b103fe15642ba90a1002a30dc8b7866f224a4b1433e82750d5209943a580650a8907fe892831b04e211241218d4d03fe533c2d2d4c32289112689294c527b20c6c16e897886371d2c35486690ca90b7613885590aea45bc2d2866f187a328487c938103560b720d8c3d30aaa35349808449260215548cb8f071a9a19f42cc94c527b227942e190a1003209d418d81b100cb09d485080250a86263c9c6844108e220ec41b878b0ede1fec1a690a1004a470412b916f019e09845208dc51d961d2403241b1a7b2) (q (ReplayFast.packedGroup 6 0x1904032441f80ca18bc3a386a70cd627dca17840b066e0684a0d8249168e19f4309864119162a2420f92ef195a0fe447689eb1505107e124840b05b6209c9ca837126e64d8420f90fd0fee42b42058613142a247405087b69917102c38581b127922a6436e852511221ff463a86ef07a24e5468a4c4994520bac5734b5196a2322a5acc479184649fa52acd5b1ac220a46b84987930e0d4a48dc91f12062494865891a868f2d6466c86b880cb0d1c2018065092e4b44224c44913110d1e316834692df00bc9ac47d98e1606c4a0c802f0a8f16c49ac436f8e1632aca0c4347868e100c035849725a218bc463840b0c260dbc669870b0dde32ac1fc94190a8e0b7c6ac896f014225cc27783dd087a4cfc225454783621bbca6987f921de1c2c5aa93311a0d0dbe1a3862f08060dbc2a38b6b1311151e1b7862f0c261f644c1436f84920d1c201862f0c26300c04d89890e161bbc0d88b5523aa2dea1a3c6270c62100c03584970816203401c8d4d0a720dbc1268547048a0d1c1e8843c8a8f31249ca86b909de115c13a82d101f10dbe40685470a6e18c4201806b092e1104317840b0c260924a0a8bdb289e0f441b7809313121c2c0d88a991b46441c52a87f51b7a3fbca1c90049a2b1c2ca0c93c9268a08a45854d0796aa4e344264cab84562672645c09b07b930de6ae820704023c3a560ca1705e62b02614cfe5200a36f4793854d216129c67f290051b7a29c47934bbb94320bcc5644b7b9fee3c8c1028db69533403479582051b852a1666d841f26c243f43fb90ad0f6e2dec54c822b15092dee385822b28311ede3778e490f6e390a5b5c70b283208ac3774b55a7921c2c11686ee961b00e40c1939519312b6e17482ef16a92a167b38f5d150a3c1254cd00b1fd23ca4542d36129212a0e7ed8db31fa63c7c538c02b292107760ee883a949306fc47d497f838e070c47348c9a26a25fc50588ff1192280a4f5c2f305d228424dcc2e716d5263e17982e91491261e878951291db2a6455389251582481c56448c9a52e27aa463c46900d520ee1f0944e8fb306c4a0c841f220e1fe4877930b0e173704794820520151bce00f898e8ce32b6c54146558c5a500a31ec91d014228522ffcab50bb22ae2035c06b0bfe500c98f806a8c1b06e485245ff880e01aa1b5d42b06d5169620085a88a7b3a646fd822b1dad0d060ea874f066d0a968ee8cd684c707c41264109865e0b3407c406b828601ac35580658b4a0424035806504c6389c12b84050681098e13182a486cf184437f80cb2809098e032826313390d069298ffe84c701ac2d2912504c614f41cc857f23224eac0848065134a23ac1b383408b4b01ac35580650212260c4ce806b224a0e6420289a1133a2694475836786ae0d9c4d3858b134651fc4cf4521918e2a344648a0d15262a1425ac5ff07210a96032898282130194201899c80d727e48928109096a0fec0358109096a03b431780650b060a9225ac62f04a2103c16e86ff08c30edc21f42dd8ae64e22084c3f510ce4494317810905b90a964d189a5133e1ce42fc82a50c410b7603580651306268c4d389a5133e1ce42fc9163054b475c442406ba24a01944ce806b0c5e042621d93d91a9a101412b874b0d520f0c32a406ba142005c2ac88670c5e01942c194691342168c3388573227e10141fa83b32a0a13044d189a5133e18f44754065a24a27e408486ab054a0884084806b00ca219c53894c527b20b72152c1090d56042433e806b00ca118443384b5214209c401294cf161a14841528dd71b02379c4148dac854b0a9479b93f71f5d0a962a888a30ffe1f64152831f0b4915ee20291448a4315ec1008dd71b02379c2908dac8af73cdc7478f451e3614862a892e4896b4b1464592b3207239dc77b899702e20bbc4c344619b7640047f1855110ce391411688a31fae1fec138887920064b547c9410982120f2c290410980ca01ac08485210c1a11844768221096a1014067857b237601ac290860d08c24fd412393ad271607ea2bdce451fc63d8c41d80850de63ff476081731a5912d696b8d070af6081c54344618c1a01ac1288241047e095c1108521021201946a6870b060e0cb419782f9107611844c482711372081c6eb8d811bce53ec6d644618a7a4644a0384610cf2439407c8c7d03de12d4890483b9b763ffc7f18c6904e220ec3fa90031d823e4c13b92768e1701ac306822111da14842e7810900ca4b5c683857b040e264c4c888e91312071c9e885f907ea262a2bdce75206e089c7c1436ba5a20dac5f9857b0529183630680650212098c543460d80ca01ac084826304ae18341828b7b1311183603582510466095c03281090a4223b45dd82630546009430694b7185230dc6558d810e16372a655ccab00d30104034865c995745844b54c37a06e1c2c77a4c299ad239d473092fb1c2d1836290855d00d60944032810904c623b466685f10c1a032c56f895c9777098c6dd8fff1e4a3f8c020854d23e208cc68a825091db0f4c290c8ed00ca042422f8521150f10144c448ed80ca042422f852100d6094412b823311da08845388305060e264c4c888e912d633544cb48ed91da26224dcd0571dea41d44148fc091db019489288ed150e26e41828b7b87ea2572543d0731bca416497d8f4293734f6c4dc94c9150e19743d487fd1146) (ReplayFast.packedGroup 6 0x4c8a075c099096d016e2fc805a81bb03ac06e48e389da238a61bc4fb29b1306e0df91f897ff1374a9c4be98676445a594c29918351f0e5b787c30ea62fa22fbc48d0f9917d62fa85f710b9258e9e9897c92bb2b0c2628ac68f9b053c1e787cc91932ca458e84c714611e5e9b5806a851f1c0c36092790235053e24283d307260dec1ca83cf07ea157412b8317029e11a42e78c230546094400a8017003230dc4ae8d691ad60a3c3cb874516d640b430186f90852058411f82750662314a3cbc469029e095c2ae83f5079e0dec1c983d30b9e0e5461b895d1ad235ac1478317275a2dbc3cb833317fe31f2147c2511846173c1538275051e1e5e6b488c9076236543cb8207120223f447d84c926911e5e6ae82f30f2e258a6cac0a1037e365450289e723fe28026cac0a1195a214442a87bb0efa08c492882f313d925762e78469029e0fd44ae8c3698a7314c073428f8e8a0a3c37c4c37986e35a237cc7450df135a64bd897f12fa52cc4ba4c3791d6267c4d28d691345308e5bd938e87b735740bb81751bf10f667268fdf044e3daa0a7d38d08ee095c0e783d907b6063c95d814f186e308c5b74d93930a38fa6c0c5c701f135a60df94b2986f073c0c7814f02aa10aa611c31716f630dc3a28c229abb3ae47ec81731c7d0a3e120828e9ab31efc12b4d478c06046a69cc37b0dfd34b6246843e8e471c3c391490b838e242a063d0ff018e09122bcd0850dfe15e2248c1d7092204fa611cc230855346e2a6913a8977125c99f84ba9a2b1e2c088445388ea49fa08ec4ad2245043e330846b023a114c087928e9a0f122c1cc4cd994d252cc53d4cb78bf2322a3cbc92512d2245c4b38797195b070c28b4cab959e2b1c2648a1c99171ccc30f4c37862e40b426c8b6a96a7138421f4b4382e22f12109c2bf042526fe4df8b4316a60af417589be98532dd45d782f114bd300e1ab87d48af30d6c0fb857900aa0fca5c3c3b10e5e1ce45ec40c5818a54825c1c6891f4d2dee38894ec96d71c3ca734b638aaa4c325aac34522012d460b88e7a89774ddc25d4b45872606025a1d10b16f12c4e4f28254961b162c30e4ae982aa12ea557c3b929dd1e5e2c587969533042c9f34a85862a4a42538d2930855294680b8f2d20223e744ed90148e471c5c38f87230ce927ae15482a72579279609690850dfd20be5898af305ca2ba20d8c2e705e62d8a0d4c2f9210d06462e582d1032210a2093c82f151100860938021091e01aa093c02113d618b409389e514e206a41ee81b114a200820d8c9e5024e1d040d4802107f229c41ee86fb0d82112c0d84a7189da049a528c301227a06c24f2c1270f7e0082093c62d024d24ee49d8f6892af1224035441f8d1a1a447404127880e107c20183f9024d24ee49d8b8705e6294249dc2ef05da29e2093c40b024d22e60e39224909b0e0c90889e4824f18f4093441f8c5e107c0d48021080637b4377884d28162d0c116915d04e22b8a426c34118060194a3187d996120a7c56e441f8fb2107c0358469080e100c152441f8c5e1c2c3ec824d046601ac203841f080618bc0d486ef08d2102c3098c291532255c42683830db632dc5d5441f880e130431781a90dde1f6403584690816100c6c58957083d18f631e8a888fb306a445c862f0c26100c2038a7100421f641a048b9880e00840ea8317100645643b094631276102c20183f909ae2ac45598aaf155a2adc50a891d11722a7249dc021068206a431787d98c261bbc6018b6b0fb106a631681a8895309343138244835306a425447a595522ae4559891d28422a22254c40b00424e540d8c24d0c4e20ea0d4c0210f7e0f44205874f004207541249463100645640d38761035218bc203840307f2189c1dd809d087a02f424c84a9024e06c414f8a3f16922d3c5a29297127506c65bd870b036250649f487a483534b740d48b5094e334bc5384a83806200ac6bd49eb83961c52463c22725e1169e844914a812b02542d3483b900609123dbc22b1c391c56857813c8a43346c544443993aa3bca1b7c6db130d0086203802080cb37b4377822b186d008631780650e8e408431780650e2a00820eed297149900861b787b70c5a077419682f9060e0194a0d824906de18bc3a3942f08720084317840b118e184c20183f91076148448e8ab915662854a5a8aac90771bbc6f68cab186d0dbe316836e883f0e0c65b89e487072e0c4a2436f80ca18bc1b7874709621a9a1b7c1dd06de093411980650c5e19f446384030706334c54c870b03621bbc138854f18ea1fec43c92d51b4e3e5c8f88f14870718bc032874703ba0dbc20593cf0806093411989f7285e231c30983d1276a0eec1c191ef087a02f411d8c2919a62a6438581b10db6368c9b089868707102c4fb8b0c86df18b419682f9060e0194a0d82490c5e1d1ca178439004218bc0328747118e184c20183f907060dbc542852086df0dbc37740218e8e50bc205944f004220ea0eec62d03ba107c3dbc403228907763178065083e07743178065168e184c201938d0f6e445454141dd88161d1c4fb942f07a20eec4f581dd0042513a4f5d1ef294123b69a2900f0dbe401a3dbd3c916aa3d6a20fc62d0c5e01945a3941b083e1edc4c480650c5e27dc571899d1bda23b4116867291db102c1e89395289e30dc93c82291e8e34cc6f447b78c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e34a84820b08d226244ce843f098225cc9e283211a85082e658840b0416290c1d88af50c02083c977815f1a6639145c3850f0386213c42a90ed11021ec44708b8f1726176499a47b1966a2cec8b18b3c8c0333146308cea8763290c658912518f24bbc0af8d331a860c8451c8a61147e0ec43d8432185e62eac59f8baf17261804190420b8816494c514820b151a2a3c5408a9329c9082e205820a995f44f41ee420b960a2e1c56a8cad10a621543d7888104163fe40f58ae098f333147b88c61995e08ac6f14a5b80ca102c24b92a317ca40dc73090728d4b1a947008e728d4b3b4472a817320691a3e34786a52a6e296a624d2991a660c3a3afc63b01f6021c2d7875e97ef409457d4bf3a70a2be2455d37b275a22aa5b0c43f0876041c26d89f5211a10aa572cae515f92d060b88e669667159c2b68f40823f047c0a047058e0a1a4a27acc9304890dc627a837092bb257450e4b319b061a5257aca1514c2162c52f4a438bfe285455a8aad1566070ca594957845a37b2456cb7510e22e9a3eccbab10e22de23e1d46d0a92153c83247298d7a220a33bc67714b91c5641a90b68cef21c452644b38b5e545204bc097020a0b3c5fb4287896e44220e9c241050d019607880ed00ca074c38a806504e64e321e3c70f29810b66a3682d920ca153c83142d98a92152c83341f7a14e39d20d3c54f0bc643c486c40df8bfe2a2204dc47b024a0502032c0ed05b201940d980df22cd0196078806505b201aa032c0f101360b648ac81a703a64314247848908f60194892840b078e091c1e781f68487090c0d88a6305d2290a1e3c2750aba1f0c1e783b926f62bd20fbc275087a0f0445693688137074c03282d901360c5c1238337228e1ca48628d0b22b231840fb43c198f209d20fbc2d903a64314247848d091211ec032912507f62fcc0fb424398922c2a0fbc1f704ea090c21e9369115a2cca121c40b08d2130421682430fb20f042878bbb16920a7c5d443c18b52213c42a90ed11020f043398ac1156e2ad42ff8cb6878308b41138ded1582238454a4243881616a40678cef24a6090c11686ef0bfd090e8078dc11fd2152c79f834e83ef102c2d480cf09660f0492985ff15c6383a04dc1d319a61d642478489091a11ec234806505b244948b3809b03ee0fec5f941f78872102c2d480cf09662d345f2409baa12019607882d912ae019416c806b091e11ec0e9840b034e4f3404d832f0f7e4eb45b7867b0ced026e0e983cf279a069c035848f08f64494205824d0546157400b843d0e561f0c1e3933912f1019620582d900d6123424785a9224a074c8629167024239ec12387bf05f207dc59883b7013609c412180650fb31f645444243881616a4067929b24a651e466d82431bce1bbc3ff878b0ef22d049ee8ec710c23a5a5a0cf650456401a598c1d3218a0b648b381211cf6091c0fb82f90f7e01ac246840b091e16a4234912507ba1304216827117862cc4032925315122c2c56e8ad516122c1c39687b080cb01941214b31881616a40358469019e4a6c929947919b6152c7228b870a1e214c42787d321da090c3778b31168208ac108926096833d848c48e9696632d045988b610eba2d7a722ce45156539ee16c806b091a074c862840b091e11a416f912504e216a466b8b4d1cf64a6a721cf0904563ce26b6d093213a08ac7bc4cef9fce40347fd8a6f1d89334e8ac82d981e20b6245ed41114b512c6258868e87ff47b4122812d27510b6689281d3081622f416c83ff07320acc2ac813f024604848c8811f225e49f415b9469241a334a1ffc2b303a622f409f82d907fe49f409083730a6e14fc9d78123224a464408f912f0816334a16cc2b305b133ae6778d9a85b3074c45e813f023e44bc93e8299224a102c15b827304de505c21f864905b213042048ceb278e350a675cbe51c8635b2669c27312f2079c13780170c92526245ed12504de102c246941719a60a64234847b0912123c1598be51e0a09cc15482a51a9a33ac151855d004a1f0c27683b911793c167328e051b9f3a044148e38917b173c6a1840b019e22f4a6987ff0ede373c3d7887f0c3a1d9e3b38b069b9f08341058041270522f6931904b1bb63b848288fb302220cec0218087117933ae2058469091a12242478be5019e4494259848d2a1210e2669c48d08f60fec65c4be59cf6334a259d0432036373c6759022878f42042be8be48133042c04c84b3078d39268028ec502e6392277ac6f116dd3bce6a680e69d1f06dc2d44e7b9c8a48c494f4e7585ae1512730cf8320ea365c7e044cf82e6133a721ce431cc1232695488c88f874e3c9d687c29cc34f84722cba70b162ea25cacb9522a1390e9cd858b061e2dda5cac46b14b213145ca4e2590a6215444c8881281e1a4a70cc61526812a4e54984c9151926e64bf8990931f263c4dc8a7e99cf1cbc28b4cc799ce399a662ccc51c32089c6634e199f0e3c441028da49bc7378c72b4e17805e356a6f3c54d220d372e3168dcb1bcb0ad412b4de39aca081470842198b76086258dc317054e2c6a6ebc0a114fd33de35b8cf69b975344316832b05661f326d6c339067641225d9c4f709f613f45d94da3834a06cc0a04da18e5a47fa095c2fd0255365e11495309b2b0bec91b4b878a0e2e1a5a2c62f168935a618b902c98a71cc4a1244b785fa) (ReplayFast.packedGroup 6 0x36c475b802904e63eac7e8852304523d645ed8221046647c478e452390ce3f3c8928fb70a4631a42d887f51eb2425c5ed82210466197478e4523916e1b841e88fca81df3f4465d803504e63eac0778229045a079c7ac8e3d0a72024435c917b01ca513c0a982f7031227d4099850085ef5294a5392bc81df3f448928fb718e23f3c1398fab00be0a6465d80ef013a039433a87ff0ff21f8c87786af07a2513c2cd8fcb02c61b8449b82f70b2e148a357c9cb21a519d686b8eb681df3adc01a82731f5638f40b891251f6e31c47e78cbb03ce04fc29c8adf179a19d42278225192603bc239444f8a1a113c95e46758a923d64042879c8cdb03c428740c9a33a0322175c0850f6a1dcc8779327014e0bac62b46558066060c89380e306ed0dc633a83708c3f1adc175919a8c0f43f44518e168be700c40178e088b2f476c9ea41f183e209aa27ac39506ed1246203849086071b0c18144eb87fe1bfa250c8e50df9124625084eb09221bf2250c40911c9124624883090ca9124627586c488ff0fdc2254463908e43f2211c9f70de9103617c816087fb17ec4598c8b17ad0ab60d6815309e906d60328256827f25b4032813f0be6095a09fc96d055a04fc51a9087057206d4355413f9452100c506896d00da01944828a33080228c40e391a70c0d01b6036840d146101b64b682ad00be050c0368a2d00ca28a409f8a3505724ac21a1c05f00d50ab656b896c827f11ac156406d945201b42018a3280db28a40368a35027e19e4511834312da11ec02f927c868725b423d8065120a07540eb8a2714620a749ea87ef0fda2074303896d00ca24143ea835706aa016a09fca2912da11ec092805f00ca24149dd928114560d5c3ea881f0fe204fc0a181d505324f54513406d945225b423d812500be0194482806d068619b423f8357146e118c5158a2f0be628cc3ea8819109e12842488a30868725b43369452855b25b40328905038e1e045198343146e339c42790ed055a108c4b68065120a28845118a0d284628ac1fe8a2888471e0451984230492289a211c2ad144625b40328905038e0d0c51b8ce710b61fc43d18a0c855b25b40328905038e0d0c51b8ce710b61fc41568423146a19bc30f4423855a289c4b68065120a071c1a18a3719ce216c3f88422855b25b40328905038e0d0c51b8ce710aa1df43c08a33055a092459943438f0228cc4b68065120a071c1a1881b0d5e289c1568249144202dc2cb8a3526da21543be8b1a8d5f206c506923105421abc51a481b941a25b451187bf144e0a6c918478194521e0451a896d00ca24140e38a0d0b8a181a3c0d03f12d91abe337896d056246aa30fca2712da01944828a3724761094512460787ea28aa2f9c4031451165e61e85970aed1676892843a884f18ec07d88ba881b10045144343868628a21f4c1db230d0d0e2138a3306864e4c51a434392da0fa403284271466103451883431455109e21384011461109e309842712da0fa451580650687241405c81c716760d0c06b4427946a0fa4515840112da019448280b9146228cc39c85f30c3e130430386af0b0615bc2ce86210f02221404e881d07ce0e6c2138bdd2a091abe24a94f68c3f25b424a8a3100ca24142f98a8b0b0653da303c96d00ca28c438f8b352552372c8d545c58e7246fc8b143e98c0e1844357840512090e66235936c8687071c04e80b907320d0c4b64399838e2cec84180b90be64db4427881907d20d5c4b6805f26da21544408735091a0e62211d47514190e662f9835508060e64a838a3286871cd438c87110be61c7c2358a2d22664e74211842106ae0fa440d8819255221ec1aa8ce10c3e17141a14b3b817217cc38f877b0efa206442a83e926da0d5c235896d273a28b230fc5f31812173c2f6861f14652cd638c871109821bd49544b33944202dc58dc0d900be01ac56bc48d14512a4e549873926a92a4e5628733158d2a0615792bc94b74a1c6c049ff8b62085a1acc35913fd1f2e73486dd1c9d1e76017879c8dd31cc437447c98e22382a329c54f0f921f2c0a390ef0a6a22242ed85858b0a194a06ad08f01a9290e03f806a9473422406148e18dc2178a061c2250446030c22747b192a6028453046018c5e312a14bc297063a102c30042978546005c2ae87b10546005c08d826f0aba333495381ab0d86019412383cf04722dac441829705751ec608d8ccd04ae13b4301475389e6064a37cc6010c5a4bfa300cdcb029e18a41ac85a913fe0ad4935451b872e505c03f407b8032007c03d450f856601fa271cc8f23710ec65998f3d20d1053e316814f13f2138c6e583b9081e15e415483b089c727e428d8519029e534412882a70482157489282a3002a006453981fd18fa15046b48452829f18b45bf89f9029e0ec66e583cb07720f3c20794d104a20ad45cd86fe829f27e428c94d10656053c2ae8c22829f27e428c94d106560ad40a783f7076217bc37c84e319710ec64fc851b29a20ad49d68b6f0aba151423a8b1a864306fc6d0420b8a5233ca0e9cb8d017e2ce2075c2732a1203b4139938d0812102c10582a70ea644941fd8065080a09bc65480ed04e60a645f280e101e603ac6688497087240da075c40b00ca0a641268285049e50ac0e980e714b603ac56b83dc841709cc1fd8409080a0a64032840b0576091c076826f224a)) (q (ReplayFast.packedGroup 6 0x401a82a31e0620fc78085490c264494772896d08160a644de8ed904524c2c43788150fae08cc126874f0afe505486d49bd853200d41518f03107e3c042a48613217a26f419f8e93040609e495b49bd907e3c044de8654811300d41518f03107e3c042a486130caa4494772896d0b62102c98482291db2431c0c18089137b159c1bf8ee881134494772883f1e0200d41518f030a9243f43fb90ad0c26251c29b8c6313a6163410186911d263be40288199136602224b6c5b11c1217cc11593088cab19548928ee48cab20fc780803508164c4c7748567113a3a4c86f804f009a449c03d807f0c260a8c4a385390caa12a411280c307ae38245da82031d92431c13990330871195601a883f1e02184c20593131dd2159c44e8e9300fe318c28782490afe3b2432a82030be6274a064c0f1019120fe078883f01923b9241fc96d0c5e4a841cb839d01e24a0c03d8349107e50d4461483f8c5e4a840789283072e526c41f825692db18bc95080f1091e4a0a4a5c3b70dfd227e0198ee51df23b248508f010ad2080c3488d1a867f203429b80ed01122274a46839502820754958416d9d920ce402f802b18d24bec03587f50ffe3a4c85d90bf04423a940f08c670116450c24c83df05ba3ba42b3804306c60cfc009844102da3bc23e1c03901da0eec7778867232a3c0c3e18ee518c609cc4068ed90a6e14e44a5861312da227c6c4496d81da0a0435780af07a2100ca558a3b00fe143c03d80c30951227e2d788671e0200ac44f9309046608a45ed8ea4929709cc76c80ed07763bbc4338f01232a3c0c77282510466227c076825705660cc4406853b0072318c6c490db1aaa13fc35781ad16c1227ea6387f5120a205474982211d4a08a444f49058fea425c015856900820814a488613288607b2476c3cb08d2017c035862908d2318c9e583589177102c37c43ff832604fa02bd1ed025a015c1ff48b58d16460a423d0db00d5206e29b81fa8f6b265c505829f137912a625482568f4723b47ef8fd90db63f723b6c175231916862aa93ad0d2e16823b5c06508164fec4ce4523822245e496a43198d72324c0c54197832e123c6389454832f123c0cb86aa85730e2ca7a419782a6065c29180650396054c18c82b900664ac41bb4523891e148a3a6c2b903691a5e34e869717a90b2e0d581af059519d6195806a8c8f154c32c45cd96823b8a0cac065032a1d443a6825680eb0c2403a457f86820942291d0af18150e064a9894b08d6253a1b9d1250041018e1b98e9d00c63d7c1378f811ea603ec45a87870ff64c448928f7480c73a741c08f0b019e018c3b587870a4603b4711937f1ed9148e1c08f0b019e09cc1388f5f1f023d4c74e827900c61db48e443819d3a44947ba83811eda3e0413888291ea50e061c08e23224a3dd42918e9d02e23e04307826f1ea5148e1c08e23224a3dd402f840b00d63a740b885231efa15641c988d48a47554474e4381a24a3dd48ca8f7f0aa200e48508f7d1f0231a436e87fb10f21964292863b0d163d4c1378f5e86e703c46cf42dd86f650aa140c9eb229d07961bd85cc812743f417587f880db148c14081e51b6201b47cd8093040e3f3c077c39300d5024e0778fd1012638f42a881e51b62228c3ff876f05ba3ee401392f2850315fc0f28db101de3f440368f9b05023f3c2a48207224a49cc7db42818a46156416e8fb903ca36c40778fd100da3e6c2a888a30ffe1dbc75b82810402426c78e42dd83ca36c40368f9b06e63c7489283811f6e008497d82dd1f9d0e061b98f1d03ca36c40368f9b224a01ac7db838125f63f3a1b9c1e51b62024c71e80ef1fa201b402e83728aff07946d880931c7a03bc7e8806d007a010c0208fb91e3a0dce842857f21ca0dcc1ef91ed0c8e0dd47de8fb721ba531a0f2c1e518e23f3a0f2c1e501de3f4401a80931c7a01b47cd912503ce3edc29b86750fea1fdc40a90ad0f463c748fa8221046608547ac47a3840642447e28395151107960778fd100da09d401a80931c7a3e6c65d822b224a079c7ac8fb70a7208848bd8c950cea3c743fb90ad21223f144d98d54812703b404981e500da095c18282748f03075492d409383ca01b40778fd100724494406853b04ae02bc0498fbd272a3d640cf8cbb04ea42f419683e107a23edc0188fcb06a61fd485f8c67093612647df842b08b210fa0f2c06d1d6e09d401c806d1f3644948508fb71f9e079465d84030ca907966d8820703c903be07791951c79079601492f90fe503be0778f5903ca089c7d590bd224a3edc3c0817302221e1c3fd94d28a0b05cc08841e58c5a15740368f9b26d636c40358eb704ea1e8c032872b1306081c1008fcf1e3a15d40f2850522de1a741a847a384ae0c1409f81730f030f3c7e540ef8b861574036936b01de3eac64a82a30442449400b802102364a9c66640ef80da0b7c13a406d81de09cc7d591951c7a01b411382a31eb21b1600b859680db09cc7d58eb701de1b147e791951c7a05c49b58db119761e0420583590ea601b23c0c6f901dd1dce06786f88d8b09cc7d580ef1976160c8ca8e3d224a3edc2a682a3002e165c7ac8227010a1b14067814e8d8b3edc71e936b22ea36c22cbc297249103be0778523a24a3eda077ceb704e63eac0778e3d02e23f4411685511d6e34ec3ce40efa24a3edc4338fcf01de) (ReplayFast.packedGroup 6 0x27841fd824700ca102c5f583911312267405f8b8d174e2ce40e983fd0c7e22145a4881d211630d205fc40b17d601944d689d713be4f1405f86bf0c7e0d5c61a89b0872301944f182470ab60fec07680650816198c4ef8603110a215c1c88973060a4e32331c2470ab6102c5f58ab3174e2ce40e991030c7e2d743898b488c072c344598a948ab701944ce43bf844e369200dc55b077e10bc00d45f38e021c122e1c2772391168607d863b13690b2e0d682ca8b2f15443d9451b8056521a275c0cb09d50ae6078851a83231c340c842698e8609a20ccc0f10571015602a819885fb0bf4a3e458183862922271c33d1b5907a620581e889bf072428389cf00ca242a26dcb59087d134e368891288b7042c5384109862e042220bcc81082d0a3e26e828e83231c640c8440d881607a41edd0a722ca17c212ec98300ca24620acc55127d60d3a062c15509b6137c1d583f90e321c745748159018a0fcc12e81cb13bd097667f825d015230ca062c1a519fe031218ec40b16ea1b345b892bf10aa220499b8af0859f0dac62742698d82134a0f4c0f104d207a414bc6c5054507a60f4806a84d3170c64a826924324dbc9538aba84d307a42e1867525d6019411e806b0aba33345f18c73283e0aea0f4c1e90236005c15141e983d22aec1348301052d09a60f4831d047a08e455d86c307b6312c07980c10b8615741808275079e10141fd82cf04d22dac22d858087b7170c221869b0aba47f20f4c1e915750b1e1ed8d5d1c8e05c476141e989da4864301824c829f1c8ca0f8496826f084417382c682670c1420640df88d21aaa049c0930e6a1cdc5b9409397521cf45bb4089891e01fa02ec4ef1475000e09b8ef902664494772814f1e0615440018d8901263a4c02e88671e02037c3e18ec880bb024c74991251dca000c6c48133029e3c0c2a88e0921fa1ffc3b794871d92017411681e880bb024c74980031b1204cc8928ee5029e3c0c2a890fd0ffe1dbca4390c7026e44940a78f0300ba16bc2308eee80bb024c74980031b1204cc8928ee5029e3c0c2a88e0921fa1ffc3b794871d9202243fc90ef0ef2017498488b711c21cb477e84e3265e0edc77744e3819e095c15982b5133a269c2008e252332268a044d1251dca000c6c48133029e3c0c2a890fd01263a4c1028905019e0222049c2211d4a000c09b912500d61f0c0a78f03224a3b942a88e090456024c0f4c2731db104ce8928ee5005604ca09bc13703d2088474941e9800636240a78f03224a3b940f48f010ab2138c8928ee5029e3c0c0018d8903d23c04020855125fa033c2d0805d10ce180412b8e09283618f209bc5a1000636248928ee5029e3c0c75281371d2607a4780855910ce138c704822b151107a60208551040a49ca09bc5a1000636248928ee500ba19547808c690fea42fc0f481371dd2010c2cb41e9800636248928ee500ba168432a8f0118d21fd485f81e90be63ba409bc13705b919562ac88d48be74494772814f1e06154445187f921de1fd485d88150b620ce41038567265a4b6c764849f0f86198c704896d0456085489c86170f8a315a2d0c0031b124494772814f1e06154419c839306f6228c7808ee90fea1fe42b38043102a42ec877836306c2165c10382051d923a4c3e18e0904423a942ef849f042a185c3318d0304561ac462b4597829e3c0c8928ee50aa249ca044c54d0111053e0a791951c11126e1e183070de21bb4185830104ae31442218b5487871a5c392414f8006053c03591251dca000c6c4814f09363c0463487ff0ef200ac14c82a304e6431c37c80170b2e033c1e1449b9df2000c4768d88829f000c6c4855d029e138c780820709361dcc76444e380ba0e4c46a8b451d260804764449ba24a3b940018d89005631a410382050ffe431c749877904420f0e4638ea4829f053c0b6c065150d053e02e8c63029e3c041c98b450b424e8431e414f87723bbc1e78efd224a3b940018d890056017463185830a9a31a43fa87ff120a42fc3bc8e9304420944752814f048214242dd849b02da3b647788ef50785088e07788d4826f0f7c1f591431ddd04ce0018d8881bf4d448a0948681134bf4005917480bb04cc752808900ba3822044c62d1e06000c6c491251dca184c2ef405d8c5a3c0c0998ea50b62449477285510006362401580890c26219c4068f010a6e274ca4893090ace3a4c1148ee901be3b6402e9085053209c487288428267449477280031b1218bc780802b0112184c11094911d25022604480031b12081c1028e9301bf3b243168f0300063624309912504423b9475285df0f863822044c62f1e01000e41f8f0118c600d41518f03000603c4892825104ae3b9411980df072a0dfc0448ef91dd2382463a87f50fee205485d90ad042a3a94110823d1d261d5c84884411d92431c15982b5066608b464484e31341037e001883f1e0200d41518f0301e2095c44e807f0a1e3a4c3df8ec90406037a049c5f30125022689283950f860cfc44f8e92800700d41518f03107e3c042a486130caa449477289470a72318c0018ea522f60884749856901123b2410189d3196a17cc4328bdb212e08cc85c4089881611cc111822504924af40378137026620e2001c03505463c0c41f8f010a92184c04480030fae3b24863826f045201b498582bf10de20544ff47d78112))) (q (q (ReplayFast.packedGroup 6 0x19f415a82b7257a361c9f680548097011c02582b91b0d012e023855922be3a442d185731dce012c19d8561000609bc75a863b03c6317c62d8b451dee0e247718553262200ac9f687f50ff61a0434390bb10ba21e41b083630cb217f422386b3069e218c05c881d07ce219c1cf8e070eaa034c08090f480ab0e2477140478006011c36e82c300aa01c4160c54f0cb245fc63a407180aa0b0c16080710006153c1db8e0310024c74448405580aa01c48928dfc80ab44941bc8ee104de3aac17b82c3058201c400180470dba01542a785cf04e61a5c6be84731db60cec2b384ff1d3644f41db815f03261bf476f847f119113fe0f185b10f723432239c3b707d60deca1581930dfa497c7468205143d0de65a282f7a24a10fc1db82c0858701c400180470dba01542a7826f0a5618ec31c8df71d5e178c43a88730ffa21e42928c750cfa3aac2178eb10d123acc1c49484858301c400180470dba01542a7826f224a0b04295863b0bc637dc7558875005e0bda160c071224a000c02386dd00aa153c32c8891111a1ff487785e30b5e37fc63a8edc85071564a854281902a051c1404189857e2252038c3d10776000c02386dd00aa153c2e7827304de1bf40c4809111a60a0c293852b0b5e3ab477591711dba196490a807111110a0e00180470dba01542a7826f0bc621d43fe82830c760b048b88eaa8583000c2a7910685070154001854f008e1b742f190eb10e50a0631d931883130eec00180470dba01542a79171031218ec6cb86591d3a3a6ca65888c8313000c02386dd00aa153c1378eab1d2a4ffc62b4071800a0a0a023c071008e000c139826f1d5218ec8928ecb150648543584071808e00e4001827304de3aa431d81e300aa153c4f5807103123b3c19e90a122e63b5474585690eb61b6c35841898776011a038c04704e631042d685b103123a62023c00304e609bc754863b03c6153c6fd8047006a4494765802f242a3b4c14090df00a601447668e8b18ea1fd403885af076e3b3a140c2731bf64494765802f008e000c1378ea90c760e5c1ca8ed528d63b4213ec05306f2437a023c273008e05fa038c33b0abd011e1398dfb05023a646bd8027000609bc754863b00aa485403882c3058202142a78c3f188645d406980d1010a153c19c85b1004e18ec0f188a3116e1e749ac87f50daa05ec2fa88150f1a0854876876310be48842b5804704f90a061398dfb1af6009c001826f1d5218ec02a854f041e0a048928ecb242a01c489e8ecf0b5e021c8ba80d3116e16f43ce428184e60af4038817fa24a3b2a038c2731bf635ec013800304de3aa431d8c3f1886015490a8c750fea1ffc0a3877904be003c07f8071020248bc06880d30f310156001854f04e609bc1408ea903c618ec8928ecb0672015476a8c710ab235ec317931127da1fd43fd867d10f2168c32c85610baa217202ac2730502000c1378ea90c76078c620805502fe35ec4a3853908e606260c486b888e70a0413991251d9637ec63a828104e6000c02a826f1d52078c31d82211d1615a48928ecb0672153c3fa87fb10ba21e42ea864682ff08847458569224a3b2c015820502fe1764a48428180aa000c2a7826f045a1b748928d4d04420a047468dfd1d562f6c433880d0c7608cc77085390d7206246be865d21d61e9a140c05504423534116800304de0a0431d8df71d0e2f6c433880d04663acc29c86b9031247c46bb428180aa08846a680030dba08b42a7826f050237dc7438bdb10ce20340ef82331d6614e435c81891aee161485843238cb245fc634428180060a0401586dd0a9e2c5a17bc7fd06a50a06116805505020bdc63888671ab50bde6a68d851c0a0394357880d031229b2140c0550442353400186dd045a0a046ad8df30ad20bdc078847285ef0ce42a786591112224414187fd000a0d4a140c0550442353400186dd0a9e20340488539044a06246b98569050216bc1dd8d7e8503078c19c869a83132f6c11d827301ca4e540a982f71386062427f417f805616144e9405584e6198c04e80030a9e09bc14c912510ce20342ad85370ba6078411485b1188630fc7658ea918820ce431d82811af62a0c90a8ed318d21fd43fd885d0ad2159c7458ecd0bca015484289f5054e21e42b1863b0a9e196496a86d50da619fc2c4885f0f1a1f9c0bf832314250a06765833900060a047458569093e222440086b187a23b4a2e9c2730cc6203429b88670ab64494001854f04de3a6474a8e9b0dba078c31d83390ba635d41408e850ad20eec74e85af0d3714d443c86468d2f04ec6aa45d3800609bc74a863b04e6449474d8663005648541e88e9e8b0b0ce42a785d318d21fd43fd885d10f2161233ac041040a4bf2331c5cf0a7a08a41168df48ab73b541148ea087fb361c6d78df10c1e37721c8cf87044e39fa05fc405017d074e87687d10eb902fe05f82b503b20be4a9a941b07f6091c032855b135a275c4f189730fba270205fc40900ca26244f0806513ba0e441fe8b0d10f643b4442885710fe1f4c2058beb048e074c1fd8065017e32b44d689730eba52dc15389b087fb019420589de8723019420589df07f603b4123806507220ff44f0463fa24a30221fec98913ae1ce42e785f922c621fc442887b0fa6207487689ad0eba48044d88357186a44948eb439180ca27720e9c76b00ca) (ReplayFast.packedGroup 6 0x384153825681c300ec2d4827304de057c08582d502b206bc023800d0532038415d415987ba0fd422540e18a1a452415e85a90ab2168c2b0915f077a160c2608c4b080a0fd41db81e700320094461844102b205bc03680fb01c207dc0b8822d178a419a0fbcbd11cd105be88780e102de07dc7188e2f1c7638541b190f7298d07de0b8822d11ce258c4bd416f9ac208b46d7415983fe07dc080910f1b523e74716954f02b202842c0816e83ff01b40ee901e82df138c0b789a503ee04040ff95150ba21f1a0ffcca51b523e7471680d103fe26641898bd083ef153c2a9901c82df53340b741afa8060ad42d2410ba91218bc0d781ad035606840fb86a30d32042c232854324c907de0d781ad035606842ac83bd0b46312c2d4836924c9042e0d58559007609cc137941f0d461a7c20b810b03ee06b40d58417035e068493241f7835e323a085c1ab0ab21c642b793910a8a0fd4327809902160f7425583250b8e058422d928d03ed08360ba81711cf9082636e854f25e907e6160852b034d07ae2a980fb0c764c6a0e9c6890a45030e01a80532129012e7bd822920cd011e023869708bd011e01a81e70a7244944f59173007609cc13780470096100c06182b306620c5c1378273007600d44f59173224a079c29c8047009603c403b804f009a039c19980531912434c15a8c7100be0034128823307ea1a5c20089a5271a0b6409f828701c216040e9817303f207ac822903b1e6a409c2c589a1088220220f5c1eb17063e8a0fccb11126907ae0b981dd1e5a406c808901714a240644ed8689095624d45908b2722aa2cba0eec0fb17a1074e7278e571cb638b472a918f22fe321a070c13f02e223ac4d4899f252e268a061c26f04e600ec01a89eb22e644940f38539008e012c95e935f04e600d4137803b13d645cc89281e70a72011c201804b93d6017c14c90df1512232c56e801d003e013c025850f00fe24ac57882b7038a2c2439b83290fd61fbc3f487af0fca223c104820d0ad207ac929858b15aa182435680c3044a04fc0af903316062c2c21c84c72a5653548f588a51985012e4f58add1512017c14c840b00ca2c1c95e82b5048e494c5848ad5041a074c3d64047808e102c01a81e70a7244944f59173007609cc13782990d2e100c20383f90826143c03f912700f6013402784a9018608940af9033087610446248b79128a2dcc5b6838303b9011e02380f1006a079c29d85390a6e00ec638912505b227ac8b9800d04e609bc6a694f304a20ad41598331066601dc8698501007a013402780530096171c11282d307ea03e415e815f089e12dc225867b07ba138c34b84010882130407083b102de05dc73b905920ee47347e14177845a39bc71a84b31cf105be81c8fa3207612cc81440e185b203840b78e5720863cc48228fa7204640ac016875e82df138c0b781771ca2396c7168e530ace12ca0bbc05f005a05dc344806d203e40bc0f180fb12e2534a0bbc1770142309a0b7d0470203330480e40e185b2017c070810102de05c40bb868900da44a4833417792c2245453485eb14f505be71d8e671d0618ec5324101845a040470e8e691cda15a401892a50699040634486dd17b22f5c36c896881c30b64070822d1c723a0436e87c681c339fc831907f239a3f32025c0f1006a01dc0278c8903ce14ec89289eb22e61ab438f86970a06230a023c66d29e500ee37c803b04e602ac161403b91761be42028273232a449413782970aba0f6c37c872b0546006400b8015017e10241fd83cf077201941ae80f301c235344bc8a7328564f1c33b86a5087a00ec0b080e7050a4efa01dc8ab09761a84462400d84e6003402382970aba012c1518015003200ec15a824d1a9a0aac37c862d01c21cac12281fd275a0f3c347873f17fe2d62023d1250006011c1378eb50c76003415a82b7257a361c33e93ed1dc500360069171001a00e40f3853704b6011c025825f07763bb477180031dfe09bc75a8d8704e63b5c015854b21fa1fd43ff881505ee1dbc13b810102de3a42080c22103f23a8c11982bf01160862006d125008e096c703800300963bfc2a5825f1b0e3b8c191800d04423a442b482050c0e2ed43fa8613212e03fe9058250801b096c12f804b008e361c77f826f04e6000c771802718b2000c2a58ee31d46021476b82271d6a0afc62f8c5b0fea1ffc3fb8815028e0a043b790ad0426525429385b90b6a08cc00680ff020205dc12a86130b1a4e0c342867f1aa105de76b8eb51d460afc3fa8227102a44b477687ff0fc60c7c17a8177076e3bea191c25b04be012c0238c5d01d50bde0a3909718fe51cc74882211d45096e0388273232a096c161c3cf0325096e13782730096097c2ae82a30076011c12d86f88573162c4a8425b8006102c032840d017e0aec9e382771d5235ec7658ed5081218ec634854d15ea024c4e78e450fea0c8c0a384c90f2a096a12fd125000b1a5c0258047000609cc137936b1dee3ad476b8eff1dc60b6431d868925aa42d44448005005e051c12f8e0721560af4751805597da2032025c04b00aa18ac2d48071880a372a02ac04b0c56156413982b505560a5c02a916f1b961cac4bc40558c56189432a89788097011c001826f1d6a18ec02591251dc6015433e82b727da46bc6c34055a90a012e2018003008e09bc75a863b0096)) (q (ReplayFast.packedGroup 6 0x9cc006803b018209bc03680fb00ce069c16c804b0122463c3ff81d30fea425c40a840508060edc5a18e831ce2022c714822101fe38720e9c029208a3a040b88c9a80970034025826f03ba01b2025c3bb07a200ec06081a705b20034033802904de01b407d8273203e4194830905502ea012c08a41a786aa0242033c26f00da02440608047007600341398dd31be2019c1aa8dde80cf37bc2a480fb231e1ffc3bc876d1bd60f441db8d7100ce37841168087245d059e2a581d282b300a421341018dba109a070d1252035022e11482bf011627fa053c205258d02960f1924b05ce1d6a048c0c1008e00ec006827304de449416c8101014a03840538159012205c480c8f9d203a407c80d83b703c603ec31d9013067a021c2d792711e5a05dc40b87a12656159c1ef816682ef03ec0f187cf002647240218277210a4042048c00d008e449408080a501c2029c0b1803b01820b64139826f02ee1bf480c905d20c23ec482f8e630dba078c31d83bb209e0cf42d781890ca63ddc9048091272a0af417382e315fa091c10f4177801a011c8928101014a0384053803b01820b64139826f07a20edc7348e671c9e39947178e5f0f96078c31d833d0b5e194c8e4920904ee0b9c3ad85690ace384c0bb8e5c82b337646e283d102e2359a070c02d005203841e88dd8814f09bc139800d0076011c8928101014a03dc053905f1bba3ed41e883b703c603ec7339053067a021c93381590082010c13b8f39209a05de2bc942a814f09bc139800d0076011c06091250202029407b82d9014e406482e8fb10dba078c31d816b0776413c19e85af0312194c7bb9209057a01520b5d0191cc6064c0ff40a784de09cc006803b008e03048928101014a03dc16c83d1076e029c8098f9d2036393c19e85af03c603ec31d8c9b102e1e8499585690ace0f7c7968167a8564042053c3b707a209bc139800d0076011c06091250202029407b82d90dba029c1168e651ace38bc6638e5f0442078c31d833d0b5e384c3298205008215a490487a1057a1d9412d92ee814f0edc1e8826f04e6003401d8047224a040405280f702ce38bc7d680870b5e21dc053416784de09cc006803b008e03048928101014a03dc16c83b70dba002207bc06d203e41848338ddf03c603ec1e883b7005239a482a822d0eee0cf40438f7b014e08843b883d51e750296006803b008e030408080a504de01b407d8273224a03dc16c918c81ef03dc823907d02e20f4474140f782c601b407d81e300620ce416c80f702ca0edc0338e5b1ba640bc8c780870fea1ffc00990bf0082010c9958f35204e0f7ca154067806205c40b3816b1ce23a046b88c2f18d21fd43ff87f9102a425c3b790ef226e38a41108e1d040a010449c8c7f04f62a140334165841a410207bc03907a21bf482080ed04862cdc9ca82d4814b040400680a507a20eec414827300761bf400690d90ff621e401880c104de3f1c7e48fa51f761b742d78525130e162c55c40a5801a43643ff878b0222003401d827304de029441480d19f5205c471d40a584de09cc006803b018244940808213076e43643fc90ef0ff621e419c82d9105202947168e390dba082429686590a4a0b9c71985290d1210b40bb40a5801a43643ff87790fea42fc01881010076030489282d9008e09cc137816502e205a46528da919463e9c7d080870b5e50dc05280a101a2069c3698bd1231203dc86740a5814a19d4115825f9e2e08847a74213a1b21fe487787fb10f220a47e48fa51c6e07de1168208820300ec060912505b2011c006827304de130408081f70262064c8c5813105b2084c12f901d1f6a1b7c213425f82621b6c2138f9d03fe38ba109d01f1cd2419c0ffc22d027d07de08082730076130437e80c1224a0b64023800d04de0eec0fb821300da03ec8c6906520ce377c82a86e103123dec11081ff1e75012e01d90670dc2011c6ef87830f0a425c87790c90096088479d920b17b5096e119893884274494080803b01820b64006954f0425086668a87fe8427003401d80470182449416c8101077607dc36f800904de00ec7da80471b563ecc36f827309821bf458582291ea2088478c81ff840a2ae2004c1e3281a109c31d8009005219646ee8dd51bb621e46cb85af1b3a14d42b482211b2107de01d80c105b20034139826f03fe07dc80e860f1f5107fe0369129203d0406139803b224a011c006826f02ea06cc1dd81ff00760034139826f020207de139803b09821bf40608047001a09bc36d81f71b523e747d08fa7005216bc1b781a72302184c2c585fe83ef1b6c139803b09821bf406082d9001a078c31d88011112224444687fd21de436480d9013067a16bc864885d0bb6184c2c385fe836705cc0ba81311c9e396c72c953f1c5906be81e907b0dba41e20b7c16f02ea05cc72b416f96a240f2060c62f0181056631d9192826300b407040c1818215cc2ac87aa8183156440691250181042e98b852481c300a40188d66818318bc07086a3056e0aac15a81af021615642c1827304de0a640ac9247139e079c8b78d4d049a005400b80190182101407991fb27223a3c073824502620894a2e815f229210446248b73063a2de20accde501c303842ac85a30ae216a48af920d077a51a4625840503ce005c00c822504a209140d98465118503862d4840516fe) (q (ReplayFast.packedGroup 6 0x139c37e81db0ea20cdc20486f881d7028452f40e9948204fc5778ae481a735340e580e8806f00dc13e408b83ae2e5a038cd4d00ca04e427a40478396517a020c6dd03f1002e0048274800b05fc0208d7b0016011c44e839522ae0d240388ed704423a642d880051bf614f40178c7526b21fd43098815042a08cc967878104a90016002833e808f01046bd8c711d163b542b480411af6011c0018eb90d16080c68d404180e23b5c2a8808b1bf6228c3fc90ef0ffe1de43fa90bf217603ac0158c3f1886010476785af010e4cac99785971a4e0e9c3ce80b90bf2034c39684c702961ad40bd878d0f22206441e876310be22043ea919f089a4b6c310404180e23b5c2a8808b1bf6228c3fc90ef0ffe1de43fa90bb102a03ac015839b00823a2c1108e99042a43ec9788c57046602dc2fd81170e5a0d6c11b8ecd21da4cb4457408b80e23b5ca6380eb00e23b5c2a887f7215a219c76a805f0012000c75c806b0116081c766837b151103ae0388ed70aa203ac1108e990cc6078443380091daa000c75c868b040e03dc3fb90ad0b2616442ec85290b0903de03894c71dad03ae745804180e23b5c2a888a30ffe1dbc004851b1d71002e07591251d9603c46bd80ed1bf602fc0388ed70aa2033c00591750a7a0884745804104024e8a005c40b019e01c476b800b010a4e8c74c8201049e3a2a075c0091d7101c6038936b1af501c603883d31bf501c60388ed5224a3b2c2a6802700be18b41dc8ecf21fa1fd43ff9097217e1dbc068800904663ae4035865d040e3a2c11c8e9922860f7c16e92f31d9901c631580eb1af615541e58ecb01a208cc0388eb9044601ac745839304022d8c76680030aa60a42075c0f118224a84843825680e33534038862b06b206049e540e19a9a08e4166824d065a0cbc165860c81a3093405f825080ab01547c582271d05030626386b5029607043f787e90f261f9444794d702fa47a425186e901fa176444540bda4a62bd4050863d05721ec205dc5f30dc902963cf9090812306b40aa80bc81171a2c103932080cf0d542074055845208b47144049a24a419a01fc40b0b5203aa01dc62f271100361149304801300340048031007e015402486dd0122030401d946d231e1fec43c86470a56261c8c0826f04e620a43fc90ef041208b4033808b0d12184c114852d080a02ec10980a51ea902ee1e88e33085a38d2045ce3907a23f1a033c1752a9d0126139800d008e0304048803f001200eca368055105200c41378ca51f4e328c033852b0c6e18d431c804909821b6c1b786fd23021ccc30a858b0d12217c2028401109e2494a098ac8809336a47d3918f0ffe1e2c3fa90bf102a3e941e883b71c5a3e840248087265650dc25180a710823c5c3e08221199208547a7406784e609bc00680c1012200fc004803b28da01544148fa7231e1fec43c87f5006248549a78fa51f460ce41db837b1f423e7c2d7856717d2127c0ef825e80ab00ec004834904e609bc66180c100760024a36800d231e1fec43c87ff0f161fd40a3803f04e609bc0f5954f02ea03441e88fc8801300fc060804700760034139826f00aa00240d382d9203a37747da86df02ea0562004c09106aa00fc02a86db0a9e003404880c1008e00ec139826f001206cc09884271f66019c7ce4009801a01541378273008e00fc0458175001221d43c48110801309bc1dd800d0076011c060803f00aa153c1398091011605d436d80091f5a16bc2018405098244441148f51014b095c9ca880d039e28eca55853904960c62045c6db0a9e37147ce80290b410156139808b00aa45c41e8901880ab022c8b8803f014a152c045803b001a09bc0708fb120be1b741dd904f0176062415e80551eed03861e8808a817716bc19e81e30c76194c90440a5811603048b883d120b9022e060827301160294070800d018205c48928e64814b022c07b9125007e02ec36e800d02e2152c13792631c5e078c07d863b076e397c19e85af014a194c2b485672392384c72e8277210903de04580bb008e003413981a702624064727803f04de09cc7ce863b001a03ec0f180471b8a152c04883b720260cf42d7808724e23cb40bb88930f42321c2b3901706f6404205dc03b04e602ec892901c817700ec89285cc811702441aa803f01220304023803b001a09cc13782d90262022c7ce901d203640640b381e301f618ec80b83b706f6404c59190110b5e159c64d87a08117003402381310076030416c803f04de022c71781011ccd022e0068047026200fc04880c1007609bc045906307fa417c7da81e301f60edc829833d010e326c4498c8720b20dec826804324cd022e006803f009600ec06082d9008e1b74139826f02d60edc0048fac809708b42d780872222490467d403f81220304023803b001a09cc13781a7009600fc80f906520ce39a40b880f700cf130437086fd07ba064c21f8405080610041fa839b08d2245c53e8a7914d6185430b9284807f012c01d80c1034e0b64006826f00da03ec0238273007e06cc8c6403f8096003401d8273007e39f40c9907d02ca07fc820403f84e6003401d80c104de01b40f180fb00ce069c16c804b231e1ffc3fa90bf102a0ce4014808b19c6411c6728e5b076e40bc043932b0eaa50dc64d80bb007e0104021814b02d21e6c79a881f0442480410a8f728117) (ReplayFast.packedGroup 6 0xedc67642bb99e2225c1db8cf8850b000413f84fd2656204c42484cb057633e41cd809d02ea13e427b8c0909de135c2708bcf14ea2ee41fc83fb050a2c7215dc4fd2656204c42484cb2166106415d8433085e34c215dc3c909fa4cac4098849099621e42a78d3d18aa012c66e8271001232cc665868d25a90a5e27e84fb06c90a162ec80a112bd09fe0ba827f1a020ed4694808702ea09fc680800109fa13e41d188132166212420c8d3718be0a142188d4884ff05d4017827f1a82000427d84f7162a3162008c45507d60db45d980990a3a004213fc02f0002154c0ba827f234234da13fc175289205d400084f909ee34fc3fd8849099a05cc62f41ed82ea000427d829703da0e1c1c9837b072a33a416c8cfd17de30740048cbe83db0a5c0ba81ed224a34020f6c29709fa13ec0f6827f05760e241c58d1317f6010c1af880510224cac1da8d24857733f41cb82b9801201aa13fc37506fa33f20f6c1ed06ea09fa0f6c001052e0ae434484fd09f613dc0f68ce908da20cc85f932b076a34220f6c2b90d1213ec27b81ec8573449467a429785720a5c000802f02ea0aeca228d168577154c91a802f06a61fd43fd90bb109231bc68483b70996343a15cc297005e05d415c8393072a344c6a78bfb06a643dc14042b9869209fe27e84f909ee10041fa827f17710a5e0008553246a00bc0ba837d06f6316414b87fb1a9e349442484cb076e351214bc0010aa648d4017817518b2009c3fd8d411a42212426583b71a790a462108bb283db201c6374175879607b40ba8c4683db07b40008553246a05d41e98c04850f03c45f041ed82ea0ee4626417587960ee41e9800109f213dc0f68174804f13ec27b8026850b13e427b943a82eb13f427c84f71832307c1e790d9184a1fd43fd8147217e21241d483a30742133460680830b5a05d41128c15057a0b249048c0e83db07b467683cf21b2348c14287fa83db07b427c84f7079e50f4a268cf8850b05cca2541ed8aa648d2013c8f718b100060f68c01004e00046ab83d307960ee46178d051a5650f440790bf21521fd41408c691a32354c2b98629271107b6000936b1aad009e1fa80011aae465461783b90c5a100427e84f7161e13e45dc855d079e1014455895902aa028453340018002009c69583b507d607b41bd8401177e09fe21a8bb283db00040138d2b07d6173c27e84f909ee2e2c5c68269080e2e4c5c785d915fd0666029837f0825009e0138d050aa250fc40887f9231e000a013c4f909ee0f341e48c2f287e352c4098849099a05cc00140019a32009c600828521761fd400080c904fd00060cc8c911aa600041018009199d00060138c01050a42ec4328199192215b46a985490002202c3b281ed0b1e08cc30980d08333009c600828521761fd4028819904ff341413f8c75185d00060138c01050a42ec3fa8001007a06641a98d04850b00d427e84fb06be31bc01e8d53072e437a13fc027180213f427d800304fe1fd485d835f18de00f42988d5284ff00c41a9402789fa13ec021835f100a2044013827f185d009e27e84fb00860d7c85d87f5100a2044013932b1a560d4c1da8d0484ff50fc13f428189fa13ec021835e84ff0eec695427b81e202fc13d80650af509f67bc822b20c5018e042808700c509ee076829900d60194202840909de4e345f391251942115c138946484df185c9c3916b0c761e3442e85651c31054e0a982fb031d097e0e293e484b74ef412b4185806606140bb41ff97e207fa12ad363284d093e02c81b2849717648db4243880e102407b825681233534048403f9a9a00fa11ccd4d138508de6a693b0843f35345ac42139a9a0f0a106cd4d093508166a69264812b353404a42019a9a0dc20ffcd4d14b5025e6a6809683f3353426d41919a9a06420f5cd4d0de5041e6a68106820b353408241e39a9a2fd20eecd4d0c45074e6a68be2838335342e440dd9a9a03720ddcd4d18ed06de6a689b28367353461840599a9a01620d3cd4d149d00466a680108313353428041819a9a119a0bfcd4d088505f66a6842882f735341f041779a9a0dda0b5cd4d0ec105a66a6834482cf35340dd41659a9a06da07ccd4d01f1033611d80cc82b3052c41541319a9a2f2a08bc3ab0dfd044602989fc81cf2b6c5b282e116f902c67228b8715722ad455b80e7022224740e38117039e02c455182fb0262444c429885515121f4c44085ff10464ab430187090e0e2ab4371871301961a2c54e824b023209fc12c800a82630bec26084c30262117455840b1822e3914088891d038e039c55c8b87016202740ac92bf0a2a262455884c12785056655a8e4510a2223c92992c9060a04c626084c3249a2ac208bc111123a2ad455c8e4515ea335454440e781ce0446032898881cf2aa455c8e45123a487c57a898901ce02740888aa305ca323426084c327862ac2088c98903964a72073caa91c8a02c455180e70a424842073cab909862ac425e93e10f4902c66a68ab91c8a044457a80e715520b944c48065123a323491f8cd7098602c49f08ab102aa27ba073cab9156a039c54a91031511039e1238e451572044457a81cf123a103c6a680cb1c8a071c55c811115ea494c2ff82e922562ac40aa80e7215e2622088c4c903864a2c87193328203002419b40f7860e03da075c0eb160d03fe35c8cae81ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2608c3b00ee31a43fa87ff0ff2000c40a90970ef243bc0cc82211d2e516c0f085b1010a177c10b92e125e2315c0df80008333017c0fb407785ba083404e85cf1af203c40cc945b128e088403b853906260bec11d8c9500fe06dc7604199800e087c6bc820d05be001c2608199010e00bc2a883530f3a1fd43ff90bf0ef250dc995932f02960f8c3b442dd8c5e31c4035820d0aa20ce41c98c4b000615649c8938903ce05fc2b080d104e2005c94382331d4e26bc74b421f876e3afa106ceb9045a00bc1a987fb0ff221e487782f483ef3a2401082e30cb9001e1068ec7000e37e48928ebb005e0d4c3fc90ef0ff621e47618003100207dc31d82f6841b449431682dd1d8a428400c82c907261804109820d27221a7444186c1043d0b7600191251d764dac6bc82dd014e3a2216ec0071bf24dac6bc91251d763b0c63487ff0ef21fd485f854d07723afc0178339044201ac74b81e10b76450c28483df1d720b741388ebd1d4e159c9194007863a0f4c1e68ebb060635e4763800706a61ffc3b788671d8a0eec75f85af063201ac1bd92f31d790c0e433833f062d001e4338ec5000e0c0c9b0431d87a60c720ccc1991d790c767638ec300061b6c1e688671d8a0eec75f85af06323aec2a891070ff621e4323863b1d4e09c437e8ab886330f3475d8ec30aa2000c36d93ff2a26162c8e24077806a09344138bc30afe01da18bcec706270e2c75d83951d820bec6fc8e8903be3b14181c37f1d7a159c1c58ebb0a9a0ce41ca8ec107763afc2d780030d12441c3fa87fb10ba21e431d85251d4e1b741388eb885f73b142a68c750ff61fe443c90ef00061a240fb92d505ef3ae41388ea685eb082400142e3846603420a9c1cf02a50b861e88df885ab1f3425b4263968e18ac8824235802a00741319202842305241088234859b11ac91840bb8e5a0b3444c80bb0d2622a43848618859b1cb443f88a70c350b2e0d094da859331c403542c39436285c4818a19038e52ca12ac0cf04aa0b0c6e5806b071648f2161c255019e002452142558b16173c16483d308d20b0c399899d13ba14641fb89d7017217e487389730922278c12a89c91b2a270418886b7186e11d44ec42c9890a0fd42e784690586268c30980cf04ae1ccc4f380b90bf24ab4873887b12f60f4c6e594b7079e28146ca82c9138a4b344f842c98b9e11a4161847713b90b0e58691b5282507e64a5840e8217523409e40d581aa4db2048c6dd02161772013c40307a20f3401387470816189c0fc803300fe449c4fe80af211250d402681cb1de6024421e41f9879a0024010862f0c4e18c41e683d10776102c4fb81dd002a007400f80af23de07e2160c6a713ee19bc4d540278012100c1fc942b079a102c0108385004e4b6424193572936008215fc5e70de90af602683f285770a347794297960a04fc573922916150a461b3825082fb0a2c2be81fd003e05f2143d08f28250a160328d5884df0c0c1a34001800209ba140c0010b5509fe00090c280b7300c02d426980b207f20eec9f703b907b624b8a4283a32524426951f16f2251494588b910a2066c92e417b8872102c0bd8bab129e29745b98b0501421cc496580b907f22e320bdc439081605ec2648b0b12aa2de4050873d259602e41fc8b9282f7137c21c840b14c604fc4868a4d18a621c43f7877f02f6036402f846912e600240a1417b8816243405c83f914ad05d65d5894f14ba2dcc58287311792066c7fa407983aa49f2013c37f00a64eca011c3072235004626a815503a20632000c1ed004605d461580110002009c6108431184a21141da8c1e804f07b40118c05000213e48688825102207b40ba8023185600441da943f183d008e1e6801184d2009c011802b052e0a1c0ba800109f213dc03c817b050a0a0485f882108320eec00890d91a5235243fd83a9109232742668163272905ee0138023005626ec000407982ea000462a829118bd009e00081ed183205d46808269004d008e13481ed02ea00040118c191a02009e67c8845077633b2011c2bd04d2008c62a817504d23524018827f0776348a011c2bd02ea000415d803105222ff40ba800100620a44143802318e2353a011c033000200c41488175004e51146a08d17072a014c03c8135027205ec68f8022857705d462f80010aa60aea15ec0010aa609a40f681751856309415dc4cb10921fec8834287857603b40f68286857709a40f682bb05790a462a98290857700ac15d42bd81da3062140c28121ee4362008c0010aa643f43fd884904fe132c6988d231a1e34f41bd8010857703b414bc0010aa607b40ba8c2b184a0a4623184ca850b13ec27b8b15262109fe5ef943e84d307b40ba800107a20edc6158c19183e50fc85f87f521b230120f6c00104fe153c134802f288243f491a87fb1092132c0f68d1d076e34c20f6c00104fe09a4017854f21fa1fec42484cb106e1fd485d923503da0a5c691828505210a5e0f682690692135c15f851916a50a4627d84f708de34f2142c011076e343c140829717f2106c641426984fe00041428269076a0f2469184cb10961e2c282828504d20ed46264269850a000413f8ced05760a14676827f03da05d400084fd09f60af467c86db09962124439834b192e0a4423f8269075610845db4291857e0eac14842bf89f213dc5cf42bd850a) (ReplayFast.packedGroup 6 0x2a4203800929c200e42059125232a049c04f83d1080628ec254833f0b4e115c0b288b10f46278a0b2c235255d049e04080090816100c0b240a38102061c01c840b030602a400494e1101a093429b812703420dcc051839521bd068611f8059034d049e0c38161034201aa040c0090072102c1eb80af010209244069125103600842019126810318bc09380090072102c59b8081035e32644fb8717061a09c4057808d07ae20342548537080e07f419f840321ca109424b806a835f049c1388039081602bc046808107ae002431787410bda101c406824d095214dc30481fd067e07741e8840321ca01ac8ad8c39092d049e09385ed07a21bf2093c00904ea102c1eb880d0a6e00e4057808d010212a40fe826101d2465431783d1080e100c19f806b08d205ec09387d9035e3f641038dcc84ef2b4456c82e515a5027e004840b272a0f3404f426f813a0c4a044c397011105f6387817c80e301c46aa40e581ca436a125c0090591091e2479454812f06b404b423988a610fa111c62f044508de11482ea844f141c5ca42138e7e108a0ddd39b174d039e073882e834303940dd40978342025a108c489081d07d611b800a82db18f499288e9132e25ac4c181bf080e0fdc4c98da11315016e55b805b08022b1a04ac2f92239019e90291c280b72a4404a850700b632ac5678a1d00ce2b2c2058923015722e4945819b243a2142033c05b159e025450e81e11521016e548805b0a0e02ac5498acb012a28740e180670982257438184bd23c60e6c55f80ad124601944c694b30a2e173c42d82fd0fe2321455540ad8142472c8d9925080cf016c0558acb012a287403389230cca547c16f8aab0f7e0b5455b406781562b2c04a8a1d00ce216c8f040678fe2321405f8aaa80b7025450e8aa515220b9c0338aab00b608e2033caa5017e248c13b80ab1596025450e8a9101421d1428384ed00ce2574360921b0b9e1bd2033c095143a2a4417380ab1596199418e892280b7141c0558095191a21c48ec84c112ba11a43f787ed0d82207402d83ab07ea02b425c405b9596033c2838abf00ce016c20740e38d8213649f740ab8816248c04a8a1d152202840558ac302b22aac3df89948157102c4918095143a2a4405083f9157e49443be87ed0ef602e42f687410d82137437d82df23b22aac17e8aa501c6084204ac0ab012a184c0b68256815b10849f04095812a02ae1098aca812b089c5678309012a02ac3a94095844e2b3c18484f30e8a184c0e7818f0ea609442798b6b015a493c04a824103ea03e435e85ef0b35089e1138a97048e248c0e38a91049602746d082768497089c54b82471246071c548826f049617e413bcabf07ea2ada137c1cf0982130c9be8ac2844f2a442ec9103154a089c11cc92300ca2652113c5fb245652ec04e84c11b29084e2018ab68423092454b416782ce42520f0c2f3038613242ec824b0e0e466a0b2c06b00660584521409584ae05943a2830916d62deca558a3b012a09120b2c2570e8a0c2492187c9032628ec137824482c302a44bb40a58a9a0292064c5370a7e07cc3344089811218bc3a594f2811303c403f91ad011218bc1ce80f100fe449c03d80c9081e078415892e7118610fca1a843509de0edc02983ef07da08e40b2816105a62c4a0f0d3d90d52368ca4d81e107e50226078808883c30ed423041158e7e54dc07c40e3a1da1f6c10840a78c56084a039d11d00e5028e00e801501c603940c18166813f08840108403128e00d48d7807b224e14e451c406386460f2c1998063044e000403183d906760b1a031c32307960cec1998001005a018c0b9809f1fca3d9480481e121b21fd43ff878b04e20ce400086c90e921d52031c3230c5a0f2c1dc8333014e00040168271060e045412b80cf00c6028a053c33306461574000802d0c5a0f2c1dc936b16de4eb42f885ad03ce01ac1098271002a006413b9497231a029c87e80fd01f607f43fa8f4d1f1e3e4487290bf085612646334277805a36d47f38feb1fc23d747c6854b067a021c0f0863b01f6464c938827703fa3c82053c001292e463407d8da71e2a029c7cb4115800200b43ba87790f0e1ffc08a80fb00da34fc7c6433b879e0c8a199c323079e0c8c1e580011c823934163827106650b1e2a982c72a9d0c8e191833b224a390219dc32316b609c40009479066720a47154323a8f20c8c8928cda86472d6c13883330646516a199d4611f310c8e11588291e990c7612380d086332be42058928862f2c2c58292e915e10c4e260817307fd0c0e2348e571c7e261400291251c9e00c485a8c59234618cc3fd80f5106e11c417dc44111850ac61588a80857b014c15e42f7806a050a17ac1d5030108f604d8556830301940a182cb006a05da0abc14329ba00cc4bb411baa1a155408d84ed0f9a1664394411ba28e069488e862516c62aba039c5ef00e602fc3a2950d0bd22e143e64073817e27ca037c06f00e6055a04ac18122f6025408d823d193e3bca113cfd3044e3d72133c3431b76099c4a342e1890a46e208bc117081d0b76064838d00d508ee608806a843f072c6534217824a11ec916420d8e7e4b7a0fbcb870a2d066601680291ac901de0cf80810d59001e0768b368003001c00083c91d7500060038001079e3b1a000c00705c20b74762802f013a15442e783490672)) (q (ReplayFast.packedGroup 6 0x3cc21f40bf801202fa0bfc68b00b502fe03393f5081203c4032806b08d203cc20280bf03d246548dd8164817f5424033c405081602fc0338409174d02fe03380ed080a02fc20481d907f6102449d8065139e05fc8e185f9171905fe2048b7280cf02fc202824f01da08ec03381e10992547c2058b7480cf102c03381fb14a5019e0328409139e102c20283fb02fe1764033424f80ca10144f1423ba4d203b409f928b10b61fc463d80bf080a2bc211ac61f251621443c784c9269a08ac3f04067846a019c09f82ef2a02295a11ac4392a022e4a033c4c905e2019a0fdc405149a2bc40f08b7883b3196c582417f85de48442648a5e81db03b405f80f1001201ac234827b081205fc20281e902c905fe07680bf01e20024035846904f610240bf8063080a42da0e6cdc11b6a08d46b1417f839a03b494e9125227a4c0a0b2c063216d03ce00495350e7e03cc0bf8c45293e27dc0b2830b060207640d988e3049d07660768b4b224a102c0fd417f969605fc36180ed2a6a449420581d903f725e40f4939683b3122c2058654835f0cac0b441a38ae215bc0e993ac83231cfc0d740ef98e200240b480ef0b5105a63a58009066e068c0d2823b03b2092432a93892722002ca748245032205a20ecc74b00120cdc0d181d929d215d421b81fa83b3002489281d9210e08ec8d790c10042094211dc009210e122c11d42758d82516212dc01d002e425211ac6c71b31084e0b9800083eb0a9c0fa4211860240ca0d7d3d90d52531408a915a83130e6c1ab83e4830b02aca5740238d82008a0b8c61101a105b60b693e30c4a19ac0e9811b04ad05b639f95370d4d05460b693a102e205b412b8331055e0944472849109e6103c1e983b90bd205444f2417189e212840b6c62d09e21bf43178273042505ae21c817b02ea362c0e8830f1499030e11f875904d1015606180551cb5047e5768b2f0c3e2c9a061c05528ed02261dd83f280a7022456280531242030c566811f0156051208fca1b1326061455a40ab899202aa061c28513250226029808904b62ad2044c4e51436022402982568113058c02980f7080205b2029c405156901265bb82f114c100f60068009009200f40ea811f1b460b2c0b589470a764494461403d81e209444a3853b224a31c40048035071e030c6449095007a013c0298f4920ca41b42b688c320da110423283630e1e42eca0a87f5108e31d4740405384661aac044805300b61a447a2905b20d64ca43d487fd1bcd022679580891fe50296726822d1fbd02267f5853b0006435c3fa90bb05f61d5a029c2031e8a1a449e5818880930e5400480350836437c029804d1aaa019409c81b704a2012417c829100ca0842024c00b066e1c3c38891f7012e0912006c0491aaa0034044907f08363d2c02480650276403c10180a504ae1efc247848901610296309800d08363d2c044907f009204ec80782030006251c99e803129210226006862f01110126638800d08363d2c0048048801b0e5401a800d214241fa006c00d071e3d2c83b912520ce000c01880a50012403a024d07f01461aac807820300b5003602480352142000ca36800d22fa01b2006d46d20fe0024807800304e246248239071021a12340d782032a9e3d2c0b89173001a1e049af41af81461aac02d414fa2b6019438b870f081233842f4814e83430914068416589da2daa0a2c9a500df06840da82b300de1c9c595406f836a1efc59682b303aa01bc0328933164a071c0d78b1908d60e6442788550fb61df40a283370e1e08d4570812328c61c4c149805f15d609640b280d8846b08d45834145860a051409f4235964a06bc58c846b036a0acc246827504cd01be59281af16320a2457c903f00de2cac14c82cc80df0a24592903f165608d40d78b1908d62be4133806f053a072c92d8ae085130b7c59281af1632421c595846b056608d43c0826704ea2b8211ac48d160d06be89289a5035e2c9423e8b52835f269423d93cb134a2cb40d784c10992130c09f80e9163d06be0d7823515f22fcc9084275853e2a3a11ac9a503aa026c15989a4835f26940d78299061e0acc57c421789de054a0d7c9a50396026a0d0c401160d051646888cf096a0be4575406f95f22d5c5f98b0703420a644d2806f091a05120d0d35315c20a744d2903f1655066e30287190e820afa0c4ca072866269a083c1db03120bdc0c081430dd6368c1c581e7020e14ec1704189817e076c3a8851f223a101c03580350a5e322486982f909a206220c3d1af00d50616246950282cb066c16241278dfe0342074c155042d02a693d81852539022604485a881474aac59482668123384c70e8df310523832023ce5b06063952006c00d0016251c29b80350b064494040861323ea106c028914f071e0a2412482610516011c04880e9130a393c72d800527ae00c410540918dee0e5428186488057359c6b88d611ab61a2c91c400d8102449400480a300420884309802b0d1600346b78d651abe16c41148090801b1a2c2c182d90c26081c2c9886d10d21ff48778c691cce388472787cb001900ae3098e691ae23a0c72d8e2900aa00ac2a340a38b0609c416c80a3015239a4036917d000502a610386130d16164c436886b0ffa21e496a8c691c5d028e52a8d66813f51bc7354081804e027c04085ed09e650c204fc0a30102) (ReplayFast.packedGroup 6 0x26c5cc88b50061033e01f8256818b00fc0578ba712a2071c0328ba109da2ebc26092bf09de214452f878f029650a40a240af8812254406280af14be033c5ba93a707ee2e3c05c8bc90289033e067875100125052067c0651742297c0df80f7175d0316270849313bd019603281d307ee2e3c05c80c502262ebc0678b75185203d2089c24300c903d639880eb2595033e032942d13bd031603280af832a277a032c1d3019e103c26b8065175e074c5d388d911b603148f18a5f030a2d7a032c06501c62dd2032c06505be0c7c4ef951d0ecd01965d388712422130405780f5175e0eac99d8421037601944ef40f5815e074c5d381c70e7a0c9c3f788572516031452f40afa6ce074a054c62d07ee2aba041cba714be144c5d7407f8bf230da018c083000a01fc81b9125203600c40a183530ffe1e2c4509031022603ec7d3864d01ea0a645c0831b118501fe892901b02860014018807f1cae02a481e8353015e1ffa03fd1252036027403f9044815300142169045015240c20a1d043079e00141e9816f224a406c10c87f281cf14641ee40af82e63452054d12514de406a041c0091fb501fe01f8e57000a00c401c8cdf21b21fd43ff87fb217e1e2c43c91950776410c81585af001e0e94a1b83d1207a1b6c1b79215093a14942fc86350e6609fa007c00f01060f14057405195662aa46979115242100ce054805129c2101c0198161080e0144a7080a900662c9c57b87370816017c1fc8196806702a4205803311d6102c0548051006624d430994e1063201fc150825c80ff072c0548051080e48c42349503047900ce054805129c2100c0db867100a25384203807f039602a411e80330c5a017c8fb8c6b0286068c42c88710e7a0b7c69a83c701ce0d9c13b41a3838e2bec39a81a326d906de203805100fe072c054823d038e00cca70805f17ee48c438a873526da31ac0a181a39a6a2154579877d06ce036405b8ad281a7071c92a90828153100c03840518b3e07ea019c0a900a25384126823f006604d401a80d282c32a3459382a115ed00ce05481a3006605820d1c4ef23c902a6201807e80932ddc0248ba8809b01fc09c841b006a102c0d18947224a449c03d90df02ee14dc29c853b009a02a48ae8271068207a2054c40b012212a41a081330e9e189ca8b80f9118a12ba048c097192a002a038c07f0c5e02040388091015206dc35540a9812201c4040862f00fe02a40dbc1390c5a102c01a894704e244940bb8539192a35b406681b7105238e4105cfcd04563d5a0dbcf891d0208ac00640cd9d4238141158efe815302a403f409180fe02440fd80a981520bd4079409180e2020420d80a900fe101c316840b019a0244006803504e2437c8ae806d009a12a4a70830705f206dc1018279141e2a7c5508235153506de3db8f12812318b4054841b010201c40fd9125019a1a2c10581b704e2016c10180911d0a08ac748420b84e2016c1018e43012106de054868b0c5a449431782d90c2600c486c87fb10f2082c32b40cd80fe04e42058211036e05dc1fc80cc842301c464a8539128d07ee317952f00fd01c620d807f08160d0403881e98826251c00e804d0a72520411284a880e300d403f8341083618bc054840b0826013400584a9012e01c435580f28153020403180350152101c316840b224e079c86f8539104e0894124821102d502a603f81cb0816018c4a39127015229b20d1c48f00ff102c03f419795ee24c49618b0e832312fc8f783d680df18b42aa81a30b45019615b806514be01bc5d3831f115a484423484c1099206445d7406580ca0c7c0cb815103962d7c5d780f105ca22b4234832480df0bb403741bf837e074e01f8950837f0514263814b02c606fca1480eb0f221df406b80b907ee2e3a074c90d01d225320dac03f1289053e8dd806501e6095a0a1c2ff290105065308a5914ba11ac9db40f3969a0a640798679237649d41fc836a81e7102c079814f0476024c0a1805f02820a8455993e11a6a0fe45564141a3762d3409182990286017c11d8093081603cc0a781b508d205040e581fb23e607a20dac23b1752050c205805f012603cc0a78d3507f22e420a1c23b081603cc0a78b4d2376048c14c914b03f6050c05081e8828746ec5a681230532452c0a191bb036a11a40e98ba9172252b49db423b969a46ec0918299011507ee50a82a114c103ce5a691bb02460a640458b7723762d340498b7307f20a641b58b6d01e611a462793a481e7102c4a280b9038e048c14c85171a6a215402f877d229603cc06b41e9a8162a220dac3f90369076630893f083a70a84152414f923a0a844a9404980923fb453040f387062bc206ac05f08d20352078c74d01e20b7407884950d5503c6032848f0282050c02794f481db20d403340dd8c2623344658297125502fe951849704cd019e18b813e807f02fc01f8067169603c4004840509da074c0a7806a807f101405f80dd01da03c401f806701e65002076c067060e1024078806500d603cc24b80ed116219e40978ca081db102403380f100d603cc2058c4b08d20c1c5f284ed20090376892806700ca130407880bf03b201ac0798409178e125c2058c4b08d2456c180830705be03b421e933f08b203740f48be51c9219da0f4c06500ce03c403580f3060e328445841d980ce130489280f1007e))) (q (q (ReplayFast.packedGroup 6 0x37601f891481b300fc4b240d3807e259a062c03f11e102be01f8910812300fc487408b807e245a03dc03f11f1019e0188207008901360f183f7076501268d780490276013402481350276022c0678049027200fc01a817700f6449c86f81350276106c207809103b2182c0334091827204ec15e83ad075604cc19b870f23ee019e06880910259012601f800905ea095c004818103ae019c01f912702ae0bd40048071015e00fc20d81e9009203b2057cc7100121aaa033c06704e61c82033c273006a106c01f8da3030209c489381e7065a072c0eb915d04ae14e42548071044a19c41808066808b01148928dc4808b00240628d65008a00141378dcd1b6602bc018854d1ba61a2c1e78dd118ea1fec43c88311b9210b40354045818a35940698d9b045637441dc8dc701b2372400280c51aca02bc01890d701fa1fd402283cf1b9903660628d6501a6366c1158dd10772371c6d980d90fea1fec85f887918ce12640028349018a02bc0188dd30d1620a48c291811b5218cc368810d26d24e341e78dcd18da08e469940d9818a359401780af0b6e00c2069cdb3015e08846c78ae3015e00c42b480c51aca00bc8d8868b1ba5031606980af006200246d9800507a20f346e68dc51ba61a2c06240d3a32a3742062c6db230102be01f862f049618040b4825680a3156411140498c5a5422013c407007e009c14c8049017e40fc07980510f7e1c4c06e40518092009c14c903f018a03ca024c051004e0a64a708613007e0124057892b027e2c1446688cb030a1c4c57340af92e6012401f80af129e08d4389893c815f012405589dc812700fc48e8a15156602ac5444049807e009c14c862d11e625cc4ce89e301421c4c18389c10dfa18bc173804907a2364a024c74f053218b418385950492098c5d18b3d13ba29843d88136804f012404989c9004e0aa405f4093804e1d3ca5c4027815e40fc04980af055e19bc013874f133a018c124862706a2042452582d1235102be057809313ba034c58240af812602bc4b980d3027d02be05780d901d300fc47940d9815e024c01f80d908d20a9c52140d9815e267405081c3012627849b688550efa489c12489ac815f070c049803f049202bc42a877d01a624ac56a80b701b2017ca3140d3856603160389462815f0acc12480af03861d3c316928b0a2232b439a8bb125be4542057c46900d6519c0388556812701245b98a4d00a203143be885501a6024c05740d380924a2c39d8b78818b0124526803f128a2dcc1fc8b6d24a2028457840af96ee32b4a478469274a49bc5b840519392012602482a900a1012602480ae80a3012402880bf015f101c4ee405180a21cdc024803f015e101c52e83f9171a02e4078405180920314028874702250146024803f0cde02bc02880c5880e2ea2057c407129d014602880bf07f202ba05fc12301d102be18f866f01e61cdc33c8049080e2e340628a5c80a30c7c33780f30cf2101c05f404980a2012409180e9015d0146028923108d2061c024c051246211a402480d30c5e5442069c2a900a248c418784c10092141c18f862d25460fe407a40af8e7a01449188469061e01243688507007e02bc075867907020fe406940eb88d202bc2608741260e066c07c86c1044e0fe416740af8c5e4d0a028c049063e0a64079862f0cde527a024c04900a2048c057829901d300cc8a540af80a2048c024803f0e7a07242838329246203dc3f7846910ae302c02f80af07024b0c1fc80ea815f01240288123246211a4605803f0e7a02bc18784c3098203dc2838c4f01d204449e183f917150146283831f00a203cc187923108d24a8c93789cc80a31d1c33780510532044e31786a680a348c4234866f05561782024c03f0e7a02bc90f804900a225ca024c03f0e7a02bc90f8507063e03cc024830f246211ac0ad846924de2962028c31f007e1cf4057805102b64844a4189be80a303dc14c8027007e1cf4057921f0a0e0c7c08980510cde45dc2f0826108d226fc438411385324f0c01984c1241e548a028c31f00a20a6c51f40f7804e00fc39e80af0a0e0c7c18784c101ee4f0c0b540f7861e056c0e590af1a2102be057895481d3049401f83df081e1cf4234831f01e603a4961805f1816020a074c30f098200fc4aa92e9098603a207ac4690cf232a462782cf21e609b437e40f197922c12069c1c5063e03cc19487ef10ae02bc98a80eb0172034c12f8141013a0c2c3a940eb97222e341cc8b8881a70c7c07980c581722f242ab90b6815f2ae41fc8b9313c6101c5d580af018a0a6414d8b4f0cde123c2f040c593c6034c02f8246815f071418f80f317620ca43f78857103a02bc1fc840717262eac4f192b9061e11a4aa384c1024a4de421095290e2e062425c40af863e03cc2038bab061e101c4f1831f01e634cc057821f00be0fe49618b92815f101c5d5831f01e62ec4aa392308107102c203816a80cb002404180cf00ca54344ef4065818a2c1c07a8a5f175e0bcc0578ba70e5e01945d091d101d6074a062c0cf08d20bd44ef408381ea00fc4a880eb019e277c0ea82df00ca2e8407a8a5f0296031405783070566020c04d8469037603c421f40f5819e03d403a8bae81eb02bc5d3803f12a2071c58380cf039e03140328ba10d6a130c4ef815316be0ba4a0d8305271a0acc5d68fd910ce) (ReplayFast.packedGroup 6 0x2401080710081008600480490042009c0198249196100ce004806b08d2009c01081290066101c040867102c901060048027004232c4124822100660204020403380660ad43178033049201243a3912505820082019c06f006602049c640338c5e1d1c04f912500de00cc2038081001244344fb80210cde19ac02580e1010e4514031406f81060b7c0374083823618bc05f82210092020c23480b7080e020400481650872019a037c083080e01bc23486771c3e05ec06340bf809200241b940838c5e1aac14c862d0962020a05bc0090c5e101c06f81d300de1aaa04fc6090499012e01081b929c2021c04f804b06a2266a04fc06b08d23e52043c1cb013d02167c4822b20fd00ce00480328097389c05f86708083053c031402f83aa026c102402d9c823fa466d822d044a0be47e9400f801e36d49ad800f1b6a02146e1802f1b6e000401685cf001e36d42a7804b008a021c6dc84311b7a4c3c0b984270081021e0178db70b5e00040078db5016e36f4219808704cd02de851841c810f1044234859c810b0f346b1402f801e0ed46da400f801e370401784e1003500be6de8dc3001e370401783d31ac60ee46db80870aa608ec03182130f3900be6e18dbd001e370400d85070da200bc6b18d3f0ff621242678000805f003c1e98dc0801f0d24007802f06920212017c221005d003e6e180011b6a003c0228829008309c46d3400f800236d4020800f1ac50216042800f90ce003a042c039000236d46e190d90fea1fec3fc814710f243bc0428045030602040f380cf0a6e0cb413882690b86369a042c209045208846cc400f9b1a36fc2b4802103be36d42a883390072203406783bb00024d84035853b1b6e370c2d783530fea1ffc85f885d0f1618ec31c800f1b4e36e4a1b83a504e2043424c83df223a10b42998186805f370c09d8d991b6a358c4308085045600bc2a885cf18ea43a40e6926d0fea1fe40a48815046e085405b87688277358c6cc85b1045636d486c896f0fea184c40a82e30429049e443934b0e122cc2090c46b0cbe49640ce807280df122c090848f02360c1c0a8846900360b7c10689dd10e219dc5b881b5014201ba090c48b02360c1c23482df1c3d046e08d9509001218b40b6411f8e3e05f208dc03f11790456316938e801b00346f8410b8c5a4eb2069c6d70035030617880c0813f042c0104041845a010201fc401003718b404f8187007e006c4fc83cb079e528a04fc09f13f1031e0e88174813f11dc00d401d94120ba44e3401b80360074316800926d62aec02bc0d100d60dec02b401b803a18b45b7936b0036002404f806b224a0a8c00c83cf0a65027e04f81a4814f0754401813d28c604840fe81a0813f0074316855d0be217040934073850e52fa012c25b0266059a00ec02507ea27e403986ed004a007404f849707e2045204fc009003a4dac401401d804a18b40b880730dda1bc42f785e909da18b41138201003a03440678d4700ad01ce012809f00e627e204fc1890bde17a400484ed0c5a47f43948b7b0ae6166411340738c5a002403984972a1a033a039c3f5004901be0a584c508890096316800900de033a00dc62d00120344067801b004a01be183811b00e500961d583f5051e13aa00dc62d275a033c06884d70012173c00d82f9060a029c1fa835526d62aec2ae82a304e220342df8d2d00d64e3c012806f018e027c0698145027e047c12a817681a718b4067801b05f20c1405380d107ea135c1aa936b157609c42ae880d0b7e0a8c012800900d601bc9d6938f018e027c2348d2d00c6034c015cf05040e00aa04fc00900d611a431685cf00b625040f1823500c6028460b809f069a4d9452a40d3832a18b4069897d04aa03aa069c2190142034c09d85c501ed029e31680d1014e08ec02b40a78c5a045c068401b8c5a006c55d935c8037135c31693ad0012029c9b5806b019e006c9f1823d048e07b2053c0090f2e18b400480a70c820842123d463078108f626b80090d5615dc00d83c0847718b455d403f807e034210fcdcf1cc906963168186831318b400481a50196451c0c441fb980e107c632406f8c5a1234245806f03f5024e0498ab8837f087c58440d38c5a173c0df80d2807f1844065803e81530cac0224037884254a401b843a807f00fc054400f807e003a0c8c03f032105b601f816c82a300fc0a84077807e01da08dc03f023507e601f81f8822f00fc08b4239807e0a4211ac03f0585089e01f8aae83a300fc0e84175807e05d20f6c03f03d9088e01f92e2817b00fc05e421f807e1ec210cc03f0b01084601f85f683f700fc3e641e9807e26e20f1c03f1235067e01f819e83b300fc31e41d7807e25fa0e9c03f0f49072601f8960838b00fc1eb41c3807e32220dfc03f09a506ee01f8c2c81b700fc06d41b7807e513a0d1c03f2729060e01f8182833700fc2434197807e16ca0cac03f2269062601f8252830f00fc2074185807e23f20c0c03f126d05de01f88ea82df00fc49a416b807e249a0b4c03f1285058601f88ee82b700fc4834157807e24fa0a1c03f12b5050601f892c827700fc47a4139807e240209bc03f12a904d601f891c824700fc4954113807e247a088c03f11d1042601f895281fb00fc49740f7807e23ea07ac03f11fd03ce01f892481e300fc4b440ed807e2422075c03f11cd)) (q (ReplayFast.packedGroup 6 0x104183804700820cb419783b7002200cc11f8241224a0c1417c808700b201e40f5808280b300bc89280410066090411f83b7008e04fc197832d00d60c1417c808707ea10f4041847701320162043c1f3011a10f2023c009008203bc1db83b9006608fc892802f0d0601ac0318193008e1c3419a82230e8a002c02a8105016a4d7416d82d70e2645642998448808f010419b81bd010e0edc0c9802f0d06018c00883b9016e02fc03380b31ad61bf402a8047130102fe017819300d611a4031805b00a61bf402a809301121a2c1fa8bbb158232f4a5940b7805e01ac0f291250d060ee41db819300c6004408d80b70166341c04940b380ce081c05940b7877200bc24580791a66045c6f440b58112263c34580b3997a0e42056c2650015013613e821e802301041dd8011001244740f38019002e00543a88033047e090489283f7009a0ebc2568130809b076c3a888d7009a04cc15d81b2802314e402081db015a0044274818d07ee5272056c53700821d440ed8243006608fc12091250012447417c808d09c210f2051c48d0025023654c81c11de60a3413440898062019c0bf408783aa0402041c1fd023a06ca03dc05505b21a2c0668031197a41bc8c4906280eb203401c853705f21c4c10b81c5034606dc00381fd05b6023438c8071848a00ca030c05d1429017e30880cb011101760298aad15720c8409a4023801200da00eca3d14f251c40414013828a017c01180c700260344277804901b2071c02e80710e5e1ad426192bf10a2216c44787f1284e021c182801d0dce018414c864301be1a3434590350c0200c200ec153003901860a28023018e017c00980d100ba01c406c84c30092071c95f885b0fe2509c043830509de00247ec405d828a017c01180c7002601f4068401381b2006c02480a1029613140ac80870026038405c929718360174038401381b2006c1ef80490142056404384c50296071c05f80b7015601c4276805d05fa142c60d90e1234a04343c680b3016a01843ef86bb0d96053441e889b2286128c40b81030025008e02084d70092017c06c801b028a01d406880ab004601c203ac4d702aa529202fc40100c9017617384b70219012e1f48040809301740258139048603dc02e80c500be0124075951f02ed012e09d80c50092012c03d80eb018231ea02fc04b00f6012407584c5098e03dc121813880bb05dc02480eb009601ec09d804f003603dc10c8739098a523c0f0884f10a204e441e878f09da0bf40b084a5238e0e6c04e863e809f090c09c812102761cb402480eb05e6012c03d84c7251222a444083e901ea2c34088404b80961004074404b81ee05dc02480eb0276012c0f081388097006c02480eb0276038c10684d90dfa456c06282df23be1fbc42b804b08d2433406d404b827603dc39c804901d6086428b4049808201d40bb812102720c140e78049223a006c07b84ef294a49ec0aa8161256a01ea024d41b01ea04ec088858b00ea05dc09c8305039e085c0b082e90062053c02e81f4808f1b748e9403d8cc20a7c2c58694806f00bc0354035804a003a017c049004b00241ca803718e2010401f803d006a079c29d80a3224a540c9cc802f004a03945c081fb045a1b744d44037a24a0e541928395001231c43558041007e00f40839125006a079c29d815f00be0e3c0728137019e0fd49cc8025008e1b745978bbd01e229fc5eb804b015a1b641cd93c0804b00d484a804f0386449419680370049033e01f805f07ea4e6401386db02c60514040c0810142033a0b1c5d9162205ba09bc6ab00b6065409b415f808200be6d1802e826f392c73f82031c35049e3ff81272581049609080a10249049e0508d14824b26042ec80d0824304e42ec813a822f03542ec806481ab0104010c02117561d448d689e2804300844f1409b87ba01e61d5813c806f00dc4614021a07e2ec403c809b08d2551c4f1812f21aa10845d2802114c60024253407997622d3c0928bb1026e01940e38ab90b16278c09384692a8e012403c8040813704dc0328bb126da216c3f88739038e2ae49119475167e278c5bc8b0b0136057c53180490e35026e0ea84c1026e0acc04d83050326454c17a809d01a9026e09b81c70a0e01945318d330142026c5ce812106ae045a0afc137014200845d2816300ca1ce48f08665252a214c16f81b113aa06743e9815f04b21c4c5a789e303522ec46098125853e2ae2010c16300ca1ce409b88df11ba1314a47885310a22154416878f0efa2c2c050866502f21b6494a81b113aa017c01480b3016a1c4c5a789e30352342c5d881252a8e2e743338415239d0076010801c82eb008466c40a78042029a02bc02100ad0196010806481df008407740538042014a01ec02100790516010814482e700840fb4171804207e208bc021022d05b6010823881630084058416780424ee205ec021017905960108af482a300845c3414f80420ef20a4c0212419051e010819a827f00840cb413d8042061a09dc021030904a60108a46821b00844e340e1804227a206fc021140d03660108a0081a300844be40cf80420362063c02113f502fe01088be816f0084460409f80422f4a043c02113a1020e0108a7c8103008453d407180422822037c02116d1012e0108bd880830084067403380420342013cb2f1bae03c2010c403224a) (q (ReplayFast.packedGroup 6 0x14320401780364e640204015801a2a22008c0111305004e200800c8023003401780010571003e0d7800480171234a424007838e0122002c48b0591000e0a289a3134e17144cf40018082123424580110002004c0058075072a03bc001896b00ea03bc0018007096e00cc38987b505e60012001c02700cd00061c3801100ea004c00384b7002e0e540048001003203bc16c8075000e03bc0078029000600cc119821b043a005401690fd0fea425c00e80310cba3c7a00ec0030dba08b437789968033001c01c4017800e00245ad401385f2004600f848d00260064008800b091a075c23485d92966005c66a83f512e9005e008800b091a075c23480190bb252cc245815108ee007401181e101da0374057815b0d6e005a00ec1572196024200cc0110916002c24681d708d2004c00c80f107ea050c2e280f2803300442458469091a004c00c80a100e602e41fa89ec8033141c0058469011629fc00c81c70046287c2e28a6a8033007404540178cbe17ec18a82808023121400b80110916027a008c395003201142ec80090726004200cc017090a016c24a8990802f00ec2428045002e014c0dd803e802f011401d848508ee0e54051867d0066000c2ec858b224a0064004802b00220a7c07790a102920a0c19782f904e2005c06481ff107626da015c5d905e6001c001802b017619447258fe91e5202845e04045890a001c2469399140900fe08980a11b420fd455e403b890a002c246897a805702a401a4027800e000c4ab867280170c1401381cf0056002c0c54039814a403a005c009282a1c3c182800303560a5404b800a805700ac00494150e22000c038402b860a009c0e781ad0315009e00c803280470034001812d227a34e2002c031000a00bc02280190466001c001819900d23ccc0928e10803300e4001801900ee1c641dd83d1032200340cf8023079a079c29d85328033002401c800300820c140e781e7282a14e438882ad07a2063a00ac00d006a08cc00380031fd23ca4805854d23ce43f2006c00d004e045a006c04100560a6400683070031003600a867d290a0032015c041004e006400a867d290a0194003832b060a402c05e81650b1601741fb80b08033005433e94850031009e020801f800e4e6200cc009000e54240064015805e005402083e90012090c08b94850022016a00ac01500820064183811a803301040018009001a00ec077857305f205b409e4015a90a0054004800c802b13b45d48015008204240e380650e72466488c8b3d224a1d14003800305fa04f4096830701fe172c37d401580fa4494260800722a209d40db809a801b00bc08b8011022e00bc0328003008200cc0358469026a003455980932826071c428885529661eec4408aad0c3a04b4058820f0c860b7c117400d801a0102008c007000637b438540078012006c121810b007e0044032804126d6005411d855d022a029c00340158012010400d8243007e00363a8941507ee0032008c01b0096006c004801100820c1488e4011807e006c121810b22d20024001936b00b646540df86ee801b0764030400784aa0122001c003048600bc110804100660904006800901a6042c88e8305014e12140088007001a0024110800304864494020911d00c6034c138848507ee0c141f48167005e00ac030401180820fa403281d9037e0954027400d8006010400680092239003689280110006001c09f80e7006d000e00380110036088400a804106560c1c182802f224a09c401b803300c6006400180470036016c006801f040e009c6b8400d8036003410380271ac2359ca7d8d5a804f006c0e48081004e07842ec83fc801b0334026821f1052460404085d91f99000e13880030d160334026821f1052082a001c271000601b407d801f00a200348d18c16801b0b64115800d20ce081c0938c6880a3468c7bd401f810a3a0200cc02f002a01041958050802b00642a0853b03ce005405681fc8033006c0038011044244941ee84c1008200bc004806b16b611a402a801928c6015c00f938d1302006c02080ef005e016403380b305d2291409480ed0db217641df405980a607a450c8a110bb233da00fc04101de00bc00f82f300ce014c4c88cd50091007e02080ef005e007c1738067132d007e00d804101de00bc55380b3003d015e00d8c08803f2d9c037816901421b6200cc055003209ac00540198032007c53b81e680ab0884003801b005e0024035846916b601040778011224a0f7401987130a1a04ac8428579085a05c402a807b0c82123404480f50f6a280c17986dd038e05d2023c14708f2122c275400787a200cc1208041000e0cd403a832d0016047c07c81cf036e219c0e2800903ba07540ed802f00d611a44068539232a027437e864b02ba191402f8046800f00cc11f804100ea203429d853700720f4402b808f0306001c922800b03e2069a02bc04107a200bc004806b08d200cc11f824100ea203429d85390a6e219c110809d1de652940618269023204bc14681b70aee07bc02b800b00be0b7c197830701f21b3c0ae841100b2045c06a806504621ef43dd882d10fa208c38485f908a22e2202cc06b08d21004023c047009201644ba80ab13cd016602c897b03ae52b40b940598432368400940479302086402489ed0172035c3be885502e62812008c3bb008e) (ReplayFast.packedGroup 3 0x1200040098041000202542008041048600540108ae706221adc98f899d00820fa4584814508fa0fdc580807f15fd0006001800d00020094035400380060b240018005091e002a002c0030c020104001800f1339000e01b8017003a11a40a2801b224a0014001825d030205bc091858b000e0064240816b01fa0a7c087803520163f9c02185d7069d001e0a2816f000e17141fa8140800700bc23481452826214c44c801f08d2071c008899d07ea000a002c48f000a267200fc01f091a01040a28b09007a518c56e401f891a005200cc019008100764d1848d160900660179462800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32546 : (runProg 6 (evenMask 217) (s32546,get4 s32546 0) p32546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h36 h74 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7680,(R u1 Z3 1)⟩,⟨Z978,(R Z5051 u12 12),Z978,Z978⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6027 u122 122),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6896 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z193 u84 84),Z3829,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1366,(R (R Z5193 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2277,Z6276,Z2277,Z2277⟩,⟨Z3074,(R Z7035 u122 122),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z423 1),(R Z4750 u12 12),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1533 90),(R (R Z5376 u36 36) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6563,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7171 u74 74) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4920 u12 12),Z697,Z697⟩,⟨Z1852,Z5739,Z1852,Z1852⟩,⟨Z2645,(R Z6743 u74 74),Z2645,Z2645⟩,⟨Z3399,(R Z7467 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,Z7697,(R u65 Z28 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5073 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2110 106),Z6079,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6936,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1412,(R Z5246 u84 84),Z1412,Z1412⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨Z3116,(R Z7079 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z543 79),(R Z4781 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1627 u24 24),(R Z5410 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z6611,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7333,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4946 u12 12) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5780 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2694,Z6788,Z2694,Z2694⟩,⟨Z3467,Z7580,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7729 u122 122),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),Z5127,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,(R Z6126 u74 74),Z2189,Z2189⟩,⟨(R u49 Z2929 49),Z6972,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4111 u12 12),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R Z5291 u84 84),Z1464,Z1464⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z7113 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z614 u74 74),Z4846,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5588 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6683,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7389,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4992 u12 12) u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z5854,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2732 113),Z6827,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,Z7624,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z153,Z3773,(R Z7765 u122 122),Z153⟩,⟨(R u90 Z1262 90),(R Z5155 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2237,(R Z6164 u74 74),Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6996,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4680,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1502,(R Z5349 u86 86),Z1502,Z1502⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6524,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3197,(R Z7134 u74 74),Z3197,Z3197⟩⟩,⟨⟨Z669,Z4899,Z669,Z669⟩,⟨(R Z1788 u36 36),(R Z5670 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z6718,Z2594,Z2594⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5019 u12 12) u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z5955,Z1989,Z1989⟩,⟨(R Z2777 u38 38),(R Z6862 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3596,Z7644,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7684 u122 122),(R u1 Z7 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5055 u12 12),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6038,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6900 u74 74) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3842,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1381,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1381,Z1381⟩,⟨(R u106 Z2281 106),Z6284,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3085,(R Z7056 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4756,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1542,(R (R Z5380 u36 36) u86 86),Z1542,Z1542⟩,⟨Z2466,Z6571,Z2466,Z2466⟩,⟨(R u63 Z3241 63),Z7297,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R (R (R Z4927 u12 12) u36 36) u84 84),Z712,Z712⟩,⟨(R u104 Z1856 104),(R Z5762 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2656,(R (R Z6747 u74 74) u122 122),Z2656,Z2656⟩,⟨Z3418,(R Z7487 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7707,(R u1 Z37 1)⟩,⟨Z1085,(R (R Z5078 u36 36) u86 86),Z1085,Z1085⟩,⟨(R u106 Z2116 106),Z6092,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u104 Z2897 104),(R Z6945 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3877,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1423 90),(R (R Z5258 u36 36) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2327,Z6412,Z2327,Z2327⟩,⟨(R Z3120 u122 122),(R Z7096 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R Z5414 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z6623,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7341,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4951 u12 12) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R Z5784 u36 36),Z1897,Z1897⟩,⟨(R Z2698 u84 84),Z6807,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7733,(R u1 Z103 1)⟩,⟨(R u88 Z1217 88),Z5136,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2203,(R Z6132 u74 74),Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z6979,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4191 u84 84) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R Z5309 u84 84),Z1478,Z1478⟩,⟨Z2364,Z6476,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R (R Z7117 u74 74) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4855,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z5613 u36 36),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R Z7396 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5002 u12 12) u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5859,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2743 113),Z6833,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,Z7628,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3795,Z7788,(R (R Z165 u12 12) u36 36)⟩,⟨(R u90 Z1268 90),Z5170,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨(R u127 Z3045 127),(R Z7000 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4734 u12 12) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1509,(R Z5355 u86 86),Z1509,Z1509⟩,⟨(R u102 Z2389 102),Z6535,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,(R (R Z7144 u74 74) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z682,Z4903,Z682,Z682⟩,⟨Z1799,Z5706,Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6726,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z5033 u12 12),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5980,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2787 102),Z6879,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3615,Z7650,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z7688,(R u1 Z15 1)⟩,⟨Z1025,(R Z5061 u84 84),Z1025,Z1025⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6921,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,(R (R Z5206 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2286,(R Z6291 u122 122),Z2286,Z2286⟩,⟨Z3091,(R Z7066 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4762,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u40 40),Z6588,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R (R Z4933 u12 12) u84 84),Z721,Z721⟩,⟨Z1860,(R Z5766 u36 36),Z1860,Z1860⟩,⟨(R Z2671 u36 36),Z6769,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3455,Z7572,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7720,(R u1 Z44 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5084 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u106 Z2167 106),(R Z6100 u122 122),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6962,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1430,(R (R Z5272 u36 36) u84 84),Z1430,Z1430⟩,⟨Z2338,Z6432,Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R Z7102 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z562,(R Z4795 u86 86),Z562,Z562⟩,⟨(R u88 Z1649 88),(R Z5444 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2521 49),Z6659,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),Z7350,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4981 u12 12) u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R Z5788 u36 36),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),(R Z6817 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3515,Z7593,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7745,(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5144,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2212,(R Z6148 u74 74),Z2212,Z2212⟩,⟨Z2976,Z6983,Z2976,Z2976⟩⟩,⟨⟨Z354,(R Z4303 u86 86),Z354,Z354⟩,⟨Z1491,(R Z5315 u86 86),Z1491,Z1491⟩,⟨(R u106 Z2375 106),(R Z6492 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,(R Z7123 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4865 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5652,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2547 49),Z6704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),Z7413,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5009 u12 12),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5868,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2755,Z6837,Z2755,Z2755⟩,⟨Z3572,(R Z7632 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z178,Z3813,(R Z7842 u122 122),Z178⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5180,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6248,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3056 127),(R Z7015 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4740 u12 12),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1516,(R (R Z5363 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u106 Z2393 106),Z6547,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3218,(R (R Z7162 u74 74) u122 122),Z3218,Z3218⟩⟩,⟨⟨Z688,(R Z4910 u12 12),Z688,Z688⟩,⟨Z1815,(R Z5712 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R Z6730 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z7441,Z3372,Z3372⟩⟩,⟨⟨Z960,(R Z5043 u12 12),Z960,Z960⟩,⟨(R u104 Z2013 104),Z5992,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2801 u86 86),(R Z6883 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3619,Z7658,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7693,(R u65 Z21 65)⟩,⟨Z1049,(R Z5069 u84 84),Z1049,Z1049⟩,⟨(R Z2104 u42 42),Z6063,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2880 u40 40),Z6929,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1394,(R Z5221 u84 84),Z1394,Z1394⟩,⟨Z2295,Z6312,Z2295,Z2295⟩,⟨Z3106,(R Z7071 u74 74),Z3106,Z3106⟩⟩,⟨⟨Z512,(R (R Z4768 u84 84) u86 86),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5405 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2491 104),(R Z6599 u122 122),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3254 127),Z7322,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4939 u12 12) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1868,(R Z5776 u36 36),Z1868,Z1868⟩,⟨Z2681,Z6781,Z2681,Z2681⟩,⟨Z3462,Z7576,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3730,Z7725,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1156 88),(R Z5092 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6120 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u49 Z2920 49),Z6968,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1439,(R (R Z5276 u36 36) u84 84),Z1439,Z1439⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R u63 Z3136 63),(R Z7107 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z609,Z4807,Z609,Z609⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5469 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6668,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z7360,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4988 u12 12),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5828,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2718 49),Z6823,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3525,(R Z7604 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7761,(R u65 Z128 65)⟩,⟨Z1235,(R Z5151 u36 36),Z1235,Z1235⟩,⟨Z2219,(R Z6160 u74 74),Z2219,Z2219⟩,⟨(R (R Z2990 u26 26) u42 42),Z6990,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4577 u36 36),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1496,(R Z5326 u86 86),Z1496,Z1496⟩,⟨(R u106 Z2380 106),Z6512,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3192,(R (R Z7127 u74 74) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z657 79),Z4879,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,Z5661,Z1782,Z1782⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6712 u122 122),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,(R Z7422 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5015 u12 12) u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1969 102),Z5872,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2768,Z6844,Z2768,Z2768⟩,⟨Z3587,Z7639,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z189,Z3823,Z7849,Z189⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6256,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3063 127),(R Z7030 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4746 u12 12),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1527 90),(R Z5370 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u122 122),(R (R Z7166 u74 74) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z693,(R Z4916 u12 12),Z693,Z693⟩,⟨Z1848,(R Z5716 u36 36),Z1848,Z1848⟩,⟨(R u113 Z2633 113),(R Z6736 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z7450,Z3380,Z3380⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5047 u12 12),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6015,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6889 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z7673,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7681 u122 122),(R u1 Z4 1)⟩,⟨Z979,(R Z5052 u12 12),Z979,Z979⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6028 u122 122),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6897 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1369,(R (R Z5195 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2278,Z6279,Z2278,Z2278⟩,⟨Z3075,(R Z7036 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),(R Z4751 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,(R (R Z5377 u36 36) u86 86),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6564,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7172 u74 74) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,(R (R (R Z4921 u12 12) u84 84) u86 86),Z705,Z705⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨Z2647,(R Z6744 u74 74),Z2647,Z2647⟩,⟨Z3412,Z7480,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3699,Z7702,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5075 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2112 106),Z6080,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6938,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3874,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5248 u36 36) u84 84),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2318,Z6405,Z2318,Z2318⟩,⟨Z3117,(R Z7080 u74 74),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z544 79),(R Z4782 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1628 u24 24),(R Z5411 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2510 49),Z6615,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7335,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4948 u12 12) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z5781 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2695 u84 84),Z6790,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,Z7583,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7730,(R u1 Z92 1)⟩,⟨Z1167,(R Z5128 u36 36),Z1167,Z1167⟩,⟨Z2191,(R Z6127 u74 74),Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6973,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u12 12),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1465,(R Z5305 u84 84),Z1465,Z1465⟩,⟨Z2351,Z6460,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R Z7114 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z615 u74 74),Z4848,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6688 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7390,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4996 u12 12),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),Z5856,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2733 113),(R Z6828 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,Z7625,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3774,Z7766,(R Z162 u12 12)⟩,⟨(R u90 Z1264 90),(R Z5156 u36 36),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2238,(R (R Z6166 u74 74) u122 122),Z2238,Z2238⟩,⟨(R u63 Z3030 63),Z6997,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z390,Z4713,Z390,Z390⟩,⟨Z1503,(R Z5350 u86 86),Z1503,Z1503⟩,⟨(R u106 Z2386 106),(R Z6529 u122 122),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3198,(R Z7135 u74 74),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4900,Z671,Z671⟩,⟨(R Z1789 u36 36),(R Z5671 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2595 49),Z6719,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,Z7429,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5020 u12 12) u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z5956,Z1990,Z1990⟩,⟨(R Z2778 u38 38),Z6875,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3604,Z7647,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7685,(R u1 Z8 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5056 u12 12),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6040,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2846 127),Z6917,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z5202 u84 84) u86 86),Z1382,Z1382⟩,⟨(R u106 Z2282 106),Z6286,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3086,(R Z7057 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4757,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1545 90),(R (R Z5381 u36 36) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2467,Z6580,Z2467,Z2467⟩,⟨(R u63 Z3247 63),Z7299,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4929 u12 12) u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u104 Z1857 104),(R Z5763 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3420,(R Z7488 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7709,(R u1 Z39 1)⟩,⟨Z1086,(R Z5080 u86 86),Z1086,Z1086⟩,⟨Z2135,Z6095,Z2135,Z2135⟩,⟨(R u88 Z2898 88),Z6959,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1424 90),(R Z5266 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2328,Z6416,Z2328,Z2328⟩,⟨(R Z3121 u122 122),(R Z7097 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4789 u36 36) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1643 88),(R Z5415 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2518 49),(R Z6627 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7342 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4955 u12 12),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),(R Z5785 u36 36),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2699 u84 84),Z6808,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3506,(R Z7587 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,Z7738,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),Z5137,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2204,(R Z6136 u74 74),Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4273 u36 36) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1481,(R Z5310 u84 84),Z1481,Z1481⟩,⟨(R (R Z2369 u38 38) u42 42),Z6479,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z7118 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4862 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5614 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2543 49),(R Z6699 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z7397 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z785 79),(R Z5006 u12 12),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5862,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2744 113),Z6834,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7629 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3797,(R Z7790 u122 122),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1287 u81 81),Z5171,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z7006,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4735 u12 12) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1510,(R Z5360 u86 86),Z1510,Z1510⟩,⟨Z2390,Z6536,Z2390,Z2390⟩,⟨Z3211,(R Z7148 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z683,(R (R Z4904 u12 12) u84 84),Z683,Z683⟩,⟨Z1812,Z5707,Z1812,Z1812⟩,⟨(R u49 Z2609 49),Z6727,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3355,(R Z7433 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z922,(R Z5034 u12 12),Z922,Z922⟩,⟨(R u104 Z2004 104),Z5984,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2790,(R Z6880 u122 122),Z2790,Z2790⟩,⟨Z3616,(R Z7651 u122 122),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7689,(R u1 Z18 1)⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨Z2095,Z6056,Z2095,Z2095⟩,⟨Z2859,Z6922,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,(R (R Z5207 u84 84) u86 86),Z1390,Z1390⟩,⟨Z2287,(R Z6292 u122 122),Z2287,Z2287⟩,⟨Z3093,(R (R Z7067 u74 74) u122 122),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4765,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,Z6591,Z2477,Z2477⟩,⟨(R u127 Z3251 127),(R Z7306 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4934 u12 12) u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u104 Z1861 104),(R Z5767 u36 36),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2672 u36 36),Z6774,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,Z7721,(R u65 Z62 65)⟩,⟨Z1129,(R Z5085 u86 86),Z1129,Z1129⟩,⟨(R u106 Z2173 106),(R Z6106 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2912,Z6965,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1432 90),(R (R Z5273 u36 36) u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2339,Z6435,Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z7104 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z599,(R Z4796 u86 86),Z599,Z599⟩,⟨(R u88 Z1650 88),Z5462,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2522 49),Z6660,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),Z7351,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4985 u12 12),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u49 Z2712 49),Z6818,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,Z7594,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,Z7746,(R u65 Z118 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5145,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2214,(R Z6152 u74 74),Z2214,Z2214⟩,⟨(R Z2987 u26 26),Z6984,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z364,(R Z4311 u86 86),Z364,Z364⟩,⟨Z1493,(R Z5316 u86 86),Z1493,Z1493⟩,⟨Z2377,Z6496,Z2377,Z2377⟩,⟨Z3182,(R Z7124 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4866 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5653 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2549 49),(R Z6707 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3316,Z7415,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z789 79),(R Z5010 u12 12),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5869,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2757,(R Z6838 u122 122),Z2757,Z2757⟩,⟨Z3575,Z7633,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z182,Z3814,Z7846,Z182⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5182,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6250,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3057 127),Z7027,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4741 u12 12) u36 36),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1520,(R Z5365 u86 86),Z1520,Z1520⟩,⟨(R u102 Z2394 102),Z6548,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3223,(R Z7163 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z689,(R (R Z4911 u12 12) u36 36),Z689,Z689⟩,⟨Z1817,(R Z5713 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6732 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7443 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z961,(R Z5044 u12 12),Z961,Z961⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z2806,(R Z6885 u74 74),Z2806,Z2806⟩,⟨Z3620,(R Z7659 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7694,(R u65 Z23 65)⟩,⟨Z1063,(R Z5070 u84 84),Z1063,Z1063⟩,⟨(R Z2105 u42 42),Z6064,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2881 u24 24),Z6930,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,(R Z5235 u84 84),Z1399,Z1399⟩,⟨Z2300,Z6340,Z2300,Z2300⟩,⟨Z3107,(R Z7072 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z525 15),(R Z4772 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5406 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2497 104),(R Z6600 u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3255 127),Z7327,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4941 u12 12) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5777 u36 36),Z1871,Z1871⟩,⟨Z2684,Z6782,Z2684,Z2684⟩,⟨Z3463,(R Z7577 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3732,(R Z7726 u122 122),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1158 88),Z5096,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6121 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u49 Z2921 49),Z6969,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4104 u12 12),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1445 u84 84),(R Z5286 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2343,(R Z6446 u122 122),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z7108 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z611,(R Z4828 u36 36),Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5470 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6672 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7361 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4989 u12 12),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5831,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2719 49),Z6824,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7608,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7762 u122 122),(R u65 Z129 65)⟩,⟨(R Z1257 u26 26),(R Z5152 u36 36),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2224,(R Z6161 u74 74),Z2224,Z2224⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6991 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4579 u36 36),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1497,(R Z5341 u86 86),Z1497,Z1497⟩,⟨(R u106 Z2381 106),Z6516,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,(R Z7128 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4882,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z5662,Z1783,Z1783⟩,⟨(R u113 Z2573 113),(R Z6713 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3322,Z7423,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5016 u12 12) u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1970 102),(R Z5882 u74 74),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2774 u38 38),Z6845,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,Z7640,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3826,(R Z7850 u122 122),(R Z190 u84 84)⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨(R u106 Z2272 106),Z6260,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3068,Z7031,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4747 u12 12),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,(R Z5371 u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R Z7168 u74 74),Z3227,Z3227⟩⟩,⟨⟨Z694,(R Z4917 u12 12),Z694,Z694⟩,⟨(R u104 Z1849 104),Z5726,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2634 113),(R Z6737 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z7452 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5048 u12 12),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6019,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6890 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z7675,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7682,(R u1 Z5 1)⟩,⟨Z980,(R Z5053 u12 12),Z980,Z980⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6031 u74 74),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6898 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R (R Z5196 u84 84) u86 86),Z1375,Z1375⟩,⟨(R u106 Z2279 106),Z6280,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3082,(R Z7053 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R Z4752 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1538 90),(R (R Z5378 u36 36) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6567 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7295,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R (R Z4924 u12 12) u84 84),Z706,Z706⟩,⟨Z1854,Z5748,Z1854,Z1854⟩,⟨Z2652,(R Z6745 u74 74),Z2652,Z2652⟩,⟨Z3415,Z7481,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7703,Z35⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5076 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2113 106),Z6087,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2886,Z6941,Z2886,Z2886⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5256 u84 84),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2319,Z6407,Z2319,Z2319⟩,⟨(R Z3118 u122 122),(R (R Z7081 u74 74) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4783 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1629,(R Z5412 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6619,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z7338,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u12 12) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z5782 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2696 u84 84),Z6791,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R Z7731 u122 122),(R u1 Z101 1)⟩,⟨Z1181,Z5134,Z1181,Z1181⟩,⟨Z2197,(R Z6128 u74 74),Z2197,Z2197⟩,⟨(R u113 Z2952 113),Z6977,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4149 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R Z5307 u84 84),Z1470,Z1470⟩,⟨Z2352,Z6472,Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R Z7115 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z616,(R Z4849 u36 36),Z616,Z616⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5609 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6691,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3294 127),(R Z7391 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4998 u12 12),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5857,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2738 113),Z6829,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7626 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3793,(R Z7767 u122 122),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 Z1265 90),Z5166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2240,(R (R Z6168 u74 74) u122 122),Z2240,Z2240⟩,⟨(R u63 Z3036 63),Z6998,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4732,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1504,(R Z5352 u86 86),Z1504,Z1504⟩,⟨(R u106 Z2387 106),(R Z6531 u122 122),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3199,(R (R Z7136 u74 74) u122 122),Z3199,Z3199⟩⟩,⟨⟨Z676,Z4901,Z676,Z676⟩,⟨Z1791,Z5686,Z1791,Z1791⟩,⟨(R u49 Z2596 49),Z6720,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,Z7430,Z3328,Z3328⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5030 u12 12),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1999 u40 40),(R Z5960 u74 74),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2779 u38 38),Z6876,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z7686 u122 122),(R u1 Z9 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5057 u84 84) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2073 104),Z6043,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2847 127),Z6919,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1387,(R (R Z5204 u84 84) u86 86),Z1387,Z1387⟩,⟨(R u106 Z2283 106),Z6288,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3087,(R Z7058 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),(R Z4758 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1550 u86 86),(R Z5391 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2470,Z6584,Z2470,Z2470⟩,⟨(R u127 Z3248 127),Z7302,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4931 u12 12) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1858,(R Z5764 u36 36),Z1858,Z1858⟩,⟨(R Z2668 u36 36),Z6767,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,Z7568,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7710,(R u1 Z40 1)⟩,⟨Z1096,(R Z5082 u86 86),Z1096,Z1096⟩,⟨(R u106 Z2163 106),Z6096,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6960,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1426,(R (R Z5269 u36 36) u84 84),Z1426,Z1426⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,⟨Z3122,(R Z7099 u74 74),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z556 79),(R Z4791 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1646 88),(R Z5416 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2519 49),(R Z6628 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3266 63),Z7343,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4956 u12 12) u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),(R Z5786 u36 36),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,Z6813,Z2700,Z2700⟩,⟨Z3508,Z7589,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7739,(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5138 u36 36),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2205,(R Z6139 u74 74),Z2205,Z2205⟩,⟨(R u113 Z2958 113),(R Z6981 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R (R Z4275 u36 36) u86 86),Z349,Z349⟩,⟨Z1482,(R Z5311 u84 84),Z1482,Z1482⟩,⟨(R (R Z2370 u38 38) u42 42),Z6484,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z7119 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4863 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5615 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2544 49),(R Z6700 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),Z7411,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5007 u12 12),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5864,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,Z7630,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3799,(R Z7795 u122 122),(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 Z1315 90),Z5178,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6244,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3050 127),(R Z7008 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4738 u12 12),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1514,(R Z5361 u86 86),Z1514,Z1514⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6539,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3212,(R Z7150 u74 74),Z3212,Z3212⟩⟩,⟨⟨Z684,(R (R Z4905 u12 12) u86 86),Z684,Z684⟩,⟨Z1813,(R Z5709 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z6728,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7436,Z3357,Z3357⟩⟩,⟨⟨Z940,(R Z5035 u12 12),Z940,Z940⟩,⟨(R u104 Z2009 104),Z5988,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2793 102),Z6881,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3617,Z7655,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7691,(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5063 u36 36) u84 84),Z1046,Z1046⟩,⟨Z2096,Z6059,Z2096,Z2096⟩,⟨Z2860,Z6923,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,(R (R Z5212 u36 36) u84 84),Z1392,Z1392⟩,⟨Z2288,Z6300,Z2288,Z2288⟩,⟨Z3096,(R Z7069 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4766,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5403 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),Z6592,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z7320,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4935 u12 12) u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u104 Z1862 104),(R Z5774 u36 36),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2673 u36 36),Z6777,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3726,Z7723,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1153 u24 24),(R Z5086 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6108 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u49 Z2914 49),Z6966,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1433 90),(R (R Z5274 u36 36) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2340,Z6436,Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R Z7105 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z600,(R Z4797 u86 86),Z600,Z600⟩,⟨(R u88 Z1652 88),(R Z5465 u36 36),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7352 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4986 u12 12),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5826,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2713 49),Z6819,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,Z7595,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7747 u122 122),(R u65 Z126 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5147,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2217,(R Z6155 u74 74),Z2217,Z2217⟩,⟨(R (R Z2988 u26 26) u42 42),Z6987,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4569 u36 36),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1494,(R (R Z5317 u36 36) u86 86),Z1494,Z1494⟩,⟨Z2378,Z6500,Z2378,Z2378⟩,⟨Z3188,(R Z7125 u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R Z4867 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5655,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2568 113),(R Z6708 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z790 79),(R Z5011 u12 12),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1967 102),Z5870,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2762,Z6840,Z2762,Z2762⟩,⟨Z3578,Z7634,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z185,Z3816,(R Z7847 u122 122),Z185⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),Z5183,(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R u106 Z2269 106),Z6252,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3061 127),Z7028,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4743 u12 12),Z406,Z406⟩,⟨(R Z1521 u26 26),(R Z5367 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2401,Z6551,Z2401,Z2401⟩,⟨(R Z3224 u122 122),(R Z7164 u74 74),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z690,(R Z4913 u12 12),Z690,Z690⟩,⟨(R u104 Z1845 104),(R Z5714 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2624 113),(R Z6733 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,Z7445,Z3376,Z3376⟩⟩,⟨⟨Z962,(R Z5045 u12 12),Z962,Z962⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6008,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z2808 63),(R Z6886 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,Z7662,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7695,(R u65 Z24 65)⟩,⟨Z1064,(R Z5071 u84 84),Z1064,Z1064⟩,⟨(R Z2107 u42 42),Z6068,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6931 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1401,(R (R Z5237 u36 36) u84 84),Z1401,Z1401⟩,⟨Z2303,Z6343,Z2303,Z2303⟩,⟨Z3114,(R Z7074 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4774 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2498 104),Z6607,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3256 127),(R Z7331 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4942 u12 12) u36 36) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R Z5778 u36 36),Z1885,Z1885⟩,⟨Z2687,Z6783,Z2687,Z2687⟩,⟨Z3464,Z7578,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7727,Z88⟩,⟨(R u88 Z1159 88),Z5101,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6124 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u49 Z2926 49),(R Z6970 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4108 u12 12),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,(R Z5288 u84 84),Z1447,Z1447⟩,⟨Z2344,(R Z6448 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z7109 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4839 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5471 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z6675,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z7365,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4990 u12 12),Z758,Z758⟩,⟨(R u102 Z1955 102),Z5837,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2727 113),Z6825,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3530,(R Z7611 u122 122),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7763,(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R Z5153 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,(R Z6162 u74 74),Z2230,Z2230⟩,⟨(R u63 Z3019 63),Z6992,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4585 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1499,(R (R Z5342 u36 36) u86 86),Z1499,Z1499⟩,⟨(R u102 Z2382 102),Z6519,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3195,(R Z7129 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4890,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),(R Z5668 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6715,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3324,Z7424,Z3324,Z3324⟩⟩,⟨⟨Z810,(R (R Z5017 u12 12) u36 36),Z810,Z810⟩,⟨(R u102 Z1975 102),Z5890,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2775,Z6846,Z2775,Z2775⟩,⟨Z3594,Z7641,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3827,(R Z7851 u122 122),(R Z191 u84 84)⟩,⟨Z1356,Z5191,Z1356,Z1356⟩,⟨Z2275,Z6264,Z2275,Z2275⟩,⟨Z3071,(R Z7033 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4748 u12 12),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1530,(R Z5372 u86 86),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6559,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u122 122),(R (R Z7169 u74 74) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z695,(R Z4918 u12 12),Z695,Z695⟩,⟨(R u104 Z1850 104),Z5731,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2635 113),(R Z6738 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7465,Z3395,Z3395⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5049 u12 12),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2062 104),Z6023,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2820 63),(R Z6891 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3639,Z7678,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7683,(R u1 Z6 1)⟩,⟨Z990,(R Z5054 u12 12),Z990,Z990⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6032 u74 74),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6899 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R (R Z5197 u84 84) u86 86),Z1376,Z1376⟩,⟨(R u106 Z2280 106),Z6282,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3083,(R Z7055 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z447 65),Z4753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1539 90),(R (R Z5379 u36 36) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2454,(R Z6568 u122 122),Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z7296,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R (R Z4926 u12 12) u84 84),Z711,Z711⟩,⟨(R u104 Z1855 104),Z5749,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2654,(R Z6746 u74 74),Z2654,Z2654⟩,⟨Z3417,Z7486,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R Z7704 u122 122),(R u1 Z36 1)⟩,⟨Z1084,(R Z5077 u86 86),Z1084,Z1084⟩,⟨(R u106 Z2115 106),Z6088,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6943,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3876,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1421 90),(R Z5257 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,Z6408,Z2326,Z2326⟩,⟨(R Z3119 u122 122),(R Z7095 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5413 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z6620,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7339,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u12 12) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R Z5783 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2697 u84 84),Z6806,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3745,(R Z7732 u122 122),(R u1 Z102 1)⟩,⟨(R u88 Z1216 88),Z5135,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2198,(R Z6131 u74 74),Z2198,Z2198⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4189 u84 84) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R Z5308 u84 84),Z1471,Z1471⟩,⟨Z2358,Z6474,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z7116 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z617 u74 74),Z4853,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5611 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6692,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7395,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4999 u12 12),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z5858,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2739 113),Z6831,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,Z7627,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,(R Z7768 u122 122),(R Z164 u36 36)⟩,⟨(R u90 Z1267 90),Z5168,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6999,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4733 u12 12),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1508,(R (R Z5353 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u102 Z2388 102),(R Z6532 u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,(R Z7143 u74 74),Z3200,Z3200⟩⟩,⟨⟨Z677,Z4902,Z677,Z677⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z6721,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z7431,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5032 u12 12),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2001 u40 40),Z5968,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2781,(R Z6877 u122 122),Z2781,Z2781⟩,⟨Z3614,Z7649,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7687 u122 122),(R u1 Z12 1)⟩,⟨Z1023,(R Z5060 u84 84),Z1023,Z1023⟩,⟨(R u104 Z2081 104),Z6051,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2850 127),Z6920,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,(R (R Z5205 u84 84) u86 86),Z1388,Z1388⟩,⟨(R u106 Z2284 106),(R Z6290 u122 122),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,(R Z7063 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4760,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5393 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u40 40),Z6587,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),Z7304,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4932 u12 12) u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1859,(R Z5765 u36 36),Z1859,Z1859⟩,⟨(R Z2670 u36 36),Z6768,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3452,Z7570,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7711 u122 122),(R u1 Z42 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5083 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2164 106),(R Z6099 u122 122),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6961,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3880,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1427,(R (R Z5271 u36 36) u84 84),Z1427,Z1427⟩,⟨Z2331,Z6428,Z2331,Z2331⟩,⟨(R Z3123 u122 122),(R Z7101 u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4793 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1647 88),(R Z5417 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2520 49),Z6656,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),Z7348,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4980 u12 12),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),(R Z5787 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6816,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,Z7592,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7744,(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5142,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2210,(R Z6140 u74 74),Z2210,Z2210⟩,⟨(R Z2961 u122 122),Z6982,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z353,(R Z4301 u86 86),Z353,Z353⟩,⟨Z1490,(R Z5312 u84 84),Z1490,Z1490⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6491 u122 122),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3175,(R Z7120 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4864 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5616 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z6703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z7412,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5008 u12 12),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5865,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2753,Z6836,Z2753,Z2753⟩,⟨Z3561,(R Z7631 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z176,Z3810,Z7840,Z176⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5179,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6246,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3051 127),Z7011,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4739 u12 12),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1515,(R Z5362 u86 86),Z1515,Z1515⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6540,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3217,(R (R Z7151 u74 74) u122 122),Z3217,Z3217⟩⟩,⟨⟨Z686,(R Z4909 u12 12),Z686,Z686⟩,⟨Z1814,(R Z5711 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2621 113),Z6729,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,Z7439,Z3359,Z3359⟩⟩,⟨⟨Z941,(R Z5042 u12 12),Z941,Z941⟩,⟨(R u104 Z2010 104),Z5991,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2796 102),(R Z6882 u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3618,Z7656,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7692,(R u65 Z20 65)⟩,⟨Z1048,(R Z5065 u84 84),Z1048,Z1048⟩,⟨Z2102,Z6060,Z2102,Z2102⟩,⟨Z2870,Z6927,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,(R Z5220 u84 84),Z1393,Z1393⟩,⟨Z2293,Z6311,Z2293,Z2293⟩,⟨Z3105,(R Z7070 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4767,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5404 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u40 40),Z6595,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z7321,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4936 u12 12) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1863 104),(R Z5775 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2678,(R Z6778 u122 122),Z2678,Z2678⟩,⟨Z3460,Z7575,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7724,(R u65 Z65 65)⟩,⟨(R Z1154 u24 24),(R Z5087 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6112 u74 74),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u49 Z2917 49),Z6967,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1436 90),(R (R Z5275 u36 36) u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2341,Z6440,Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R (R Z7106 u74 74) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z608,(R Z4798 u86 86),Z608,Z608⟩,⟨Z1655,(R Z5467 u36 36),Z1655,Z1655⟩,⟨(R u113 Z2525 113),Z6667,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z7357,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4987 u12 12),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5827,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2717 49),Z6821,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,(R Z7596 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7760,(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5149 u36 36),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2218,(R Z6156 u74 74),Z2218,Z2218⟩,⟨(R (R Z2989 u26 26) u42 42),Z6989,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4573 u36 36),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1495,(R Z5321 u86 86),Z1495,Z1495⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6504,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3191,(R Z7126 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4877,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z6711 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5013 u12 12) u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1968 102),Z5871,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2764,Z6843,Z2764,Z2764⟩,⟨Z3581,Z7638,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3817,(R Z7848 u122 122),(R Z188 u84 84)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R u106 Z2270 106),Z6254,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u127 Z3062 127),Z7029,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4745 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1526 u26 26),(R Z5369 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6552,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u122 122),(R Z7165 u74 74),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z691,(R Z4915 u12 12),Z691,Z691⟩,⟨Z1846,(R Z5715 u36 36),Z1846,Z1846⟩,⟨(R u113 Z2632 113),(R Z6735 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z7449,Z3378,Z3378⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5046 u12 12),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6012,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6888 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,Z7664,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R Z7696 u122 122),(R u65 Z25 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5072 u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),Z6071,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6934,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨Z1403,(R Z5243 u84 84),Z1403,Z1403⟩,⟨Z2304,(R Z6348 u122 122),Z2304,Z2304⟩,⟨Z3115,(R Z7078 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z539 79),(R Z4780 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1606,(R Z5409 u86 86),Z1606,Z1606⟩,⟨Z2503,Z6608,Z2503,Z2503⟩,⟨(R u127 Z3257 127),Z7332,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4944 u12 12) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1887,(R Z5779 u36 36),Z1887,Z1887⟩,⟨Z2690,Z6785,Z2690,Z2690⟩,⟨Z3465,Z7579,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7728,(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),(R Z5117 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6125 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u49 Z2927 49),Z6971,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4109 u12 12),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z5290 u84 84),Z1452,Z1452⟩,⟨Z2345,Z6455,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z7110 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4841,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5472 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6680,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7368,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4991 u12 12),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1956 102),Z5853,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),Z6826,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7622 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z7764,Z141⟩,⟨(R Z1260 u26 26),(R Z5154 u36 36),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2236,(R Z6163 u74 74),Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4587 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1500,(R Z5346 u86 86),Z1500,Z1500⟩,⟨(R u102 Z2383 102),Z6521,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3196,(R Z7133 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4898,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),(R Z5669 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6716,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3325,Z7426,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5018 u12 12) u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5942,Z1977,Z1977⟩,⟨(R Z2776 u38 38),(R Z6847 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3595,(R Z7642 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3828,(R Z7852 u122 122),(R Z192 u84 84)⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨Z2276,Z6272,Z2276,Z2276⟩,⟨Z3073,Z7034,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z420 1),(R Z4749 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1532 90),(R (R Z5374 u36 36) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6560,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u122 122),(R Z7170 u74 74),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z696,(R Z4919 u12 12),Z696,Z696⟩,⟨(R u104 Z1851 104),Z5738,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2636 113),(R Z6740 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7466,Z3397,Z3397⟩⟩,⟨⟨(R Z969 u81 81),(R Z5050 u12 12),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2063 104),Z6024,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2824 63),(R Z6893 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,Z7679,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32546 ok32546)
