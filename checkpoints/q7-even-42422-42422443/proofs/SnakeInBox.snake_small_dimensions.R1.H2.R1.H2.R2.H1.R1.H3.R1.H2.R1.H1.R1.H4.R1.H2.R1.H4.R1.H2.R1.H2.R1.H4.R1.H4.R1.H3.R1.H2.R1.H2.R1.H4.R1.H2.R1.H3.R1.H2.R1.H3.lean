import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 8855256894083166552088) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 6375997476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 7231970434992514236436) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 864770297587589136) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 8265006131814288850990) (lf 12550758539) (lf 12550758539)) (node (lf 7852466259) (lf 107758515585092) (lf 7852466259) (lf 7852466259)) (node (lf 8121147447) (lf 945863679390810148) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 5570453523) (lf 5570453523)) (node (lf 134153036562580) (lf 9298122896727891165262) (lf 134153036562580) (lf 134153036562580)) (node (lf 53332555816989) (lf 134155384815704) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 8117414170323392626744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550643867) (lf 9297843639466133225488) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 860278797688422412) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 7748515291257270468616) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1098986069003272260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 12953329809) (lf 9150512885654113337368) (lf 12953329809) (lf 12953329809)) (node (lf 15906611397) (lf 860285396503117862) (lf 15906611397) (lf 15906611397)) (node (lf 16040943823) (lf 8560181044298291658772) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940491) (lf 878297595049787416) (lf 9731940491) (lf 9731940491)) (node (lf 3154468903) (lf 8265006136212335362102) (lf 3154468903) (lf 3154468903)) (node (lf 7852498965) (lf 1004423676470984774) (lf 7852498965) (lf 7852498965)) (node (lf 66527500640313) (lf 127550328864804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312403) (lf 981891934036115520) (lf 10537312403) (lf 10537312403)) (node (lf 4362543159) (lf 9298167937122211463254) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 6936606350433440595976) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1062950674377605176) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1004423672578670604) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 6936642381429482881036) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 127550328864848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 8264979100320919928860) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 1062954526560845862) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 891803990382395428) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723147) (lf 783715955829489692) (lf 5301723147) (lf 5301723147)) (node (lf 7583686673) (lf 8855301948771138011194) (lf 7583686673) (lf 7583686673)) (node (lf 1108007568553853078) (lf 1062960569982378058) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 7453331373773036159014) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 1117005970372755534) (lf 12282159239) (lf 12282159239)) (node (lf 12953526425) (lf 1004384089891045384) (lf 12953526425) (lf 12953526425)) (node (lf 106390194929471084095471648) (lf 74772696563720) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 9002893916859104002108) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 7896134284241535614992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 76971720179724) (lf 16175145189) (lf 16175145189)) (node (lf 3506491) (lf 1062977062656868440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 466981) (lf 9150548916650155622428) (lf 466981) (lf 466981)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 945857082320945188) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 864786790463569966) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 9298086860234290741312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 115455096979538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 8707908129171172032550) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520954912905) (lf 1117015865977405536) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 1004418174752014344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 7453313342881852227592) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 8560280145480326545468) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1044957719029415956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 6936723450620822208532) (lf 15772246187) (lf 15772246187)) (lf 3227975)))) (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 9297996766251510611992) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 6376063012) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 846758099712180244) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 927831143100301328) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 8265069182209072152622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241804309) (lf 1044942872669577284) (lf 6241804309) (lf 6241804309)) (node (lf 16712130791) (lf 108857557303332) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 927848738104918074) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 9298140911126400680014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 1062972122370768988) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 7748515317645549535288) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 7600761199080276983824) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 846753702135431180) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906709733) (lf 909801897425715208) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 9003056050843736145988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 9150548914451132366872) (lf 303139) (lf 303139)) (node (lf 129757137682628) (lf 1004410480183771174) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040714415) (lf 945837291514511380) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155211) (lf 878307490654584856) (lf 1155211) (lf 1155211)) (node (lf 131403384971431) (lf 8043708257722201391158) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 1098987168514957382) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 1098999263142838308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537312389) (lf 1080969474624847936) (lf 10537312389) (lf 10537312389)) (node (lf 8120639543) (lf 9150593986731289870426) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 6936642379230459625480) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 9002956965054864048184) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 8855256889685120040976) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 1062972117002059788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 846753699786424332) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1062970465587003472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 8043645193033766928412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 1044957720505810986) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663525096) (lf 990883183660941348) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745239183) (lf 878307490923020316) (lf 11745239183) (lf 11745239183)) (node (lf 7583834129) (lf 8265105217603160948794) (lf 7583834129) (lf 7583834129)) (node (lf 5973401625) (lf 115455096930384) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 8707709970787567370278) (lf 2056315) (lf 2056315))) (node (node (lf 48929945329673) (lf 1008923977362178134) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 860278797419986952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709958095008) (lf 6936723444023752441864) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 103359999246396) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 9150512881256066826256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613957) (lf 1004411578487455764) (lf 1613957) (lf 1613957)) (node (lf 1925227) (lf 8560280119092047478796) (lf 1925227) (lf 1925227)) (lf 3408193))) (node (node (node (lf 9731907719) (lf 3359103) (lf 9731907719) (lf 9731907719)) (node (lf 7046897701) (lf 8855446047466539712540) (lf 7046897701) (lf 7046897701)) (node (lf 102158438020456222074355730) (lf 990893079265796152) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131109) (lf 1062950674377408548) (lf 8121131109) (lf 8121131109))) (node (node (lf 82209907356971112272592904) (lf 1080959579020197934) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685041813) (lf 9150548936441364922432) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139083) (lf 1044957723190165586) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 990885382684606506) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6789122479188201341064) (lf 1135043458626453624) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 1004423672310235144) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 945863679390908484) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 7084252369413516525592) (lf 1826977) (lf 1826977)) (node (lf 15637979273) (lf 1099000914557960212) (lf 15637979273) (lf 15637979273)) (node (lf 1639371844329750628) (lf 8560036929110215540756) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 6510092321) (lf 8265006119719660945432) (lf 6510092321) (lf 6510092321)) (node (lf 129207314768011) (lf 127550328922148) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 9002857866071852417044) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 1008895936393117712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 9150548926545760272430) (lf 15906349197) (lf 15906349197)) (node (lf 6241853509) (lf 1098986069003329604) (lf 6241853509) (lf 6241853509)) (node (lf 16577880247) (lf 120952453726244) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1080971125435793466) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 9150666037728258162766) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861148) (lf 1062977070374420584) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 891813887195267128) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 9297861653864642740240) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 1004413776973873164) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1098953083654373384) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1044943972181147718) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 9150593950447406153752) (lf 1368227) (lf 1368227)) (node (lf 129757137633420) (lf 122606687223846) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129722695761) (lf 1044916484390453268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187981) (lf 981891931351760920) (lf 1187981) (lf 1187981)) (node (lf 1071961176664260750) (lf 8265105215404137693238) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 945866978798223434) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 765703201487142950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 1135012670153392192) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 9298240000213807661152) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 8559955857719852957704) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8560280143281303289912) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 9297996761853464100880) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 81370236092436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 828739302619283468) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 990907372917162066) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 2617548809) (lf 7896134290838605381660) (lf 2617548809) (lf 2617548809)) (node (lf 53331750412305) (lf 1099000916571226162) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 846770192460890148) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 9298167921729048674362) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 120952655151184) (lf 8120967257) (lf 8120967257)) (node (lf 16980599027) (lf 882796792335859750) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054144109948558278664) (lf 1135024766928781398) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 882780300131205128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 8117315064743311228936) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 945859281747066940) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 8855401004873196158992) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 122605479264276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 846758097832935444) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 10268844169) (lf 3506559) (lf 10268844169) (lf 10268844169)) (node (lf 860169) (lf 9298275991627431346204) (lf 860169) (lf 860169)) (node (lf 133605361344659) (lf 891820484734795844) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980582645) (lf 909830483788398628) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 1135002774548742190) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220153) (lf 9298167925027583557696) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 7748479285549995622450) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 828750302635278472) (lf 6862873421732043227152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559227) (lf 1062924286098661384) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 846751502105542664) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 1062957271447371844) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 9150287705672744402968) (lf 1237135) (lf 1237135)) (node (lf 127556637982856) (lf 105015708942372) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 7231925398996240449556) (lf 139104396091627) (lf 139104396091627)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 7896134288639582126104) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 134153237332004) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 8117450179329202356244) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206980094371930122) (lf 1116999919636250640) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129754989936780) (lf 9298167915131978907694) (lf 129754989936780) (lf 129754989936780)) (node (lf 5973254165) (lf 1004418178912763974) (lf 5973254165) (lf 5973254165)) (node (lf 2039929) (lf 115454627168292) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 927847087293972544) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 9150566962934502342742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1099008066416705644) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 8560199078488010473528) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 7600842263873569800208) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 1004418175020449804) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1044909887320686600) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 990902974870650954) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8264925057125391384604) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 122606687289382) (lf 43435743043599) (lf 43435743043599)) (node (lf 8657969233) (lf 9003074038853966594068) (lf 8657969233) (lf 8657969233))) (node (node (lf 1286285) (lf 1080971123154092056) (lf 1286285) (lf 1286285)) (node (lf 385041) (lf 9150593966940080570422) (lf 385041) (lf 385041)) (node (lf 118211661586583) (lf 990902975072010314) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 8117396146029278461990) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282175639) (lf 1008919577168183374) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 120959097626716) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800657) (lf 828737101985251336) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958079) (lf 7748515319844572790844) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 8265006115321614434320) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1004396185324437524) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 846753701128798220) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 9003002015344788996178) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 860199) (lf 9150512887853136592924) (lf 860199) (lf 860199)) (node (lf 1513262256791076880) (lf 1004413779926663224) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880275) (lf 882806686598234148) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 8043708263219759530048) (lf 16308986035) (lf 16308986035)) (node (lf 12691900407449987498008) (lf 129749620613200) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315739) (lf 1044926379995037734) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107194376) (lf 1117012567442522202) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 1004413776705437704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 8560090965708674318344) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 9002956967253887303740) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 9298140877041540218896) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 122605479329812) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 81369766330388) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 2885787659) (lf 783715955024183312) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 8264979110216524578862) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 107758515519556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1044938474622779428) (lf 2023543) (lf 2023543))) (node (node (lf 87970662154376) (lf 927848737836482614) (lf 87970662154376) (lf 87970662154376)) (node (lf 134153036562610) (lf 8043744299713359953998) (lf 134153036562610) (lf 134153036562610)) (node (lf 9224371956382669815962) (lf 127558314950744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 9002956961756329164850) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 8043465042451602014224) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 666609717040283660) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 8560136001704948105224) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 9002956971651933814852) (lf 3293453) (lf 3293453))) (node (node (lf 1826959) (lf 8264925054926368129048) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 122608700391460) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 7748461254658811691028) (lf 16980484331) (lf 16980484331)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 9150404799263056248856) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 14965932068) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 7305757411287486660628) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 15772115115) (lf 8855301942174068244526) (lf 15772115115) (lf 15772115115)) (node (lf 5973368853) (lf 122608700555332) (lf 5973368853) (lf 5973368853)) (node (lf 7986798647) (lf 107758045659172) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8265123242996786741326) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1044956066809110620) (lf 8389369947) (lf 8389369947)) (node (lf 139104664395965) (lf 8560136028093227171896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 6420169578360718196752) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 1004393985764278284) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 882780299661443080) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 8560280149878373056580) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 8043744270026546003992) (lf 15100813457) (lf 15100813457)) (node (lf 14832672909) (lf 860288695038050342) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 81369766690836) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940491) (lf 878301993096364056) (lf 9731940491) (lf 9731940491)) (node (lf 7449468971) (lf 8855301946572114755638) (lf 7449468971) (lf 7449468971)) (node (lf 7852302357) (lf 1044957722384859206) (lf 7852302357) (lf 7852302357)) (node (lf 113643749955258445950943320) (lf 129749620555812) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86321931657349) (lf 1008911880586788928) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 9150666042126304673878) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520860) (lf 630578720528236552) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 945857082723811384) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 9150368766067990708240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1044912086343999500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 666609716033650700) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 129749620555856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 8855274910680699322396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 1098983323579875366) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 909818389160312868) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 5301985295) (lf 5301985295)) (node (lf 532497) (lf 9150449853951027707962) (lf 532497) (lf 532497)) (node (lf 9076798001593970114710) (lf 1062972121162809418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 846767994779959334) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 105012487553032) (lf 16711688377) (lf 16711688377)) (node (lf 106390194929471083827036192) (lf 990866690986508296) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 7748524327043827548220) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 8043708236831480463376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 882786897200971796) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 8560235083095773691916) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 1099005860212703320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 303113) (lf 8265123215508996046876) (lf 303113) (lf 303113)) (node (lf 6107619411) (lf 105015709204536) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 101160975794212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957261) (lf 878307492130979886) (lf 5435957261) (lf 5435957261)) (node (lf 12685090995) (lf 8043744292016778559552) (lf 12685090995) (lf 12685090995)) (node (lf 104576584825608357357895706) (lf 122609640079442) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 9003056034351061729318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349909) (lf 1135030264486920288) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 74773166751752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 828737103596027912) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 9003002003250161090620) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 1062930883168428052) (lf 15637995717) (lf 15637995717)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 7600923333064909127704) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 14965997604) (lf 14698504331) (lf 14698504331)) (node (lf 1941733) (lf 8117414150532183326740) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 927848735286345744) (lf 11476885643) (lf 11476885643)) (node (lf 12684976269) (lf 8855364992568851546158) (lf 12684976269) (lf 12684976269)) (node (lf 7852417093) (lf 1044957722250641476) (lf 7852417093) (lf 7852417093)) (node (lf 16712130775) (lf 111056043720740) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8855446074954330406990) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1098999263142862940) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 882806687940509752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 8043483056850111528976) (lf 14698111115) (lf 14698111115)) (node (lf 1548445) (lf 882782499154460684) (lf 1548445) (lf 1548445)) (node (lf 16443580645) (lf 74772696924168) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 9298122867041077215256) (lf 319523) (lf 319523)) (node (lf 120959836651660) (lf 891817740720455718) (lf 120959836651660) (lf 120959836651660)) (node (lf 8855513644349823500462) (lf 8117513229723985657876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 927848735823216664) (lf 9731940485) (lf 9731940485)) (node (lf 131403384938639) (lf 8265069186607118663734) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1099000917913403462) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445145505848) (lf 1062977062656868388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 702645114753925252) (lf 1080969471201927232) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 9298167939321234718810) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 7231790284410349322248) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1044936275599753272) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 9150404794865009737744) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 1098955282677751820) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 76971719819276) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1098999263142838352) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 882803389875388466) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1044926379994693668) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 927848736091652124) (lf 13892722831) (lf 13892722831)) (node (lf 1369155863667130384) (lf 8855401027962940342330) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 66526963769431) (lf 122609640030288) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 9002857875967457067046) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846101) (lf 1080981571400237142) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 1004393985495842824) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 7231871349203642138632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 990895278289190972) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615890572) (lf 9298086833846011674640) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 909808494965243924) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9003056020057410568204) (lf 7315742795) (lf 7315742795)) (lf 3440961))) (node (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (node (lf 7046733833) (lf 9150593952646429409308) (lf 7046733833) (lf 7046733833)) (node (lf 133605361377491) (lf 1062972119954849848) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566565) (lf 1098979471933243428) (lf 8389566565) (lf 8389566565))) (node (node (lf 79724190736521) (lf 1080971124630487086) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220147) (lf 8855419045659984740416) (lf 16443220147) (lf 16443220147)) (node (lf 121510733373595) (lf 1062964968028889170) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 8560280135584721895466) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720660063086346376) (lf 5756068777307456864272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570860061) (lf 1044940126038065160) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 107758045757508) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 7600761203478323494936) (lf 1269911) (lf 1269911)) (node (lf 15570878660) (lf 105014500835364) (lf 15570878660) (lf 15570878660)) (node (lf 1639378441600868458) (lf 6936741465019331723284) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 8855301930079440338968) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 127558314950692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 882786896194338836) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1155085) (lf 1155085)) (node (lf 12617859212) (lf 8265123225404600696878) (lf 12617859212) (lf 12617859212)) (node (lf 7852499033) (lf 1099000917779185732) (lf 7852499033) (lf 7852499033)) (node (lf 16577781975) (lf 127550328799268) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 9298239990318203011150) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 1099005860212703327) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 8117459206319666413624) (lf 1056863) (lf 1056863))) (node (node (lf 33537319477269) (lf 6715398548333900709904) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 76972189941772) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 945830694444744712) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 9003056051943247773766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 9150666008041444212760) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 945860936248999974) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 1062930883168370708) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664227982) (lf 8855401025763917086774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 1004418179181199434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 7231952430489609371686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 9298276029010826690656) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 9002677715489687502856) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 9003002001051137835064) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 7600923328666862616592) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 122605478903828) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 828739303156154380) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309875) (lf 1044950569250914386) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 7046750245) (lf 8043708243428550230044) (lf 7046750245) (lf 7046750245)) (node (lf 62127843434513) (lf 882806688410271800) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 93463857414180) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 9298239979323086733370) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 122610311200848) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 8560172046994641551398) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 1008926174237950042) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 1004410478170505224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 8117513251714218213436) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 9150548910053085855760) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 945837291984273428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 882786895388770324) (lf 16846266603) (lf 16846266603)) (lf 3178821))) (node (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897673) (lf 7084369475098456277038) (lf 7046897673) (lf 7046897673)) (node (lf 1089990970954113218) (lf 1004411581708681284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 103359462211620) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724123619464) (lf 878304194132918326) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443187349) (lf 9150666030031676768320) (lf 16443187349) (lf 16443187349)) (node (lf 8191345281055680184474) (lf 120952655151192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 7748515314347014651954) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302635262088) (lf 7084234350616960499728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 139101174472891) (lf 1062972116733624328) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 7748479262460251439112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 1098986069003206724) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 9297861658262689251352) (lf 1564823) (lf 1564823)) (node (lf 15570878600) (lf 122607894986788) (lf 15570878600) (lf 15570878600)) (node (lf 16175177963) (lf 7748434233061047418900) (lf 16175177963) (lf 16175177963)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 8043708241229526974488) (lf 10805780625) (lf 10805780625)) (node (lf 15906611403) (lf 134148203995172) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 1135014318145765392) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 129754989936780) (lf 9150666020136072118318) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852466197) (lf 108858027212870) (lf 7852466197) (lf 7852466197)) (node (lf 66528306077785) (lf 1044950569250865188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 927848738507571264) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 9298140915524447191126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 630578717038575624) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 9002920936257845018680) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 7895990169053459496976) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 76972190007308) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1062924286098604040) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 1044946171204403274) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 8855220867485170778140) (lf 3691372583) (lf 3691372583)) (node (lf 100949364644900102929465414) (lf 990896932522786854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184976) (lf 828753594659684388) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 1171471) (lf 1171471)) (node (lf 925743) (lf 9150666024534118629430) (lf 925743) (lf 925743)) (node (lf 1108007568553951430) (lf 1004423676739420234) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 8560118003799113007142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 1008919579315667022) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 129755190755423) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095537232) (lf 846751500763168776) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445859000902036996286) (lf 882808886963765308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 8855301925681393827856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 828743701672427540) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 7748479264659274694668) (lf 16175145191) (lf 16175145191)) (node (lf 3522871) (lf 8707908153360427843666) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 3825524745) (lf 9298086840443081441308) (lf 3825524745) (lf 3825524745)) (node (lf 1513271052884099088) (lf 101161445752888) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 891813885987192868) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 837765199141748782) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 8265069192104676802624) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 129757338239056) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1044926379995103270) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 1080987066810892384) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 74773166686216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 990895278289256508) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 8855446040869469945872) (lf 778263) (lf 778263)) (node (lf 13893165191) (lf 990873288258060308) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 990873288056274964) (lf 16040943787) (lf 16040943787)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 878297594512916496) (lf 5033271307) (lf 5033271307)) (node (lf 12550791339) (lf 8855274920576303972398) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 122608700489796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 1062952873400696868) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 963877534855512118) (lf 1204243) (lf 1204243)) (node (lf 1098981675520901268) (lf 8265105228598277226574) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810525) (lf 129749620613208) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 7305757431078695960632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1004384090159480844) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 8707709954294892953608) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 990899676335767620) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 8855220865286147522584) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 122608834625572) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941739) (lf 828743701202665492) (lf 1941739) (lf 1941739)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 7084387477402337886232) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 122609640030244) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 846758099175309332) (lf 1974509) (lf 1974509))) (node (node (lf 13624254603) (lf 864770297789153296) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 9150449847353957941294) (lf 15771984011) (lf 15771984011)) (node (lf 6241804357) (lf 990899676537126980) (lf 6241804357) (lf 6241804357)) (node (lf 7986667575) (lf 1044942872669356068) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 8855419053356566134862) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 1044957723861254236) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 8707709980683172020280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 6862891436130552741904) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 828739303625916428) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 9003002007648207601732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 8265105198911463276568) (lf 15101075617) (lf 15101075617)) (node (lf 15906414733) (lf 860290894061338662) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 1044916484390387732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 878304192119652376) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 9150449851752004452406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262711205956) (lf 1062958370959122502) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 113643749955258445950943288) (lf 134148203937828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537345173) (lf 1008913531800387648) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023607) (lf 9298276023513268551766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 666607514057605128) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 8117513249515194957880) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 9297942718657935556624) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 1044957718492545036) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 134148203937872) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1035927981531652258) (lf 9150422815860589019164) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998051014) (lf 1099000915765919782) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 91264834125860) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 837759151358033948) (lf 9731956875) (lf 9731956875)) (node (lf 925761) (lf 8265069188806141919290) (lf 925761) (lf 925761)) (node (lf 6510288983) (lf 1098989367538212938) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186360) (lf 8117414160427787976742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 74773166325768) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474209) (lf 1044909887320260616) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067521) (lf 7748542341442337062972) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 8265069165716397735952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 1004410478975811604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 1044912086343942156) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 1099008059235991640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3506557) (lf 1677860873) (lf 1677860873)) (node (lf 860197) (lf 8855419025868775440412) (lf 860197) (lf 860197)) (node (lf 7718264915) (lf 101161445818424) (lf 7718264915) (lf 7718264915)) (node (lf 2007157) (lf 990893079265738788) (lf 2007157) (lf 2007157))) (node (node (lf 5435957257) (lf 1008901984982138926) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 8265105220901695832128) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439179) (lf 1004423677276291154) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 882798991359115306) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 1117024662070427760) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 122604674023432) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 828737104132898824) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 891820484265033796) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 6715317487938654404632) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 1062972117538930708) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 7748380189865518874644) (lf 1941613) (lf 1941613)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 4362346513) (lf 7896071238244798824472) (lf 4362346513) (lf 4362346513)) (node (lf 15772246155) (lf 122610311200804) (lf 15772246155) (lf 15772246155)) (node (lf 2072813) (lf 8560136008302017871892) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 963877532305375248) (lf 13624369291) (lf 13624369291)) (node (lf 15906349227) (lf 8265105211006091182126) (lf 15906349227) (lf 15906349227)) (node (lf 5570600981) (lf 1062957271447494724) (lf 5570600981) (lf 5570600981)) (node (lf 16712130743) (lf 111056580591652) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 981891933633462330) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 9150593980134220103758) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 1099000919389798492) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 8560172056890246201400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 8264843985735028801552) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 1004410478438940684) (lf 2072765) (lf 2072765)) (node (lf 15638241477) (lf 990866690986868744) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 8117513257211776352326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 8265123213309972791320) (lf 352291) (lf 352291)) (node (lf 129755929673868) (lf 909832139229970470) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974385) (lf 9002956945263654748180) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 963859940656201752) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 9150512902146787754038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 47834326425623) (lf 111057050402890) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 1099005860212703268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 9298239996915272777818) (lf 4362543129) (lf 4362543129)) (node (lf 778319) (lf 666607517010395144) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1062950674377670712) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730843) (lf 7084387473004291375120) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 1099000914021089292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 1099005860212703312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 319525) (lf 8855301932278463594524) (lf 319525) (lf 319525)) (node (lf 8781650092016033906830) (lf 1004410480989077554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1062940778772611108) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 9150548933142830039098) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 6376063056) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 882796791798988838) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 1117010366271782998) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487979) (lf 860288693024784392) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 747672310303211528) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1044938474622943292) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 8043744265628499492880) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 1004413777510744084) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 747678904554389524) (lf 7315742763) (lf 7315742763)) (lf 3506497))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (node (lf 466953) (lf 9298167905236374257692) (lf 466953) (lf 466953)) (node (lf 120410953375891) (lf 1004410481660166204) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 882808885621522468) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 1116988376039227438) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138197) (lf 8855446067257749012544) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 1062972121699680338) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 9003056036550084984874) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635278484) (lf 6420151563962208682000) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311901) (lf 1044909887320743944) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 9002839845076273135624) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 990899676335702084) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 8264843990133075312664) (lf 1269903) (lf 1269903)) (node (lf 13289160840) (lf 122606686879780) (lf 13289160840) (lf 13289160840)) (node (lf 1639378441399517284) (lf 765693305882492948) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 9150449835259330035736) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 129749620613156) (lf 14832722117) (lf 14832722117)) (node (lf 7449927727) (lf 7748515297854340235284) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 1080953530431176720) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15839232170) (lf 8855446057362144362542) (lf 15839232170) (lf 15839232170)) (node (lf 6241853461) (lf 108858027147334) (lf 6241853461) (lf 6241853461)) (node (lf 16577781943) (lf 129749620490276) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1135009371618508858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8265123247394833252438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 1099005867393450088) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 909828285704781880) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 6862972500923845558288) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 122604942393356) (lf 516151) (lf 516151)) (node (lf 1099008067021611204) (lf 9002956938666584981512) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 111056580640842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 9298239960631389061144) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 1004418176765280294) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 1098959680724205588) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537246853) (lf 1008913529116033048) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 8265123229802647207990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 111057050468426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 828753596270444582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 963883583041880142) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 9298276037806919712880) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 747672307484622856) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 8707908139066776682552) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 7896071233846752313360) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 860278798225293332) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 8560117989505461846028) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 1098993765584666706) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 466983) (lf 8265069172313467502620) (lf 466983) (lf 466983)) (node (lf 62128917192721) (lf 1004410481391730744) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 93464394285092) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 9298276008120105762874) (lf 16308953267) (lf 16308953267)) (node (lf 8120901657) (lf 127550328922192) (lf 8120901657) (lf 8120901657)) (node (lf 16980599003) (lf 9002893904764476096550) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252196339615170568) (lf 1008926176385433690) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124557991190806554) (lf 1004411577682149384) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 8560235109484052758588) (lf 17249050865) (lf 17249050865))) (node (node (lf 516123) (lf 8265123208911926280208) (lf 516123) (lf 516123)) (node (lf 12027736550504384708614) (lf 1004418175557320724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 81369229459476) (lf 15906726091) (lf 15906726091)) (lf 3195205))) (node (node (node (lf 1138699) (lf 878285499884830736) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 909834883244310596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 103359999082532) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 864791194952532022) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443220117) (lf 9298239982621621616704) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 122610311200856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 882803389405626418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 7600743184681767469072) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 1098953083654496264) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 846751502642413576) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 945863679793578052) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 7084333434206809341976) (lf 1826967) (lf 1826967)) (node (lf 15570862216) (lf 107764957872164) (lf 15570862216) (lf 15570862216)) (node (lf 16175177963) (lf 6936804515414115024916) (lf 16175177963) (lf 16175177963)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 12953329817) (lf 8265069170114444247064) (lf 12953329817) (lf 12953329817)) (node (lf 14832722061) (lf 134155384815652) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930116) (lf 878287699444989976) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 15839232140) (lf 9298239972726016966702) (lf 15839232140) (lf 15839232140)) (node (lf 7852499013) (lf 122608834773062) (lf 7852499013) (lf 7852499013)) (node (lf 66528306077753) (lf 1098993765584617508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657363) (lf 963877535526600768) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8855446079352376918102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 6124949611188743929864) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 101160975990840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 8043564121643404345360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 122604942458892) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1098953083654438920) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 115454627168336) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 7084369465202851627036) (lf 100617059360903) (lf 100617059360903)) (node (lf 100948774286038799349235726) (lf 1004423674323501094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 846767993437601828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 3154255887) (lf 3154255887)) (node (lf 4362461201) (lf 7600923351756606799930) (lf 4362461201) (lf 4362461201)) (node (lf 999917328870719638) (lf 1044946171204460618) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284712) (lf 7231970444888118886438) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1004379691844468744) (lf 136902151184567) (lf 136902151184567)) (node (lf 106389051217826615441096736) (lf 882780298319003656) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105473) (lf 8117450201319434911804) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 9150449830861283524624) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 1004403881905946644) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 846753701665669132) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 1044956066809086040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 7046897703) (lf 8043744272225569259548) (lf 7046897703) (lf 7046897703)) (node (lf 12396716473473078771728) (lf 122607895183416) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 909828284765110308) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973577) (lf 864786790262095907) (lf 1140973577) (lf 1140973577)) (node (lf 133602945163411) (lf 8855365002464456196160) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 134148203995216) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1098969576328855590) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462613) (lf 1080987068958376032) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029098) (lf 122604673957896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 7231952413996934955016) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 1044938474623008828) (lf 17249018081) (lf 17249018081))) (node (node (lf 516111) (lf 9150593946049359642640) (lf 516111) (lf 516111)) (node (lf 15503909063) (lf 1004423673115541524) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 1044916484390027284) (lf 16846250187) (lf 16846250187)) (lf 3162439))) (node (node (node (lf 5033517067) (lf 878301992559493136) (lf 5033517067) (lf 5033517067)) (node (lf 11745452171) (lf 7600923345159537033262) (lf 11745452171) (lf 11745452171)) (node (lf 6241853523) (lf 945863680263340100) (lf 6241853523) (lf 6241853523)) (node (lf 8121147495) (lf 1098981670956531748) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 134152768077972) (lf 8855401038958056620110) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510321755) (lf 129757338239064) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719069) (lf 7453331383668640809016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 8855121781696298680336) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 76972189581324) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 9002857859474782650376) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 1044942872669519940) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 9150368770466037219352) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 111057050353700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 8560117993903508357140) (lf 139104396091621) (lf 139104396091621)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 7896044216647034552344) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 12818513956) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 7748479269057321205780) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 9298023799943902789678) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499027) (lf 1004423676336767044) (lf 7852499027) (lf 7852499027)) (node (lf 16712130803) (lf 1098986069003108388) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9150566958536455831630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1062970465587028060) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 882806687403638840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 1004403881369075724) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 8707908145663846449220) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 8855401009271242670104) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906611341) (lf 882810541465698342) (lf 15906611341) (lf 15906611341)) (node (lf 16040911023) (lf 1098959680724140052) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 864780748853870616) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 7896134305132256542774) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711205908) (lf 1062972120894373958) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 113643749955258445950812216) (lf 1044956066809085988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876933) (lf 1080969471201902627) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 8855446081551400173658) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 8560235107285029503032) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 7084369458605781860368) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197728417) (lf 1062926485121916940) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911015) (lf 747674506507878412) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 1044956066809086032) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 7600923335263932383260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 999912930287337614) (lf 882798991828877354) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 91265370996772) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 9731956871) (lf 9731956871)) (node (lf 925713) (lf 8043744288718243676218) (lf 925713) (lf 925713)) (node (lf 8120901719) (lf 1099000918181838922) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410180968632) (lf 8560136018197622521894) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1253401) (lf 1008923975214694486) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 122604673597448) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668572) (lf 6789149491433807593480) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034801) (lf 945859281344397372) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 8855364976076177129488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1876165) (lf 891794096455729172) (lf 1876165) (lf 1876165)) (node (lf 1117024664621465828) (lf 1098955282677694476) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375425) (lf 9003056064037875679324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3539325) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825508361) (lf 9298140883638609985564) (lf 3825508361) (lf 3825508361)) (node (lf 7718199315) (lf 122607895248952) (lf 7718199315) (lf 7718199315)) (node (lf 8389599349) (lf 1044936275599491108) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436088337) (lf 1008913530592428078) (lf 5436088337) (lf 5436088337)) (node (lf 16443187379) (lf 8855401031261475225664) (lf 16443187379) (lf 16443187379)) (node (lf 121510733439131) (lf 1044950569250971730) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 93464394596394) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715631349897) (lf 1135039060579942512) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 990866691188293640) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 8117396129536604045320) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 909834882774548548) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 6862891440528599253016) (lf 1564833) (lf 1564833)) (node (lf 15637995657) (lf 1098959680724262932) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930661) (lf 747678907909849108) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 8043645190834743672856) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 127556167467044) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8707709960891962720276) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 981891930814890000) (lf 13624500363) (lf 13624500363)) (node (lf 15906201741) (lf 8855401021365870575662) (lf 15906201741) (lf 15906201741)) (node (lf 7852417045) (lf 1062972120760156228) (lf 7852417045) (lf 7852417045)) (node (lf 16577880279) (lf 5906235428) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9298167932724164952142) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 1062977062656868447) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 8855139796094808195088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 1004411577950584844) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 1044909887320621064) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 8560235114981610897478) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 8855446045267516456984) (lf 417827) (lf 417827)) (node (lf 129757137682572) (lf 105014501179430) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129856946281) (lf 990873288056700948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279629) (lf 963877532842246168) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260774) (lf 8043744286519220420662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 122609103142986) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 6936741474914936373286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 3691192343) (lf 3691192343)) (node (lf 8120705081) (lf 9150666047623862812768) (lf 8120705081) (lf 8120705081)) (node (lf 1843423) (lf 666607517547266056) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 1098979471933505592) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 8855274904083629555728) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 105013292859412) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 7305739392490930634764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 1099008059235991632) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 3825524773) (lf 9150449837458353291292) (lf 3825524773) (lf 3825524773)) (node (lf 62128917192783) (lf 1044957721042681906) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1098969576328445988) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 1008895937198424092) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 9150593969139103825978) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 14965997648) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 7748515307749944885286) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 1117010368419266646) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 846751503112175624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752589668512) (lf 747672310840082440) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 1098981670956695612) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 8265105194513416765456) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 81370236452884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 828743699055018004) (lf 7181262891) (lf 7181262891)) (lf 3522881))) (node (node (node (lf 10268778629) (lf 3441023) (lf 10268778629) (lf 10268778629)) (node (lf 860217) (lf 9298239962830412316700) (lf 860217) (lf 860217)) (node (lf 133605092909203) (lf 103360469008444) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 891816085010481188) (lf 16980549875) (lf 16980549875))) (node (node (lf 720655664502898824) (lf 1116999921649516590) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090965) (lf 9150593972437638709312) (lf 12685090965) (lf 12685090965)) (node (lf 120410684874907) (lf 1098993765584724050) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 7231970451485188653106) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828746454143238280) (lf 6715299469142098378768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 1044957718224109576) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 7231970428395444469768) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1044942872669454404) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 8855139800492854706200) (lf 1826971) (lf 1826971)) (node (lf 127556637982856) (lf 122606955348004) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639378441600868452) (lf 8560054943508725055508) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 9298023787849274884120) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 129757338239012) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 882786896731209748) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206973497100812292) (lf 1080971122617221136) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15839084684) (lf 9150593962542034059310) (lf 15839084684) (lf 15839084684)) (node (lf 7852466245) (lf 122608834707526) (lf 7852466245) (lf 7852466245)) (node (lf 16577650871) (lf 134148203872292) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1135014320964337722) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855419057754612645974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 1099008059235991647) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 8117477220718175928376) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 7084333429808762830864) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 945832893937762316) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 990866690986934280) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 8560235117180634153034) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 1315106069256880132) (lf 7084333436405832597532) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523106831) (lf 105014501244966) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 9003056024455457079316) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155205) (lf 1080953530968047640) (lf 1155205) (lf 1155205)) (node (lf 532527) (lf 8855446061760190873654) (lf 532527) (lf 532527)) (node (lf 135804116164807) (lf 122609103208522) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 828753596807315494) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893319) (lf 981897981551394894) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 105013293342740) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 765686706262540296) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 7305793462074738245692) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 8043645186436697161744) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 1004393986301149204) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 9002839847275296391180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 8560280157574954451026) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 319497) (lf 8855364982673246896156) (lf 319497) (lf 319497)) (node (lf 1513271053890756686) (lf 909828286174543928) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662515) (lf 846777889042399268) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 7896134310629814681664) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 127558314950736) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 91265371340838) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210760) (lf 1080983770423492698) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 909801897895477256) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 801715505831755784) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 8707809062073997606972) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 8855419019271705673744) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 81370236518420) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 945837291111481364) (lf 15906726059) (lf 15906726059)) (lf 3227973))) (node (node (node (lf 1812045835) (lf 878287698908119056) (lf 1812045835) (lf 1812045835)) (node (lf 10994736874783047434250) (lf 7084387489496965791790) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 1004413780731969604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 990895278289027108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170760) (lf 878307492667850806) (lf 87970662170760) (lf 87970662170760)) (node (lf 103366442500244) (lf 9298276011418640646208) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029609626) (lf 127550328922200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 9002893911361545863218) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 7895891089861657165840) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 1099000913752653832) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 8117414143935113560072) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 8117513256112264724548) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 7895990173451506008088) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 107758515421220) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 7231952420594004721684) (lf 16980484331) (lf 16980484331)) (lf 3178833)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 8855364980474223640600) (lf 15100813465) (lf 15100813465)) (node (lf 15906463885) (lf 860280998456541222) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 7600923349557583544374) (lf 1433647) (lf 1433647)) (node (lf 6241689621) (lf 990900776048754758) (lf 6241689621) (lf 6241689621)) (node (lf 66528305946681) (lf 120952453791780) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876947) (lf 981890282822516800) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 9150593984532266614870) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 6789032397843495747592) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 1044936275599687736) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 8264925050528321617936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 990868890211549196) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8560280116893024223240) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 120952453791824) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9150404801462079504412) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1044957720237375526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 882796790993436708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 5301739535) (lf 5301739535)) (node (lf 7583834159) (lf 8265006138411358617658) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568553951382) (lf 1044957722653294666) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 7305757421183091310630) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 666607518017028104) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471084095537184) (lf 74772159692808) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 8560172059089269456956) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 9298023783451228373008) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 846758098034458644) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 8560136003903971360780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 1098999263142838360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 7046750217) (lf 8265105201110486532124) (lf 7046750217) (lf 7046750217)) (node (lf 1513271053890756624) (lf 945857083193573432) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315699) (lf 101160438923300) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 864786796906020910) (lf 1140957193) (lf 1140957193)) (node (lf 133603213598867) (lf 9150512907644345892928) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 134155384815696) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 8560280133385698639910) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094462601) (lf 1117015863829921888) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 945830694914506760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 7305739390291907379208) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 1098981670956761148) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 9298167898639304491024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 1044916484390510612) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 1098959680723779604) (lf 16846250155) (lf 16846250155)) (lf 3211591))) (node (node (node (lf 9597722763) (lf 878304191582781456) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 5973368901) (lf 1004418178778546244) (lf 5973368901) (lf 5973368901)) (node (lf 8121147479) (lf 107757508788260) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 5570207763) (lf 5570207763)) (node (lf 134153036513428) (lf 9150548944137946316878) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057755) (lf 134148203995224) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 846777890384609336) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 9150269686876188377104) (lf 10537361547) (lf 10537361547)) (node (lf 1581245) (lf 122604942032908) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 882780299124572168) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 1062957271447437380) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 7084369463003828371480) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 122609103093796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 9002839851673342902292) (lf 16175177957) (lf 16175177957)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p31236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc25d44bd8a6612f21d5c39907550eb61cc83ac87530e641d450f78c3a3f6a27cc53109f113d629884f489e714c427944f78a6213da2a4c52f0a91151e29785468a9b14bc2a650e1877a438286dc33f21b542661e09098a0bb085c82e50118a66404280dc39d203517be11885eea1eb187c32350f382a643c6412878590a61e12158c2430492169c15850ef855a034406480728f2f1e5c0ef50ed82123fd483890368f6f214c3db421b8c3e190207bc21b01ed43ae10b83aea1d308741d750e78b56168c35f50e5843e05c2871c5f10bfa15ca1f8c05307e10aae39d82ab03f5438602f85ad07c1437e06880cd004d43762b2801d048d436e1ce868d02720c6286cc5270ea214fa869c75109a6142c08c90bd2086434a86bd0c50c7d3b3e76784810936125c70a4ecf9d9e123c2458e169d9f38a42518f7488ef0f0423b4de39bc63b442518de69bc7126c24b8de29bcb435c6f284a31d9d435e247848b1bc5435609d90b2a1a7080c1b3817703414346102882d03421e4e3e88792a19f05ec367846309c1433636b835ca19713442638ae48a87149c2a150c989aa13442638a24a18f3df4718849f1f79431630d86190ae5430e1ce813906294306293874920d21a8c85fc82510a3214c42850bd8a4e0814285853e93ff0ccc194832f13fd42ee573846315d542e62d185c6a16f014c01d8072954b387c7c084831ef111de330847694072a9450149139226235285ac7550c061c1a859c5330d260f7426050b18a663f7484d8693098142be10f816c88ef044c23b44df82f2118c26f4913925e0d9c48950ad877e17842b9454b8a5e087c3ab854a86bf0e6c1af50ab83c207ac0b450a9843e152a3d5c7c50f552a9619683271549280e501832114292ca65148b2908c62c7a853c10908f1429600a801d00e5428e84b909aa14300ec095909f803201ca84ec48318150a1e1708027050e06241b0509b80a6092284cc5310a6611ca84bc5ab0b4e1cea84ac27b06b90b3e11782cea127084c0b4509185822a12846c3c1021211da7a8cf512119423e36b835ea11b3d4c2418f5a9ea3125424481991ea140b63aa902ca1171d641d65089878211da843c21b02e1421611885a30489420e1cc821d07060eb21b0c39b06c142060c081c6a0ff085405680f485670e7c159507d8732085c1d4507b855e41e631386230ae5153e3b0854e87631d941d8507781c6039468f50758e521c7c36250738e821bca838c13b097d41be0f081eb02d509e6116807d04f11f6640f87d8a0db07840f581708f03207c3c0506b8ac2158c3714fdd8b5a3f72834c4d10a7d419e1cc8765044a0eb2832c7650a99418e3ac8708a0c31d9411283aea0bf032407a505d8712416e3ac83aea0b31d141d150578a4e1d3422a8540a0ab08841d75053876616041e250519fe61e7a827d03d0ea61cea826c3bd0a6a14cc1f0447b8eca11ea825c6b30d761cea3d8c07d04ed03e642c87b081e703e40f280f28edf0aec162899688f714bc112854e82e7098c12b8e3e82df05bc0f18172860f044c23d4067872a0c1a016c02d078a019c3b787d4a09300b41e25037877a016406a83e098630ef429a90371861411e1858fdca08b009c7f182dd06311eb643587aca087208c3c6c8610f19410610e903f827605c27fec4d71ff940f636986d10ae5091e11882469fbb08c47ee503b87321d7c19e83b0a0730e641d844498a6a0354224503780be0f8281ac7cd105320ac414503387361b7c816c6190e75072e298839b0dc21cea0e4c1c903c2072a3b9c59b009a0f523b7c85b0ee51b1e30f8644846f15d480e8f2b0b1a398c7858229006e08dc80e8f2b0f461dbc3ec858d1e160ecc731803720590fc602f83f08d871b1c39086c2a06320fc3d0502f901621ac3c1502d8aea0f12815c6e90bd940a601480e1012d40661149018a04f18c42e585e8a04b08a411b50238b9a17a2810c3c50bda407e3eb883f909620fa80ec2651cc5406e34b814506311f9e3f388590fa540660188236a02f18cc2f4501582c2056c0fd50138b0a08da808c697028a12fa807c20503be14fc3ca886b104140363f388590ee9402e35786b50e7540260cb809ca00f04c433f900582ae1aac801c78710562152800c61d0c893ffe30f82b29ffb0e54097868106123fee35587b510d62132324c52f0a9d17be2d1830f00b609222f5c5ef0aa217aa321c6430e4619227fcc5cb0bd93fde36f835c9feb041408181fa889318a4224470d873e0ac2385c70b0e3e1c327f5c00700063faa7f3c53508911f9640f87e48f4f3f9c3d347dd90b21f9a3b4c7690fb93fce42c87a69fe31f7c3f44fef827607ea7f6c007000220de2cb83d28ed71dac41b47df8ed61f7a7f5c5cb07f920063f5884b10011ea63f787a89fd317b43f38fe790b220ea156c39f05591fbe3b787ee9cdb374c72c82ef1cd91df641388490ef93f9609f8143004d3f8e0a0813d004d3f8609b8135004d0ebe1cc83ae9fbf19142c486469fbb017c1244fdb8a62100c2244fd98f7a21ac42e4a2989a613442628a289faf18dc31a8f349fab078c0f581c69fa707940f681c69fa31c9c38f818106bd21ee43d892d110e3f3e16088e290f721ec47582bd112d21ee15f82c910f53f3615f82c913452ca659484d1098e2c52594cb29098a2c627e5c47f092238aa7e4c2110745) (ReplayFast.packedGroup 6 0x13da8e0c4032381470e0c381faa3831c7c39184f7237f07b47f351bd8f26068a8ddc7910f8144fe0bb86cd227e068a8dcc57b078946de032917aa36b1e4c3795143a286068a8d9c27d0e1946c609d9048a35f0e4c3de877106a204b41668318a35b05e4270516383da13da1b8c37122c5441e06a9106a35700cc1e280970ef61f6a8d4c7db0789469e302882aa34b0f5c22550b1807642c401351a387ae11128d0cf5f1c12128c79d519f82ca00ec8ced0b100e5466e87e853ea33335dc76282511ced44ae36a912aa32f180c322519587b6111a8bdc20509a604648bd90bca3273f741f95191827205b28c7c18d06bd46361ed844aa31704640cf5189902a208a8c3c761205545963aa86030d8d458e8b2827b075e07840f29162a30b1cac8a251838ec641521a9c17706a546060be817f004d0d4e1b58352a2ff088482d517d8a8645ee8788158a2f31c843948708a2ef1dec42151758d1e1cea32dc65b0e7545ce10b91718ec60eba8b7c723056545b64148542a2d705dc1b381a2a2d308048b3861586d618528b3c50d0e8615028b2c27b0e3e1c8c1b081ed2289458e8a2872b06c145860bb83538d9a0d4a7f7c5331fdd457e3b090eca2bb1d8c323515b908a1f228acc123023a009a8abc183225545562a190f102ad43fe3a690ff20ad454e3ab851d222945463d287daa2270e8c8898156a29f3f8c18d514d8dc213e28a5c11902a540262ff8572815702ac05080268d07181432146158d9a05dc1c9850d0e860814293882110461ef43c6884506a60d440d081a30dea1bcc80480790b9a193407e85e910763fcc07c879d04ee0b3c3418615105d452609c8318a28f03248a2c27b0e19450e409878a8f2f1e343cb5141882610b289fc6f50f271e4c433513d85120a5a89dc0c920fd44e60f281f102d544de09c831a81ef01c407b513580a6091a899d0ff0a8144c62d18246a25f14742a6512d830613da271c6cb09c544ae20184f6a253100c22450ed843243b2893c403224b063437084f6a24704640d051218e62130288fc1510f12206a3bfc77f0f994476064870ca237410c0d151198192442288bd0350a814456111854ca2271e1c3e6511182f21b2c887c46309c144362898472a217032413d91098c3e1c32883c6290e1944162d1909aa2071b2c270510183e205c287fc6f521fb211441143b187320ec287dc21f0c9143b628f854ca19f1dc441050c1842e40e2858c04f00a207ea851c5890b8d425610e9038a0f718742255069802e01ca832c5892171416630e863ea0930f5c26050458e8640b6286853ea057181436350218c3e0aba809c7c31059403e30f828b055d4026379857f0de9401e1cf90ec850f08d414342ab873e0aaa7fec39d20893f26293900e87670ecc81042b184620ac2618c4d121812ca68648b28954b0e7c83d4a038462428a016c3b3005927fe267900690e708c485848719d9e2a9226fc52909bd21be3a4906890db00bc804486b8afe40aa430c32b1ff9217e29490ce8da71b4c816485b873e425242cc9ff14051dbe163876e90a714bc832484b87224162424c533186120de1d990488f63173c3d8482b8ec6191240fc3b5106d206601a901284ef08b413b4401876e10022a0c5270a810f3e1da83ce87ab0ed41ea4309872a0c221fec3b707f90d3e1c9834e854b0e5c15247d187223f221d1c39107450f161d983c487a30ed41e843d3876a0f4a234c3b908d1138e29484e28f331f443cc47cf8fa21f3a3e1c7d10f851eee3e887ba8f131f443c441df9056077a3c8c82b0f211fd641587f48f8b20ac40c477f90561dfa3c3c82b0f0d002e3e2800a8f5f1f143d747a58f8a1e923bdc7c50ef51ff640f87fc8ef3207c3bc48479092211a403c853100d203e429880e908b218442f481590c22052402c86110091efe43087be905f21ac417477190d61dc2409c86b1025202e435880a8fe721ac3f947bd90d61ef23dac86b0f692076422881c9023211440847fb90961fea3f5c84b0fd51dde42587768ff3216c3fc479d90b21e7238ec8730e3921a6436871c906721c438e483190de1c72417c8690e39155641885548f3b20bc2aa479b906615520efc79b03bd1e663ce81de8f2b1e640ef47718f2a077a005c77100151db63b6800a86ab0e4c1aa435187260d421a9c39306a5138629484e0895f14ac25744b38a5612ca258c52b096112d629584b4887b14b421e443b8a5a10ea21fc52d087d0fee1db83fa87ff0edc1ff43f9876e0fe229fc5270a7d14ee293853a8a7b149c29e4fcb89323f2a86cc21121b143361cd90cc8a9f14bc2a7508b8732422a1d8c225076142a629790a8a13708c484d50718a6641c2856c2332159423e1cd908ea14f0f0485350838682420a823c5ad208d415e107905684f3173c13c505f8442417a183c661060d43e62c190188ee70ed43b94fff873e3ffa7fbc39b1fed0abe1cf82ae856b0e7c15a444d8a6a1132278c53109e1104e1df8412888f14d422344458a6a1112225c53508950c5e1ce831686370e7418d431d873a0c72239c3c108e50d8e1cd836286bb0e6c1ae435b87360d6a124c231049109161188244849708c41254475878211d2121c2310485130e29984c2898314cc26044bf8a6612fa18ac39d06290c661ce831885c308d4170428984660a221f0c3bd07c111e61e084788977)) (q (ReplayFast.packedGroup 6 0x270457e804908a22742938c52f0a6614d450c8a25089e289a933d26724db49ac5f05267a4ba49b467c5263a4c6499a937c7370e4a1902936c47f19d149ae251848d1a2a49a692d8ce8a4cf4984297853324d2499c58e404983f207a4024526986820b1429982c703f207a44da80b10091499e66b85350a662bf40fc81e908a200b407a89d0938307e429981e90a6a113c22a8049138149960fc852f0a6607a429a8afb163a114c4e7804980e203c2016ccd70a6614d49328d05084e108c20e8d11191632fc2c08049089e11544e08071005a0fba024c5330a6a2bf4228843513a2328c038802da1c22dbc61f80490059499629c8cf8a4c71cdc3928646a4c31cdc39286470a6a14cc50c852f144a289c2278cd6a4bf11fc5cc925d8a6614c492c525b8caa426292cc10908e9495e1e0830697072e3c8708b82a4ab1b840c68360940b0db41b58a04a4a708741a39038a4a3149c284866710de42fc353524f86f2423a435c75b0d8920fe435883ea49b168c921523180f6172c91847ab8b9e01e41ff87f10f561dec13b82b9012d492e36a84f0871f0e3c14e524980f6025a923c18309f1491603d85cb07f9490e1858248a4831b5c383523f8e8a433c1d1523d8e521c8491dc6750e0d479e34b91e6a45f0f8402a83f4a04b139485340f9859e03e43cf45878b0e00dc8124c418b0e48ba5d7cc0f175d30662c3803707892fd63e78856975f2fd491b8bf118822ebc1798c189687095c5a152398bca0a5291bc2550055306660c8497180d40c62ac85690ced303e126802a96d701ec26e83fe805700ac1328c0e805700ac9159031181e098c5b54fed886a3fac7f88fec938f191c07a863701c6271a607c02b206248ac5a18271181d48d67f883fca2db0b0416489f4a06300ac1ce839f21093fa632a9088988715a41444c418932301a61dc29d0526175c1444c37820e0b82617c13123c230b6801815298571954613c58f0dfe19da612c6552119307e041828897d701e404b4bb58bc2023c1444b818b9e0ff25a4d16d0f7121ae26784d7139d20fe4e9897f099a27723d0c52d0186077a01ac39d073e16b402f824a805730dc6138beb006a00c45c084251882160c60f883f1fd230dc6138beb006a00c45c084251882307c20c8c2d00562d240018c2f07fa10d41f28c2a806b30bc61b8c270f4231042128417170230b403d80350f461de42c2c0e3012d00d601a858517691e8661b8c2717d61e845c08419185a20fc2c1902520623fe241fd235187600d45da86e918491e8660f8beb0b0648d461d8035176a43e43d0883f0bda21ac612c6ed184a0bd46215235985e2fac61b8c27084210542118c41185a2e042c18c1f006243e403d92318f3e1e8c3d087dd0ef220fc1fe809708a617a261bcbeb1867161c01b922e8f03165c1e7439b8c6217a201ac035246a310a01ac035246d046e03e85cf07fd00d61cd923917d600d491887a30f02046c3bc87270e6a30dc24c8483184e30cc21185930caa2e040ca8c2505e21c0c33b86c507d22d2420a8c2d185e01ec814523997d600d408c8c37092a126461d8c272462108c3d18b81082a1de4616807b013548c65f580352462409291bcc3b092a30da917d22f204948c62c38c270b06108462041c58382108c0e24c218caa19da1cdc0ff01fa30cc610839b073a308e089866105c1307e2e69231183d16165f590250b0a098462182f318451dde3bb8096a46b126c61b52338aee405a918c39b073e17242e58289011e30b23bbc7770f4148be3d187d9078948b639387350d8948ae1ce839f2453014c12151fd899e47f2913c3930d9a20ba912c23304620aba32fc46f0985196e32f865aa4471b3437a522185b6045490fc65505f946ce01390df236544563b09114a43b1c8c324521b8446153a90cc5e50859485e09d816aa42b022403f842ca42702bc10a81c6a42308741d450fd8e8643f2907c75d0d81031e06280c7004d48263ae9208a25f087c3ab912ea41b05dc366835090a714749064225844a214a906c7570c1a0dec384520b8d2a0c72904c2190a99481e1118648a40b0e141d752038d0a48060998308a3ff14340d151fd826219fc25951fb859a199417f51f986861d7c81c513f86d644fa8fbc26f04c23aaa8fad1f504e2098c73351f59ad2099469c47bba3d61eec41651f386fe0ea28f8cfe3004e0b4c18c51ef86fe0eba16bc2d706bd47b6058905ea23708140bc8501223614fa8efc32b23bd45863de9160a3d70cac0978681061147a6130826f1d41479e0a284c2a2ab082c8aa51e58d9644ca8f1c20b02ad478633f86a6a3bf04bc40451dd822204340fd51dba29204e4174816c90131d2410584d722a9200e0c0837703811e26365850320e5054625388031012204c3c484e103a605428c6c0d30c3a46328ecc18323af102427b4fdf8e3e1b6c36f8fdf0ae52c462288ade9393272459789e108a22c424e4c9c908aa114c58649c993ba113c4e451d58c52035422551d3816a04a40e450cf8f7e1f223cac0d1047a0aca0cec527099a04c4867854281bb05dc1c9820101ba067406d80df0f2a1e140a740dd8f1e1e2c3c2877101ba053a8e3c629238d474636586f4a37746ec0d051cf828a13028e6c13b098143f629f90fd0de544ce3a19132a397437c15951c987820efc27951c781aa0aca8e2c40b0316) (ReplayFast.packedGroup 6 0x1904014803324ba024c37f8005196631fc5b083e519323fb46654005812607e40f4800513ae03d44c58cce800b15dc01980070006001463b8be10b96405c41d87dd0f3a11941ff49d7987e07a40fc809301ea15dc01480010a5e14cc2e5898b16ba18cc1f29017192e165c2548bdd1639262e31880e30a6614c44eb46ffa4ba330c6768c8f16e633f41f28cdb194e1bfc25480488137271c92e8bed0136262c676848119f9262e04a89c70842026c5fc925d091630121e9c43507a5026e04a8bed182e00b4627898b0136331a4c5c98b189f10845fc498b80f600b42bd809b19be4a141e2409b8af6262c04d4bed8e6e1c942f28641005a271c92e8bed196630fe319809303f214cc0f48531195e03d407189d697db179492e8bec987b15dc66f8bb91827409c5ffc43510761f749224bed805a15dc39b8725180618fc8138bff17da20ec42087dd0fb249141e2843517f20f945fd49d793ae118c4e84bff80f615dc813917720512fb62bb852f0a662d645b08b5d00f6172c3189027107621043ee8779248a0ffc924845108c62c7237fd25d19da14cc29a83e5194e33f42cd8435095228620dec1bd0a5e14c4381409b8a5e14c437f85230322026c03d8bfe97cb0c146144bb797da43845fd49c7979a2edc5e8843517a2024c016873703f21c940f48535138d2f7641d883d0ed21dac1ea84cb0b6d2f262108be4976f2f2401685350a66438412c8bb696d70bc43624095812a2dac5ee8be909262f625b5c09516d64974609847d092633c261ccb6107ca3262609cd01090e338a5f0c5330a6a16642cb8c2921c231ca5e0c5330a6a30e48708c9c977314cc29a8c4521c232aa5b5c0951a1a4974672848119e91eae29985350b32165c61e90e11941025601687ab012a31224c5c77b2351025692d80930a5e14cc29a842f16d6025467a8ce519a6262c5dc83e5194212a421a8afa9773334c04981f90a5e14cc0f4853101e22da407089d508c6273a4c5ccd319ea00b4299853509a61314268898b194243841f28c3d04be2da24c5c7250a661ccc29a83cb086a0fcc50c8aff02ca1b1204ad25b005a02546718ccb0a72332c04985330a6a262c21a8c9921c20f9461a825f16c1262e29781e903de14c429a8b030a0a140c52a8b0f0e02071a04ac52f0a6214d426e847d199e02540708b6507ca327421a8b030a121154584860116090256667807b012607e429781e90a6214d44c580f107ca3274605843500622c0c1fd850b0fe21dec04a498b8a5e14c44c5850b13a92dae6598cb708fa32ea4c5c52f03d207bc298898b13aa071c284870113b11eae92d809303d207bc5ee8bcd03862f5426e87ab17ca15dc2e58b6b0fba20ec80b47ab9772066c5e087ab17652ee6297853114c614243068a668f5700c414687ab17712dbe2be901893832144418402d99ae33e44e0925b19d200b423e8d04805b00b467c89c124ce322c92d8ce90a6614d420a8cbf0b36328c87083e5187e304c5b7459b895210d429785330a6a134c57d43d3809a166c1e94ba589ae2bfa516c5330a6211d484c80190ac641324e0cd1524fe49e45f048438fd649123b6c20b079b1d2429f83b7a17e1aaa183c33313fd00b60169267191500b60168ce9145a49f2016d25d17c2210c65f85330a6211d484c80190ac64134651802d24f628b468a89c1108632fc9228ba5084649ca016c5310a6611d400c90990ac641346518a2d1a2a49745f083bb060e313c07e864d045e27042bf8843197e172c1db802d0fde1fac3cd84a1079a34142118ba500f600bc3b64a2da4d233e4516802d03ea07a42548ca31a230f940b582f302e1304e1288c12938334444e0922f1a0a496c930522fa45e49b437f8a2d0a5e14c493249c19a2234544e08d0524c6497467484210916322a931cd1517c2128c917c4211915270668a89c124c53126049842a938349d468a48438a6614c44218ce90a6a2704209801f08e927064218ce90ad24262421c02d0a6a14c44218ba50832021420985610a6614d467c922f13810ece2c083b290874a34943809318260a6c516928317c204949438d110b064a3462480790b9a4a243ba877b1fe6210c13b82bb0bd14a3629885352517023c2f08412a51300c45f5928919164a2c5b780e119ad4a2e0168cf909520f9465152898a5e14c4242848b1a0a3454381c7030a454a1e20b841b1916121468252858fb61dec2c25283890633e2940c2f102d928b65168cf8a4f710d466b4b2981c210d44ba4a2d965249a401684630a5e14c42628a2c96531c94399927b0d7a2f84594925d19d12ca629785330a622ca467c527fa4ba33a493ecd15090233e293dcd1524f3126c67c5277a2b61bc293ad25d090e33a2939c4a11a0949ae299853124ad498e2508be0a4c333a423e8cf8938312a4651402da4c61cdc392852f0a6614c44e08d0524c249ac58a927324ba33a426e8485197e322c20b863f005949ce0fa81e902d949ae68285330a6214d427e850b15f2297493580af139a114466b526b8a66341427e85310a1629740f481ef024a070a930c52f0a6614c451184fd1449270693089c1191649ac5f087370e4a14bc298802d0c7e1804932c1250a4500b666b852f0a6614d4024802d15f62c7422980b1139d012629985350091270639b87250a6614d4211842119ae18fc9388049a4ca))) (q (q (ReplayFast.packedGroup 6 0x4a6e09f84789b0b3a141318d84a5330b4494b924e9b1f363c13882651a7d4a5e0f5831c991f04bc647511789ee13c40c390889b1f3a4c1318d8e8fa31d4488b87d096931d245a444b58cfe12d25a4c20b169149fe93f8782969347ac26b8b48a52b1a0419586aaa5273f8c18c810f03f54a468018156a51f113c8ef528d831a061423c528982ae400c3535287828a0c6a3bec77d01d13fee7fd9202a50b078c260528383c6192293fc7b50611073e101836d1095056610a80f482ab05640e78154a4fb074c0d05019889e406293dd0e1206e0ab2000c001078949e65978a3324eb1334591527386522a8a936c08f082549a61378fd784aa392a319cfd71e4218cc78f52678666284a931c05b0491498613682551a69444e1049112a4a7146438251dba3b628cc2698b2ea4a328542698aeea47706341b1522f80be091a906cd3504b235128abc05b22ad48166a082571c8d47fe26b897ca3eb2b742288aec97eb0e8c5fa86aaa3cb04c40978ab2a3b713542688a2ea3b31a0464b51cf95d6140c57a4f718c663dc24e3c4d7138d3e8e7d086331f45470e0718daaa3733a8412c8e46a36717bc0fd51a980a6014418e517d8e92082c26b8542a2ef3f741f65157861e092286cce690c66399a84ed09d22ae3aaa84ec633213903be0f880eea06b436481a87d0a2d7088481c5167876e150a04ec6810d55026604e80030131455e31a8e92a2570394739511b83020d7a888c9c10d55432606482aca13b18dc74a5099855218aa841c215038141463958723247540a62ad85570616490c00c82e082fb05f408a4c2f899e30ba813d22523654066105917c9fbf1cac7ef419d841606727fec56f1ff932ee3478cba8dff13f437f501780660f1264bc73f192d0e6e2bb839a9ff313fc8f24fed840a47fa6e0c33723b5280e9158a0297df16745f748af840a22ba514d0c9145134562c08ff89a1315dc81347a1872e1e82682c5052221137e28284de90df149c43748618e92218267cc7632071197e347865e99d30dac90648538dae214a66dc51b23b1335e102916699a714648954819843e40fa3d8c51b22ad08b611687b0845308a440c47d18ea21f4248ac7592105235e0f081ed01e9231666988c5122a0d9c46b48c586d20db44624cd3920a24c41b588c69987004c00a90c4997f47d4130826f1a8932ee2b8856f1fca009c1ef84c0995f101c0678446994f1a5c8e74ca38b3a167c39d4ca18a1a43fa64cc2172409325e2689250991f1a040334c8b84f64952627c08300fe1c3261fc42501e530f60c184f4986b08642a44c178e621cac33190c4982707ac0f181c28bb317642094bef8ba216242b9405980b207ea5f6c26d23e92fae5f580e501c6348a5f5cd8b01be37025f0c535019607ea5eec231077a16b481e48af8a0214fa456c8ad115e15ca4afc203041a08244b5494d929a13344af4bb98a4e14ac58f4bb789a6142c7174a29945228c451484c9163d188631085729743144c20191c10a9a07840f284f70e563f9a5c1c0bf08a6184421f4b7f8cae19da5b7c7530d792d5629891c296971d7c9294b2d844603d24ebc48309361264649925b18fd1e765bd848309362e6492d8bac8dff131442f91890a79166e10281a089bb080c8b5409b8b62026c2cd84dd1739166e04d925b0b622cb45a5879d0136275c2d884a916aa045c00286ff174249bc20a8b91172a166c024927096ab16c42be8464969711f404d925b0b622cb65cc84dd8afa001204dc9d724b61e7421184dd08321cdc39285330a6a16c4212863f0136334c6728cbb1a12262e318843509522bf204dc7370e4a16c431f852f0a6a2cb404d847d1966262c6654b2d88fa1cdc39285b10c7e14bc2988ced199618c429c8b2689bb275c211841924b61e7429885350b6232dc67a8ce309ba10949378cfd199e18c421a8b048b0b17242e58585196d275e3ce83cb0b620faa4e3c7492235262e29c8631086a2c2a3d1c229103241443d8457d84ca15f43d1898b1926126c641498b8946126468047a38f4615f492d8c7f0932338a3d1c57d091a2fe22bec79d0f4610842118415131615f424d848313ae496c4e3457d8afa32dc5ce8ccf182633f24ebc57d173232cc6658c1319d9271e6638bad187a34624c5d09d1816301424d925b18391e8e3d1925b1316343424d8cf49317128424a8d008f471e8c3d5c4950912338a3d1cce5090633d23cec79d0a6614d45db479d8f3a09ac3d1479d8f3a09945fd479d8a6a14cc87083e518522f042d8879d093211923cec5350a6643841f28c291782497423f898a8b33165c2cc8bc10b2e16643d58bb924b61e744c5847f17c11eae2cb85990b62120424d898b24ba11923cec5970b3216c492d898b090611f400287ab08461e724c5c5330a6a30d48708c988f4714cc29a8b5521c22d2a3cec5330a6a2e0a3bcc25304d62d2a37fc465000a49740038c0516fe10942138bf9090a30322c2c5310a6a02142094465800e2eca04dccc309ba33b204ac46514dd0016002928d0136025420b86ff0b0a2fba37fc03317f116166018417005a2fe48dc87db0ef6038c5f54465965a1404598409b806200b42be80050a6214d45b787a30ef21f6404a85d5082e104c1e280750b0a31ea04ac005251a024c14b4005800a001e132802c800b02544e3809b0066313c01687370e4a) (ReplayFast.packedGroup 6 0x4ebc71d825f1ccd4ebe13582511d754eb62d38246a757094c6a350918c1242429d4c4b909f14e9e2468e9ca74b3a046e9848f1d0d4e8e179816aa7432bb415d8a8091d723ac49682bb11c523ae16282b711d54e7e18e8348a6d719d49b550518e561c8c383905126d719bc862535b86920b8c95d4b6f8ce22dba9a6cfe102e1365623f84971b294d06330936a985f1cc497484bb08d641e24f6c9ed268127c608c8c2e93cb27944f85251a4a213549ad5341a69a4d029ced1dd08e94c7633f8bf493cb0cc44f24ad5a63a2b529cdca13023229329adc4d114214c769ad833126394e66083812a976f04645db539783fe462a9cac67f095d4e4e1de83bb07d92b4613e80a1052d27b69a68209040627b2520cad106d20db45204ad195a20d9c5365391816210b23c9c6cd02ee1e4a9c7c27b06f60a529c6c09305254e2e36581790a0e13823c9c7930de927c651f832313e14e260588b2ca70f09ec1ba8294a6b30424331501399ae404c1a94ad5a6b222f2522cad506d20db45224ad594e20d9c56a52ada55a0c029c2c985137d4e0e0f581f101223f829a2c7390e6e176c1449345010e07ea9c0c66709a2142487e537f871a0a726d8cdb101be358a9bec605267d4dee1198292a35f46bc410529182624a448f051238a1e448a816c73f09ae40b24c2c985130e0dac4d64fd99fb20d4a9bcd0b30ae54dde33782fe930b0da41b68984a6eb08240ff8986a6e70dd41b0537182560bda831c38720c54c8e3048572a0c7183483152bf841614f499192be8efb1df42a0536f8e564d0c30190912189459e3a4867f0996459a9b6c1b3044d0afe15f8982a6d7044c23c5369824a424a956c37525594d9e1c5812506011b9e41786e70d454d961608a36a6570b44995835ea50b4a143245091871a4142547ca8f2122266a547ca8f05820af45734a8f94fe0b245475091936a0afc4e84fcda6ca3f3457982bd15353f367e69090a6cb4d944f0516da6ce45b44b982bf12d94d9e509897d057a27ea9b2cfcd13794d8e14a83af010607849a8536189ae133c546483f828e20fa9afc63710c14d761c5812103810a9606182a493cb27a419289e4a6b74c7419288a2a6b324bc1918900a33714348cd534787160a729a2c08b26954ce63a583a2957f292c55f836b15e14cde084812aa4f34a7451a5275a4f249d499c8a2ea4eb135c2678b1c95232a4493a9337268a4ce62658a26a4eb2a4499c9275268d2a465489337268a132c50682bf13ed4cde26b84cf266d2a4699c9347099a2a429abc5a507c14d560658446a6a71d243a58aec97eb1d2c5fa53518e560a2c1af934aa6430b6c9904fa39f4618dc31a8fc0a69f19fc3408ab2a69b0844102820b13d14d2e2ed828881df078c0775347a68e28ca9a4caf5149a0dac5605347942a0afc4fe5345945e284415f89f8a6870e3433790b4a5b74ba496d5341942207fc525533f84660a5a548ca91057e2ba299bd33715194cf605880f2a677183438353318e721cac39b872326614ce65978aef057e2a5a99bcb1d057e2b9299ac7390e6e4cce040807f03f54cc684b824aa65f142c81a53199fc24c6401352ff9266246c48e88c9120e1cfc333852d0cfe4bfa996c2d1249e4cae0f58318828b0514973831ca653007c095531186564c42985c1e32615488e19893289fb33f64911532989aa49f2993c4d30a164afa821c50d20863fb2992c44f14f94c8e41181d30f1a067a616cc2d0d554c4639f81ff09aa04643339310a643078c0f0872b0e62198c98fc2f30229446e1bb82d922354c76454832b11ed4c6e16a930c9daf3a3c1268ed69a9b35341318e44a633047c0b452e3866e4b8a98bc46b0cc54c561318d4e8c57158c2b4862aa627144c27a527d823208241b6850f10961f2c3e687850f2249f2988c12f0d024b0a987c1e3097d463e16c918ea61b0c6418b8141048d4c2e0f880f4a61307841d752c98a1e4b22983c6010c8543c6878853ea60b0b441af5303846208d418b5301a17e1aa293ed27d02a54bfe91386cd06d64bf642e86f2a5f714ac68286cb25f3205443452f78b3a171a97ac50f25e733a41b58177237518863128620a5e30b641af52ef8e7e199c35352ed8e721cdc7fa812aa5d700fc09552e987820ef425d52e7846a0f043308572a5cb0b5418c52e385aa4522960c20b09ae4b049578824a1e7134c105811921e642f2970c7230e624b8280ed01d1e554b8633683390d814b7e367817b09c14b766f4824d1bb946e61198231219132fe65f91b8a5b73f942604cbf84ca32fa96cc2cd0cc532fe1268eda8d5b3f0c1328ea48d531ab438886a897db2fb465f52d7843e153a96ac6670de54b4e06b81faa5a308144c352cf80e203ca94dc4c1253612ea966c20b025e4afa965c6cb02f24b2637987938f2606828cdd19b24454b1e132824d1aa53b669638e93049a3b62963c26504b23912962c27104ae098c72552c3985a1a9a960c4d70a871d242a152bfa1e614f295ec2d120354aee0a2831ca573098c6ee52b7870245ca7d6cfad04ca3a5a95ac13309654ace0b283f4a5631c8c39886bca55f04bc3c2885102ae09c404e51df80ca477a868d0d10a81410e821853ea55b0b8417e52ab80aa111a954c7430a1214fa953cca706914a962898546a547078427a52a188c612ca94fd02f02ad4a76286836d2069)) (q (ReplayFast.packedGroup 6 0xf1c02387f717ee16241328c888fef2df4023852d0a4e32343ff8bfd0fee306a5fec7dd2836107463a47ff808e32345c58bf701c614b429384590ffe2ec63d290f896fb011c4368c8509263202023c86d008e2cea5abc7e10ed21fac3e983fb00060f12023c047168b18dca0045758a5a14a4951404790da156c0238bb10b1215d43e987db19221f743d28b7d16e22d14a0d848b16ae2d7c27290a704522cfa5bec7d50ff21f4c3ee852d0a4e3024a0d845901c245445be841d17f915d62ba883716e22d1401b90529923125c608c49d19e5302660880e5282d2ec65b68bb1093a340a5d8c5750916339c2ad8bb1214e128c5ef4bb18a5a14a42728cbd106e1f4c3ee941b07f6343c03d84271745011e43680470fa6306459dc4971811011e24580470fba506c2ad8b3b092e12746798ce1204a32d259dcb3b09462ec260dc63508ad2cee02386352801011e6488c11091630643e987db0fba1e943b48c1b0b1233ac0238b3b04522f8a59dcb3b0abe157429685290a4a00ec084802700ea0fec660808d0112405403940478a5a14ac023805507a2329260dc49719ed304660d8c109923036424b94171811306e2c48c1497c303b45f04be7810a009a5d5c083004d2dd603f80851fcd21b660d8c9119de2f9c296852919522dd468987f70ffe1f743bd8d171756038443692a3198921b620a886d1a15345e2128d1728361064662541b8a5a14a42e583f89a27506ca118d12a83732a45ba852d0a4e506c3f087fb01ca1162a0dcca916ea306c648852d0a56506a654cc1b19225094a1387f70ed2306c648878107ca32a23c0c52d0a561e02a13cc1b1922508ca12c3e91a2550861e287d5283b1fe4a1052a380f60fea677d41d1a2e306c6488cef198a4a8c3fb852d0a4e116421280e31755507660d8c91284a344c6778cc50a5a14a429585cb07f21fa43ef83e92839506e1f1941aa84b306c6488cef198a4a8c3fb94238a5a149ca10c63708ad4a8e29685290fba0fe41fd85cb00f6345c2128baa99df306c648841519dd33fe084802699df342c60d8c9100860eec296852b0a4e5084205840908064a8c49c8afb1fca33fc23e8cef08d64de61dd83c726f14a8e60d8c910086151ca068c350a921c7c99b92a2a843342c60d8c910086508467f940d186a4cdc23e8ceea843342c60d8c910a5a14a42958527162a2c0c203804319fe11f467781091976429aa0fc7610a8d50761f18b75283732a4a0cc04b07a1505e296852718321f5c22c4c1b983614b42938c1928021f543fc82c708b15006296852728010b3e32782cea82b1d641d5541389ce11e423a868f23990ffe2e583fea78b0f8c9e254118eba42a23e8c2110fa1503e1ce868d0e7540262fa9008860f081c0328306a81b087c2a4540b8d2613028ddc17723760d4aa04c20700ca27fa8d9d1b31ffd501e32e86590e755016347873b0cba130aa01c49d0946376aa00cc190fae115a9ffc5a304914ff622f87d78ff61f5a9fdc6530ca21cea991c6cb0a061bba633c5c50c7d318e090812921bd1e3e3ad86c68613319c63181fa834304bc0d0878f0f1a1e143db87c9029e0e8c12b871106111a1e34486870ae517e62fc9322a7f31d7c1a190c09e5f3c8c797848b1e154fde34b91cd245e0cdc94353f58d161af29f9c3d720924fc60f8844aa4931714435500da492403492244b58262133c25a53ef8b7a170c81e53ed87ae47529f5c68b09814fa623884f8a7cf1d742a353e589824b6c0538fd4a7c7175420945a98b521cea9f0c75d0a9905fe091811d073e437c0fd817f22b14f7e912802721be014c1594ebb849a098475d53dd84620ad29edc38b024a07229ecc56f0ae24884013477f8caa11ca074c20d01d21dfc1d153d78a3e30d29aec60d0e15420e0f281ed015a420c9ae8129018d4f561a183aaa7a716ec2e0903ca7a30e3438553cf8e561c7c322409b813600b2919c21f0fdf1d74324479b8b1215842e9904b0b8d119e2e5923287730ee41fe87f10fde002c233879a9db70ef476d53cd948e2af41b58ae0957f0da45374a4194822afa9e5c2a927754c963a6874315e9292615d93248503142c27e8a4883130a040c450998bb642629bac20726e94d4e3a39352a6871b449a152e58d224b92647c32b191d463e370918ea7931d7490352e38d224b8a88dc6db22354a1e34b9286a45f16b4917465f827e197a66dc6dd19b54f1e1df93909db716942b94eb98e9214fa4a6c25504de3b6a45dc25d04d23922129ceb91e62094c73248b39166253445d48b3a78e22cc2678946a78f135c26588aca78b10549aa53c388460a720a2c14520214f061eb8ca6a77f133c5864e2d90e23b3c24c847f1c594ef601d92eca777014c9d6418983124dca9d3d3bb274e377a9ddc48b0946375a9dcc38d216928c61978a3095432a8455cc321065e2ae29dbcf2b04b23ada2d3c5a704894ed62628a26a7434e8415b82c515294ece16890cca133169c84c53279bc63b72963c20502324c9a550caef06522a825c0c07d17014b1624184951f7138ae24d8493090238aa8a8d1510b0d483696292c724194ec623f8e9c9a8b35141a453af85760b1446f53ab867245da6b4c30127320be26a9c3011a8b0c2c17f4d35a75e354c6a28d3504ba34e26a9cd6904d2093c6a94d69a75635a29d7d3af04e6096c1338e4aa75f) (ReplayFast.packedGroup 6 0x2db629680030cd612e45c2886d19ee2db465e84931a06108c2108ba31a1e0384014900c990b13e40f584bd07c6320667b848119cd2f6e0c38026970b12e4335852d0a4e24ec49c852b15f61164001804710da2e1467b83f309020f7c1ee841119cd2e1602384b9083219ac2968527127624e42958afb08b22e1423580ef081215ca077c52b0a4e14b457d90b321aa16f40778a1d161a271426a806516c52e16023845909720f8c2968527127624e42958afb097610242bc441188da11ac27285730822009c0218cc517b512e622c886d09722cee59d84970926120464284e518f92cee640848b093a33842728cf2897314b4293886d0cd60fd41f6852b15f62cec25b84b9170a2c3c3338b0d0b8a2c2c5e18a1d200a0d0c1628adaa00b14b429386c10ebe2b6c1968c53092e31925e1c34502dd12e62968527127619ac1f683f50b4224e4023852b15f6116459d846b0ae612e4236886d0dba2f0c007818b09ee30bc8534c578ea60d143604c2f8a5a149c3338b0d0b8a2c2c6178345210e0b1c4e24c2f8a3604aa5e1c52d0a4e24ec33583ed07ea168449c80470a562bec22c8b3b08d615cc23683df004e00fc2fd842c970b14ac293852d15f6116459d8939127619ac1f683f50b42011c23590250ae52cee296852710da011c22c866b07ea0fb42d0852b15f624e449d86dd09e213e40f584bf0d162c34333914d161d19ae436804700061164802852d0a4e24ec49c852b15f6149455a83e71a2e19ac25e84bb17a607ac0f181f3027e15e427c841121612ad655a8cf68cd714ac293852d15f6116443680470006401449c8525194e0fac5558d17167601bc01d8039143a44146628de3064e2f6c11d84e5151245341cf8c2f161e199c3358b0d2096315c62987e717092cee436804708b214b42938003200a0fac68b852b15f6329c555846b127624e487181eb02763f9450e8bc3167613dc20885730b7a2c348a8c32b1071345e2968527127624e436a86dd161e16f468b4bc38a56149c2968afb21c604ec436800308b240141f58ca708da13948a68b0f0cce19ac58685bd24c6146c2968527143a21b42958a55025604646f18bc317962f1c26c8772a29b146422c50e390da011c0018459200a0fac29585270a5a2bec49d893909824fac2bc8b0d0cce429e5879025881214642fb8428a00b14b4293852b15f60f941f4803d19ee124c24d84811a062f7c67385190a364cdc587813b27d6345e3338b0c881f1884222844b081e07c4a058572952707b422084f888b314b4294852b0a4e2a4c22c8b151606306c5a8c4bd097607c4398844a88b314a4295845916a22c643ae89cc96a314ac2948d0b08b22c6c333886c88b3342c549800310da2d4468983d708b1344e3f7868b261d2aa687186449073135441c4a938a5214ac5498aa91a26342c58d4d138a562aa4294886d152627343ae86671631273623d852b0a522b8c90382c313992aa6549847b000621b4296852903ae07445a883d7096e2b64689845916121fbc3ae9233241e08642a38a1b063e294c27d811906720db40d08aa89a272a4c685c7570a3a151a582c2c916092d4623d852d0a52342c0f181e5043e086426093eb0e62112c56c8b071436294c08c84d516a1342e3f786490e421c8c3ab84c127e21162683c3d90c4a112a644c03b266d2ad624b8c889527011c43685270a5214b45818c1b23aa2a4c2958b15194e2ad44a983c1195e33bc0f88fe50286112c1e4933107da00ec67dc23b1bc533bea0590490e621a3c2228ca5880a15ca5e9cca518fa128c5e94ca589163292675c1f10985330622284470e5607b427c4ca98a3230b2652c48f178531c628c8b20985b1114223872b22c5304627884f30e5646fa604d23121f12fd60c6914c974f14642784b9f97422c0222cc52d0a52116236ec6d90dba15ca5b8c61d1fcd2d5e0cc8bf496a30cc441c4b3b8946128464248398e3607440ed87131859204638d81d103b61c4c80247ed8026008c09546e9801e4ca22bcc59f0d1e15ca22ccb070cce2c22001c86d000618c42bc852d0a4e116434d84570ff21ff441e88390b6e154c2f4445990da000c22c8c810c6214b42938c0908ae32d43fc8415107a33cc37485ea88b318c4a008b3a800721b422c8003191a125c67d44d98a5a14a45ab400388b221b400184d908362dc46088c8089b315e4295852708561ffc34d8497171631d42ba87ed0fd220443ef87f909b21e045cf849b0902051c6388b51178631f401d93370a36147c60d4003884e107c0018b71892e124c64240039902000c65a47ff99022e6c3f38cb488b311645b88425082e2e6c65a85750fd21f7c3fc8b9f16c60f943ff4b9f8a5a149c6544b7199f61166436852d0a4e2e7c2498d07084610545d38cc10aea1fa43ef87f90f02116465280e107ca2dc25cfc4250842105c436852d0a4e124c5cf8cb90aea1fa43ef87f90f02116464f80e107ca2d9a59fcb6309362cfa5edcbdb093633ca662c49309422f5a2eac5d50ae51fee3fd87e09953038422c40038af214b429394210a5a14a4293800307f650743f447e7806615d43f383c499231f5c1e244018a5a14a403e85cf0801306e29685290a56149c58a83d71605056604f8158981314b4293941b08ae2ff63fc87e897ef1d6c31f4b7d8eb64fd23ffc78119351fde00c812a808f)))) (q (q (q (ReplayFast.packedGroup 6 0x446c56347e789aa18dc67b45b3808e000c32a87230e4216ca335c64b0006195402387230e4214a42958527162a16ce1eb85b28c97000c32a80470e461c7c20185c9888a2a4c7f345b399d6112a198c40307ae30b20e5c5290a562b8c1988a22808f172402341a18c6e343a023c1cb0d32011c00185290a56149c58a87ff034216cc52f85d50cee164c2c78403085117563298655187916ce2958527164214942878b390b6618749fd85d50ced16ce29585270a522c5438c81d703a22c7459086650806449c6088ac90caa0dac33b89470b2631220d0c0470a56149c3ff8b210a522c540e586990006199438d871903a21c4c27d886d0bca309c377864b0ca61954431885d10a21ef43358a5f0806108421384f917ea07b456490f706d644fc3c98ce9163a068424c848d0d4632c42d987e68cd7194c29485270a5619aa436c0470a56149c3ff8b210a522c5400186650e32075c0e8886d0b26162c82c8b1d0cd313ec201851b085a297c049894706ca0dac564818d17ea11dc3344947a37a41ca436c1cb0d32000c3ff80470a56149c2948b150cee194c32a8403225213e454681ed21ee0aec58e47ff8a52149c2958047162a000c28c85290a4e14ac58a86d50806445c32a8c108cd31b841af4347868e251a0e5c5c90a56011c293866914be072c5128bb9000619c41a28b210a1e1ffc436836d15ca251e10e83ac90db011c2e48bb90a4e14ac3348a5f000619c4590850f129219b44a386730c4214a458a86650e32075c0e887130de621943c8840303463f9c06580e3139d1ffe2958527000619c459086650e321c4c1b282eb0de6436c4338ab10f9e1ffc1bf8ae48fff07443898321074519a62e48527008e14ac5dc8947129214a458a8669000519ae3d88b148397011c2e48bb9000614ac29381cb14be251c4a48529162a19a6339866d0c42251c4a484030f6211141ec86dc839714ac2938947129214a458a86650e32075c0e887130ce619c43368b210c42103c1b2836b1592072c92a45c9808e2e844e641cb85061a1c0e5445986da103a023c459008e07c400185290a4e17244aa895307ae33bc2c9858b07d517562c7858b0c7d172602384b983ca192222cc4590806468a22cc04703e21cc422184c08823157c2b88676881f143c8da912287f3162c33b41a18a5214ac63a8c7d1716040423488010ae9011e0018047234a068432a83d716a1068639883d7253503861df8ca480970efc2c785d4808f3f6c395804703d6100c9d48446808f1cc4824400388b2012c95280e100961164001804710da1c8438f92e90342503461a854903c2078c27b84f5216613041ef8b3b08220f8c3f684b883431164289804a81df1c8c39093f281c3012c22c852d0a560384077875d17422bfa077c04b254a1162070c04b08b221b4296852b01c2199c07785470c9214540f28fdb160103be436866700961164296852b0eae2e7a070c04b08b21c8c952404b88b221b402580e11676103c0778fe707ae14ac293861d163a2cec22482bb151903be1fc804b019e14ac293840f07ae251c07783c107b6042401384430a4a07dc84694070cb2045c023845907b21b7443680e1167607b427b84fb08ee11240018ab503ae0744094812714be28942e48bb920961d7c98682f915ca0cb45588365034117261fc804b019e14ac293840f07ae251c07783c107b60424013803f10da11640708b3b0cd213543ff43f9808e116402580ef0782032c1fc840f10da000c0708ab507ce039459f440f81de0f04025886d08b2038459d844900062ad402385250a56149c1f68c2d088a111c27387310e7207940f880cf209232a44a38a8d164218843338471177242c4970910519f62ac2077c86d08b2038459d804b198221b422c80e11676012c60884fb17a6045c023852b0a4e0ef41eb83d9128e1b74549924714be31c42958527128e07445fa8fe715921cc431092d925e50386001886d01de03841f48c8081df21b402384590096100c0778003081e12e41f18445088e1cc40f880cf01a6412402583bb08b2011c2958527128e188423883c9004d12e667b849b17bd103e20183bb0a56149c0218109081e30b41eb83db128e009c36e91c4881f0424021852b0a4e146428d9337081e422459086590cce2ee41a286c30d820f8c3918444881f0f5c8d8873108890fe629585271122273c1eb846b081d038643684590096100c001852b0a4e304421183f90972120467380e116bd12e602580030a56149c67b8b6301c30f8c9e280e116a2273a1fccb9709022e6a077c04b08b20f6431284030889012e22c804710da14b4295852715f619ac25c8b8516da012c68b90b301de07ac21184f6809712e45b683e30a5a149c023800308b214ac57d8939127619ac5c2886d0a521b74642846b0ae617241fc8c9b16c6012c65a43f98a5a149c49d8939008e14ac57d845910da000c25c8b850cd61b74642846b0ae62db424983f9167e2e8c5b343f98a5a149c023800308b214ac57d8939127612e45c2886d0936124c36e8c8508d615cc2e48b6d07c614a45bc8cb9193e012e02583d10fc21fac1fc4b798a5a149c49d8939008e14ac57d845910da000c25c8b850cd61b74642846b0ae62db41f1842317462de45e38bcb0aea012c7f883d0974714ac293852d15f611b40218cdb0a324cdc587813b185d) (ReplayFast.packedGroup 6 0x175228ac51300e90fee1fd807483b701d40ed83fb8a2615220edc0030386162c023852d00ea14541fa806308f6291c2958a510cca1c6c0e881db0e26078410f89eb07f6404468989e514b2135494443fb8a5601d428a80470a5a294423685130006070c2c5807507d60fd402a858f0abe15742a3871f09ee1754218432580ea072c23d80470006199438c852d03ae0744389852b15ae2c0422c8a18838701d428a81cb08f6011c00187190a5a075c0e887130a56070c1fd8ad7064a294228ac51718690c9658086650a1e11641b68a1924662bfc97186f3064a2a9a1fdc0030ca219543298075097e07ac98941c380ea070c0e5c7570a2a151a0e1c00300ea19dc3ae92a4834313d438f854680eb011c001852d0a5214ac2938b0315f624e449d85c9038601d41ef83dd03420f9c1f183fb143a072c2fb812720dd072e2968527008e000c2e481c30a562bec03a83dd03420f8c1fd8a1d0276149425f8939127615e42948b030dba072a292c52b0a4e14b40238afb0006172403a83dd03420f8c49d89390a522c0c32a85730a4a409433b45258a56149c296804715f6000c2e481c300ea0f740d083e307ce0fec50e8529160624ec49c86dd0a4a1ae4820903f15b6079c8058623056e2a221fdc52d0a4e295449d89390a522c0c332871903ae074438983fb0d7219a432a85730cd619c458746698a56149c2968afb20222aac1938c5318ca11fc62f41cb881213e20d0c1a1000619b42968527008e14ac57d81a10d1601d41ee81c314aa172449d89390a522c0c00186650e3214940eb81d10e2615cc0e58a1d023219a459b8bdf0cd62c3c82786d30ba22c2c3188be28cd7103c1b2836b158a0a0c92a4669943a2954332867105e62c3c362840f0ebe0db456d41cb8a5a149c023852b15f6068434585c90a522c0c49d893900ea0f7436e83df0386295400186650e32075c0e887130cd2045c33583f5008617dc338834505da0bd45879041039519ae08b8a55127624e4332803b02ca17dc362867105da0bd43af81cb161d19a629585270a5a011c57d81a10d162f0c03889c5068a49241638b0a834301d429585270a5a011c57d83df0386295449d89390a522c0c00181a103c217dc1fd8a1d00de049c90b43fb8a5a149c586852b15f6199438d81d103b61c4c08c83fb09aa0c7c1938bd715560bb480d41a18a5a149c0238b0d0b9214a4581893b127214ac57d807507ba1b740e18a55000619a427a8519161e19dc328901120e2068455546698a5a149c02385c90a522c0c49d89390a562bec03a83dd0dba000c32a857323ae000c2e486550cee149c29680470a52146458145f783162f6a2eac03917cd01d629380470a5a14ac57d800300ea195432884ba80eb149c023852d0386172449d89390a562bec2948b030006175403a813b239a4fac390867721aa1ca42b985190bee0e3438440758a5a149c2958afb194e2aac52a86650e3607440ed8713143a01d41938b0d07f7046426a92c280eb149c296852b15f6329c5558a1d064e295449c852916061a2c9f5813f023219a45e38bbb0d720fcc5ef803d0f024b6c3f0807508161fac1fd8bca8cd3010c09545d58a4e011c29681c314aa172449d89390a562bec00183eb0baa19a409d91cd27d61c8439885c7155219da334c5c9008e14b42948527160624ec49c81c314aa0fac2ea86dd07da018c2958afb194e2aac2d88003143a0c9c334868b161a135440846698a5a149c50e85b114aa14ac57d85250982078c0f881f3023220e458686b920164ef45dd45d58a5a149c2958afb194e2aac2d890d50b7a2874586811922a1070e023852d0a52149c581851b03850dde09d8323842605aa0e1c003008e14b42948527160614ac57d85c9038624e449d83230baa336c2b9869307920f7426093e505ea304a191ccdb0baa01040538fe526f1070e05c8003008e14b42948527160610c40e18ac506460ddc0e443238dc2060c17a82ed06bd070e29585270a5a011c57d8939000614a458185d50b9224ec66d85730d26060c38c81d703a21c4c0e182f5038e484c10b89c515b60c8c3068b0e86470da40718b888387179433281c30392304c109821706ca1c0450e8adb161e1bc442e88670f7a1f3c1a883a3059a0c7c19183191555172600185930b1e162c2e48d0f191a2d1460a45c98c6a011c001858f0b1614b42938643161506869888a1c808f011c07781a083974b241af8a40834319ac0d081cb008e1c8c38f80030cca1c640eb81d10e2614ac29386692382100c3d886fd1fce172452f8677164207940f88c250ebe1adc0b68ae508b22892334c66b0342011c001871903ae074429585270b26163c332912923822a3437e8b210cd22c743b182b715c919ae5d081a08c9708841d441a1808e14a42958527034203bc58a41a18a56011c3b085290c962c5c31a80030cd6163c2c581a08cd7011c3ab866b0d32072c33b80028cd7011c32585290a56149c58a875d1631192e07780468b67088c2a441cb808e19ac3b287570ec21d7432580030cae1c8433287190a520744389852b0b662c6c5718b190396503427d87e70de60c7c1929149155d1f9e294852b06ca0db41b48a5d1fa22b1a379c6f322b64ce20e5c52b0a522c5c58c8ae31636000c332871b03a21c4c51181cb0fce16c435288570f9e212c1b6836914ba)) (q (ReplayFast.packedGroup 6 0x5fe109817f02d9304e60982c7058a26f2609c9e105862bca608c1e502d930367ee82b2981346846048e01092e3842604c49909363d022bdcdbd1e923cec7ae845b0af61f5c80b4157826213340ab902f0961301e3ac924097cf3c242408f0e97c7387c2498e1897bf2f7c71984971c712f7e24c84a31f892eae1198055077a00e45d54bdb87ce0f9402a83bd1d0a3a8423f8499092e3a6c6ee8ead144608cc17a829497af00e414e4bd397a609641328e4c97a73aac1268ee097970f941f38b89997e2e2424c849717962f4c13782650eca37341798e4e97a72f2c7258de91dc60bcc30d4bcb84aa096412687651bba0bcc7564bbb9c36126c7c44bb995360adc5794ba386822e8a5cfc72106392e265c48e3f04b23a125c4c265049a3b4a580c56916012d463b78bbb17712ce649482c71105028e1f3805516722d44051807100de2e243418b9e978f07941594b9f97462eec5dc8bc705862e7c39184d121f6276a5cfc3bd204e047c09a90af02da276c0f284cb05662e7c4e84bc797460ef45e39027023e04d4857816d15da079426582b3173e2b9a5e3c72309a243ec5764bbb85720adc4dd4bb993420b0c5414ba386fe48425cfcfdd17370b4c80d4b8987ce40725a2c38120f922de8ff89da81471f540518b5116720f9c34c91db203904fe1de83dd027e12fc23785728fab0f9c34147658c3638ec12c8e668c8f1d54323461b84ca3aea051c3e700aa028c321921b0a9e1d840f186470e62174430d8b190bfe12fc03992e70076487c66140a38a6e2d445a28b3907ce01540518f1d1e5615ec3ea8db30066038c3b247d5807214dc45b87d51cc522de06c8072814711ec29b8b51168a2ce45c484d508fe126450982c3116e0f9c02a83bd12fa1f540518b979cc2288c6e747d5983209943ea8f1f0ff2117a5c5ce670d3639aa5c4c3e50d321354263847f0932124424b8a2707ae2e246858b8b0ab2163c21684310a2649b414b4b8b96fe19dc32886551bf212fc792803b05ea04fc28f9370971337fc7948f330076147c99b4b5184c22d425c2c65500952de605286e896db0dfc4334b698b1e2dfa5b3c29d01060a525a8c26f16a12d8e7528e7505ea37625a8c3e71d422d441f3869f16c60bb47564b6387ce377424c8b4496a32d141f38b5116c63a8424c8ddc96c73a8434f8ead05ea39e25a8c36505f22d445a283e71fae0f9c7508fdd2036309423f8e9a96bf1c84398864696a30d9417b4b4587ca0f9c5a28e8507ca0f9c5a282611e192d161f2826f167f099472c4b3987ca0f9c59c8b3f168a3dbc3508f06968b2cfc59c8b450d4230cc72f4b45967e0f9c78f8b4384c23a4a59fc3e507ce18dc59f8e6718663c3259fc63707ca0f9c59f82611d092cfe59c869f0c6e0f9c34c8b3f08fe12445a182611d592d0e1308e9b18563a9a59fc63523ed09de0718079806601e404b87750ef63fcc3ed82770aa315441e24b3ba45e3f74883901b21c12ce61f38b3904c22cda59ccf1d0c6e3caa59bce8f0c6e3a8250fc451143d2c8619a821d1b82484225ac4cf02624a7c25a4b1ba79248cc0394b198c3a4d5a58bc0c90565032e0658b70961b1a2c25f4b0b846e171c7954b098eb6171487a4543841e150a583c13924c52c1634b92ba960309fc55246698cd2438257cc249210a015c3864ae3898e1aaa0d1c17706d6068a1a3c75f068d2b1e007803922792b1616282c7137d2ad605c81c68f3f303c60345879fe61e7c2c34ab181364fea557c53322e92aae19a824895531814553c0b9268d2a3632d82e095131d8452ec6050c8929660648b2d0ec24454213864494a703249c44a5186ea0a4a519c3751915137604984dc944b10649aa4a23807633fa50dc395025e1e624f5c2c3058a276a4f2cb43005527364e684a1092a3a924e6cea909363a7a4e2c69105aa0c724e1c34310cd251e1bf83aa90db1d7c9ea425b84b6097c35548678ec60eaa42bc45119ad20e636d92f090230e1ca0a47ff866a0ea23f3c37f23051c4634686c48b07160c38842cf82020b3a3e7c42b27c610c23d8c41105f11d96648845e8e373c2c791848d1bf51c6619792668e2728cc1968af28e2300c4604470f8ac215642e347018aca15742e346f38ace157c2e3466b84664f72334d0111fb91756653922f250d17261cf87610c3e1cea292c68d0631145e16983148a2b0824106897a87f719c462b4007981a001c1fd8c86800f098c5b483e9000d11661f4802c87f70fec686925b19ca11fc67a43fb892e33d2192c1870229076e281885e83af14148d641d183c640e20e5c68b0975070e388870f08c612cc2708815101906861cf86270e7501d617a9280808f420c83f400380ea000c0e180470a26072c2c985490a8e07843ae8c210341011e00181c30b2601d402387190a5a14a40eb81d10e2614ac57c81db08f62b64332851d0a3e2c24529832508b219243f78a1b0e4219dc32a9070838701d423d80470006199438c852d0a52075c0e887130a56070c57c8ad903b613ec1fd8b09064a1fbc583851f14a60db422c92c90de6286c08b831f027642ba1fdc51d00e90c9610f8a1b0432116452941db8a5a011c294807508f62b642a4854704461d8458289c2838701d400181c30aba157c2c7858b03b60fec0f081e3043e14542a381a10e421c7c27b832508da130421883f507be) (ReplayFast.packedGroup 6 0x1ab662984d50d5a199c5c2c9e305862bd2590c2c7058a261c4b989ad03fe04643c94abf9fba48bc025805505a218dc039803914a309ec52846378c123f74025823107ce01541de806f066e18dc86d80a323e22d7c609460980aa16b47ee922f009608c407383e7077a003c066807325c60cdc0ac80a30b1e1b0c3048637866e2c8410e87212071182611892e32012304a2bdc9db08670b0c5764159a0f215cc2eb870c813f0e2c0e440799b7a038c7a4404b80aa16b482680350462039c1f283e7077a0364038806d245e3f74064809f0162235c07a82230096009c813827d0e621c8c30f8629012219a45c286bd02b21834521807923b62afa03cc669046216b45c28669245e0a7c52184330af601e47cf849b1f5501e631b8eeb1b9201e47c1457b8cd2290c2bd8637092a431a2bdc49f1ed6126c7b944338866368c70980791bd910ce31b8da51bde01e470d42dd85de0a4a025d22f01624c2c46b82310b5a3f740738be10cd2112416e804b0d22195c98f831885bb2f8433484331fba039c9178c15223a0a3406480b101ea088c82f83bd046216b403880d907ca0f9c30482dd0af630f46158fdc8af740442bd927518570ce436142dda1ea4024390871f05ba198a304cfdd17c2039c9178c15223a0a3403680c9228a02c407a82232616235c82f83bd00aa08c401a85ad209a027c2ca807107ca0f9c615810705f20c4419c8c3d0c12055c87a900917bb1c7c33146098b5a08c41de86090ae62f743314c3d858a494459b86ad04ca3ecc2458f7c98570b4c08a4be181ce48bc60a911d051a007c1de8055046216b4511811317c211245c282fe97c308c4073922f1fba1654870869717c13056917823101ce1654398862921c22f86305813e842b3e947118f951d1e1e8c773409fa30208540fd80f5013e3f8a5edc7530d892afe8638265139b27346ec4a4389ca148a2cac5d10bae44721d3c7430a1a3f62082cf5d04ca39d2073c055077a30f45ed80e700da31c45ed80e7019201c41d38c3d07ca0f9c02a91ed020a471c86482b326ae09fc3988c2b027e0d243398594820b0e9c2d6909b0672015482680e722ae411c5ed91ed020a03241cf8c3d07ce190c1f283bd0162235c07a8545052e0a7408a822304fe0bc41c685950ece501c2b94849889219a22a2c2a9052d04165ed80e7019201b4038839f074e30f402a83bd02b20424081810502420bbc14e80ed17c24bb433482b282b3009c0ac812a81cf039c1f283e718290e96177829c82af4d240ab8a4306da2b4a0abc367157d039e1d38bcb0b5a426c19a83e70c860e9c1d28bcb0b5a426c073805517b60f94424815713b60cdc1f3864313762f2c2d683a721360c7c1f2805500e61514007803913a210b4218829707ae40442f0c5e109ca104a0abc05507ce0f941d38bdb179616b484d8643074a039c424831f0796018c1618aed08a22b741eb912915ce0cdc62990bb02ad212632188490586342c57a833700e600e4218829d052e13ec28f836504ea09ec526939b23762b02424c6431a16278c19b807318a600e4218829d052e13ec28f836504ea09ec4c789af023246ea073cc8101ce25f419d89bb0422080c4ed93d7131d15163a8806300e6314c01c8131099a322c14e43a597960e9c02a83a50022323403943a599222f6c1cf83a7187a0f9c1f28055077a2f2c11c85ad208e212464f8073216e003c14b8ca504fe4f2c14e83a507160bc411385950ae632a42188545280e38b2654ce8f04ca3e82652d09b0622455c1cf829704fe09ec15393cb03f60cd414e864306720e2c1c682f1031e165436e85730e76198c3b384e70a91327e5ed8c3d00aa0ef40378027193709f414b4c91874e015401c8073179632362d683372135322e1b29112857b263c15e8a3a990f0e2c17f4c8583c21922640c2090416081c4ed847b137530ae582811320212e5e2a4854703ca1c8c38647a7a0461e9c11643a7972e0f5c61583a7187a0f9c3218055077a2f2c91786691fba406c08980a3182601b4638cad1004d2f6e9178bca972f2f2c8708b97089248ba5cbc5ad18560f9c5cb91e90c86398c1328b0a972f43849179107011e10cc6158c3d07ce0f943218055077a2f6c3198c7124ea14dc6408e59093211fc5cb4c818c6609947868f1f1e6a00dc22b87d720a531c61f38c2b074e190c6384bdb84de09845ed4c7180e2028c6094c658eba43b262fc27f0529315e7418e99091a3762624c4d31639305684e8c33182930ae5e58c3d245e312401c8297054e30aa629c97d0586284a624cbcb245e0154629807301923122629c3e7179630bc7ee922f0b5a30f402a83bd00de2c1c86d9027020e05b40f28c2a989330ac61ec231179530ae61e8bcb0b5a0f9c61786c3077a48bc38685e1185530f61f39075185e312461e85e3179609fc9174c498b5a2f2a61ec3e7185e3f9c5e5805507c20f9c3618fdd0cd2406c33992e6985f1cc439186c4985719b4339857298330dfc14e4c15982a18dc7b84c159ede18d47c343a7874e2f2a5d5c11f02d90e9e1d38721128d0e9e4a380551fba2eac1d3800f164201ca1d3cbab182a00e48f983a70539305602a85ad209a3f749178231077a01cc0138fe3043a401c0b64bab87320ef4036822122d61c843918725179608c49178fdd0192417c88e8c4f25262eaa325c37f0c95))) (q (q (ReplayFast.packedGroup 6 0x228c45286cd06d605dc1bf847b18e20cd41d588b511721c848d790568f8732c442b83710f8605dc5d188a490af0ef41e0852b0a5a22ac66089348f8732c43e1882d174622ac45f847b10ae22d23e1c39506060dc4100856f003a15742b58565077a0f043e18799025a04cc1248897174622944568353098609d439882ae912f22fc6618950911f0ef41e084bc90ff087443ec34119f121de1dd83bf085921d665e8de9197a1d641c383af03c6204418f891506e20cf428e87bb040213ec658856f0aba15ac2b283bd078221fc049851910fa149c6de8875111e22c445c88a50dfe1b3c3a6861120ae0e4c43b488f8232134c95f487d840224ec48788b50a5a02fc1c9817710fa1e5e3cb918a90ff0eec1df860d085921f61de83c1025e04c447e91e7129121de4568821098619e44174875877a0f04484893b126e22ac37f811909a624d496691e711f11eee3dd847b11251eee3dd8de9112d1eee3dd8877040a32c444584fb0c221d3422785411052223c44c875f1962222c29683bd07820dc443f839310ea20cc33c837f191a0ebc43e81e30d0a130c446488f8e9a13ec3dd8877040a32c4445844f0a8220a4308852d077a0f041b8887f072621d441986810cfe21f48f3888c90eb0efc1e086c90d9a1b3c44d888f0eb20e1c98484f88fff07841d647bb9962222c29684fb077e0f0421c887d072a4fe444c87490d024adc44b8611089e1eec410882f0d92491c44786cb0a42226a3ddc74922fa14ec43a84cb1986223221cc2170ffd0cf665e895715561d8c64c87bb10ee0cd419e889915561eec615887506660ef41e091e7111a04c423d889309961d24658888b077e33e40f091c9111e14040bc8f131e2e31a421c8fc88f7721f4648833d11322aac82e8cfb10ee223c1c1847b11261d243b1917121d2079443a8fff09ae08e43dd88ae992321f419e8899155611ec449876311360dfc8b9917121d221dc0fe81e510ea40b47ff882504721edc8f5433d86862aac19e801d0aca33e40f282491ffd0cf63b1861f073e15bc2b5833d0d1a40ec64681e103c607940f491c90a4a442439d838306ae1b8a555cda310fa2aac346833d0ebe1b0464683871921368e44b8aab1b462d2c43a4da3844a224c097832716961d7c3a68c9910ea43cc43b4aab8e02226444b85b5112e32c44458aab044a224a555c8990e8e15bc2ae83bb0782113c2688aab0a763edc7c18825091621447e386a90cee0c7c4084aab8a1613f443b8c9f111d255e65e8aab12ad343e68789610e9a2592687c7470e922572686c96112ba22d44a485b528110e2610b838921151ffe1c087fe955702e464c8723042e0e141d4801d0aca3f4c5554c918ade157431b867695572aac1594957997a324468682251b46343c6f482c712ba14044ab4d0f997a08946588dc107763db46198e909a1b34341458d0e9bd31d8c8154911858e24426eec2c712b937061dd83bf085218146de895d08a624ea6dec45108aa24fa6d2cba31139368e1dd83bf0852181468bc2c711a5343e1df83c1239213c40f6872b0e1934361df83c1239213c40f08d038e3e0eba1d3c36b074d33fe1a1906699f70efc1e0924a8c2b185466b4cf78eb20dcc984908e99eb143c28488d099e748648e84cef8d164ba2670c3bd07821a0433f8cdb91ee479c48e4cbd997a0eec1df8ce1197a181466d4ceb85a20be2673c51b1242199c9914cdb99ce336a633c75b18cd339e1dd83bf017210b266dc4fb1962246c4438cbd230e2494228820f11921b1c8b2873d12661504411878d19b533961dd83bf19c318142144cdb8a1a0eec1df842d0126068c9c38906998b09ec1494cc3877a0f04660c13b097932f649682c7110d32e69eb88c8974f0efc1e086d5174d32c63148cb0996b241c3658bf5124132c61de83bf01aa11321f7c5c507dd32a67d88f7b09163efa652c61d0889327e0c191c899230eec1df842a991b0cf41d545b98aae158c2dc90d699171a3418b90e7261932063658d050e7e199c40992fc96fb17145be433f867e4642638c37f066a219a61ecfdd238d30d661a8e9b04de398261ac26504c23c9a615c21d0ec60cec81c4c1586a6433c0e74abf8c6a404a276c73b09da2afa5f0c36b1fb11f5e3eb845a979719cc3614b219cf2096471e4abfa80e11e24ffcead049a3b8a3eacf6b1f4a128c7114765840a140486846ad8a1a0814899461b8c3649a43b246378ebe0dfc9ea45d38ba2174c39d4035806a2f2a304c4d7025e0cac8f144b5a6664b4a0acc1e303e245bc1d7414587ba039e34b814481470b1c16289728097182c2fd8572806b18247ee823100aa0ef401a806f066e18dc18991f0806b3f74917804b0b5a039c1de90b7006a0dfc19a82311aa60ea417b858f03ca0b540ac40358faa00d203cd1c31d1d00d602a804b00e600e485b8abf1fba48bc2d68035047208c407383e700c60f2c1de80a3054e4f2c1468d530b1e056455886550cda0b54337873d0ece19a48088c1305ee112418f841b186a15240fe86ad18a612d426a89d102ae01e2356c2c7058a16d44b989ff1369028e025805500e600e455f86091fba48bc07383e507ce441c14990e10d5a028c80d8c1305d61b0a356d22f220e19a4870829307160e341b28fdd0b5a08c419c82f1182617941de86ad158a1d1c30585fb0ae611ac3e784fb1641) (ReplayFast.packedGroup 6 0x860e689250a4e04cc05e893301b6238c1cb83bb077e092c48d80c302ea056401088c9040a18340bd842d123a024c66181db0f2e22a2010cba700420eec29080af0f9d05ee0ac817b1042070a0acc0bd12660084099824b174e24840e68925077613ec28081590f9d070e0e68925060a22a4266813102ea02f44998ba71242070c29f417b8266092c0ba80db11c6246c06181cd124a149c1cb83050ee204c44544175817a24cc5d38921026605d40bc817b1192241c290837d24250c16099829980e24e4a125c3bd077e4d520edc3bd0782479c6618304839b04cc05e9153126504ce44380db0572238a05ec0bd119202e409985e510ed056605788c8826704cc49280bd1192166c64f892109fe0e0412587430a4e0a6406d88e3072e0564419882f10521f1442e85410a761bbc0e6848109c105660998925017a23242cd8c9f124213fc1c08159125a1d0c14c867919c20fbc497853b1042208c40988450dde19940ed459b849605644968133124a1d0c29380bd11920a6406d88e3072e13ec28d89210b36339c377892f0cca1c744108813105e076e0ed8b7d1239076e3ad80db0d0a076c47b890706720b44645471d89f60a6409989250e86166c377838107760f0429d849709023da22cdc4fb0702092c09989250e86149c14c80db11c60e5c432885d105220bc29d867907df1314974891c870305644968133124a02f446483bb077e03dc48d8451110e02bc19ec6050859067e2e283ea82b318b406d88ea826732e405ec29901b6238c1cb83bb077e05644978ce10e7e092c0cf892507020dac1f7882f10ba02f4100888701624e4421585e509f61bd205ec38102b224bc39f82990496036c471839719c2067c49283ef10d21efc67482cd0e3a05dc05e83bf07821e64096833d123a04cc47b859b1242144c278872921ba0c722cdc0db11c60e5c0ac892f19c21cfc14c824b033e24941f7871d070205dc05e87990b360cf41a581910dca141c97f459b833e249419e891d07020dac0ac892f17422484261c50719010fbe294852d12422e8448d4381870207fc45483ef198624721f7c159125e1cfc12580db11c60e5c67083c1077e241c5fa92fb12410e0614c83c1077e241c5fa892102f20564497873f19c2036c4718397049614a438e80bd0f320cf497d891c867b04b4447430591ee04bc4544299877e0f043668cb4833f092c0ac892f0e7e338406d88e3072e0efc1e08527040a14340cf853f104220a441992271969092e06d88e3077a0efc3078617088a246a0cfc4cb09ae247466188a8817b036c47183bd077e02f4061888726aa246a0acc159124a1434102874301b600741dd8565077e0f040cf8bf5120e05dc1b586cd19de2474262853f21fa208441187bd0f1a33a4891859b059a22a408b848f0946436c1a28f09049623dc1828de4833f05644928921033a33bc48e419d8a1a08143a184c51a0a462429f415982b224b40ce93c9110d067606d8fce82b3036c471839707760ef41df83c101ee48cc48d88a90a5a030c0ff8ce509f6144c3028921085a05e40498119033e1e2c40987711a0a04bc66d40f7877a0efc65240db833a036c0ac91ed12660a6448386cd11920cf407b892d1962246c52980b1124a113c80986ad04ea179414b429981b605640ce91ed067a24cc07b892d119232c448d83c1077e2fd4490827b06ea294c05889250532081422785e51ff10cf606d8159033a47b449988c906ca0dac483827b03bf02c414940f7833a036c0ac91ed1266232407b836b2216241a07bc15901b606748f688c903be2494102911904ea24cc06483bf07822c2449780f7115240b441087bd067a0d4c4908bf5120d0cf6102902d10462114286874307760efc4e3809319e5077e30f8a58833b183406d83bb278d056689d80db997a0cf406d819d06061eec658801d0aca056423d92b71196234422882491ffe077c0f2887d1139077e0a383bb077a477c85283ef11a905663dd81df1a2e1eec1c093f9028e0c0c658801d0aca0ef41e0906120fa43ac687831f0e4209240ac84c31a1a36f416391df12c9077e3dd8da503be0b1c45c419d81b632f419e87bb033a32c41de83c10f86479c19a8c71058e234c4a593f907024304032813112ca419c39e84cf066625746de91548f87230c10b8381058e45c447f419d997a036c0ce88c31146077e1c0834120f9067665e833501b60cf43dd819d113a087467c8d16833b10e465e40db997a0cf43dd84fb10ea1f0c06d837119620ef41e0847b03be250c48b890312c602fc1c9817723ce31c4228895112ce1d340ce41df9962077c47c8c71058e24fa0efc1df08f60dfc42b88fd18e2377242bc36b0d9a080422886ad19ae404c2f2882304ea1e3414c882d8126068a0efc37111e631c448840db8f860dc43dd820109f632c400e8565077e0f041818395025e0dfc23d882d01b62424487852d017e114466b88210ee205d40bc890d09f21c7c39583af04922f1a06dc12f072a080427d8cb102ee0dac0ef893b0e86215c7e480db2085215e26b84cd128233bc49a41df82ee04bc1ca82010a5a02fc3b881df0f161f040d18353012609d4149482d86fe08044a1891712c614b405f817708a2286c416905722fa259c4e189688f871eec65887c3017e2e8c45547c39962215c1b887bb040213ec3e18ba3117e)) (q (ReplayFast.packedGroup 6 0x540128125098a019c2b7855d07760f042638e2d12c2152c33b40258a024f5c4a4401580ce15bc2ae856b0aca0cf406d88ad129200549048770802b0cf406d88cd0ad615942ae856f115a019c01283bb002a0f0409581191f96386423e8e1481b7019c06d93e70ee9036e377844d0b35019e0e680db00ce067c4ae859b028e1a6414c82c11125067e1c084c50411019e22e80b100cd036e0e683810412036c1f7819f0ddf22d42678960833f132c26688bc81b70eec1de819f05320e0410486ef0586036c38084cb057223ba380c1cd07021e5c10446ef839a0e04104889309962262226d2d70899166e1dd83bd0b350736377923303991bbe1c0820900ce024c27d86ef0e3a144c23d851d12b200844b48179040634141b691428ddf0e042638208870333bc1de92e90e621c8403383bb084e0fac322870084130824010838112921bbc104837f00410e0610483808ddf14041a3833c84131bbc104833d0ec9082610489510f3214744a447998dde0cf2104c6ef04120cf44a44209919a0db43a2856b0aca15742b786ef115a082427d8025077600541e0812b02323b3c965851312891dc626a894e8ddf4e4c03882c3111919e65f3849708fe3ca22a8c1eb02d903de26980f68a0313444a7433d8a6e15bc2ae856b0aca1dd426988ac80cf019c1dd83bf0679019e280806687230d941b683470041025e1c8839701b6239a033c09700ce13144ae4501812e14042a882bb11cd154616280da8a431844309893b1962239a280c4c500cd0b0616482c101b600844508b4b11dd025e0338097098e0734377444d87760ef490d844c80cf019c66183bd078212f41dd83ed2616429207bc4d11179019e03389490ade15742b5856501ee22b426a894f039b4f2422e40f780ce252404bd2d7077615941de83bf085a48cc85183ea80cf019c16684fb0ade15742b5856509a61344456894f21b623ec0e688cd06fa025c07b8935272601c4446845106421f421bec365068e00841b689510ce20d1417c41cd89a2253c03382cd0ad615942ae856f09a622b4092834507160bda033c37d00ce073428088cd0a4225442b7855d0ad615942a8879927f200841b4890b0ee219e44564799929e13443b245518a4225442b7855d07760f042a8894f0cee199c7ac847f1e8115462b7855d0ad615943b8855111591dc626987658a3e25222a8c52112a213ec1dd83bd077e147c28d8949128a1b2c1f583ed085a171403885e5129643fc4464501839a0df428087750f321dc43b285508f33131429088d08ecb1d942628797898e25823bac4c5099222d23b8c4c512c51d961a3802106d21314468890f0cf3084c33c4501898e132428092330e3b147c46a4679824a200a2cdc70107d507360e684c7039a019c1be859b09a225222cdc71d0aa20db41c041cd80ce0df40e68679129e15443b28cff004115461dd83c10aa2166c79c8eef1c0212041768f408ecb0db438ec51d12a119e60e6837d0cf21c74010836d0322009400a877102561d943774771a46600841b6819112d2214c489476587760f042648e2d0ce222fa38ed06706860d04377c4c9117919e61be84690b370f0433c41cd80ce0df41e081cd0b3611a433cc55108fe125c7788e0705da3d622cdc4c50992258445a834700420d9c1b6890f0b36258a0e6c4fb0ade15742b58565129e252426988ad068e00840e6836706da242c4a8859b8dae1d4c338933a839b15ac2b2855d0ade134c456834700421d441dd83bd01ee24d42a8859b128a05e40e687648b3708141df83c117ea242c9798ba712a115461dd83c10a83120c24c8f3888d30eec1de83c11e7212a479b40f7877a0efc07b9355111903de16480f7129511761dd83bd089b42941f643ef87760ef40cf41cd889e067c4a5412d8bca0a72033c37d077a0efc1e091e725d212f46778cc30cf21c843948731025a07ac0f181f109f211340e6845d00ce1ee43da87c708d222f44ac89410a8223540ff81790f4223bc06d81cf07de25a22a0ccef198622f4269851f12c111a626884691986135445a45018a3e2272234d2e90e420ef41e09283097911761de83c1198633bc8f388a309aa24020e6c31f03990fbe6618cef07de22f4268851d11690fbe67784d509a614744b0438188f600821bec3c106fa11fc24c838105ea0bac6f9438186fa125c23f83bb078238b41748ef886fb0eec1e0837d1c5a0ba41dd83c11de6120477b437d87760f0417a82eb1be2120c779430584c20954723424b8d1a0c5a0edc52b0a5211a20e6c3ad15a9025e5a58020803b007461983bd1d120efc7468e8f086a00740e680d9016236ac019807b012e1dd43bd87dd0fb615441fe41cd877a3a241df8e8d1d1e10d400e81cd1116076c31686051d4616042e585e9107621043ee87d91fd60f120edc3bd1d120efc7468e8f086a24fc6de893b08f60b2401041cd877a0efc65880f7088a111c39181e523de21ea00ec3bb1d0600741d080db21ba070e1268ed0803b098401083c107763dd41df8f67077a3d949c9801d0aba15947858265049a0b141618f7d1da2426c86e924306060cdc19c8cb11dea429485c82cf0f663dac8b2913b0ffa10d422e88cb253a250a0bdce7504c635d20bac75f07550566902824d262904ce2c085e9203e20da061c7290e3e1b0205ece35091a3ed2057c7290e0d) (q (ReplayFast.packedGroup 6 0x6460ff902c8303441c93d41538862146c209414f8656054c41240ad829e02b2065c00318dd02b60ef80dd0302064413c937b0196231405682b91105032e0ef83f701ba08c415d82b91252220c0658919034638f41318d49006a3afc21a8ec28347037411982a1049a39420c8c19103be09e41a688c6832306040ef819102ee09e4482419183be06040c888c50532068c119833d10ca09e4482892306961b343a182050a1a1e3416088230bca14fc14d80dd04620e2447a823b1d821074762434b8466241449186cd0e863fb428082c0867b1e440ef81810322231414c81a3046609e4491938d1fd9068e14c81df0302068c0e8c2791252037414f93ae8347077c0c888c501ba068c15b89048347077c13c833d0706143c0d181d0867b077c0ff92d7114d07461188ec51cee445412881d11aed068e0bb81a30f16204c2718513123d0a660ef893104f30adc06e418183be03740c082b71261060611a823306b606040ef80dd0532077c119827906da0a4c06e82b90162220a13cc1df01ba0cf411d8278867b12cc06e82b711e909e60ef823504660d6c0c080dd04f20a6615b88c684f308c471e82331d5e0d2c14c8ec9067a3b1420d84211d823af42c38278867b08d4119835b03c20d7438f833d09f61434283854d12a50a66119923883bf077c14c44b3846a08c4119835d06b61ca494b44ab83c60eb214cc4b3053208c425586f3241914062f28093053512ce00d8013096601ca0e8c01b00260742259c34709650a66119829889574fe425544b3846a0d0448a87b0895708d41a183470fda0bda1c4c571046a157c2b682310ace2c141c48337067222ca1c4c23504622c142b8855f0ada159c861824b11650e1e09d93ea81bb03741188233204203741c491b9070e12cc255889508a224f2259c0dd046608c415681e51db21bcc8fc80dd237212cc44a82c3125112ce06e91b9058a2ce21c3c0dd23720e1c4ad82c7112112ae1c380dd071212cc255889089670e1c06e838908aa114c49c44ab889e2222234cb6b0d7910462898412856b07c415a438981aa18a4335438781ba48941188233055a079490e41d1a5ae01ca06ec1d10c0a4cfc058887901ba0b0c46f43858b8a41621c1c09326f50d3605c937a83a3037446f82c511d1037606e88f1070e053e119860d052903760a7834d11820e1410b917111d21d0406e846911b61b341c486f110c62e8c44f81df10f2081c1c181d111b24fe447684d502a50e2611985e501720a6a1a6c37f06990e0e0e888d917460c9c44f434d88d2236c366814f0466077c14a906110f217944728ca10c0a23a20e8c335046a08c418b83150e4207420a7c389063e0d0c1a08335113e23641a688c10232053a1a6c38307120d0444f834311da0d9423488db046a006c119801306d6230410b81df22e221e403988e90de601942da8d55069a35621c4c36508d2236c11a82f905ee0e24478836b11824fe42084389871224543f640dd846a199406e836505f20c7c06e83650cca08d417f834306820cd408b88d9029f227c09788ed06ca11a446d801b0466004c0ef887900e601940a787830f6a323c8f5834d049a34da0efc23303bd053e1038065029d037606e88c127f223b43338383a0ba23c206ec665046a12ac47884b3113e0e0c17c82ff063e0cd408b88d9025e45fc44f846911b6006c009887900e601945a780dc896712ac48a88f08957199411a84b3068612aa259c66711d912ae1bf82f888d308d4119836f08bb0d6c0f08d0306b911367658e7d04a235f219ec18d06790fbe11a823306f243321e0c1ff19d214343e092f31052052c0e643bf8e521c841b787ff06bd02763a4809c877b0e2c1804047802a011a0a9c681025e1e143db885102a6323c353811723f50eee34485ae817b3b3c4388e2d01790e4624b84811eed0e06249849108fa3de21bec5050a1e142c5954363840a080c10089b8867b08d411986e106c50b0628686f48147028c62942998c0a0a52033c68500cd08263af8946839b1d0c29f419f88c612cc0e99102828f1d2429d40f78dae0dec85a40db8cfe4be442f40978c1a4dfa033c463256900963aa919680431d84322401d8172027a00ac01d004200546618cef01ed00861de83c1002a12f40f1806725d21c842a68cc319de22d426a8960802b019c00a81472822036c012802112c633d40e6895d0a42067c3a081e1012e47244aa41cd87de051a010c0db00ce00540a39411004a234401083bb078233ec4aa84630a0a3ddc24b86711f71067e0338015028e504406d8521004a234401083bf078233d41c88741068a025c4aa91c909e207ac061807508d211fc7a9409781b6019c00a81472822025c01288d100420ef41e0846325f612ac7c64147802a019ca0680db0f2e008206dc4c500430094466801500ce15bc2ae83bf0782036c4a48225043e153401093e10e7a1c7c3ab8203129e13c44a88677128a0db42878667258a4b2a06dc025119a005403383bb0782140428580db028e3ddc24b8fb905ea0bb41be8f52828f0094466850b01b6140400a8067077611fc2408f8505ea0bb41be8f3c81b7019c1dd83c1033d009600a806707760f0464f80252412036c4a2894909fa051c0cfcfcb1c32120c7bb4147824a005206dc12500ce482464f83bb078213147e5895508c6385424a8f76804b) (ReplayFast.packedGroup 6 0x3c41f38c73095206f463686b918aa07bc3999249009231ea115c7ab000e14bc298867124c907be39281e90f56001c0de86b9075a1cb429981ef04562834176867106be28ac1b48a06845714bc29984d3065a2b920b4c14d13ae320a0a6c7ab000e496c07883e50846108420a83e9005a026c937859904560534002802f04a205a464e8cfd196e333c02685cb0aee01ec21a83b884a303c40318c391966332c67683d3086a210c3f0416981e21eac00383e924b60f942118421082a00b4937814d090600120a6c5330a6a2e745d48b91172a2e644c58b8e81e31eac003825101e22d4c0a68423167903c61288b6501e20c7c0fa81e902e21c9429785330e66222c1288b6524b611fc5b0414d84a205343d58169000d09460788267029b03c418f87ab000e1cdc0fa87250a5e14cc0f48733168e05c4605814d04a2228451486c508fe2fe421083e318ce2fec60184a924e1094660580f1063e07d40f481711136120c6024169882a2d644498b730b062d7207fc7ab083a001a078c0f101fe320c6678c0b0f56001c0b48b9d04a2105465b42518f56001c2c1842119f905a607f889f190503fe5b28c0b07860fb41e58251178103c60b480f101fe2ddc18486b904bd0c260fa852f0a6607a49d18a2881ff03fc24d8b4081ff49742408b6081e305a407880ff0f56001c39681f50e4a14bc29981e90a6228a40b5812505de0bcc2918c1d04d6094438386010c0e00b485c8c4481ff19940b480f10f56001c39687250a5e14c407f82ef0612049429187070842180430392b30f3b0fb42d085c6861305a4078852f0a6628a207fc0f103ea14bc29981e901fd07e62ad85c681ff05ac51440f1861203c460e925b0d720bcc602848308c903c63d5800701e20bcc44e84150846108466f8cc7175a160c68c40f1868a1eac00388970292120c4eb84230f3a22643d58007084610540fc81e90a6a1ae407f8cc719be03c4594489788ca1ae45f443098f56001c44b84810936105421188a106122dec5e88bcd0b062f22184c7ab0612001a450cc0524ba2eca44fc7ab0846001a44ec9d7112e324c5f4847f24ba33c244bc9d7092e12045e2925d18fd0c2692e8421199633b46598583173105a60f481f5112e045c0b481f903ea07a40f783091136120c630489b8e4a14bc299873324b6222a44bc1f903ea07a40f78bbd112e0c2244cc26b0059225e92e8c6117e6225c23f8c54912f1eac00384150842108c62c8c6b170e160c62e48958172148a449c7ab0842001a2f9c5f30c892246029924c911325ec4bb84cb12fd0fc61f88248859f31540fa8733063231348828be5059d1de62d083e08ee712a43b9425f805a026c11c877904be2d1a3d5c891111213ec396872511261c243d5848908fa0bd45ec47ab9122496c44487ab0e5a1c9427d88930e120bd45ea47ab9122496c3d548938c1a2222448c7250e5a13ec444860d0e092226444852f0a620df444884fd0a0629b2448c5310a5e0df4533850914c5223e27e85030a0a29b43008a6881ff33c45168caa81f714cc29880fb01fe11d4678488d80d6009a445c6c1145122261c584fb03d207bc55a48878a122762441c4d12179219650289e706d227a2431c77d10ad12ae43287c510c6203c0cf43bf866a0efc99583190e3e12aa43ec87d089e476c2628b0d144d21f626284d114322c3451047b180724672339c6730cda15ca301c7550c05011e1c580468c07180c3d8864490f7134426989fc90f348bc653487790ee171443c8a210996286243cc4cd174921de57d8a1d0b8a4efa43ac12502dd21a6056837f10d20372438c6d524a521a643482b7110521a615c80dc90bf1bc40b5405980ba0162427c5c30b7a15ca0c6c18d0dc20dd49824805842642ac0e0461781a6009a2fcc20f27010de61bc85f9050648f42b945678ace168c2d08061004d16a636a8706854b185c15241cd8d9613fc4178821039916962d182310b161ad480593fb0bbe15ca253c5a50b5105fe35484a7100a213a00ac01502fd012e00a804a8bf300542fc45b9802a16e242bc0152395214e00a8b00906f005451146dd802a1b722bcc0150af117de00a85f6900700549ef47ff802a46023ecc01527dd1a1e00a86868f9f005463147c3802a453a3e0c01527a51efe00a934c8f7700549b547b9802a41423dac01527051ec600a936e8f43005498c4621802a18823ccc015182d1e5e00a8bee8f27005481340c7802a031a3c5c01523e11e0e00a91588efb005483c4775802a3f7a3b8c015216102ae00a80aa8ecb00548624287802a0a1a3afc01515491c7600a904e8e03005481e46f5802a3f8a378c0151fc1193600a8fe4804f00540134573802a15ca07ec8d7012103e607e864d01f10e163ad838482a7054c2164299840a0a6213cc74904f10e4624983908ddf00ac558466b81064d420efc57103bd172660789e48b371d8c3634515842214522c3c52f0b91145e09e85168adf061c9f4456d8ea24c922b5c3792765000e0018bce8acb000c63c455f80062d6a2aec00319a915360018cd08a97000c62d453b80063002290c003172514060018cd889c7000c65644b3800633221c1c00319b90d360018c948697000c666433d802a0a7c06e90de864f0c9c957432b86d61e4a160c20f0ef90a663a1919a84f30cac96041df8d223ff20d1c49b2589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e023b6ce471d1201f474645cf89ae1db21e9c3d3086a1fea03ec5cf00fa10d491a83d292731bc401380ff02d924de5188a1091fb21944f945fd8736097c17f45f18be217f438088fc926b222418c493391124522498c1f11821233612f88cc925f07c42f782b2925b17bc0b54929806a329c88249258a264502491c5132515178e2f185729243098c12b8e48923f1d54363491d997604fc32f491b8dbe1b6c427491993f24d8454b49178e8e1aaa27fc7490e7e2cc204ac0950a1a13fc53249158e621c8c36049139d062d8c2458e9891cf1684a05414d829a239a488c73503e61302487c5e30af1242e394890a921b1a1c35e490b8bc62222370c6e12475242621684310812148a483c445096924162d785729207101c7f3469d9b8a1a746e3490184da09546a748ff8cb2090a47ec88901f523c61cf82af0e1a015c47848fb80ae09220dac017036923e618d82e3063923de33992b086131d4c18448f5854e0c72479c337229123c60fa824891df4b9412448ed844e0d2418780f091d7397c72d84351cb923a624f84a31d51239e36d8572836b00340da4693955e1a4c2b944af895e051a472c6f127b1238e56f8a0b25222b5a024c04909a6132457245f9841e17e438a8c96910f13f444348df841625ca253c39f094e40da46dc6dd262d1b4e2b486d289cb139494548d9a516146421848d584ba4222469cdb30d3636d2468ca43085923361d68114919729c42848a6a9193126424d84951f09222634a86910ae520fe41f8888918f1b74462c5f709ed230e5ef8f7e9183175c2b948bf9d06376424f8e9e917b045419e48b9a6be2d2245ac08701ad22ce1d483ab116307948b74299931e26bc4ed829913c522b64568db8915f22ac3948bda8f8302b43aa87c10e0d22b607180df1ae11f3e0f681e50f9e0702320c0ad0eaa1ee4320452f847200ac12f83130a5e15ca455c67111531d4c38341b58032200a0d5c1b5035603c2453c46d0a451fee3fd845a85bf0b7c2b948a585b20be23bac0ad0ee9228e54a84d713f5228673884351cdd1e5e0b3815f01e118ae31587968eeb1dd41b044e18ffe03c2258c107004d12be4128821101e204c25784b10e2a074c270489f809e4aaa382c7530e021c120fbc1e703ee03d244ec08f052d226e14185e291331b7427848978e421cc4322489590a615ca449c99f056e26e2445c64d0979210e39a87270d8102260468089059d1cce34087328be718642f947e59cc6093475b47b3852e42b421747b19cbe093475a47ab84aa0984722479b90ca28aa2eec5dd08251dde36e84f680f70ae41618a7e806301ec0184773881613ca3b8c0f511ae0454063473b85c60a7239bc13d02291cce11d83291ff51cb61ce813901e11c9608f812706791c762bc92da877f0b441b783be8da742b42eb842c8137143c04d465b865e49ca32cc05b00ae03c2303c44f12f5174e0d280f08b4b035483d459989aa452a2c2c4d70e924a5480186088afb022c078405985524d2a002c00500b114d6002919c8a6700143d84531800a1692253c005094d12d600284b48a5f00142e944ed800a13b200ac005002911960028a8c834300140d04459800a4e721dcc00528090ed600291b28767001499943ad800a501a1cdc00527f50da6002879a86130014a0742cf800a4052155c0051945097e002865a84bb00148ee4251800a1dc2117c005233d08ae00282aa83f7001436941f5800a425a0f7c005140507a6002904a837b001438e4169800a402a0a6c005206503fe0028ff481f7001439d40f1800a07ea04dc73f25a9013615b82b91369012650884c5141900be9278676800f158c32c9135063900160248007000a00cc6204007805e00140038b7b24be2e72003c005000e30cc0178bb2800f0124078804d02ca1eac00385310a5e06ec21385230dca4974002809b08fe0984630409b800a00dc04d404d8f56001c298852f0376109c29186e5000a012401b804d013733f42c283b2809b00141e1852f0a6628a4338889c809300bc00288a108fe302a017c0050932128c2468d0124b6338a016c0532261002e1978ae4800b1eac00380490842012407883e50f56001c21184150136001464e8cfd173a32dc21a92450fba20ec2e580ff01e1001600584810016026c02487ab000e105407883e5000a1cdc39285330a6a32ac68c8cc7095210d41f4802d0c7e18c457e400b813601243d58007082a108c07883e5000a05346558d19175a331c67883b5086a01ec92e926b248a2fa462883e901f61fc4017822f005a002c026857c829b0124078814d24ba0fa424d8464829b026c02487ab000e105421180f100c633b46598c39173210d42e592450fba20ec07fc39b08b1026e0028cdf199e03fc04d8cca81ff00142408cde813749745e8849b199d01260248c82806343e4018877680932274002c0f103ea14bc29981e90a6a496c0a68c7f000a2e3407f8c77009205a404d83e718e606f4254816d18f610d457d822b09a22bfa0dec14d1905026e0a6816918aa00b412e809a82d301240a680f102ca320c4eb8bc480930534641852f0a6628a40a68005171a1eac003852f0a6219c444a40058126496c0a68c7f01e207d429785330e66320c0b48bc5000a0f9c639804914520bb40b282cf06321ecc88287e50ee630a2024c14d19061eac003925b18fe) (ReplayFast.packedGroup 6 0x21a20fac23903e9103e0ff840e88d311a405643b5873e0ed2524c2c514911e9e2c087a6828b051465347b98222504a2e8c36b23750da62e883688f174c0c3c5476d815a1ee203ec07d18661db216fc60505bd241e19989bc91cb003c834431783c645c216fc02110d2180c18b418581060a2c60f8027030a0b7a464c8e511922f8a472cf7b1f02128470b407d9dca3d9c7688f6500fa3daa43bc8771bee120c784441198460a0c97343178c860fa41f385c10b76171418b92d700de01ac208802d14e623940b2816702be241a3b6ce550eda3a3a483c02110d22ebc1d98027063e4f3c5808b29052a241c17f86770caa15a408a81850511241e010886905b6043c3b290ad120d2ca69e78365051601d4594841d0a4615bc2f14b29965230cc45f88e90922376a594cb29038623241268e6c9653378c76a4b0190d20ecc013838b0ffe0a5425a82df14ce4d2c22248e594e6190c18b806b00de0fa4010886911ca05840ad811f004e4cd41d987270c89239658082950c8617042e28931015223922f1c02110d2178a472cbaf004221a4013893903c22394594867705f92ca6175811301792c0632185c10b8a008443480830516009c08f8afd85ee2dfc1804ac78ec64252539c297053a190c2088a1987d223b2209c337226d104632183e7112e0c5c035806f07d217042dd802110d2187c2d28793003e04d420881651432214c8108fff0ae607b416d811508e2195420982ff051610b250cc3170c86225c20883372209104630f806b00de1e4c010886908222466882871b9ffe178639289308823007c3c543178c86170401088690e360c5c41586190eca0dfc8b8829d052a078441c8c1e862f0c5c321871b005a0fa41f385c5112e0084434834910b2104401c8073002e006496d87e50bc21d84876941f0a26428423a87b110ef11fc24c8df88bc3190c1f3871b005a0c5c2e2834910b21f940108869082200e444b8073002e4b6c8c6883f10ee1eac16182b908a22a02208c643062e1c6c1f482970bc21d84a0f90010c8a1864216808f08211786321802d0b8a0d2442c87e50b62018c01085e1107e0b0c15c8a73123227d42c28a848bc3190c1f483e7112e008426084bb03d6078c0f881f30a6a41ec007842d0bc210c218bcc71062d24ee1268de709463b720e1c1c31d050c5e321871b005a0fa41f385c1112e0084434831712761d842a7864503c627143b2493b994e286449d8039051601cc8d482e705ca258a50cc39d052a0a5c9b688f9007207ac29a493b853a23b61ba8357976a10b218bc643073a00b41f485c10b76225c0108317063607ac0f185330a6a0a5c1ab86d3158d1c6e32183e907ce17042dd85c5112e4f3c01088690b0e187c0da859b0b4a01cc01c8297053a09fc2b9871b1ffe07c426088f90692216451487e48e3706d40398039052e09fc01d800f073e441415388ed194e0b5417e865514521c6c1308c5691db4d1c47687e7927610b22ecc657143100863418605267a0fa405887e7222a1d848008021165a03149c885130bb12b961318d8a95c70c6498186f48fcf02c43f34935926a08c418a4ad59ce609947a64a97804e031c07e47e78d064cf430287e726162b5444b831d0632168c46b9135223209f454b933f07d20a741778ae30e6e0f9c2e091d50ae611c4209939095c72b5498587e7112e0c742d1894b226a446413e806d10052b560588ad495af358c1318e5e86af0a5c1ab829c95ab2b5430282350fce4c2c07988970c860c6c0168053223209f4036878a95ab181439d4a21865e0cb45104937926e0cb41998aee956b099478f4ab1a11a13e23e1d3030f8522ae1c688aa86c3395c1318d5a85bf02b416f8360955f3adc12b8d649557043c07847e781621f9a015c02b04ae2d32552c2d906b91f9e3f3933c952f09fc88c4a03940600aa3f3c6050d0644143f392cf0b8a0f9c44b930b098228a44ec46bf8eb61afa51eca4f065228f2546c03507d529fe3748c3a94e31d1493b884a8fcf4cf403887e685bf0a0c16f835e94cf2ed441c90ac94cb193425f45e38eca178a52cc08b051104fe33f8ae28047008c09f4a3181624df2466c1f711ae23323f3c6930fce0d22516cc2305fd28ae1318ea68d27171434140fb8d2603ea2dcc75b0b7117c61ce87550be21912511ca071a72095c71d4a198caa0452507c61f0b4d281e126826304c2351a502c2310e5222240f74a03849a2fc23d8ce59049a3aca3d5c7ab0f6127f62e0857293e74c2c07a831d018a08d4169802693cf365c1318e9e924324846a8824d1a85279613882651a81276618287e493af35941318e62938f1b5407d46478eaa191c30087098e561c222ccc1ff0b31270e0908129004d262e69d8c331add243e394890e92ef049c08f802692d3195c3b241f5805607d243cc8791609259e2d690e10cd215cc235852292b30f741ef88c692a317dc279488f911e0df44ac895092cb07ac04886f492c70bfc4b0c477017925766b38f3104d639924adca0f1422283450b819d13d125662848a6692af03fc095495585a223ca4a8c88f06fa298a4a7c39b0ced0ee61dc940b0ae5252e30f93ba929337bc77684a11dd5251627e8a6692874ff480b49418dea1bc41a4493f994e28a249ec5570ac619da49dc41309d610c23fdc08d0bee104a3ebc7d720a5116e21a845b17fa)) (q (ReplayFast.packedGroup 6 0x32fa140c03505be00f41f492b108564c2c9f588d70b2229cc2ca913b223a09ec343890d051a2dbc38f8417084213dc2d7810502ae29041628b37050209947de45af80920b140ab888f1cee09947b0456f834638ac708442b91ca00444018b5083ef2bb45348a2f24fa2cc2062c2c5137101f603e80c500f20bbc14985d7015a00ec01a833903ee235c1f58047220a213c41c8a7f02564cdc0648b17264203fa062c07d05de02b4172803b006a01e41a182df11ca00445a88073216e200c30580510e621c8c395877d27d6198c850847521da146c0628a57038630cc24e8ea484433cec6198e7480fb01f40368069006a01e416f81f707d60da435d8221015a0a4c17f884f05b617f4013827d195e18aa110c079067200d41f5910526164fac16f81f706d201b403493c906861794146838b06ea0e3487793a103a215b4427822105ae258452b42d7a74213142698049056e27da110c523083615bc54b40f5919230cca0188e91bbd01f603c82df0bf6182c01a833907d616f4882807d05fe4b9c05e407d86860fac35d8b51051a0ab40f281f10c924fac062807d083610aa063cc33117d0316051804909a627aa04ac5bd009501e604a80790c96025403c822123da0b7c2d786f300da235c07a837f20aa031c062871f05ae30ea2d7c095066a00d42d74a579ef630cc74f45af812a01e48f6922906fe415439087230b5e02b411088d701ea031452b8c3a80f3025403c837f168a20448508a9a929b25349db4a9b86022da417b4a579072012a500d1e92039228e4c7829906d626ba3c2c8a305760b1c4d246ab89fe2c0452486ab114614343c248a393c60ae454e46ab8d561e1654a82b913b51aae9a7853f104a1e143db885111461aac5008a2704b24802524ca57131e114453448a3a3ca478a117c999114632fa03cc0950c1a182c01a837f00220e6416f8a4921464bdc1f4856300f2112c22281ed03ca100c11784790cee02f203cc5630b460fa416f92f70b62418419a801111ca018c33b8b2900f22a6a594c37110060b8401d82fe95373b5c4f0c8a31333266415d82c71345266654d82b913c1228e45182bb058e26644cf8993251e25b203cc9c91602228c0e18c3300f2276c4d4858512f92c0615d82c71332113c4cf48a3916e0ae44514aa59ed630cc7474a91907e3b5a524c09506fe00d41f5803d00e6014c028809520c2004447288691522502c5244a91809632ec524ca29197d280e310844a92cf1df4159496192c20aec1628967146d25864b089cd056e143c54e49f38f2a1e4a4e6c2b71475259e15d850f150d25865098a4d15ea2b040ff81190a1e0caa0c5d06b03e9036661993a6812b0b7c04a818b07d2036442c89610b124bdc85185a3162e4c2c47385630fca2a442d98c270a2611cc33c496181b2216416f818b2146168c04a87e505be0e7605184d51825036616f818b2146168c2cf858925ee025418d81f1261603620c5c095073a062c42c861b203a1b8e985922910e603245968a2883172a341ce84210b664c2c04a92e503160c5418d82350d2a012a0c5c42125ca0f94653803d0b220b7c1188053009618342fd86950ece24d43c581f505a211dc0c586e292b7481c5968721018a1e2a4a7d22b00a648a406482b0927f3f741f5445b847e15ca1ceca8d007a01cc02980950c3508b642b8b50828b0cbc4e4409585be0d241ce8095214616241b483e90b460514116930b24160b9c1728960845b0b7c04a83490b12428c2d1839d06d205142cf83e925ee08b45a8892f24160b9c4b04095812a0d2422d8223165a19242a4804f01921c84210893e929340449a08878927f01b41f5922f13e5116e04a82df151a00f421080730a8e014c027872301b30acc5a840118022427a04ac349073a0b7c06c80ad012a163c17382930bae22248d4860d0ece24fc985831d2796253a1c4cf5f1c1212847ad409588b6036405685fb0692182c444860d07120c7c16f8063052600d4653806d151a235c9858047082e10849aa8949022e0b9499b831d09e64f2c4ad9147274202541328fc31f7a121c7d94095966e025474f495b820a055c52082c50ada4f3480c895a9293354c65f445b81b202b42fd83490c162224472822d12ce354c16882d5187615cc31380350b5d0e261a487a9151903661a482df051a0bc417182ef071217ec3058967151a0f9420b93550842036422d829f139a09947e189491f361e8c718445ba74227341328fa112923e6c7c88a4908b5259e4348889235224fe039803d151910ae4e68c3311910e261ba838d07160b8c1788349071210ac3d483490712182c2fd8889051a24fc98583eb11f213b691785ad030110ae1a4860b0bf622248d482df0ece239411380730f52004421584ed26b620fe93a82c7107d13b6395860b0bf6222418781f5277608ac025818f0cc611ac514442b86922224514935b11120e74653901110f24fb42768967085524fe1a48035194d1ea61f2893e845b42dc501411b845a1ea408d4a0586fe0d22501c8e5007601cc3e182e52351025629b80948957140c25540fd818a03f231ec721140918ae31e862a800f19840034857a44a215a429c55910a51d7e539875e805748dc01546db8db62a92441d237140513fe3a384fe8ee70814822418b83161dca36cc749110515be36c856e946328c44344a73a372) (ReplayFast.packedGroup 6 0x2a440e189d9060a2c0417380b914920884619841f1bb20a540c9828919ee11e20c4c007085603b42748007085603b402a83e70312078c9f581e5000e00e4039805300aa0b7c1f4863716a20ab414589628857001c0588007075e01541f38189000e00e4039805127d614d400883e9017a11d427784e708520a444b14189800e0624076842b09d306bc8504479907e266454883050d550eae19a83aa8857001c0c480ed0022015416f809507d210ac84480bc8857001c01c80ed00e6014c008805505be025438780a107ce0fa496d888b0e3a1c8439884790b1210ac401847b13320e740e1887112761e143338ea483671c8c2a34189800e06cc0c480ff00d20ebe32590a08313001c0588007007200440d9805505be02541f383e90312235405e40a181422392117c5f709f102ae29f8455143d01a603480aa8313329c95684e9140a0ebc17f87210e3e0b840c492da841302b40dc87ec836707b4075853280ab08bc0d98055041206cc1a1805483670b7c02a8869000e00e42158b510c4e188c47b41a9836606a407844e5909248ba02ac055045f02c40034055800e00e403980530c3601541f284e508f6001c01c8073009e014c47282df0832227c0318335045d1396003803900e6014c30d80070072015416f83c709c918ae398890a87571f0c39083aa88bb278c59884511625015600380b100a9042e0858aaa82ab14340aa441f800e00e4039804f00a6018c2f2860d051e107c156845d113e266458087850d56292410088a2845f21a41178cbf056618ac41f4055800e00e4039805507d5192e01c81a5035e14d2319c75d0e2118ae39892da8c0f08fc02545fd8eb2271a2d9d28b052d16be1378b4282ab055410590f08adb2ad472f453f92fa181c4ba44f7888e11148ea81e503e24d12274c34925590ee689083b889cb01cc029805110d20d244e2828088d32c84132824d1d8d116e48880fa874b4a6c514439da3b60b1c15d835990f6267a1abcc3d23a907de1ac8c4305c1074613f845a80f31a343c5406d8ac2156436940478d2a44d2003c00700da0824023800707ca0fa40368c2f007a0b7c0e8842b09ca4f240248a0080db011c01e83e9000e01b40fb864b00e6014c4a6406d808e0fa4003807905be01b47d180c9203901b616f804707ca0fa40038079073a4c2c03688590c66476c9038a530e4213045dc84d5098e289a0fbc04707d2001c1d887a903ee186a11bc8e525b507de01e80530dc601ca064c7190e2501b60348047007a001c4ad87a8808f001c0238723128e0b7c03c8007008e2a3401a873101924c2c2608723240e16742d8806d00d24cfc398829d052e0d5c2ed827d0f1607dc339891483ef28a442c8b0a81930b7c4728b510c52188c218892509ee15144ec4047808e01e460c404785be07440238035261601a403683eb000e01e414e829706ca0d5c13f827d01922c5c3c98b2d220a24a41698525126a28a42c5823705fa045c41b82611225011e01a83eb00f20b7c5a8842b073e47549bf8297086210b401d81f9251613a405e8169012a0fe2003c079000e0bc414e400780f20e94003834306720c7c03c853f07d24ac424282df007a10ac01a83e903a2018c9e484e51156011c0248fa303ee15b42d9917b0b5e11a48a381568b6727bc93c8a128b5f47948bd91131499012602482c50b2b16549da8a2e8b2b1324624457b9efa38c42518fc28a7f02f454680070672441403c829d052e0d5c8e381f889ef028c269857b018b0b1c06244e58d164fac96d930b11c91216394871f0d7911a64e68a4c800f01e4003829c84471cc439586630c4106864688430800f068417782e306ca0c7c03c82df08d20fa401e82d726164cfc1bf8a0507160dd41c6829710f209d45da842f090a13ec7d184e50446001a272d3a113da15b429f903510422b0457a916114991216985803d1452088c2d980078ee2001c8864469834201e41abc37506ae0a5a16bc37f16a1068653982ef00f20b7c0d0806900da03248f6834905ae4c2c596838d052e2b4413f8767004e0f1c44488f90a8a08fc466857285af00d40d091ed069201b40348a7305de0b8c03c88d723aa0a5c56880270e6e07e621684e50861068617181f9007a068450241f9806a0bbc178807907160e3414b91d5085a10c44918a430179068600888e500e6200c39891a881fb249421840958ac607e203ec4851f6901e603c807d04120b7c01a81d1012a16441f4803d185e1b0c83a842b084219b42fd841700964f2403488d70d0e0eec27b80fd051a00d498593eb185e0b7c10481d10d8619b402583bb008e19c40d09229228e16bc50041a1847e0b5c50040fd929e03f43c5409585be01e403e820903a200d41f585bd034201e401a83eb0b7a0b7c03e820903a2245423493c9261602549f592e5220a2c5c16b89d888d321a4215804b00760bf433080bc834319b4025407d80f2179416f831f06720d0c01a807d0cca1adc35886b90b1e19c433682f105e611a402583eb007a108420b8547003a0a04985935527d61654149827b03421b242fe810502ae29041628b37279a09942278fa08bfb27b402482c502ae29c45698a351662434c537428196a21df4215407d80f20d0c16f807d07d200f4958842b279200d403c807d05be0d0c01e83e9256210ac98593eb06720a042cad22905ae))) (q (q (ReplayFast.packedGroup 6 0x158c3bb493b89da24ea4a2c157158a0b1c4c2493f80ca27e249dc75f0ac6060245ec2ad03da07c445e492983da07940e04925855e1d7c15687310e560cf4083935892470cf4386432b865626ba227c44f08aa26ca489c45315b514fe29f8a1d08a628ba488c4ff0e861d3459a4617819e185a486c44f131122fe90583488d0b4d3c55d8685164506c674c848b1d49069e0d881a701e10eb6488890c8723219426a80ec848f1bd418e4195832a37220c5c18b048d0e061d6908c80fb0e441c0807d093a22fa03ec38100fa3e0246dc687109e16f446d4911922212442498f4092233d7c24e8f3a81f704ec25f872101f5197692a93410cb90e4665483911f0a11fc7dc490d9eb63d8c24b8f3c8cbb0d741ad865d2519242e0c184f2920f29b42818a628fef00343fb40fb8e521cc407d4901868a001a46bca49131a114c52a47358e521cc439a80fa91930cdc00348bf890e3dd2402ce771ba2065c6d445e9a20a24fa2bec2d112aa1ca41ae402b94422b7c199802a878b0f142f4427384ce09cc753436f8afa20121a3c36f068d22b636e84f890ef28f41978321147d213634f86a11b951db63b090a881bf037c80646a38e921a8a3adc8ad01c6039469047018eaa1db432246d38de20182345c41d16e115f605980a50de2424a043c0870af919e621888c90859029e05a80a70de1180e69784a31b390f1680f83c4898307c44b2442b841e08144b543d3909a1a8a005c6050016190a10cc02110d21c049dc400b8b8a002c3b0802110d20ec4301858d0a9e4b5c10c81e30c8a216497287648433180c1f1858d00161d8401088690a9e4b5c2dd81e103c6086444b86c70c8a13043b283d325ca42121e9c7610a8e1b1c21183b10c5a342c20a851308563adc78e8f111e2a2fac1e9442b850e00843ad82c3056e10ac4ce89a3134a260c261899a8c07002c8c3860300160ec42a792d703c6225c42c86ab0635180e2e0800b0ec22a2444b92d70be640048af802110d21d941f686030dd203f401f92eb123a00643bc460380162a248c386ab0d160084434876510ee195436945b98cf23cba274c3ad08e50d861cd83f883cf079c196890683cf25cc197897e80572884505400b8ee216e401587710b4605bc0f3883f024e235c2c683e309d241ec1b0906d0eb600844348603112e05bc5838171042607f408b8ac7090a223c46c889f001622fc263914914d62ccc56782cd25e923f63c7888f1ab6039477f4361805641b43b885a311ae16340b7875b004221a43018897160e05c410988fd22920ba41b089d691fb00ac83687710b46235c2c6816f0eb600844348603024e079c2748b0702e2084c41f82452212275c1b088f785162b5c83b888f911e273c26389dc86c32b1c3c7836091af170446b48e98c3e27ca46bc771005620fc46b92e30d560746010886903a2442246bd1770ee1222e14193728f1f290426880ec8eeb2d9c013475b804221a41ba88390eea0a0c2b9468b92022aba2dfc2f9186e0c02015c5c5005516e62df802110d216e43ad878f112e1914842930d12d21b02015c02b090913a60108869028613a430f868b0e4212dc445468b82861a2c7ee861f0f2a235a46cc26104da34fa1acc0b7008900ae5b69251145216ec010802b07c6225c260868b03e23ffc16182b706b100ae5b6802b145217040108869112e180c1f688d908621dc49a388d109d123661eb83df10d202dc05c80a9044e009c3268a650f1604440118fdd10a612d2445c88b194e050c13f87108d17329c34548d78f16007c3c948d38c3e215a466c1f1161923262018522917f002c55c84c715dd002e0058b1e913f114426884c515fd223e26884c513a5222e2b98579075a12ea432c86511fa285c1b38a0881db2914076487d9e321a6c78d487b843a1efa424c13b194e502c12441f387c610b20f3c1e703e605c241fc1e52201200e7528e9f090e3a623f6d3ff0ee11ea61378d98890b275c242826d13ad1e6e22580d322611dc65118a0724c11d6683b8db08da71b4c6fb849b1e1d1cde2c690b88e27222418d47118b462be2371d30d21091b4e24b84991bfd1b262c585c68d7b213c2ed85df02d11ade65384ee8d6313941f9410b82160b82355d22f07d91a2e93184c08cc703fc97546298c52428a325c8d31b6d18a62d083ec8c47078c85945338cb244c2277cfdd24c64faa274d0111fba12ec25e85ab24c512161308d4082871754121922f048a050ca0544798c42111222ec37d0a122512076c0ed15860dac57b41a18ce21214455415382a60682215c287148a131c26a879a883f128c74b43af8902126c6eb43ab9482055c22a898481b303649d2430588ba0b7e16f89df08a62c3a16fc44f08aa272a16bc4950926389a143c287098e132450a428795d2135450642819d3237642478ea4836f134c43e41ad8d7a0eb442741939d0e3a0c2408e808313042c14340ed948a293a075c8d908590386314935681430f640704055836e06b4078400780aa001c16f80b100d30e7c1cc8b5080ab001c02a80b110d101560038055014203b407580ff00d1028602a83af000d015600380b1031201542c5800705be00e405086370cda0a02050c007007201cc027805300aa162c05082df07ce1c3c04a871d1406259c140806300aa001c16f8039014201cc02982d7075611ec4f0870f07d2) (ReplayFast.packedGroup 6 0x176003860b09ee18342f28869052622241e4841700ba085c23d887d066a12f40ac8a29241a171c04a83e30b3e0b5c1d2845b047e44941ce44bda0ca464a10bc05d1112008c43e405d800e182c27b85fb10d23f4c451907d1932085c39184bd0566017483283f29147008c27744f7884212ea1cec39d0f0a2fac27b88a30576260c5db899e9113182c00384ba910f11e422382db0c2d0c6e05c92ea856b0b54444831b0efa0ad21edc3db0c51197e23c84470cbe185a43ec3c91ad11e7608986610f39200e85c89e08f9f292446b84551492243446b41c78ffe071a3e1cdf51e02065c6d644c189820c623d1c497276110ae105842a8f3f158c348930c8f3b0cf439ac77d0e1919763ca823d0e621f0a31dc06f1119189639087348b23001c5f6456f8cce304a277cbed21721dc225dc79d07e90f7613d865c87b3083c96843b990fa3c521d7c7470c750e261978329134d0b5e1ee84ba85334e144c289b106ce264210acf4b1e9e121c7a341b3875e3a742418dde83030f64312844482430b249b2402383020114210802327ce048400e860d084a105c4808339068a16442f28b5106ae06cc1468375042a2d442de83c907c60b5c024421596a20a7c5f58299042906ce0118b51008a1084090801d0c1a109419c8cc5128a06cc11f829285af13bc4ef41b38ade0e220c0c02302424ac4070c045084216442fd860d084a240419c85e516a203841469193055d038619c8b5106ae4f9c4348687003a24041a28cc5128a1d6c3d1829907920fcc0248fdd07ba0602011c0450842048400e8023066e183407081670a921d9c0af83e507d217ec212841710d216442f28b5118260a7c1cf835707721e7c146837503660c1433386fb0532038c6e341b3842a0b5c0d9479f98262d4400e8cc5128a0e2437dd0cb089f0b0c4474299928a0a64162844f018908fe13d8a2c81c3008c0228591047e419497b80e0847f060c01141b39f561a6c7d3402390d201142c88417084a17ec1a488890f3e0a3401188f907921302011c007024201143cf828d06920f2420b87370b2217ec43488890c1a10842128b511826028c11e823f09aa231c1f9829f12761bec01181b28f3f01142c8812107921e7a224c449245e25323d1cf4d04e235c23cfc34910d2354c17f82d505a6218c5a8472f8c423f9a0d9c1b30f251bee5f581291f7e3a7c7178ee90f463e6237bcac5170908b67178fbf091e3ec2090c22d008a1644090834520ca4bdc0b280e181c22d4225ec969052508b6090816503070fcc19b8fdd2419048602285910c1a105c212842102420f8c25e93d7045a0bbc0c142dd80922fac09489e6830721a47ea93eb0306242c003804917d6200c09482631b2d08b6022842105ba0a341728fd5045912f6022804302420f8c003842102564cdc3fb9399020612f411693e706724ffc326422da146419445f412185de04820c1d2590306251a090c0450842109420b86f70526010c397800707e64ac409086fb04591cbe02285910842109420b85fb0dee21a416e8349051a0b944448fd31faa0c7437d844721322d44146879512b51bee146922f00be256a37bc00700864cdc1b4c6b1241904a644389d48123151c4588548808b01141b4800702ca16241f38901068201c4037870f2146419497b872f05ce02440948b508123162437b86fb01220aaa397c3690b12011448092f720ca001c03883410e5e0a3446d472f808a0da4003815f1202428c473816512c51ba65d1800686d30da41f546298c2e112a2bcc5f7115914ce13e89d688b71ba499b8a64889b009c30b890286d300d402240cd819a26ea0c0c85700462622094c2b310ae07b40f88c2102290246434839f0e5e1e7c22d899c80e301c4003405d8f9e0cd46064045808a4f5c02e4045a67a0fd402286b90c510116434805d02521134022847b16a10116146829107ea16f402e8589073e0da402583ed0fde4f9c177818103c2079420d8045012214ca226c05d20c22d4402e860d02524eac83087ef03ca0ab413d8945089a08844c5849702e5069e2bc91cc80bb017405883f5034e18dc31441a780ba0a44056828f07ea16242fd80a9016e04a435985bd109e069c5a849e1a5ee236e1578b508a6715e448e432b8656292227bc97d057625b21d6c257049a34fa02ec05d068604a2079cbb509ed033622789b880bb04a41a280f30a660fd409486b300ba0a34177804510d20fd42c48b5110a61d7c06683ec80bb0fd42c4860d025214cc35c85fb075a21a442782930d662d4413e87cf056601748e9891d0c9b01240ac43ad85260eb413d8b50875b21a44a282210d7230241d6804905ca236c2914533a75604a631483f481c30acc392913880bb1f3c1cf83ed0252038402e896112c504a60118129008a32ea245cd9d0916364a115c5ef045614ca0d3c3ed123a0602094c1290c9a069a369c6d3004d0336156893b019a24724efc75f0cbe275e19e82ac93970b1c4e549d593be140c4ea48cb9196142c2878b3293a709c41328d42939b11cc05e49cb857228ea353c7490d4d271e16382b9152926767e684c7151d262681b82b292eb09c41328d3c92d3071c8408a5892b70a3c154895b03912596154922e92c3069c3fb495b824204a43c9494f814a02cc0134783814a02cc109878310bd2536223844501a64eb24a3d08d24b2)) (q (ReplayFast.packedGroup 6 0x1a627b80690e721c9c52e470989ee2d421c9c4f710d21e0a16ec2dd18ad02960b784f710d2084c0b6806f0de22d2c5a88023014a326a06dc39301b51c1e16a879e8ddf03144ed46dba30a216a367c0230b1d1afe049829c8b1f19c42c788ae81b71b3c29480da8d6304c40ff85050bea046488f46ad915a07b41598bf514b11aae464909a8a4b0ce429246a189ee008a1e2c58107891a7e03880228cb319649ff46638d9a0dac356417da2fa135c980411d823a05f2057c721015d163e056858e8ca7008c14e46278dfa1be433882ab0b8d0e3e30680b9071d182e13f88f084a74a6c4e6424f84a622ec12745d797161a8434f8eac85bb175c24c82dc8baf3a042418dd28973175c25c4607945205622fdc60717961a1a2fac179221d06ee0dd866289730f5c07784b90895075633f86cb08c647f4406880f102a20c40ea91028baf0f5c2d7c7230e624a122d6c77907e9163e3ec88a88af3245497b456d8e461c2228ac66726024aa2086d089211a04340b644e58042008a06bc04f01ad0eee0f683ba89831c845ee44bd884a108c38540319f8200c46e241b18e461cac3834193897a06c40c943ad875a353218ac1351755011e18a8047229100c60188ea0897b1e8c0c9403180623e6a253c4811b01123e7cb8e9b1b86160c7dd448d8462017c013427384e625721f8cff707e10a8672982a11c8911fe8fb8f3504ca39a220dc62b11e5093e12782528483274c12043f18db615ca1e6cf931f1e123c710424f9d4e093c76f42fb8a2a0bea1bec51506fa081c4dc43bb83e2045430b43a9805a1aaa1bec51505f628421b4c42b079905ce0b98d3d049a352a1aac0230c850cae4ba8d84819b03348fa845512250bee10788de85af129c15941418e622c1418e81411631085e52d8a6d08a226420c5c165000d01d603f80d680bb003400c83da8097257c4f4402380ea085c2de802300ba0a3443485fb009616f42e2886906fe062c339891511b5062e339891503150ac646c8ad6842f01d42c4805d051a0dfc30288028317062c34887108317062c388870d03e24b920c5d31b210901d630688690046062c02e82d7000e17ec037806b05220a3454683e5082e30bc91686c30ce60eec3da82eb00ea085c0f282b0856b16bc2b6418b85ae001c0c5940d08422a320c5c05d06ea0dfc16b860500460a3443487670c1617ec003806f00d6220c30d82b507ca105c21088490316178417d870c831748a40c5893308ee254215ac3eb0bd248bc15a8b3a85f71df497182b085af008c5f6429385722a12147c06b10bd09065158d9e80470174178805d0c0a0dfc01140458c0a011202ec60d00b9085e34684c081c30df410b405d8bf60384302805d0b1e21a419582fb051e105c210842507920a4c1aa8369281a090402586730ece0b5c30d4241a7b60d54149827b0ac624f431390d520ea178488b887d0efe09043c9811f186a28044a2848308fa382a1b4c05d01c218142fd8869065616421aac6370cee24f45bf835505ed0a3e17d886900ba18142fd832b01c2163c1d4866d0ce60da42f0828f10f90ea6434805d0c0a17ec19580e10b1e19dc49e836925c60fc430d436980ba21a430285fb0656001c1fa4355968a48441d488b30fee078c47742fb90d2017430285fb05f60cae195866d109d0cae49e90a285f7181417d863716a10bee070805d0b1e19dc49e8b7f0f3e091430d42dd88fe375a147c5ad07d5038602e8605008a109414985d705e6108420b858f10d20a3c35c8901068619b41f98edb01c10a3e33b8c21012a0a3c16e940d0a92001c1a481e30d62271216ec2f3003a308433b8095051e194c14982e70ece0b5c5a8885b128a11a216bc23908924264377428f8682001c1b4425f9c463dac2468f9c842b1cfc16b405d8c0a01720e5c04d1335048e1088c9680fb05dc1aa405d8246109403e805d1746008c1e4829305f20c0410a806b039612c210ac07d00ba2e8c011860b09dd048e03e860b00ba011425d806f00d6048c180921110d2047c01381cb84fa2d42091c07d00ba182c25d806f008a48440e5812305f5072e03e805d0c1612ec035806f10d2047c01380a9052501f6302807c82eb09941388d2480fb01f431b802280fb183403e8300824721a45a8879d017901f648a88690bea05d417c810700fa00fc147857880fb0be420d93e70d8616f42c48843122a21a42fa811702ea179414985d7097a4b9c12f82d90e7a01f420b83e907c6010c222889903960b740918b51128a09f43ad82150f7e04a4066830503fa0b14195441b90d217d42fd86c30c16108420d84e48af3248c5a844e590d216f4343920f02ea0be497384e5000e01bc03593670af2148a272c91507da13945a88989119a0aca2ffc2a7116917d62ff85f50b8a1a1c35f47798ef20fb2303c75d0d8909ce1398d9f04d2350a15ac60b0bf60ad416a8606911322b429141c78a1e1f3a091c21302463f540e3806b02e107de26884c714bd022e04581f680f30ce403c487d94e6259a429c0d323291b9e29b89108bfb1b7c4454399873217f21b9c373180d14be539885289ef01c499e44b1846a12c225ec2331181117639f86e6830b08cc0c2445b8dba2ac21f7c55b1239073629481cc873b1cc44874379846a14ba16bc4cf252108fe1f78378842f1174483405d800e182c02e84250975) (q (ReplayFast.packedGroup 6 0x404f8423092a1532000c0030196000404f81af007e01fc99b85650846153423e84b280ff05840b1855f0a76099c2a540018196065c27b8869013e00fc03f86f100021594688838280ff027c1c1807f010a020429882ed184a066c211840118fa0404625419b8a5214ac29384f30a922c520cbc09f16f2000404f803f032e4cdc2b284230832152460d82090fee25420cbc001013e06e405681a480030d340ed8197013e15941a585010002138c20e819a83b7065c04f84270aca0d2c0cdc4910a990006296852b0b02506c26c87dd07a21f4c0004197813e066c1f4855d032e1e020cdc09f0abe0a3c0cbc42508321f84280821109c504064008100813f027c065cc330a75027e06585210aca000c04f819b0a9a065c1c185930a5a14a429585270792076c52a88cf14c6297c20189591859076e2a683830b264f9c6858c21091212ca0cdc41509c615d43f887a50842140487c853a813f027c1c185930a5a14a42958527082a146c28f83c912a62c0c58a8c1b0cbd032e29080cb0aca0f941f1855f0aba09ac29d40cb869a0e0c2b2819b0aba032c3c0419b87060fa42af828f01971f8c3f0881d0fd61d442ba850109c610542a6819b05ea032a0cdc5290a4e066c37685108203193c08081da84231faca0d404f80a2013c1084401810a020c200438387061dec2b2849706951dee3bd8521084615343cb83828ef70e0c3bd854d0f2f124c1a5477b87061a84280834b0ef6125c2b2477b882a138c29d852d248a2ec43f84751882e15d42714401988e100463a439385860ae4540428f8a5a14aca0c41c1801a005c1474137824a0c8c09b906f04260e2c1c981c086870d0c40846c5871a4b8c2be823f12a91836044883689e316c403b422d883213c20d1c22d034638ac3b344878c1a4f42116c1a3045a1d9c2438e2880d301a4362472f80d21e5a085c06902151b6e0348956811301a404441bb80d206ea043c069010d189e03486268cb301a432c422b80d208aa1c0c06907011af6034896081f701a407d44e980d213a21b0c06906c106ae03481aa80ab01a402a467580d223520d4c069035106b603481ac8c3701a449c455380d223fa002c069000914d60348534896b01a425a446580d2119222cc06908b10ece03483b2873701a41cd453380d22d52298c0691fdd0b3e03482ce855701a4155425d80d20972128c06904a107ee03481fa83d301a40f441bd80d206f20b4c06902d103fe03480fe81e301a407841a580d206944e181af000913863368468895b01a4154853088d301a411986bc829b1ca40a6435b801e0d6a21bc66f0cea15ca1eac069042613821adc01f0a65005609c801485974ae46984277882a50320e8c0a10e5d01de03b861b241a062c96e81d1197e126c4ff4259892e12643b341d1a41a00d41f5861b05e2483400384f710d2186c0c58167007a01ac0e28469006a0d0417381d104b107163ff81c484b30d545a841d18b2621a401193870a5e190c14e8945084645e42b69377120901de13282591712483472284f700ee369c01a8e41197e008c5e985f50832390a04cc869111901de049874304b20994137920d1c7632fc0c58dcd00ee126c727407784b2099413782f11c75011630e91d50f3500ce0228e0d0066380436d83e91a5100ce0198e0d008b09946e840338db634a401980351c0500ce1e586db1a521e74016829f008a383c2c083c3177e38148ea863503a236840198277202e038c1e28deb0fa61f6c3eb91ab1286154c0fc87690ef61ebc21b800900ee10c4703809905960f5427d84ad0ea212a47e441d18f3a1b6c69480070b464414016805300720d6c3cf894b189e1aac49881df03a11e7e36d8d2900721e748828053217202a403c435b8b160d6a3cecde1049a374236dc2631ba10d6e1e18c08808b01140118071187d01160228df504c23742100c27b06b607b436d404b84024dd4025474389ee194a353c6810d4d1cd602282968dfb13dc01182968df3011414e46e58b9a0f120fac6f90dfa07d2371c5a30dc51b1615586c48c2f185c2234571872a1a0488844a189963ae20cac1950332065c6df4195832a3d8213cc4a10ae20aec4cf8279132515c64d4827913b512864e382b9058e15c20d1c79f034612842448fb48bff2a1c15c89be8beb15dc3ce45d380e201ca2e4c1d310461e349cb457184f229d22b7c5e1056514162b192e304910fbe2b786f687b715a41f7437d8a0a17d200dc01b07b504d63b09000823b04d408e42fb86fa14dc17d43d980ae17fa045c10f01150e7e12485630462155c39a8242842306bc2e485d282a7084427b83d881fb03f40a941b78a6e06da0c4c39f03110eae37283aa846b08d444343ef8ae20fba0e6c74303990f6e00683da89173654245451d8a3a4d72331c5730812178a2f2c50d19ae198c80988230bca09d43c6882d052d203604982c09007270435247df912e4732100c1ff0402080c4b947d989ca225a3dac7630f4713948004129860a142428181291606114c593479f834608b23b5c8c905f91d9e3b587671a66098c6ef479d8c6210d468483cf10791dae71b82651bbd0f3e2cb87df0ed61fe41e785b70996115a3c1c33b24511de65d187088ecf377c1f48c331c3d0c660f8831911f51d6e054886900d625da39cc62b22911c9e5268121130d17262e4818b1105) (ReplayFast.packedGroup 6 0x319c0e48419088a0f44052838f225a02ac0948f0102963d6a1e8c071015a0b843e78119015601ac1c388c50efd07266178c6727ce02b416f819500bb112c02e89310ba506560e4803300e21f3c3e1880504d206521c4c42127850d5648083550d42001c9e1940c86ab01c41f48355000e0d04035810511920f9403883e915aa01dc2138849089e033219ec453163904161f481048537021c14d42e180e23d443e742df9e9a39cc1348efe84cf36ec7ab8f551e863d1c23a8f44846b363c0c582b48447054c1b18a4a830307b419e85d90a3d05ee58390e4802b28040bd8d65002a1a7c796401582f6359403888690b623c7431a87e5220a00b400385a300a600540ef806f006a2c2c8ea8b4b16361a343e780cd0586276c94e83fb0ded05ee0318484815702ac29f405b80b617bc08ac1df2261044e0d7870c82131d2c3a28b3480ff0e2428a4075816206041f1858d084a01d41c391cd21aa225c2e3407587d221a40c0858d00fe108ca068075097a109420c810907c6010405486f1046a044c19b816f107e41b408f85670eee33ac07082df04ce17144a2411390d208d4378811302de20fc836811f0ace1ddc08a80e1210a099c9c381df1289044e4348235068a044c842938705be0b840bd822314810b8644788cb0586432a16fc9e70f1e071e6bb82631ced044e43486f1022601840f69139038e0384490411390d225dc089407f824a01fa133cf011aee099c73b4235868221ea0e3c94709e506062c680a9017201d425e84250846106443483e907c6010414a8d69030208d417082df01c2071c2d185bd0c0d0b8638e92db0d661c3a16fc2df0c6e08244a280491eb50b7e39b8606846b17142dd889725b628a40e3822b81c2279a0e3c8c711321fdc23b82fe8303163421183e907c6010411281b527ce15241a489410ac2158c2d181e524160b4443e8c1e82270bfc0d181132682198423b9125194e0b8203ac38b08320dfc145838d052221a408483e907c601042c68423015201d41158235030217145e193e702b216541d68921038e0b7a0c0c58d00820f8c434829105160e2c20c80a9046a08ac1f4810906fe108c03a8181281a44e40ac82ad111e0eb444f83928303163402083e310d20a441458419015208d411583e906fe108c3038b97030108d61ce92da8457163402083e307d20a441c5828b0832108c054838d10d2168c0da822b004e4ffc4638079194e0b4c20d80e11452279a115c58d07c60fa42d181b500820424148838b05160dfc20c8423015201d41c68057045617145e186b70dee012416581c713cd08ae2c683e307d2168c0da804102120a441c5828b06fe106421180a9071a21a439b8897279e442496d85e3210a4b8c514839313ce088e284850b042e0b2a0dac42327ce117203ac86905de0ba403a81b50fee1ce438885a70c3e15e20dad3ff0c56027a03ac869124a045400c811f00ea1b6c1138181a83e2d4208ac02702561bc441f80608213060408a886907d20f8c020858d071a0e2c20c8445046a185c22384790e621c8c395822308e207b40f281f10212108c324922101c208ac4904181822a16341f18425052a03cc14181b50832060465285c6836b0f8c079886923aa01042c6891b0b7a061420c885281e74754079411587c62892012c61f000e06d41e881df004221a42e085bb004a224416d8894804b0f9c30f81df125e139401285a5000e16ec00f840107d2059435582b3204214bc0f6828b01fa0452200c61f09ca2f5c2dd85c1004221a40ef829504fe15cc0da8793000e0594200851f85b60bfa200c61f0b76170401088690ae6001c0b2892f0bb207b43558ffe83bf08ec81587210c3e1c6c2d184010f2a077c8a44401a0561c843b1823b08021c6c2d18b070a3e1d543b08b090c3e2a8429087111fba4da40a9816f04ea09ec8e68877022e1344262850b159a174459244018a3e08ec81587550ec61d843908b090c3e00842008521107e41b47ff9109228a19647ee8213239a23dc47e4521923208ea200c23b20561c8430f8795229244dc2d181df8a421004498910904fa09fc037861f0f2a008443481df13f9100601d84008a43187c3ca802110d208ec41f816f221209f44bb451f84761c6c11d85e10c3e12140da823b20561c84884827d220a01bc3c5451b9696001a28ac9bd064226aa280c5010a36349c28a83e91bed146e1318dce8a2b30cc6e74511a5ce24d2280cdfd04ca373a274c3351021138e268851485972b94747417582ea0b2a07fc03f01fe12321bcc5a30b120de226cc31f0477001c005413182624a82097c3330d021824097823b24fd12ce0f0855089130e3414743938726224a23acbff1a1104f623a925709d2006409e93ad06391196011829a88bb507c2e383f2884f0d5c1214401820e1e4a1e8c06f0f250e6e1ba82d905fd0e0e11e8078869b283c8ae8348869737642518ea486470084434844c857f43dc2914293843e1cb2090c121057d0a3e272870084230b0c149420996a209ec14a41db880a11e20eac3130b56092400c8464837300844348764835f0a7c06e877c800300042b841a58002200a0cdc00103a9065e000845c82d7000450d41018002489a065c0011065029e000882e813f12c45714085a20a24b2040c3e902d501fe05383228007162c1cd857280030d2c00084990aca))))) (q (q (q (ReplayFast.packedGroup 6 0xbc404c86b9046e092617880ad0d7210dc68585a1254e28a211bc58b1842219401985410e86125424184231ea506ee0258157053218e422982c901ca238a0c7c2f10e85043e15c898681ef1a8414a40b381660f8c16f40b38d4235ac6b18d5f0166357400a80f71ace14e40878d5b0dda358c31a85eb10821ff422f84570eb210d420c8d60821f043c17a8500821f03dc6b38495002903de0598d5d1abe1a846b58d63082a108c6b08d1f086a49143f887a50846347c87c8d3881670f0c1f6406d80da0a5a058c38d0b121c2c05781b101ee156c2ac85a3071e0a7414a8b67183e0a9c28c851d0162043c2f7902905fe02cc08f818f06a902ce35e81bb049213a4059410f8b7e1e5411b810e81ef13dc2c4938f06e603dc5a842518d1a4212087c38d1aa5040648d907481d30ecc0438296817713dc0119346813313dc0118aa680e301d4038800707ce21a405d809905de047c0b0815b076609443dc85b904c2064a04cc099017701d422180f4813302dc05480b110d2001c18983e700c601d42d8837507160e341bf829105160d9404984fb083a02640809021055a0abc05d87310e4643ec49891cd063e240460983db01d21bbc0a987d122ce26d2074c2c7058203a4576409987ce2d4465280d710d2001c189889708264f3c37884e505fa308c04c83e710d200640879221045e094a272cb5102ce1cbc96b84e5031e139c05e44e58a66148a080c3e7000e441c81082ad055e1bdc39287310c1e1c8c20991cd21f624c406687cf063e240416282c30e8a073c34289af02021f1a189c05312ee168c88280530d561e2c189876a888701c43ad8006867b131c19e43e184b21f521edc4ff0dce2cbc16389dc86f70dec42d437789ee0d141f84357824a0dda121c47b069101761ab80578486015c02e434d8d4202a42174325869a01da11bc013013d00e60388039239a08da15ec00508860f8214dc51b16a108ce0f681e5126214d20ffc093012d029609280a4829f1cfc0ff819109ae053a0e3c6010c81060634f806b02c2056c4bb83b3053504861ba88a481ff473439090fa81db1c9c09082bc80e70a74039882a810b139414e80b909ca0a740018075004221a4272829504fe0eec5b3829d004a16ec6f480030c3e0fb4042801307b640dc4c480ff0167058c11340858c3e24bc584808522723ffc02f8504810b0d2400ecd451389000e3028295053a122430f892f05e602cc00e831f09122c2430f892f05ce008443485bb00061d8c14e829505e602cc13f83bb0caa009410086650b62021407681c6810b1d8c38f848905ce187c4978b0901c202dc27a832503c223a44698085069102ce010886904fe0eec32a80250b76162c30f84230166148c20e9129046619a41f640ed853203b43c78a41041e157a059c0b3030206aa001cc5f0005157e35490bf10dd0cf627b888f113e0cf457d41f783ee29ac2628a608abb01bc03584f710d21bc441b816c89b328a400a41d183a2280a149d06d107e0a4a008c01111ca00f4029802686df0c7c26c812506dd154613e83b308c915360f081c08a9702ec40689288a7f21641a4801489170fb403a83f28837122c20d453d80de04da250c4cb23c242fc25041c189ee21a40e0453b9fba01da298c4070859145628a89548a5b1b7c44d4131899204c2191c61d0645075639081d481bf003432e40298052037a0a6c71f029901a6344806887b71a3c1ed42838dbe0a0a084c74f0211006e00c801a846708cc35645039462198a0cdc503033514ae26486b087e30e3436740478272011a0e5c0ad07e101ee03d81ca8a5329cc431452788061122118c2310ac609242b48657126514862828676847f4cb42b586950d2208fa28ac6950d8913ce05c8742894f13dc609447d8a164b1c2e4853c88f30c040098d6888eb098469d445d889201da227c0150932140220dcd83094e361a103c20d040e284a02dd0110b5901262ed85df03d1004e01f874305ea106c01d8bed001a1dc489883d10026003c4bb803f09ee008c3298c19052e4dfc174827f203601241dd805b25c90126051844f0d1a483c0248484889f304c1f783331cd6098c6b644278a1e174220dc043007e0bbc37c440183e223d21fdc043007e19e21e8c7ed17d90eee2dd89fc871338bc7df84a31ef50d764618bdf1c3a126c7c5428385060d721aac15d02c603c2170c08912ed0b7e69c8c331ab909a689893ad0c7d099e9a08d12811b485404680f0832b3f744f9922e820b009401640738e464d8a02ed22f0b4e112a027c0710046013c082835507ca0fa414e841904de0652027c29d04ce0174038803d2142013c039426787d2041402e80ad00d605840ad86bf1b7e108c1d98f61106e11f47aa41c987d21a0a0caceff1e0a3c0c77d85f51df9052e55b84c515650176019835507ca0fa40a583010b262bf402e85190842108c20a819504ce120c00a8f5d04d239d20cad34105ed01761f28355007a0c040a5859315fa02b40ca81c9082e15b402e41c988f2111c32a86570775065601e83e906aa052c18081c907ca00cc16f859315fa342c0ca842522f20e241c782e08713164c57e80ad05ee4d0423b86d5238a4b6a0e4c5930c8e2bf20a5c35507ca0fa4617838927ce0b7c0a58425082e1114272819482970fa41f2835500660b7c1c493e7007a1b0c83a8c2f00e2) (ReplayFast.packedGroup 6 0x1a8404886c307c6079448a844b091616cc2174023868a0144011816f007a070404884f710d224c41a6861a80a3008c0b7803d038213dc43489310c36106420b889c804713dc43480430046106402886c3020201ac170410189ee21a43df808f05ea1192028c4f70046010c02888690b1a16f41f4883f207e1efc205840d08b21a1c427867309821b02011c043012213dc434802307d20d343df40238d86010c17a84f710d2008c0528b670f7d029627b88690301014602882e905da0d140a286c280a30d140528657067e13dc434816d02de24c4028803d02160bac1a3810103122d42052c345029a05ba048c34509ee21a404885c50b1a0f8c2de83e9014a48cc1c3816f20da108c20a814b122a030c09090db061211dc444414b984a1d0c4568702824302441f183e9107e05bc2c68415088e108c83684f70b8a16f40118387246602941e1886907e2148c36e84f908b605a4040838102420d9408e837f0e7a1f3c066830504061dc414b84850472043613a82c502950246361809105da436c08683f31fba34d2086c09108421b0c0218415024a48cc83a84f710d201ac1f28387184a08bc0e940918d8605bc0f68519082a41d425984f907ca0e1c23b82f706ca1954086821d03fa436c617842117ee0294498844b00d60f0c27b81f5047248a40f7839f0e7a09d408e90db185e2fdc91984f7060a03343e78091058a28040a5c14b06420e8c3e587c70f6e1ef49018353159507d6159829a83db30bc361842117ee029491981d38e06163c29141cb957e0e9a065c681019506ce0d982808387071404982630386361c695849b1b0507160e28093039609942bd82591775072e0e9825903964c9a0e9c1d30396378a0e9ced50397168c35541c5849a024a0e1c2590c05024e049834b1d0506ee333878880931aec3598049035906d624a84930ecd066613687a8830b13dc37b41158b4604542e3414d87d21b0a08ec0ed01ba0534177811c829b03740768235023a000c0a2c0750e8505069f3941f0e6d047615a83e9056103e6357866d095a0c6408940dd81ba363c1588003059603e41318d2d0936364207ccd8f05620b2c6ea800309363a5a06ec0f901da0fa415a811d1d1e1a847498dd500ee00d400380531092059c27b8683007a0a7c06e8ba31202304c34d8fad05e20a7473981c508463a44a06819903ed04761f482b500ee232484d82651c4a158c2ab82651f42240424d84951f5a3e9c0fa867681f303b408e80f9000e0fa427b868300ee0ad43c18b5081f3098c6c782b1075a34b400190851b220c0c185822901f2355a08ecdd5023a3a4c1f482b100063a5c24d82ca823b16c427886831b1e0ad4003922906761c22076c0ed006a35fc1318e7e81e7004c25840ed81da0fb473f80f3049a3b32079c007066e17a2076ce7f04c23c1a063c145019902b62c581af0e21024e12c8dd309363a1a048c27b0dc10206612847705f101863ea83e11ee6126c7094041955a0c8456f402f8016000e017858b0d72000c31380950ced00be179802f00821ae42c58003217213dc04a887d06822d42017c6b90b160b9c00190b9008213dc43486a103da07940f8913901020f9c17880950e1e15240d3802f06820a540798061154a1bec609406193920cf406381c2800716ec02080910eda018417982f10d721a842c580f70e862d9c00193cf016e40c433b8289030a153441c409180824b5c048806105e21ae4350858b206219dc29180f716ce000c8c782888123018417982e705e2010427b88690d721a842c582131842047429e81c10ee9018627b88690eaa1eec52e404185e21ae4350858b000e0a543a1804100c2008425d406185e21a8414a87430082001c0da86b907da01843b082430c8a0b9c4b2814080c3001c17886a1052a1d0c02083ed0b42024c0da9061029a02b404c86b9063e162c33290b905e601848e38c5f04f615cc32a865104be10dc04881e3097e06ec1104091800e06d435c858b0c921c8c159892f039501862c586b905e205340da800707da168485c806109f6418404c831f0cca16c40768fcd22da1aa442a87910f0e4e5c0e9859880c31a842a4809103c2299c2144041800e06d435c858b07c60104211941f0a92151c85c81e303ca1c7c3ab809100c224f48188184839703448e386490b5a1c843ab8c21097d06d61788743029a026435c86a10b16001c0da848900064f3c0e5822b875205620e5c423184208b411541b5800e053435c858b217205620a6c1b5046e1ae40a686c90b3e072c94c893c83971ae40a682f10e1e0d2423d8248829b06d411b82e705e202b435c86a10b1616ec0a6835f03c207ac44b9171273d06d611b82e705e2162c2d181b504f6072a11bc6b90b1608dc85c81b50c3e0bc435c80031a161d841b041b58d72162c85c82910692168c35582e705e20ea49178879145206d43a142918d420cd42cd9084846f1ae411b8299046e11ec17886b9049302b42c58a290c4a0b2421b866f052108de11b82f305e2026435c858b000e0c4c1248c21072200cc0a484831ae50c4e17386b9062d08de17386b9046e0c4c18bd0311a1628a45828348862708dc35c82998e1e18648d342378d7208dc23d8a2905e202b435c858b0c4a0a64164c58b0cee308404a8317097d0a6605684370c46416a148c5a10b3a0e641d2423785e6)) (q (ReplayFast.packedGroup 6 0xafc1a6852703e22a4c8008477173d03bea0f854f03ca1a2a044c605026a08ec30283850f6a0d240228043000600ec04483bb05aa0bfc1c58678811318142b481da808b16ec30e83a4808718141c2823b0f6a0d2400183e300ea41ec02281f1138a076a01dc089000e02243d187610c0a0e140778a290ec61c8430e801b0076010c1918103020e1a0c1f1853f008a0c7201dc0890f461d84302838501de28a401d87630e3e1c841fa83ed001614fc036922f00262d9c172824683e70f8c34140898c0a1e8c3b087550112187400d811f0645022609283fa807700ec30e801b0812033c5b8861d003600ec20482ef0112002a01dc2ef0c3a006c005803b0ba5076e2e083bb03b610140f941f78c32187c0dc831905b20b8c3a18c1f01ed06d612881f7113e06d4134821b159e131c564426985862bc210dc6cd06a6109c3de849b25f904560018771052e12b408a420d8eaa086c13441d3841a074a062c40b018a10ca20fc2b515822e0c55e410d821a18ea02ac4f700a901260868048821f13dc08740c789ee031a119c4f7046500e60868038883b13dc2a8436f821a0dba20bc10d0da5004627b810d00210b8608682e0877704341dd41db821a076a111c4f70445104e086860c841313dc104440f821a253a1c9c4f707250f5608683d483a304340e8404b89ee012a206c4f70bfd0fbe27b83ee84f313dc13c412989ee04a2205c4f70ddd10260868976848f043412343f1821a17ea06bc4f701ad0bee27b82fa86d313dc1b4421789ee085a066c4f701990f6627b83d880f713dc03d41a7821a069a1f0c10d0c510f6e086844c815713dc05540fb821a03ea1e2c4f712890ece27b842a81430434050407f89ee01fa1d6c10d11590eae08687fa875313dc1d541e789ee079a062c4f7018906b608681ac874f13dc3c2439d821a0e721d2c10d0be10e660868a64872313dc4cc4381821a246a026c4f700990dde086867286db0434427436389ee0d8a1b0c4f709690d7e27b88b6814713dc051435589ee2b121a6c10d0db90d2e08685f6868f13dc3b7433f821a1efa19dc10d25b50c8608687a0863704343104319821a1e6218bc4f7139106f608681bc8627043437a422789ee089a184c4f712f90c1627b8994860713dc44242cb89ee2202013c10d004d0b2627b89ae856b13dc4d642b189ee25c2150c4f713050a6e27b8992853313dc4d2429189ee265a140c4f7133d09ce27b89b284db13dc4c0425f89ee277212cc4f7139d094627b888e849313dc4e8424589ee276a121c4f7137508de27b899a846b13dc4b6422f89ee268a116c4f712f508a627b896e844313dc4bf421d89ee269a0fec4f7130d07d627b898e83db13dc4b541d389ee26320e0c4f71351062627b89e2830313dc4d0416989ee25ca0a6c4f71369052e27b89b8828b13dc4de413389ee26fa096c4f712f1048627b89b6821b13dc434410b81aa09c40564105a32601da080c667081d03f6379870f21721c4a06ac0d51a7503e607e85a301f103f612886e281ab03f406a8d6f04c2356c0018d7d092e35d206ac0d5025a03f40808d7d000611d46ad41018cca01d207ec265015903563508d7a818710546b04029818604b42118e75005202b473986311cee035429c845f0ff220f420c84671ce10356027912b1a7500a61f180d51cee108c739804f1a7636a420a8e71114200a206ace75009e34ec2498e7d000609b472b40c38d4239ea056c0c3015a39e40c582611e05030e056804f1e7e00cc24c8f5c815b39e41318d7880ab2b844df845115e101060208329065e2a7a01bc75510e100be96b8006804302b4010802f00aa0472010c037005e00843418605279e225c14e82b1075a01b42d19131048a006418582ff066e0c6a017c68300060ac43418003005d01b62c3808480ab107c6ea40378d06001c0b2802f820a1eaa010c683004200dc01780ad1d223a5c24e811c806f015408e80210c0a00dc7d4849d018500de08e8055004200dc03682630922362a036c2631b1900de341811d00aa0a2c012802d006e18b41e285cd049a3ac202ac11d00423a442488e8e804302b4302811d0786015401088ed0c0a0a5a02ac11d0c0a3a5402a828b1ca6173431681331a7d015634186050c5a01541f4828b01da01b474a8e53083a0094745802d05421e9a036c0550d060a2c06a806d01861994038406d8d060fa4076803700d90356341824d004a00b475840c38d0618147d7800304c23c82036c62d0dc90156341805507d230cc07640558d06008402a802d0f55015634183e9005e3a5c076800702ca128c6ea40218102181448f8683005e187c302802110d24f3c44b86c7052e01b4218858704fa0a741dd81df125e030c06a8055057d030e03680fd0e761302017c02f0c0a0a7414b800303be2862056cc330239003e00780170ba50246366809a80a30dd42be40238046079427b886900a2164c33681d105ea05841bb821305da058c10e80910102436ca0884f70f9e0334182836d0a1e09cc8cc86af08d202b4371408187860472028c02302c6058435080910d860f8c27b941103c2084c061858d10d216f438281e5122a112c2458043085e047c1c3821d03c607f41e1805109ea47142048081070211dc28886d30d0e0d9408e83750e7a08e437187cf019a0c14386810d09090146011816302c2) (ReplayFast.packedGroup 6 0x28403d4079a5ae27d2034c057009200741c9887f09124adc8b88867000e24fc54c8a3903c203541b58a7918e220e42fe83bb0649015e024870920c2015c4e3828080af01243849061003a0e443bc8069058e27ec032807904f229d422885851516015c27840798e12029c0248779000e01a416389fb00ca03543848335077e2d1453d836b139501a63bc801d07221c240c0823500f20a6c21c801d072206043bc823500f20a6c3848069014f13a41d340798b6a161412b88b880d30a843bc8235041600741c884d7066606042da87490e120644286882510420da419387bd0e2a19fc14d8237066a0efc80d8305059a05dc1b5835080930dfc00e8709068e18141c58375071a012403482c3042228dc2068a770e7e01e41c98643014216c496b807b060e0112050c7610c0a007432193cf25ae191415586190b5e1704005922f01ce0d2203cc8e111ba45a4228801b14f901a6024838d06ea0e2c1b2801d05420a4414c8305045e0cbc0e780618f9221140484049871a0dd41c58365003a0adc15c840d021e0ad40a2873f00c2013433f804880c30e2c15b810f06ea0ae415a8177071a1034366801d028a0d9403080450e7e0402030c2b7003a0ae40a2838d081a1cfc1ba82b50716043c1b2809110ba007c34093f70439012600f885d012100ce26592d70725007e36683970f7a029c1518352803b1a4c00e86a1154e007c019818f00d201240e1801e806701a403080790d2618dc00f834501462404024803301aa30240a480031cea09ac0564079803e240419c804905c60a2c05b83ed1fba14bc45e89d7055a0abc1fa85bd06da11bc08881e50579018600f86a1270e0ce4034863700921a4c1b283c50ea619c40d088ab015e06c42d486d1125e018412940698092007c009818b068a0bcc99b841b04c6064a030cfdd0b4214bc4c481ad1619012600f8339003e1a84349806900060fa403c804900c218dc06280a309a601d42a2815880c301a40248693003e01e41f4800300c21a8423d85af014601d42a2808909920562024c0610d26007c03491d500f216341f4800307861a840f4892f27d602842d18711069a012413e85dd016a11ec0a093c300ea0bbc05181b301ba022413184c91a46366c2c18d88816b01a42c6801f0d6602842d181bd03d20d3447d93ff0d26018449793eb23aa01e41f483c3016a047405581290c6e022406286bd099a279a05ac0690b1a007c35980a10b4606f438881e9069a1a4c00180490702018449791d500f20f0c350831f0c6e03740628185019a04a40db8075268e0ea481a40a1803e01a435d869300c20fa403c892f27d60acc0f286490c6e193203cc345003d01a600f834500c2001c1f9406187c614ea00fc01f185e01a4030875d0c66182c1f840618d2618dc03080a300f2134c062407980c2007c0038199002901a600f907480c3018400f8c2f20ea01e43ae863300d223c413f837680f3007c3498079006a05bc01183f480f3007c5a58693070e02845004061803e1b0a01dc2f901e60c0200fc01f00760ba407b801f00760ba408382ed002609f413d80f301be16fc2b1874300ea02d484d82a9032a0fb201dc03b00c20a2c270830080c3007c030858b0d6a19b417581af0ebe0a541bc871080c300ec48a8c4f055e1c4405b8382807701e434980e1246618dc0308301071a06141de8a510076031416382c503fa072c15a403b81c21a4c31b806106020e340c28365077a294400f82cd007607d4164824304061b341a787bd0f8e2f0c425803507d21a84130829723aa07e406c403b8c6e1a4c1618bc3006a48cc01d91d501990386349863700c20c041c6818506ca0ef4528801f059a001c02580a301a21a8414b854504ea075407080ef05862b045268637241e03142f283c120ed03be16482430d9a0d3c196923e81c31a4c16382c503fa0ad40e5920f01890346003877080f309d437e4061803e0bac3a1401f803e0bf417b858b0cda03e40d7887d0ebe15bc068828b051a001c08a401f8026007c2c5866d01f206bc294824b0ade001c070401f80c2004c17c828b003e047c48a8922803f018417c828b0716004c077801f003201e49ff85c3124903be009812a80c31a8403040e180320f42030c29704fa0184003811f021901860308770816b245442b4061852e09f49a380130c6e1a4c2d183831fba498c030838702e2087c24280a1818a1314044c089029a0b14124408985860b1c57340618fee4ffa022c169057227d2021c0210e1100ee1f48060803b18dc384400b84761704302801d001601ac1f38161198247340d3855d08260a141ce401d8c0a05bc1f387de80371a0c022801d007605bc0018045011217042dd801d0c3a006c10c8505008502262e0801d007644e40e840438c3a006c022804300760d641ed801d0c0a4b5c16d8c872002130423880e10a462482022c0430c0a007496b803b0c3a01bc34183e720f632941f08931000610141dd80450a3e0e2c0388678808b17042dd82188087072400e803b227207cc83d401d8d0600ec30283850c3a006c2e0823b00061ed4003834900860fb40448b75008a00740df82ff05a6103a00ec349085202d422080a1062606a400e40458476000c0218605070a1ed41a493c1008a02240778a29000e0fb42e085bb0076040c214840301c20e22081c6050a46))) (q (q (ReplayFast.packedGroup 6 0x8e341802f0d06008c00180710006008c00d88c9000e062c01280f700d6059c0af82ff01160d82011c023007337a400f4033809a00cc2718509206a003a019c055265e085a011c023006600e405e803900660fb401186830006006c01f90e108ee011417f403f8172122401f92d70d0600cc023852307da16ec2e084b708d601ec04180b700a1011e01c803300461a0c00180f48073008c341803f25ae0bbc01c403f8172008c34180330b8a006c1a48047007e4cdc3fb805a808f008c34185c50692000c02382ff061a02d4036801e808f008c34185c505c600cc1f683490172000c00d84890fb202a405b828b048e123433484ed245e11b48c3852301e900ce341803300450116807801e8073021400f402b83ce24dc228802a8017002c26c4023803e077c3414011a30e007a007caef16220512004c0b30012003c0088007004600be0ef801e80471a84011801d003e00d414b809523aa03ac0fc83f90b71008e07680a907ce007400f91d500d604343d88317002a4ffc5cd833c80230024059800f076200bc003801d225e025403983f91e1d003e0048b3f1e19002605980c3023a002400a800f08460724008940d000d004620c83e900221a6422e833c80230f941f48ca700721c8439481ef00ed003e0e4800f000e0054011804502760f9465388730021011634c833d07ca4754035803d07d2101420383c700ee017489a863d013e08cc683402384ee001a007c0150046003c008c3e900ed003e224801100a60f94424869907d21a840078d0b041a0cf2011c01507d2175c02285830771003e2c985208013030c05983e90012008c02383e916be21ac554802f002a1a8420a83c7001e01ac03c820d0a42232c799849b05c2140203cc24f260e232a007c3e5007a003c19d8a28808f011c0038415281a007418b404787ca475400f40239cba099478c4009802a0fa435085cb00464364733857707ca0fdc4758e5b0b2e0f3c2db87e9106a0ff43b48009103d008e00a83e907ca008c2c18db50bea36ba011c3f707d2008c34185912422032a011c03d07d21a0c2c880770846014c224940d078e0c5c361802305160bac03c82330226011c1cf40c381661a841f4847e8167358c5f680c31ace02cc00a84931ad9030e0798d5d084634e468f80f31aba1a846b58583018503ce1e182de817b0fd400180bc80d31cfc33f813100d212ac991880b0c5e0f4a077c72120e1005e338875324a5003600680170fee087c19f404980920482073c7490941028626980a080f7181403d40e18c0a178a048c36b0121037e3508c1881bb1a8439d40d98dae0dea059c003016502c62c580b08197007425340b58c0a4f3a056c6a10cf1029e35088d08143081423e407b869a140a03cc55b046101ce00e83ee80d31cfc0cd4057872a032a026c36302a6074c111404988c60532022c64b109a1a72016c3c906b1007e0228683008a007c0168049003a1c241c890610ef20aec15c8077048a0c2411c833503822184138812e808b0124022870920c200743878391009a007c00186a1005a0cd45d1829516ce0a241b983a705760ae412281f50612053c0e0405187be0e644538026808b00b400f86a100920a5414e804505ca013402b82b7091216c418f807300a20e4c206822309c5015e3b08a89190a19aa022c01f000601140e14051805a007410882b70289013602484f2808b007c3508049053a00cc350864300921a8414e80b9009a012402290610d4200b49e182bb05720904122850b03e901363748045803e1a84024829d008a00ce0018074803f00b415c802d00920adc0348709003e0a3c099401f80d21c24554802d056e007403481450e7e01e4019839309a200b415b80690e12006c139801d028a1cfc03c80330726043c3b988210f5a005412a807f054a175413a804d00a219fc00f82b4806701a4384802d056e00740a280570b6200bc40c804d00661ccc149821c80f300b415b8069003a0514384805702d2079c00a84cf00160132034c02d0576012400e906110ce48441c8835f06120ccc00a40578092007402b80690722219c0a2406980d21cfc0168049057601148308867168a484412281f50766001c1af83090322042c412836b064e0b241df81c080d3015c02480690e12071c099406990ce50541d34057874201163418708805b015c341801d005a08bc0248057008a219c148832f002a01a4005823680d3012402b804510ce0074016822f099e00cc11a404580ae1814321801d005a08bc02b86050092000c14e8075008a232419b823509aa08aa022c02d003a012402b85bb0b82011414880030c0a1f0414c831f045e0a6c1a4868125ae048c1c940458c0a0a540018c7100d100b602b8605009200b403b804510ce31c400182950b761704034c073105610440fb404580d20b0c02b801b14fa1144010402d80ae00b40728020805b0b0c024805700f24214638802d008a0a3c206860501aa01ec51b836f1ad602cc3758d6c80f7012403c802d01aa0b0c02b908518e20114147840d0e0e0dac53b82d105060eea022c069003a012402b8079210a31c410887490586181418f848900060c2c20682ff066e045c5538045146e019426b815480f31a0c02b406980ae181432182c3009201a4830805700f216c4161804900d2418402b801d04221224206873f060e) (ReplayFast.packedGroup 6 0x405e4041878e07440f280cf01a610240b640019a160004020802500964f5c87d92330e421c7c017805700a2004202bc037001e1b2c263837d0986205c03d880f12aa019c0194051a7ae00dc685800f004a1b2c022907108c24d049c5881310ba0ae4048809b00a200ac1b2885a80970004685800f008200943658045019a0064032804b18ca1fbc01b81e302f214ac00884b91a26099c0238461017e4e2c40d816b0a4a00ca025c001008a006403280cd0082342c036800f004a1b2c01780f70cce135429f93d7202200dc230811902a10106289940d27ce0004022801900ca001c0178d0b001e13549eb8d970a1e03ea000c101000212e45d0804127ae48cc87d8723058e1d040a68121028a07f433f84c701fa16d433383d28083040400084b91742021c1638699050e05340908069002d000668593d70d42000400e8087058e00140258073098e50347d18513011a0fe402484731f690006043800100ae144ca0693d71a160104653901108c203e202bc2c70241010600093d702020104163821d03fa040433385b50e820ca434093110d4a21543fa8085281a03fc28983cb17060482020ca4715b22a7c2899311281a282a000d3d7020200045238057153e01049c584612622282c07790fa80832a7c3408699008216d40808741102e214433386a480af000408093d7148e141c0bc901108c2440c409885d09b6252404881bb157a0d941ee400182021b2c26d93d70e82342c30882c700021f1402b821d194e404434b8461268223cc07c4001a7ae07f408086cb0b6a1a643a0938b08c2404410e807f072a1a04000848103490406685835481fb118c263880b10264e5426f83cb07ee1112034c66700d103de022800f005e033433380f681f707f4163803681f3002c0618073010a00d4287833309aa04644f2817e81ef011404a8019001e00440328214809701cc3a3804b058e002c002808503ce27c2079d1d5008503b601280110dfe00aa02ac67f098e067a00bc085002e11ec1164017802e04b407b826d00aa02641d980ed05620dc41df823504520e5c30986370442134407940ed81ee09b400b812d0d9602640f683b306fe0dac9c080ec81ef02640f680551a160d0c11682210db21344412885101e213a411440ed90da088200bc017046a0aec02a40a38a321a848e080ec802f028c13686d50a32418c0b48d0b0d42005c110822d013207b428586d910461e34519809709ba0ac2051c0a3045a02640f68513044a4f9c0b480f703ce073a07bc7c70f7a028c1168513013207b451982b106a609d45cb40a38a6e03dc89480a281ef02641d981ed1466179415840f58cfe131c97740f38d020732078c681065216d448b40ed8806334c43885192496061c1988fe881d7002405940a9815214c201fc2610013018c0048015092e00fc73580631866002201fc063007e0bd4052800681130cac24f8240801b0c7c0068ba3090a007455084d1010d00360b7812720da21d441f821f001a0c84044855281c30c7c3b8408986b609f41cf4005800a022206ec005083d035e00280fc818f001406340cd800a081a065c0050211032600286c8818b00141044073800a01ca061c005030902f600280c4816b001427740ab800a0332053c0050975028e00280aa813f00141e24095800a0322046c0050129022e0028718810f00140654085800a028a041c0050e1d01ee002815680f300149a94071800a4bda036c005239d016e002865a80b3001485c4055800a0c22029c005059101460028a82808f001456e4045800a090a01cc00503e900de0028a4c80670014551402f800a2bca016c00515d900ae0028ac0804b00145754023800a0622010c005124d006e002892a803300145094011800a2b9a007c00515e9002e002800b149a0b0c0fa400b858e0b140fe40058d06008c30285c10b7600143d985c1000a06e41dd860500221054005802f10fe008400180230e860f8c55492d7009a1f640fd800f07d247342dd906f0a4600ac00d85c5066e14b4844801927fe02d4070827506ca17cc39e81b502b1004600283bb0fb207ec00592d71552008c3028908800b00bc005801b004618142b4800507d201ac0af806f02ce10b41d5808d004a0112002c005001f00bc01182ef0e8500162b4800b005e000c00880370b8200141f181a715524b5c43f804d063e17142d880210036008c3a18365001e2fac019814b04b24c7412f400f8ad2002c2e0800507c6069c43f92d70b8a008400d802d2196003a016c605005e00142e080110016000c01b802307c64b5c2e2829704ea21fc2b481a70e860d94010801b04a2227c1348aa9009a1d141cd81b480570d3427a8415075900160178003002200dc2b4800b25ae1704554801b00461814216843107da029c27580fb0b5a00140b180bc8023006c01186050b66002c96b8aa90046181421793430a45002e01c85c50b82002c001834900221d84a0f91870a26252454487d9027a07da008caa9044e16ec2e0800b0006171410c80070c0a0d2401182970e8603741778375005a00440f581f1076a007a008c7d90036008c302831d010e0f6402c80f1002210bc9458bb50f2a0d2a008caa90a460d2c3ca801e801700ac2e28011001500ae2e285c10042006c42c802b230e1c1c0dc8a88806f181401b404581ae1cba01fc44f0011)) (q (ReplayFast.packedGroup 6 0x14001801702ba058c08f81270066007c20b840907be19d401c4011800a000c005c017008100260028017066e45da002c009000a2e8c2c84009800a0cd41a080070209001600e800500020cbc04340058012002c350800500260bcc177829d01724cdc0088038800b1a84005802b05ce0bc40c78295000a001c1a48077021605d41878311007e02240d58028800b0bc400280b9005100ae005803100560bfa018c00b005f0e2c1c6800e805700ac1a4400b813200240058183151a1a840278029818a00ba008c005097a031404f400b802201340008365071a032c1d187cd1052021c00586d901790046008800980122fb2008d40d0d42004401493c3151a0fd2014d40d05e20bbc211804080231a843a18375052e09d4000803105860042002c005005101060028092803f107400f403f8802007a01ec56f003d00e60028192806f0b5c00f4035800a0b72019c725003d00c6002909c804f001475240239cd600163508023004e0014016829d0172007c131820101aa00bc19a8031002e30cc8bb817280630014082402f8002002c16182c506ce014a016c365063e0e2c1bf8375071a0004005808701860b0c1628203109601840294027805a0b9c013402d805a005c0028bed005a00bc2128017003e4e1c172802b1846108c0d1402f8e8600b400b800505c62fb2016c02305ca0b9c0e1402b861601da013c0050ee22fb4012c58b003a0162011c00504c60984059401b82c2047c0ad86a101d20432002c03f000a09d437480010036007c16182c504f60046350831f26fe02ec0084005800a006c39a400580460dfc00f801700ee006c00386a1007a008c1e1811d07ca47540358849002e018c14b827d054e09fc086801d004a03ac0b381650e5e09741d582f104ca00041e68005058600c4254848e804b0c7c063821f0629008e350829d0037008c03b826100c603ac003806b0316099401a88490dd20014043867f0002006c05c940d017a002c02684cb1c622d5c7de402384c2018c07580218316005c00181c48037108c1f540198032007404180170e860dd4350842d176a023c8e387e701a21c94167877080330a2c00c80a50ee100661458013013200740038d69002e162c0534017803a16341f480b50102163400e805900060fa403a801701ca038c68e824d1a35005e18f800300ea037c05d80970d420a741ba829704ea004431c86350032030c00b800a80330b1415a40178a1e2f82008c03900a6008c60a8044801f000400580870186488c0424001803a000405e800f002e004404385b506660b1c0be866702660e3c0fe81ff01410046043808500360044284850b02660e3c0fe4011801e0064139861109a20b2c18185b50e9a005c0a388251042209c407880710a21fcc409884701e20ebc10e801109b600840a6867f0d461994020807280431fcc3088ca720220f2c230843f0876077406085cb07fe1f743f5883b0042065c2f3867b0cfa1552010c5cb0bda34542bf84a48023007c00782730c2216d40908021029a329c80883cb006a11849a0801125be4e2c06e80d90265008606d813f00aa0ad418f823f02650066268801701e6006402183cb029a44a4090804909fa12ba00dc2c7001d00661eb80f2802b02c402c4011826e07f2007c001005e01e40168045002e1a8400a80370022006c00785090042022c00c85f900ca20241b281d90d7e0b02010c509024a084c1ab813b00c601bc035816d07aa0c7c2a583650bf1006e00a838f006d004600a8037071e00bc008867f002a00dc000802d008a083c00780f7192e0494109831f2322016a00ac001005e01e400d8021005a005c0138015002200cc02d8047001e18540ce802b031a0092023c017000200b40178079004e0054019805b063e004433f850b008a083c11f80ed04de30c433280418a32121a019c0110cfe009c285804509a2150c41288510f6e083c07380f50cca003c243804104b6480c01985150a3203b2020c04509a2150c412885101ea003c40780eb066e00cc03385190049009e022808b0095005600b8001005a00bc285804509a2150c41088130fe61ef400a831f00b64a1c95e814320364f04653901100560a7c16680470796118496f80bf087a10fc38b811b00f900560178001005a011400b84d10a862094428820f0d42005419b8033013a476435385b1001e19941c680af239a3f7465f4017802e026401b8001005e01e401680450156009c020804ba36e0062020c001005a134436c882510a20104012804b0066027402e84f080974f04971805100210106000802d008a083c29380a3001e13c42714027802e026401b8001005a00bc05586a1063e025402d93c102724b8c008804101521b644108813009602dc02880250806149c4298517004d014636c8821033a03f400790910635012e01b86a1015a10b405183f709be009200bc057009611540a285b5000202ac02882fb002e138c09980a3024213f42e7886f0e2a19fc3408821071e053410e881303fa0f5c8f3846103ad014602b804b08aa05142da874d00a208743408069013207f2034c4d1076e1b62028c04b08aa000405586a127820cdc128805080af012c22a8145000202ac350831f03ce01fc9e0814d0996014609c92e30082014406b8fa280a3155c7d189d9090a032400f8635047a1124170835c8097) (q (ReplayFast.packedGroup 3 0x162c001801d004a001c038803c801300040048005002e1a8400d8aa7191200e2000c0050006007400580050002000c35082950602006400080030d422d9c01d874300be122a005c58b01690006017800f01c200142d1800b05ea0ba41c68003003a003c000817b001a01cc161901b04a2009a007c00300160bd41c680730045002e002801d002e0e34004858b184200d2004c00b0009000e00480df0682001400180170022004c05c800e80130014010801d0011003e99b803880130024002808d00220b9401686a116ce004c00b801f06922c1412387210e521cc401b83ec8013001400a8009005a1d0c05c800e803f) (ReplayFast.packedGroup 1 0x8009000d000600280010b16007400b80a68003000c000837f17462d1423c40099746000600080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31236 : (runProg 6 (evenMask 217) (s31236,get4 s31236 0) p31236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h86 h88 h90 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4988,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R (R Z6207 u82 82) u104 104),Z1897,Z1897⟩,⟨(R u102 Z2793 102),Z7118,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1057 86),Z5460,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2139 42),(R Z6551 u108 108),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3025 63),(R Z7251 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5827,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2352,(R Z6688 u108 108),Z2352,Z2352⟩,⟨Z3221,Z7639,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z647 79),Z4750,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z6038,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),Z6842,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7762 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z5034,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1967 102),Z6242,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2846 127),Z7142,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4064,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u24 Z1130 24),Z5604,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2155 42),Z6588,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3091,(R (R Z7284 u82 82) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u90 Z491 90),Z4536,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u20 Z1399 20),Z5859,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u102 Z2394 102),Z6720,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R Z7671 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4810,Z694,Z694⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6890,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R (R Z7824 u104 104) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,Z5134,Z962,Z962⟩,⟨Z2016,Z6286,Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R Z7179 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z315 15),Z4130,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),Z5660,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2240 u108 108),Z6623,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),Z7345,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4644,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1432 90),Z5960,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2478,(R (R Z6759 u82 82) u108 108),Z2478,Z2478⟩,⟨(R u63 Z3266 63),Z7696,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z4877,Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z7017 u104 104) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3595,(R Z7846 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u24 (R u20 Z981 20) 24),Z5181,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7232 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4327,Z366,Z366⟩,⟨Z1287,Z5731,Z1287,Z1287⟩,⟨Z2318,(R Z6655 u108 108),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7395,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z602,Z4716,Z602,Z602⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6821,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z7727,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4901,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6160,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z7057,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5001,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),(R (R Z6215 u82 82) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u86 Z2797 86),(R Z7123 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z5484,Z1075,Z1075⟩,⟨(R u42 Z2143 42),Z6559,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3049 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4484,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z5831,Z1366,Z1366⟩,⟨(R u42 Z2360 42),Z6696,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3227,Z7646,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),Z4760,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z6059,Z1542,Z1542⟩,⟨(R u113 Z2568 113),(R Z6858 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,Z7767,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5045,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6256,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2852 127),(R Z7158 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4080,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1168,Z5627,Z1168,Z1168⟩,⟨Z2191,Z6599,Z2191,Z2191⟩,⟨Z3095,(R Z7289 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u90 Z502 90),Z4542,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u20 Z1403 20),Z5864,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6737,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z7677,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4835,Z705,Z705⟩,⟨(R Z1653 u88 88),Z6096,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6906 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7828 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),Z5143,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2027 u104 104),Z6340,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7184 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4148,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1202 24),Z5694,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2246 42),(R Z6631 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3124,Z7351,Z3124,Z3124⟩⟩,⟨⟨Z580,Z4680,Z580,Z580⟩,⟨(R Z1445 u84 84),Z5966,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6768,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R (R Z7713 u104 104) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,Z4881,Z722,Z722⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6136,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2700,Z7031,Z2700,Z2700⟩,Z3615⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3880,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z985 20),Z5187,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2109,Z6477,Z2109,Z2109⟩,⟨(R u42 Z2979 42),(R Z7236 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z375,Z4358,Z375,Z375⟩,⟨(R u90 Z1320 90),Z5741,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨Z3194,(R Z7479 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z612,Z4732,Z612,Z612⟩,⟨Z1504,Z6016,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7748 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),Z4910,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1860 100),Z6168,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7065,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z5008,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1917,(R Z6223 u82 82),Z1917,Z1917⟩,⟨(R u63 Z2814 63),Z7127,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z4034,Z244,Z244⟩,⟨(R u86 Z1122 86),Z5497,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u42 Z2147 42),Z6567,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3057 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4504,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5835,Z1376,Z1376⟩,⟨(R Z2372 u38 38),Z6704,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7655 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4767,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6072,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6868 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7788 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5052,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6268 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2871,(R Z7164 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4104,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1179 u88 88),Z5639,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2211,Z6607,Z2211,Z2211⟩,⟨Z3101,(R Z7300 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4550,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z5870,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6745,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,Z4848,Z710,Z710⟩,⟨(R Z1657 u88 88),(R Z6103 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,(R Z6975 u104 104),Z2647,Z2647⟩,⟨Z3553,(R Z7833 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z973 20),Z5166,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2039,Z6448,Z2039,Z2039⟩,⟨(R u113 Z2940 113),(R Z7191 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4176,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z5704,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2254 42),(R Z6639 u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3151 127),(R Z7357 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z587,Z4692,Z587,Z587⟩,⟨Z1470,Z5991,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6775,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z7718 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4891,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),(R Z6144 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R Z7042 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3885,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 (R u20 Z989 20) 24),Z5192,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2128,Z6535,Z2128,Z2128⟩,⟨(R u90 Z3004 90),(R Z7240 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4366,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1327 90),Z5749,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3199,Z7582,Z3199,Z3199⟩⟩,⟨⟨(R Z616 u108 108),Z4739,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u86 Z1528 86),Z6023,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2538 113),(R Z6832 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z7752 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4919,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6186 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2781,Z7097,Z2781,Z2781⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z5030,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z6230 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),Z7133,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4044,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5505,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2151 42),Z6580,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3071,(R (R Z7278 u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u42 Z472 42),Z4522,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,⟨(R u102 Z2382 102),Z6712,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3239 63),Z7664,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,Z4805,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6080,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6875 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z7808 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5098,Z917,Z917⟩,⟨Z1990,(R Z6276 u108 108),Z1990,Z1990⟩,⟨(R u24 Z2879 24),Z7172,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4112,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5648,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2230,Z6615,Z2230,Z2230⟩,⟨Z3112,Z7339,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z544 79),Z4634,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1424 90),Z5939,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2465,(R Z6752 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3261 127),Z7691,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,Z4855,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R Z6985 u104 104),Z2678,Z2678⟩,⟨Z3578,Z7839,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z977 20) 24),Z5170,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6464,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R Z7228 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨(R u90 Z1268 90),Z5727,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2267 u36 36),(R Z6647 u104 104),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3162 127),(R Z7380 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z591,Z4704,Z591,Z591⟩,⟨Z1490,Z6000,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6815,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7722,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4897,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),(R Z6152 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3990,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z5450,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),(R Z6543 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z7245 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4440,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5823,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2347,(R Z6680 u108 108),Z2347,Z2347⟩,⟨Z3209,Z7622,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4746,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1533 90),Z6031,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),Z6836,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7758,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z755 79),Z4962,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z6196 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2788 86),Z7112,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4989,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),(R (R Z6208 u82 82) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2794 86),Z7119,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1058 86),Z5461,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2140 42),(R Z6552 u108 108),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3036 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R u42 Z2354 42),Z6691,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3222,Z7640,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),Z4753,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z6040,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),(R Z6843 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z7763,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z5042,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1968 102),Z6246,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),(R (R Z7153 u104 104) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4072,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1133 24),Z5605,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u42 Z2156 42),Z6592,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3092,(R (R Z7285 u82 82) u108 108),Z3092,Z3092⟩⟩,⟨⟨Z496,Z4538,Z496,Z496⟩,⟨Z1400,Z5860,Z1400,Z1400⟩,⟨(R Z2397 u106 106),(R Z6726 u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R Z7673 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4811,Z695,Z695⟩,⟨Z1629,Z6091,Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z6894 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z7825 u104 104) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5135,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2022,Z6290,Z2022,Z2022⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7180 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5661,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2241,Z6624,Z2241,Z2241⟩,⟨(R Z3121 u108 108),(R Z7346 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1433 90),(R Z5962 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2479,(R Z6760 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3267 63),Z7699,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4878,Z719,Z719⟩,⟨Z1712,Z6131,Z1712,Z1712⟩,⟨(R u100 Z2687 100),Z7024,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3596,(R Z7847 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u24 (R u20 Z982 20) 24),Z5183,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u42 Z2084 42),(R Z6474 u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,(R (R Z7233 u82 82) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u24 Z369 24),Z4328,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1315 90),Z5738,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2319,(R Z6656 u108 108),Z2319,Z2319⟩,⟨Z3175,Z7396,Z3175,Z3175⟩⟩,⟨⟨Z603,Z4720,Z603,Z603⟩,⟨Z1499,(R Z6011 u108 108),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6822 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7729,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4902,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z6163,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,Z7058,Z2750,Z2750⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z5004,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),(R (R Z6216 u82 82) u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7124,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),Z5485,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2144 42),Z6560,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3050 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5832,Z1369,Z1369⟩,⟨(R u42 Z2361 42),Z6699,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3228,(R Z7647 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),Z4763,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6063,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2569 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,Z7768,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5046,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6258,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2855,Z7159,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z285 86),Z4092,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1174,Z5628,Z1174,Z1174⟩,⟨Z2197,Z6600,Z2197,Z2197⟩,⟨Z3096,(R Z7290 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z507 u106 106),Z4543,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7679 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4836,Z706,Z706⟩,⟨(R Z1654 u88 88),Z6099,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7829 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z5144,Z969,Z969⟩,⟨(R Z2028 u104 104),Z6411,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z7185 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5695,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2248,(R Z6632 u104 104),Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z7352,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z581,Z4684,Z581,Z581⟩,⟨Z1447,Z5968,Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6769,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),(R Z7714 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z723,Z4882,Z723,Z723⟩,⟨Z1765,Z6139,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7035,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3881,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z986 20),Z5188,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2121,Z6488,Z2121,Z2121⟩,⟨(R u42 Z2982 42),(R Z7237 u82 82),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z380,Z4360,Z380,Z380⟩,⟨(R u90 Z1321 90),Z5744,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2330,Z6667,Z2330,Z2330⟩,⟨Z3195,Z7483,Z3195,Z3195⟩⟩,⟨⟨(R Z613 u108 108),Z4733,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1510,Z6018,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6827,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7749 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4913,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z6170 u82 82),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7071,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),Z5009,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,(R Z6224 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z7130 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5499,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2148 42),Z6568,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3061 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5836,Z1382,Z1382⟩,⟨(R u102 Z2376 102),Z6707,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3235 63),Z7656,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z683,Z4800,Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6869 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7795,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5054,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨(R u24 Z2872 24),(R Z7165 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u86 Z290 86),Z4106,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1180 u88 88),Z5640,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2212,Z6608,Z2212,Z2212⟩,⟨Z3106,Z7333,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),Z5871,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6747,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7684,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,Z4851,Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R Z6977 u108 108),Z2658,Z2658⟩,⟨Z3560,(R Z7834 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z974 20),Z5167,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2040,Z6455,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4180,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),Z5706,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2255 42),(R Z6640 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3152 127),Z7359,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,Z4694,Z588,Z588⟩,⟨Z1471,Z5992,Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6776,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7719,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4892,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z6147,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R Z7043 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3886,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z990 20),Z5432,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2130 u106 106),Z6536,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3006 90),(R (R Z7241 u82 82) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4424,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),Z5750,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2343,(R Z6675 u108 108),Z2343,Z2343⟩,⟨Z3200,Z7591,Z3200,Z3200⟩⟩,⟨⟨(R Z617 u108 108),Z4740,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1530,Z6024,Z1530,Z1530⟩,⟨(R u113 Z2540 113),Z6833,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7753 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4920,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6188 u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u102 Z2782 102),Z7101,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),Z5031,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1958 102),(R Z6231 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),Z7134,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4048,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5506,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2152 42),(R Z6583 u108 108),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3085,(R Z7280 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z480 u26 26),Z4524,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,Z5856,Z1392,Z1392⟩,⟨(R u102 Z2383 102),(R Z6714 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),Z7666,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z4807,Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6876 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z7809 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),Z5099,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1998,Z6278,Z1998,Z1998⟩,⟨Z2880,(R Z7176 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5650,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R Z2236 u108 108),Z6616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,Z7340,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z545 79),Z4636,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1426,Z5947,Z1426,Z1426⟩,⟨Z2475,(R Z6753 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3263 127),(R Z7692 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4856,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6123,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),Z6986,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3579,Z7840,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z978 20),Z5171,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6467 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R Z7229 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4322,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1271 90),Z5728,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,(R Z6648 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z7389 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z593,Z4710,Z593,Z593⟩,⟨Z1494,(R Z6003 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7723 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4898,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1798 100),Z6155,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z7049 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3992,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),Z5451,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,(R Z6544 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z7246 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,Z4448,Z406,Z406⟩,⟨(R u90 Z1337 90),Z5824,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2348,(R Z6683 u108 108),Z2348,Z2348⟩,⟨Z3214,Z7634,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),Z6032,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),Z6837,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z7759 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4963,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z6200 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7113 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4991,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),(R Z6212 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7121 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1059 86),Z5462,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2141 42),Z6555,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3037 63),(R Z7254 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5829,Z1343,Z1343⟩,⟨(R u42 Z2355 42),Z6692,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3224,Z7641,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),Z4756,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z6055,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2550 49),Z6845,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7765,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z5043,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1969 102),Z6250,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),(R Z7155 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4076,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1155,Z5606,Z1155,Z1155⟩,⟨(R u42 Z2157 42),Z6595,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3093,(R (R Z7286 u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z497 90),Z4540,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1401,Z5862,Z1401,Z1401⟩,⟨Z2401,(R Z6731 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7674,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4812,Z702,Z702⟩,⟨Z1644,Z6092,Z1644,Z1644⟩,⟨(R u113 Z2632 113),Z6898,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R (R Z7826 u104 104) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z965 u84 84),Z5136,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2024 u104 104),Z6292,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7181 u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4142,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5683,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R u42 Z2243 42),Z6627,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3122 u108 108),Z7349,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1436 90),(R Z5963 u82 82),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2496,(R Z6761 u82 82),Z2496,Z2496⟩,⟨(R u63 Z3268 63),Z7706,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4879,Z720,Z720⟩,⟨(R (R Z1735 u36 36) u38 38),Z6132,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R Z7028 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3613,(R Z7848 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3878,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z983 20) 24),Z5184,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u42 Z2089 42),(R Z6475 u108 108),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2965,(R Z7234 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z372 24),Z4354,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1317 90),Z5739,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2326,Z6660,Z2326,Z2326⟩,⟨Z3177,(R Z7448 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z605,Z4724,Z605,Z605⟩,⟨Z1500,(R Z6012 u108 108),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6824 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R Z7736 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4908,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),Z6164,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2753,Z7062,Z2753,Z2753⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z5006,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1907 102),(R Z6220 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7125,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1111 86),Z5495,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u42 Z2145 42),Z6563,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3051 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5833,Z1371,Z1371⟩,⟨Z2364,Z6700,Z2364,Z2364⟩,⟨Z3229,Z7649,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),Z4764,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6064,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2570 113),(R Z6865 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,Z7783,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5047,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6262,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2859,Z7162,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z287 86),Z4098,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1176 u88 88),Z5630,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2204,(R Z6603 u104 104),Z2204,Z2204⟩,⟨Z3097,(R Z7291 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨(R u20 Z1411 20),Z5867,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6741 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7680 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z707,Z4838,Z707,Z707⟩,⟨Z1655,Z6100,Z1655,Z1655⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7831 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z971 20) 24),Z5145,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2029,Z6412,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z7186 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z5696,Z1235,Z1235⟩,⟨Z2249,(R (R Z6635 u104 104) u108 108),Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R Z7355 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,Z4686,Z585,Z585⟩,⟨Z1452,Z5982,Z1452,Z1452⟩,⟨(R Z2504 u104 104),(R Z6772 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),(R Z7715 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4889,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,Z6140,Z1785,Z1785⟩,⟨(R u49 Z2707 49),(R Z7037 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3882,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 (R u20 Z987 20) 24),Z5189,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z2122,Z6496,Z2122,Z2122⟩,⟨(R u90 Z2995 90),(R Z7238 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z390,Z4362,Z390,Z390⟩,⟨(R u90 Z1324 90),Z5747,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,Z6668,Z2338,Z2338⟩,⟨Z3197,Z7487,Z3197,Z3197⟩⟩,⟨⟨(R Z614 u108 108),Z4736,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1516,Z6019,Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6828,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R Z7750 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),Z4917,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6172 u82 82),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7075 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z5010,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R Z6227 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2824 63),Z7131,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4038,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5503,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2149 42),(R Z6575 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3062 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4510,Z455,Z455⟩,⟨Z1388,Z5853,Z1388,Z1388⟩,⟨Z2377,Z6708,Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7662 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4801,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u82 82),Z6873,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,(R (R Z7798 u104 104) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5055,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z6272,Z1978,Z1978⟩,⟨(R u24 Z2875 24),(R Z7166 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u102 Z291 102),Z4108,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,Z5643,Z1181,Z1181⟩,⟨Z2214,(R Z6611 u108 108),Z2214,Z2214⟩,⟨Z3108,(R Z7336 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z539 79),Z4628,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1421 90),Z5872,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6748 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7685,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,Z4853,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2665 20),Z6979,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3572,(R Z7836 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z975 20) 24),Z5168,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2050,Z6456,Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z5707,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2258 42),(R Z6643 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3153 127),Z7361,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z589,Z4696,Z589,Z589⟩,⟨Z1473,Z5996,Z1473,Z1473⟩,⟨(R u49 Z2524 49),Z6790,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7720,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4894,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1789 u36 36),Z6148,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3633⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,⟨Z1023,Z5440,Z1023,Z1023⟩,⟨(R Z2131 u106 106),Z6539,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3009 90),(R (R Z7243 u82 82) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4426,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z5751,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,(R Z6676 u108 108),Z2344,Z2344⟩,⟨Z3201,(R Z7592 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z618,Z4743,Z618,Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6027,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2541,(R Z6834 u108 108),Z2541,Z2541⟩,⟨Z3372,(R Z7754 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4955,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6194 u82 82),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u86 Z2783 86),Z7107,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z5032,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1959 102),(R Z6232 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4052,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5507,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u42 Z2153 42),(R Z6584 u108 108),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3086,(R Z7282 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z486,Z4532,Z486,Z486⟩,⟨Z1393,Z5857,Z1393,Z1393⟩,⟨(R u102 Z2388 102),Z6715,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4808,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6877 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R (R Z7818 u104 104) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,Z5116,Z960,Z960⟩,⟨Z1999,Z6280,Z1999,Z1999⟩,⟨Z2886,(R Z7177 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z308 15),Z4116,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1190 24),Z5655,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2237 u108 108),Z6619,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3118 u108 108),Z7343,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,Z5956,Z1427,Z1427⟩,⟨Z2476,(R Z6754 u82 82),Z2476,Z2476⟩,⟨Z3264,Z7693,Z3264,Z3264⟩⟩,⟨⟨Z716,Z4857,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2681 100),(R Z6987 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3589,(R Z7843 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z979 20),Z5178,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2055 u36 36),(R Z6468 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2955 113),(R Z7230 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4325,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1277,Z5729,Z1277,Z1277⟩,⟨Z2300,(R Z6651 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z7391 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z594,Z4712,Z594,Z594⟩,⟨Z1495,(R Z6004 u104 104),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6819,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z7724 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4899,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1799 100),Z6156,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z7050 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1052 86),Z5456,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2137 42),Z6547,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3023 63),(R Z7247 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4456,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5825,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2349 42),(R Z6684 u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3215,Z7635,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4748,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R Z6035 u82 82),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6838,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z7760 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z6203 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,Z7115,Z2790,Z2790⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4996,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),(R (R Z6214 u82 82) u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),Z7122,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,Z5463,Z1063,Z1063⟩,⟨(R u42 Z2142 42),Z6556,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3045 127),(R Z7256 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5830,Z1364,Z1364⟩,⟨Z2358,Z6695,Z2358,Z2358⟩,⟨Z3225,(R Z7645 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),Z6056,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2551 49),Z6847,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z7766,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z810,Z5044,Z810,Z810⟩,⟨(R u102 Z1970 102),Z6254,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2850 127),(R Z7157 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4078,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,Z5626,Z1167,Z1167⟩,⟨(R u42 Z2159 42),Z6596,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3094,(R Z7287 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u90 Z499 90),Z4541,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u20 Z1402 20),Z5863,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7675,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4827,Z704,Z704⟩,⟨Z1648,Z6095,Z1648,Z1648⟩,⟨(R u113 Z2633 113),(R Z6901 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7827 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R Z966 u84 84),Z5140,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2025 u104 104),Z6311,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7183 u82 82) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4146,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5693,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u42 Z2245 42),Z6628,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3123 u108 108),Z7350,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z565,Z4678,Z565,Z565⟩,⟨Z1439,(R Z5964 u82 82),Z1439,Z1439⟩,⟨(R (R Z2501 u104 104) u108 108),Z6767,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z7712 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,Z4880,Z721,Z721⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6135,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2695 u84 84),(R Z7030 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3614,Z7850,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3879,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z984 20),Z5186,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u42 Z2093 42),(R Z6476 u108 108),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u42 Z2977 42),(R Z7235 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u24 Z373 24),Z4356,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u90 Z1318 90),Z5740,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2328,Z6663,Z2328,Z2328⟩,⟨Z3182,(R (R Z7469 u104 104) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z608,Z4728,Z608,Z608⟩,⟨Z1503,Z6015,Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6825,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R Z7743 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z4909,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1854 100),Z6167,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2764,(R Z7063 u108 108),Z2764,Z2764⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z5007,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z6222 u82 82),Z1911,Z1911⟩,⟨Z2806,Z7126,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),Z5496,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2146 42),Z6564,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3056 127),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5834,Z1375,Z1375⟩,⟨(R u42 Z2367 42),Z6703,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4765,Z669,Z669⟩,⟨(R u86 Z1546 86),Z6068,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2572 113),(R Z6866 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,Z7784,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5051,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6266 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2860,(R Z7163 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z288 102),Z4100,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1177 u88 88),Z5638,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2210,(R Z6604 u104 104),Z2210,Z2210⟩,⟨Z3099,Z7296,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),Z4548,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1412 20),Z5869,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6743 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7681 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4846,Z708,Z708⟩,⟨(R Z1656 u88 88),(R Z6102 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,Z6973,Z2645,Z2645⟩,⟨Z3551,(R Z7832 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z972 20),Z5146,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2038,Z6440,Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R Z7187 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4174,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),Z5703,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,(R (R Z6636 u104 104) u108 108),Z2252,Z2252⟩,⟨(R u63 Z3140 63),Z7356,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4688,Z586,Z586⟩,⟨Z1469,Z5987,Z1469,Z1469⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6774 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R Z7717 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4890,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),(R Z6143 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7041 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3883,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 (R u20 Z988 20) 24),Z5191,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z2125,(R Z6507 u104 104),Z2125,Z2125⟩,⟨(R u90 Z2998 90),(R Z7239 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4364,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1326 90),Z5748,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2339,Z6671,Z2339,Z2339⟩,⟨Z3198,Z7578,Z3198,Z3198⟩⟩,⟨⟨(R Z615 u108 108),Z4738,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 Z1527 90),Z6020,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2537 113),Z6829,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7751 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4918,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6176 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7079,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z5011,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z6228 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),(R Z7132 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4040,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5504,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u42 Z2150 42),(R Z6576 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3063 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨Z1389,Z5854,Z1389,Z1389⟩,⟨Z2378,Z6711,Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z7663,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4802,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6079,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6874 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7805,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5091,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1984,(R Z6274 u108 108),Z1984,Z1984⟩,⟨(R u24 Z2878 24),Z7171,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4110,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5647,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2229,(R Z6612 u108 108),Z2229,Z2229⟩,⟨Z3110,(R Z7338 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z543 79),Z4632,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1423 90),Z5883,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2454,(R Z6749 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z7688,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,Z4854,Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6108,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6981,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,Z7837,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z976 20) 24),Z5169,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6463,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7227 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4186,Z349,Z349⟩,⟨(R u90 Z1267 90),Z5726,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2261,(R Z6644 u104 104),Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z590,Z4700,Z590,Z590⟩,⟨Z1478,Z5999,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z6811 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7721,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4895,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),(R Z6151 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R Z7047 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3980,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1046 u22 22),Z5443,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),Z6540,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),(R Z7244 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4428,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5752,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2345,(R Z6679 u108 108),Z2345,Z2345⟩,⟨Z3208,Z7596,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),Z4745,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1532 90),Z6028,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z6835,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7755,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),Z4960,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z6195 u82 82),Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z7108,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z5033,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1960 102),Z6234,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),Z7136,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z4062,Z275,Z275⟩,⟨Z1129,Z5600,Z1129,Z1129⟩,⟨(R u42 Z2154 42),Z6587,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3087,(R (R Z7283 u82 82) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z488 90),Z4534,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1394,Z5858,Z1394,Z1394⟩,⟨(R u102 Z2389 102),Z6719,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R Z7670 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4809,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6087,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6878,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R (R Z7823 u104 104) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5125,Z961,Z961⟩,⟨Z2002,Z6284,Z2002,Z2002⟩,⟨(R Z2906 u104 104),(R Z7178 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4120,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),Z5659,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2238 u108 108),Z6620,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3119,Z7344,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z5959,Z1430,Z1430⟩,⟨Z2477,(R (R Z6757 u82 82) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3265 63),Z7694,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,Z4858,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6989,Z2684,Z2684⟩,⟨Z3591,(R Z7845 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z980 20),Z5179,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6471,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4326,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1280,Z5730,Z1280,Z1280⟩,⟨Z2317,(R Z6652 u104 104),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z7392,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z599,Z4714,Z599,Z599⟩,⟨Z1496,Z6007,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6820,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z7726 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4900,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z6159,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z7052 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),Z5458,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2138 42),Z6548,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3024 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4460,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5826,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2351,(R Z6687 u108 108),Z2351,Z2351⟩,⟨Z3220,(R Z7636 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),Z4749,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6036 u82 82),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2546 49),(R Z6841 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7761 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),Z4980,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z6204 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2792 86),Z7117,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31236 ok31236)
