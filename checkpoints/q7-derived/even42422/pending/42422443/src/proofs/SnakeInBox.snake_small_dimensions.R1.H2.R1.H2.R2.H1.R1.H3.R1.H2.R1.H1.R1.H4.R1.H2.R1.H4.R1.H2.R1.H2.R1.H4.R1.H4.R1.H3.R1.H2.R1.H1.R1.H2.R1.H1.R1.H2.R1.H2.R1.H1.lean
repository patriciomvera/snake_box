import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056383) (lf 90169349013516) (lf 57349)) (node (lf 778263) (lf 927848736896958504) (lf 127555966140476) (lf 778263)) (node (lf 102816351084699) (lf 85769423519772) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 123159664394326) (lf 778331) (lf 778331))) (node (node (lf 13490135173) (lf 3309867) (lf 107762072190996) (lf 13490135173)) (node (lf 100617059377319) (lf 10939662400) (lf 100617059377319) (lf 100617059377319)) (node (lf 47833655336967) (lf 7822320299542938452008) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274535) (lf 1004393986301149204) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026940559) (lf 3473751) (lf 127554355527716) (lf 14026940559)) (node (lf 59927477723149) (lf 684626315713904656) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 14227767340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913375460) (lf 12819185706) (lf 16913375460) (lf 16913375460))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 114360618450986) (lf 10330428900450345598996)) (node (lf 12684927125) (lf 9150287705672744402968) (lf 12684927125) (lf 12684927125)) (node (lf 990909030104334484) (lf 1008906379606097974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710125199416) (lf 1062957277017636932) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1335431) (lf 8657969217) (lf 8707628891700623392780) (lf 1335431)) (node (lf 8191210140627507527822) (lf 10939269164) (lf 13154287684) (lf 8191210140627507527822)) (node (lf 68723839311901) (lf 109961632350236) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005126304) (lf 963883577471844430) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5033271307) (lf 3522871) (lf 6936723459416915230756) (lf 5033271307)) (node (lf 57728185999399) (lf 14228414548) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1008898683024703528) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1062930883168428052) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3473761) (lf 8707691956389057855526) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 954842291477250064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 1135024762163740716) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 846777891391242296) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537361555) (lf 963877532305375248) (lf 8560226096787239862322) (lf 10537361555)) (node (lf 101717107957927) (lf 1116976278525018136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 13825065024) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1062972121162809418) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1220741) (lf 3293453) (lf 8707745985290935238668) (lf 1220741)) (node (lf 15100813465) (lf 136352529055788) (lf 8707800062571324244042) (lf 15100813465)) (node (lf 1564855) (lf 92363272060968) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1008923971792142422) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 8707664933691781955620) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 113257214492707) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 927841584031383596) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129196200) (lf 1004418176631062564) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10537312403) (lf 3178861) (lf 8707800042780114944038) (lf 10537312403)) (node (lf 7583670289) (lf 927820693310537744) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020455122562727954) (lf 954858784151830574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 122607895478328) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 51129505521677) (lf 927848735823216664) (lf 7674737348549831868472) (lf 51129505521677)) (node (lf 31339772715033) (lf 1008889885857677336) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 117655261069376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 14765514844) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1368199) (lf 3359007) (lf 6789140490831622602772) (lf 1368199)) (node (lf 11342749829) (lf 100066497790006) (lf 14093811794) (lf 11342749829)) (node (lf 11953940565910847266882) (lf 7822239234749645635624) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852630117) (lf 1004400582834143244) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301985295) (lf 3457359) (lf 7674728330355460833316) (lf 5301985295)) (node (lf 7315234859) (lf 1135024766928781398) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806795) (lf 113254932676652) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 1004411579695415334) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838659603) (lf 3375481) (lf 8560118005998136262698) (lf 5838659603)) (node (lf 12282388627) (lf 927820695592353808) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 9297996782744185028662) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1062972120223285308) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 13087506460) (lf 8707908139066776682552) (lf 103914386137229)) (node (lf 16711622825) (lf 1116976278525575192) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 963880278936961096) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548160517701820) (lf 1062977062656868447) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548869) (lf 1958111) (lf 6936723446222775697420) (lf 548869)) (node (lf 1319055) (lf 981891932425502760) (lf 1044938475428446268) (lf 1319055)) (node (lf 9224227824150620029082) (lf 6863008536317934354460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 123159932829786) (lf 1827035) (lf 1827035))) (node (node (lf 13490266257) (lf 3211569) (lf 7748569341049868779540) (lf 13490266257)) (node (lf 127005875364007) (lf 138549404860480) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 11275206696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 860290892853379092) (lf 16040927463) (lf 16040927463))) (node (node (lf 14027071633) (lf 3391835) (lf 1062939679798427684) (lf 14027071633)) (node (lf 3154436111) (lf 702640714223419408) (lf 3154436111) (lf 3154436111)) (node (lf 44535523123217) (lf 917548) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960495) (lf 1062954526829281322) (lf 7449960495) (lf 7449960495))) (node (node (lf 1261038684137005078) (lf 13087146019) (lf 129753781469226) (lf 1261038684137005078)) (node (lf 101167016476820) (lf 92369177608216) (lf 101167016476820) (lf 101167016476820)) (node (lf 12617996332616565440534) (lf 954865381221597242) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140754200477880) (lf 1004418178912763974) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597579) (lf 17249018081) (lf 7231952416195958210572) (lf 1597579)) (node (lf 4362346525) (lf 1335340) (lf 7748569368537659473990) (lf 4362346525)) (node (lf 11658900734477227884572) (lf 119857237147676) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942181) (lf 9298140911126400680014) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3506491) (lf 6567806592340562624548) (lf 10403029131)) (node (lf 7046897705) (lf 14631067738) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 837765192095219756) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 860280998322323492) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161240211) (lf 3162467) (lf 8560136018197622521894) (lf 14161240211)) (node (lf 7583686701) (lf 1116971880478507024) (lf 7583686701) (lf 7583686701)) (node (lf 123159329751240) (lf 1135030259721961516) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679251) (lf 936853738202202168) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 107212048302096) (lf 1044932977870307378) (lf 12550627475)) (node (lf 100617327796375) (lf 819738699360550936) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 917568) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 13960208464) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 8707754992490189996044) (lf 11074117765)) (node (lf 319523) (lf 107214061174830) (lf 115462680232016) (lf 319523)) (node (lf 8657575993) (lf 954855485616783400) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 9150593986731289870426) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997286160605188) (lf 3162439) (lf 101166076067876) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 116555749425187) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 100063074762796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 14966620196) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525703317) (lf 3285391) (lf 129753513033766) (lf 117108525703317)) (node (lf 7583834129) (lf 79172353916944) (lf 7583834129) (lf 7583834129)) (node (lf 133605361361107) (lf 1116988373153087534) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 1004413780195098684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569869) (lf 1008913529116033048) (lf 111063023042616) (lf 51131384569869)) (node (lf 66524816023593) (lf 113259898847256) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 1117015860944044096) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 15570821224) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8707601874500905631764) (lf 11208417415)) (node (lf 1368103) (lf 12483584058) (lf 129757942218856) (lf 1368103)) (node (lf 11953940565910645915652) (lf 837761893963087912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 945860934504169484) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892722831) (lf 3244369) (lf 7674737337554715590692) (lf 13892722831)) (node (lf 33538124898317) (lf 1135026965952036954) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 123151745286188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 12819152934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893319) (lf 3506553) (lf 103365502009386) (lf 10268893319)) (node (lf 16308920467) (lf 8265105194513416765456) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 954863182198341686) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 1004411581708681284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6936696433977169445004) (lf 1008913529384468508) (lf 107764756545596) (lf 6936696433977169445004)) (node (lf 1531963) (lf 7895963154052764991516) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 117661569302606) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056863) (lf 7231790286609372577804) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 8560036924712169029644) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1116999921246863400) (lf 111063828348996) (lf 1269903)) (node (lf 35738222026797) (lf 9297978754052024352796) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695248) (lf 15033303136) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 900812294115606660) (lf 3195187) (lf 115458653700116) (lf 900812294115606660)) (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113812943986823) (lf 7896161319033439420456) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3178845) (lf 765703203903062054) (lf 1812111379)) (node (lf 96218744414351) (lf 756683909751963664) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 113257214492716) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 1004406082942500914) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 878297594512916496) (lf 8560118010396182773810) (lf 10805780629)) (node (lf 31339772796967) (lf 819738698689380376) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 8265105217603160948794) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1044943972181205062) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3227907) (lf 8707691942095406694412) (lf 1089541)) (node (lf 6509830169) (lf 113262784528428) (lf 115462009143366) (lf 6509830169)) (node (lf 16980091037) (lf 8043708243428550230044) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 1135020364117442638) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3375425) (lf 7305676355290286866468) (lf 13624270987)) (node (lf 12416524455) (lf 1335408) (lf 12416524455) (lf 12416524455)) (node (lf 128106595147973) (lf 954858784151683116) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 882810541331480612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190542357) (lf 3309923) (lf 107763280150566) (lf 46731190542357)) (node (lf 4362461201) (lf 8264925050528321617936) (lf 4362461201) (lf 4362461201)) (node (lf 1008921229322158224) (lf 819750793988456494) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880275) (lf 14966784056) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 89620398571544) (lf 8560136028093227171896) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 1008919572671742016) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 122609506091088) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 936825696092291084) (lf 13221798021)) (node (lf 1368227) (lf 1008913530592428078) (lf 127557308317776) (lf 1368227)) (node (lf 581699) (lf 92366493286440) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 122606552866852) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3457353) (lf 7305757420083579682852) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1135023667417153620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509461643) (lf 900822184887795756) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266891) (lf 1062954526426628132) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537312389) (lf 3482023) (lf 1062940779310055462) (lf 10537312389)) (node (lf 11216124835160998084624) (lf 900799097828081680) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 8929206034056162730178) (lf 954858786031042606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 12819333180) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 756694358065217564) (lf 8117504242315940200504) (lf 86322065875085)) (node (lf 11511308769138242404392) (lf 10201464856) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605853) (lf 113263120072776) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 15838576735) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11342585991) (lf 3260709) (lf 7231889370199221420052) (lf 11342585991)) (node (lf 30239724199943) (lf 107214866874426) (lf 30239724199943) (lf 30239724199943)) (node (lf 954873085387358340) (lf 927833887450071080) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 14966423564) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706439) (lf 3195219) (lf 111061680865316) (lf 13892706439)) (node (lf 3020201997) (lf 1135030264486920288) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 13422362668) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314407980) (lf 1004400584847409194) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429642899) (lf 3375485) (lf 7674728333653995716650) (lf 14429642899)) (node (lf 12416606373) (lf 1116971880479064080) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262509879316) (lf 1135007169977516086) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440295481) (lf 945863686705791044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8117414155484147122316) (lf 878297596123529256) (lf 108864268189756) (lf 8117414155484147122316)) (node (lf 67624059232299) (lf 819740897712635932) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520916) (lf 136353267253326) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 8707529812508821061644) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 8658034801) (lf 6936741460621285212172) (lf 1335429)) (node (lf 1564823) (lf 107214061027372) (lf 8117513256112264724548) (lf 1564823)) (node (lf 68723570860077) (lf 10469507100) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 16912449648) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1138699) (lf 3326259) (lf 990873289667346452) (lf 1138699)) (node (lf 31338833174565) (lf 109962102440008) (lf 31338833174565) (lf 31338833174565)) (node (lf 7896134315035445444742) (lf 9298113868637915480104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 9932890132) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570453523) (lf 3318163) (lf 7231952430489609371686) (lf 5570453523)) (node (lf 855780147877691534) (lf 79169132527632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771784) (lf 116555749425196) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695761) (lf 12819251250) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 900827137522073616) (lf 107764085456946) (lf 1269787)) (node (lf 65424633258023) (lf 927825091356885016) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 963880277192015936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255266907) (lf 13557555274) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 7674728317161321299980) (lf 2483200005)) (node (lf 10805813401) (lf 123158389325868) (lf 13288505414) (lf 10805813401)) (node (lf 516155) (lf 1116978477548830748) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1008922872280514644) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 8707628904894762926116) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 16913031292) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 1135002771930857516) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1004411579561197604) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10182981046451145187332) (lf 3228009) (lf 7674737338654227218470) (lf 10182981046451145187332)) (node (lf 3020234769) (lf 819734304535265296) (lf 3020234769) (lf 3020234769)) (node (lf 63228026216531) (lf 837765192497971246) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 1062954527768805432) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025429) (lf 89620398735384) (lf 7453367412465659838520) (lf 33537051025429)) (node (lf 1515577) (lf 927825091357048856) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1008922871206674496) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 1004423677276291154) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4764917767) (lf 3522841) (lf 129751768203276) (lf 4764917767)) (node (lf 10773348923201055662114) (lf 900827140072210486) (lf 1044949470544724048) (lf 10773348923201055662114)) (node (lf 1630403) (lf 7379481348182792060968) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 129755190755423) (lf 7315726437) (lf 7315726437))) (node (node (lf 85771571798148) (lf 3195211) (lf 8707709969688055742500) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 117655261069347) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 102262098051116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 122606553301028) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3277173) (lf 6936804527508742930474) (lf 1237015)) (node (lf 11289920815357227327522) (lf 119856431841296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929206034056095482002) (lf 1116988373153480750) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 1044940129527726140) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730843) (lf 878301993364799516) (lf 120958627840056) (lf 121508719730843)) (node (lf 101717107875993) (lf 927825093638864920) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725718556701) (lf 13422690376) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910172) (lf 950367) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10268844165) (lf 3211559) (lf 101165002326036) (lf 10268844165)) (node (lf 88858040197222780681601030) (lf 113262784528448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1008898681950699560) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 105012756643852) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5435957261) (lf 3424597) (lf 8707800041680603316260) (lf 5435957261)) (node (lf 7315234829) (lf 1135043458626453624) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297862) (lf 109958679560236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554371817700) (lf 882810541734133802) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 882798993238163498) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 6862891440528599253016) (lf 12013838485) (lf 12013838485)) (node (lf 121510330671253) (lf 136351656640566) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621024313) (lf 14966882372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 778273) (lf 107213658521640) (lf 8560226102284798001212) (lf 778273)) (node (lf 94905178124558541550600218) (lf 10469343260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 123159530176596) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 6936714439023520940044) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 90117) (lf 2023663) (lf 8560027917512914272268) (lf 90117)) (node (lf 86441664369572614215221262) (lf 954870334661230632) (lf 129754989428796) (lf 86441664369572614215221262)) (node (lf 138001260109995) (lf 1116978477548273692) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 14362214486) (lf 778327) (lf 778327))) (node (node (lf 13490266245) (lf 3326251) (lf 7748524305053594992660) (lf 13490266245)) (node (lf 96218610196615) (lf 13087146048) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834057990151) (lf 900812291967615016) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 860280997248581652) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805715085) (lf 3490135) (lf 129753378816036) (lf 10805715085)) (node (lf 1433647) (lf 9150269686876188377104) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 14362001452) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 14966669354) (lf 1957999) (lf 1957999))) (node (node (lf 1261025489527685140) (lf 3539327) (lf 8560226092389193351210) (lf 1261025489527685140)) (node (lf 846777896962130068) (lf 756688303235072024) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 120960574849172) (lf 1116992771199991862) (lf 120960574849172) (lf 120960574849172)) (node (lf 141303956185273) (lf 1062972120760156228) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597575) (lf 8657838145) (lf 7231925394598193938444) (lf 1597575)) (node (lf 1318945) (lf 4496818220) (lf 990899677946413124) (lf 1318945)) (node (lf 68723570745373) (lf 113260167282716) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564843680) (lf 9298122896727891165262) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 2885804043) (lf 3211577) (lf 91270471270436) (lf 2885804043)) (node (lf 3825541157) (lf 14228676692) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453701) (lf 1116985074618597416) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 1062972117538930708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3490145) (lf 828753598686363686) (lf 12013723795)) (node (lf 3154485289) (lf 963849490866208784) (lf 3154485289) (lf 3154485289)) (node (lf 114912858284177) (lf 119854284357676) (lf 114912858284177) (lf 114912858284177)) (node (lf 111225898279995991999184976) (lf 882810542673657912) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537361547) (lf 1008895936393117712) (lf 127555295051826) (lf 10537361547)) (node (lf 101717107859607) (lf 783709902341521432) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 14227767360) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 111063493148746) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1351813) (lf 3326221) (lf 7674737324360576057356) (lf 1351813)) (node (lf 15100813457) (lf 138551552344108) (lf 115462277578826) (lf 15100813457)) (node (lf 1564847) (lf 900812289283031080) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 6936804524210208047140) (lf 9887652990688889487364)) (node (lf 58827026571307) (lf 113260637323342) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 954863182198259756) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 11006369828) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14295408787) (lf 3195245) (lf 936839989743452198) (lf 14295408787)) (node (lf 4362412049) (lf 954842291477413904) (lf 4362412049) (lf 4362412049)) (node (lf 120410953392339) (lf 963865983540789294) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 882810542942093372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537050976269) (lf 954870333587488792) (lf 108863999754296) (lf 33537050976269)) (node (lf 66524279136297) (lf 83570400428056) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1117010363385823296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 14764728412) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1630343) (lf 3408159) (lf 7674584206371291693076) (lf 1630343)) (node (lf 15369314469) (lf 107214598438966) (lf 990907374527807570) (lf 15369314469)) (node (lf 11953868501719538221060) (lf 819747498674798632) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693637) (lf 860288693293219852) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3490127) (lf 107763145932836) (lf 9731956875)) (node (lf 33538124898341) (lf 1008926176385433690) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806791) (lf 116553870213164) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838659591) (lf 3424633) (lf 8707691958588081111082) (lf 5838659591)) (node (lf 16308953267) (lf 9150512881256066826256) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 900819985864589366) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 105015977869372) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572181645) (lf 927848736091652124) (lf 1044936276405190712) (lf 121506572181645)) (node (lf 16711622809) (lf 1134990677303492632) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 1117002666804641864) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060608667254972) (lf 127556167565416) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 90119) (lf 1958079) (lf 7231871351402665394188) (lf 90119)) (node (lf 1564833) (lf 1008913530189774888) (lf 1062952873937961020) (lf 1564833)) (node (lf 9224227824150619963546) (lf 819740898383806492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 14630649946) (lf 1827031) (lf 1827031))) (node (node (lf 13490266265) (lf 3244337) (lf 114359142055956) (lf 13490266265)) (node (lf 6715398561535624495238) (lf 138551552344128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 136350717116456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 882810540257738772) (lf 16577798375) (lf 16577798375))) (node (node (lf 936836693155233932) (lf 3440987) (lf 6936741474914936373286) (lf 936836693155233932)) (node (lf 7449468967) (lf 756683905188560912) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 16643981356) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1062942977796333610) (lf 7449731119) (lf 7449731119))) (node (node (lf 1261038684137005076) (lf 878294295977984016) (lf 11409457194) (lf 1261038684137005076)) (node (lf 103366039732372) (lf 756688307798474776) (lf 103366039732372) (lf 103366039732372)) (node (lf 12618104422856248672278) (lf 102262098100282) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708339384) (lf 13289119814) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1335443) (lf 3162371) (lf 7674674273965792755724) (lf 1335443)) (node (lf 6509830173) (lf 548908) (lf 114362497499206) (lf 6509830173)) (node (lf 12685107357) (lf 123155772080156) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 1008919573745631310) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3522875) (lf 6789167521225479897124) (lf 11476770955)) (node (lf 101716168335525) (lf 14631329882) (lf 101716168335525) (lf 101716168335525)) (node (lf 1477237857751474246) (lf 95661806960684) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 108807751488355205487820840) (lf 1004396186398179364) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14161436819) (lf 3195235) (lf 8707709970787567370278) (lf 14161436819)) (node (lf 4362461225) (lf 1134986279256424464) (lf 4362461225) (lf 4362461225)) (node (lf 1008921229322158224) (lf 136347495825452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 878287699444989976) (lf 7674692312553558081592) (lf 14698111123)) (node (lf 135801968418967) (lf 100065759117336) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072629275) (lf 16643981376) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250171) (lf 14966980688) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 114358605185036) (lf 13221601413)) (node (lf 352291) (lf 13087653934) (lf 8560235120479169036368) (lf 352291)) (node (lf 96718788228421268288241696) (lf 963862685005742120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 1117015860944175200) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3260743) (lf 8560118002699601379364) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 116555749425219) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328519691862294538) (lf 1116992771199516716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 1044940127917113380) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876933) (lf 3375473) (lf 11141021734) (lf 10268876933)) (node (lf 11215908652483279650832) (lf 1116971880478670864) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 120410819158163) (lf 900815590502498350) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 1004417078730031164) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85837127537679366701088780) (lf 89620399128600) (lf 8560199078488010473528) (lf 85837127537679366701088780)) (node (lf 66524816023577) (lf 116558433779736) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 136347495825472) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 15570108511) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 6789149498030877360148) (lf 13355901063)) (node (lf 30239724216359) (lf 13087752250) (lf 15570206824) (lf 30239724216359)) (node (lf 125908377215173) (lf 837761897184313384) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3260753) (lf 108862657576996) (lf 11745222795)) (node (lf 59927477723179) (lf 123156241973344) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644899552838074382) (lf 7516717100) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408036) (lf 14966636582) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12282175639) (lf 3539321) (lf 8560136020396645777450) (lf 12282175639)) (node (lf 102816619585683) (lf 963849492611383312) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1008906378532094006) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 909834889686761540) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 1116999920441557020) (lf 8560172059089269456956) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 8043537106642709839900) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890928797) (lf 119860592590926) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 8707610877302113878028) (lf 1106053)) (node (lf 1564827) (lf 1134999476013858856) (lf 114362363281476) (lf 1564827)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 136354475212896) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900812294652477572) (lf 3227955) (lf 120956211920916) (lf 900812294652477572)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 8043735271623384268840) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 945837291984273428) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3195229) (lf 8560090982201348735014) (lf 3422724115)) (node (lf 131403384971431) (lf 783705503087034384) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 1117005965339246636) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 1004411580500721714) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 878301992559493136) (lf 103366038880306) (lf 12416393365)) (node (lf 31339772698647) (lf 83567179038744) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 13422362688) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 1062958370959122502) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 103363488743436) (lf 1409392645)) (node (lf 4362346513) (lf 116561319460908) (lf 8560235114981610897478) (lf 4362346513)) (node (lf 138551150198940) (lf 9150539909450900865052) (lf 138551150198940) (lf 138551150198940)) (node (lf 942115) (lf 8265105231896812109908) (lf 942115) (lf 942115))) (node (node (lf 11476885643) (lf 3408193) (lf 7674611236765148987428) (lf 11476885643)) (node (lf 128105521160359) (lf 1597552) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512069) (lf 1008901980485435436) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1004410480049553444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981046451145187346) (lf 3342691) (lf 8560172046994641551398) (lf 10182981046451145187346)) (node (lf 7583834159) (lf 783705507516235792) (lf 7583834159) (lf 7583834159)) (node (lf 123159329702032) (lf 7822239238048180518958) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880243) (lf 990896933730746424) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 83567380365336) (lf 8707709980683172020280) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 837753101091291160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 113257214492736) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 14094426194) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1105927) (lf 3424537) (lf 115458116829196) (lf 1105927)) (node (lf 1400995) (lf 95668451278894) (lf 129756331606096) (lf 1400995)) (node (lf 614467) (lf 1116985074618040360) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1826879) (lf 1597603) (lf 1597603))) (node (node (lf 79174300680324) (lf 3490121) (lf 7453331372673524531236) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 981902379597906006) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 12482723884) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266859) (lf 1062939679261450276) (lf 8255266859) (lf 8255266859))) (node (node (lf 14295474325) (lf 3506545) (lf 7231925411090868355114) (lf 14295474325)) (node (lf 1466419) (lf 113259361976336) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 8265105211006091182126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896983) (lf 12617244732) (lf 7986896983) (lf 7986896983))) (node (node (lf 103914386186389) (lf 878294296783290396) (lf 8560226100085774745656) (lf 103914386186389)) (node (lf 12416639145) (lf 136349643374616) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 117661166649416) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 15839518828) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13490069639) (lf 3309861) (lf 7305676346494193844244) (lf 13490069639)) (node (lf 56628540203047) (lf 109962102112320) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 954855485616947240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 1044912086343999500) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892968591) (lf 3227987) (lf 8707773020082839044132) (lf 13892968591)) (node (lf 7315234853) (lf 136350381572208) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967695) (lf 927851479636181036) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590572) (lf 860288695306485802) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282159239) (lf 3391869) (lf 107763548586026) (lf 12282159239)) (node (lf 12416606357) (lf 1134986279256981520) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785989) (lf 900819988549009462) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621122665) (lf 1004418178778546244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117414157133615890572) (lf 819747502097350696) (lf 8560181066288524214332) (lf 8117414157133615890572)) (node (lf 67623924949035) (lf 837755296490553372) (lf 67623924949035) (lf 67623924949035)) (node (lf 1008927827197329564) (lf 138552290541646) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 6125057699778824273932) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 7231889365801174908940) (lf 1597573)) (node (lf 1826967) (lf 107214597963820) (lf 120959433146436) (lf 1826967)) (node (lf 68723570860061) (lf 954848888547180572) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 8043735292514105196622) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3359031) (lf 8707908119275567382548) (lf 1006739467)) (node (lf 57727112241189) (lf 109964249923656) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 963862686750916648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 14966489108) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3375457) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 1071961176664260774) (lf 900799095143497744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632502259728) (lf 1008923970718318636) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584194665) (lf 14966734898) (lf 7584194665) (lf 7584194665))) (node (node (lf 3959660571) (lf 10939924496) (lf 108863597101106) (lf 3959660571)) (node (lf 93696104730989123407855654) (lf 963853888912719896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1008916274136809536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 13556768842) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 107761535320076) (lf 4630683653)) (node (lf 10805813393) (lf 10939662380) (lf 8707908146763358076998) (lf 10805813393)) (node (lf 516151) (lf 783718697226567720) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 9150593983432754987092) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3547567) (lf 765702104391434276) (lf 1155085)) (node (lf 15637881001) (lf 981897981551394894) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 100059853537324) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129425576) (lf 909832139095752740) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321931657363) (lf 3260777) (lf 909818391979180070) (lf 86321931657363)) (node (lf 7583670313) (lf 9150404794865009737744) (lf 7583670313) (lf 7583670313)) (node (lf 50033618214931) (lf 9297996778346138517550) (lf 50033618214931) (lf 50033618214931)) (node (lf 1126035163082014898) (lf 1062950674377728056) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 18143888187405) (lf 900827138058944536) (lf 7674728341350577111096) (lf 18143888187405)) (node (lf 35737953558569) (lf 954846689523925016) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 116555749425216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1062964968028889170) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 9396191244) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 12215148598) (lf 120960372670546) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 7822203205952626606120) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3293515) (lf 846766897684250660) (lf 1171471)) (node (lf 3020251173) (lf 117658683834454) (lf 3020251173) (lf 3020251173)) (node (lf 8634058124478159274122) (lf 1116994970222805036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910023) (lf 3309941) (lf 7231952432688632627242) (lf 1677910023)) (node (lf 11289920813158002606098) (lf 123154966773776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 837769590544482358) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1062952873400721468) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 878304192388087836) (lf 127555697705016) (lf 88521223348365)) (node (lf 136901614297257) (lf 963853890657894424) (lf 136901614297257) (lf 136901614297257)) (node (lf 12839492374438441861204) (lf 136352864600136) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606910140) (lf 1826932) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11342585989) (lf 3162411) (lf 8560117993903508357140) (lf 11342585989)) (node (lf 88859811120685952419553314) (lf 116561319460928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 92366493450280) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 122604942688268) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3359063) (lf 936838890231824420) (lf 5436088337)) (node (lf 33538124849165) (lf 684626311150501904) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1117002666804314156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906717924) (lf 1004413778987139114) (lf 15906717924) (lf 15906717924))) (node (node (lf 1253401) (lf 3383707) (lf 7674737340853250474026) (lf 1253401)) (node (lf 12685090981) (lf 702645109048705048) (lf 12685090981) (lf 12685090981)) (node (lf 120960574963908) (lf 954863184077553718) (lf 120960574963908) (lf 120960574963908)) (node (lf 13872528070710259515448) (lf 1044942872669356095) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 221207) (lf 900812295390167080) (lf 8707800054874742849596) (lf 221207)) (node (lf 103916399648939) (lf 954848888547016732) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232471708) (lf 136353669906516) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 7231862344203410636812) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 155653) (lf 2023647) (lf 8707601870102859120652) (lf 155653)) (node (lf 1319067) (lf 963877533915988008) (lf 12617416764) (lf 1319067)) (node (lf 7010609527555859234970) (lf 783712101364776988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 136353804124246) (lf 778319) (lf 778319))) (node (node (lf 11342651537) (lf 3457327) (lf 8707754996888236507156) (lf 11342651537)) (node (lf 127005338443943) (lf 136350381572160) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848834) (lf 113260972589096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1004400583371014164) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026940557) (lf 3539287) (lf 11006804004) (lf 14026940557)) (node (lf 3154468903) (lf 702640709660016656) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 14630469676) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023))) (node (node (lf 10330428900450345598996) (lf 1597475) (lf 8707800044979138199594) (lf 10330428900450345598996)) (node (lf 103366442500260) (lf 6715371531134182948888) (lf 103366442500260) (lf 103366442500260)) (node (lf 1761367) (lf 9298276005921082507318) (lf 1761367) (lf 1761367)) (node (lf 140754200477928) (lf 107764958265412) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1204363) (lf 17249050873) (lf 7305712370893166362636) (lf 1204363)) (node (lf 2214830105) (lf 13086752812) (lf 8707908145663846449220) (lf 2214830105)) (node (lf 11658630518499585654812) (lf 116558702215196) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 843877) (lf 981897975981359182) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3326265) (lf 8560036937906308562980) (lf 5033517067)) (node (lf 7046766629) (lf 14362632278) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 1134999473396514856) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 122605479559188) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161207443) (lf 3514795) (lf 7674692302657953431590) (lf 14161207443)) (node (lf 4362461229) (lf 1008885487811002384) (lf 4362461229) (lf 4362461229)) (node (lf 123709085573265) (lf 123152819290156) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 1004410481391730744) (lf 1990771) (lf 1990771))) (node (node (lf 12550643867) (lf 1008913528579162128) (lf 11946328114) (lf 12550643867)) (node (lf 135802102669479) (lf 783709905562746904) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 14630469696) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 122609103437898) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1613957) (lf 3375377) (lf 108861046964236) (lf 1613957)) (node (lf 1008894837687255184) (lf 878301994572759086) (lf 127556905664586) (lf 1008894837687255184)) (node (lf 4362575929) (lf 11274649640) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 1117010363386036310) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997286160605194) (lf 3293509) (lf 7231952429390097743908) (lf 9887652997286160605194)) (node (lf 32438747488267) (lf 113262784806990) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175328519692063694914) (lf 963870381587218476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 12819136548) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 3244397) (lf 115459861659686) (lf 86321931657349)) (node (lf 7583834153) (lf 963849490866372624) (lf 7583834153) (lf 7583834153)) (node (lf 133605092925651) (lf 1008901980485582894) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 1004410481660166204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 51129237020685) (lf 963859940656201752) (lf 8560181064089500958776) (lf 51129237020685)) (node (lf 66524279136281) (lf 1116976278525181976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 119854284357696) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 14967079004) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 90169885884436) (lf 11208351879)) (node (lf 15369281669) (lf 1135014320695902262) (lf 127558113624156) (lf 15369281669)) (node (lf 11953940559313576148996) (lf 9150404808059149271080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 860290892316508172) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956871) (lf 3178833) (lf 8560172045895129923620) (lf 9731956871)) (node (lf 24741897609229) (lf 119857707090010) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 117653516058668) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 1004417077253636134) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 3449251) (lf 7231970447087142141994) (lf 5838921751)) (node (lf 12550824083) (lf 954842293356625936) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 12214337590) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 122608163913788) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730837) (lf 963877533110681628) (lf 7305793462074738245692) (lf 121508719730837)) (node (lf 136901614182553) (lf 756690502258327580) (lf 136901614182553) (lf 136901614182553)) (node (lf 121510733455517) (lf 1135017065582559304) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 129755190820972) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 155655) (lf 9445859000902036996286) (lf 7674593209172499939340) (lf 155655)) (node (lf 1826977) (lf 92369916395560) (lf 7748524331441874059332) (lf 1826977)) (node (lf 9224227823600260169882) (lf 819740901605031964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 136354072559706) (lf 1827023) (lf 1827023))) (node (node (lf 756688309946728580) (lf 3326257) (lf 8560226080294565445652) (lf 756688309946728580)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211393167559) (lf 8043708250025619996712) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 1004411578487455764) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3490139) (lf 7231889380094826070054) (lf 1204243)) (node (lf 25841409253391) (lf 6420223621556246741008) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 16912449580) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 105014769909802) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893333) (lf 89619861700624) (lf 8707908131370195288106) (lf 10268893333)) (node (lf 103366442385556) (lf 9150341748868272947224) (lf 103366442385556) (lf 103366442385556)) (node (lf 12618104422856248573974) (lf 1116994970222854202) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315186360) (lf 13288333382) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 3187075) (lf 101164465455116) (lf 1597587)) (node (lf 2214797329) (lf 1597484) (lf 8560226107782356140102) (lf 2214797329)) (node (lf 16980091067) (lf 10469900316) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 9150593980134220103758) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3277117) (lf 6936741473815424745508) (lf 13624254603)) (node (lf 11342766245) (lf 15033720928) (lf 11342766245) (lf 11342766245)) (node (lf 1477237857751474244) (lf 900815587817930796) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 108807456308923179341512744) (lf 1004400584444756004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 846767997195878438) (lf 7748434236364146507923)) (node (lf 3154452497) (lf 783705504295010320) (lf 3154452497) (lf 3154452497)) (node (lf 114912791167120) (lf 138546787516460) (lf 114912791167120) (lf 114912791167120)) (node (lf 8255332403) (lf 1004418177973239864) (lf 8255332403) (lf 8255332403))) (node (node (lf 12550627467) (lf 756694357796782104) (lf 103366441533496) (lf 12550627467)) (node (lf 135801968320663) (lf 819738702581776408) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 16912449600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1004423677142073424) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 8560226075896518934540) (lf 11074183301)) (node (lf 417827) (lf 927848737299611694) (lf 945870278742392912) (lf 417827)) (node (lf 1597507) (lf 981877083783659560) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1135030259722092640) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720901) (lf 3375433) (lf 8707691955289546227748) (lf 86321394720901)) (node (lf 102816082649227) (lf 116561319690324) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 1135007169977434156) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1044925280483532836) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235077) (lf 3441009) (lf 8707908129171172032550) (lf 117108257235077)) (node (lf 11216124835161132335144) (lf 1134986279256588304) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 133605361377491) (lf 11677859886) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 945860937725395004) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 107212585173016) (lf 7748569360841078079544) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 119856968712216) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 138546787516480) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 15571083368) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 91269397528596) (lf 13356032135)) (node (lf 30239321546759) (lf 1008913531397734458) (lf 15838642284) (lf 30239321546759)) (node (lf 125908377182341) (lf 900812289283194920) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 12818939916) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706443) (lf 3293521) (lf 8560181053094384680996) (lf 13892706443)) (node (lf 59926403964941) (lf 123158389456992) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300615) (lf 136347495432236) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630956) (lf 122606687518758) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429659287) (lf 3187075) (lf 8707709972986590625834) (lf 14429659287)) (node (lf 8929061901273685835922) (lf 1008885488885170192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 100063074844726) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393833) (lf 1004413780731969604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615939732) (lf 1135014318951071772) (lf 8707746011679214305340) (lf 8117414157133615939732)) (node (lf 67624059232307) (lf 756690506821730332) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218653) (lf 123159127523406) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 81373255860236) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 747674511742386188) (lf 1138821)) (node (lf 1826971) (lf 1135014319756378152) (lf 8560226106682844512324) (lf 1826971)) (node (lf 68723839311931) (lf 837755300114546716) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 138553498501216) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 900812294652559494) (lf 3277107) (lf 127553281785876) (lf 900812294652559494)) (node (lf 1384489) (lf 1008916278633300040) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 954855487496159272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3244381) (lf 801732000922091558) (lf 5570207763)) (node (lf 131403384971407) (lf 819734300642869264) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843385361) (lf 963886874261880876) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040714415) (lf 1004413779524010034) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416458905) (lf 89619861864464) (lf 8560136024794692288562) (lf 12416458905)) (node (lf 65424767508519) (lf 900803493190008856) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 927851479636181056) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 1062972120894373958) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8560136003903971360780) (lf 2483134469)) (node (lf 6509830161) (lf 117660831105068) (lf 8707809067571555745862) (lf 6509830161)) (node (lf 1564735) (lf 9298113862040845713436) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 963886876006727764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3440961) (lf 93469494558756) (lf 13624369291)) (node (lf 15637749927) (lf 16644595832) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 95665028186156) (lf 14027399367) (lf 14027399367)) (node (lf 128108474212521) (lf 891817740586237988) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981044251920580612) (lf 3178857) (lf 8707745999584586399782) (lf 10182981044251920580612)) (node (lf 7583686673) (lf 9150368766067990708240) (lf 7583686673) (lf 7583686673)) (node (lf 1728595) (lf 819750797209681966) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004423675531460664) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 107212584615960) (lf 846777892800528440) (lf 1286173)) (node (lf 9076653869361651826838) (lf 900803493190172696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1117005965339246656) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 14093639762) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 8117513225325939146764) (lf 2617368583)) (node (lf 1466531) (lf 107214061568046) (lf 13959594064) (lf 1466531)) (node (lf 680003) (lf 1134999473395957800) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1564767) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 85771571798154) (lf 3539273) (lf 7674692301558441803812) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 1008923975214694486) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981897982089117834) (lf 954865381221548076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 1062972118612672548) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408773) (lf 3178869) (lf 7305712387385840779306) (lf 14295408773)) (node (lf 32439284424723) (lf 116557896908816) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929188018558074372242) (lf 963865985285799982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798679) (lf 14966816828) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 107212853051420) (lf 8707800052675719594040) (lf 121506572230805)) (node (lf 12416639129) (lf 138548666662936) (lf 12416639129) (lf 12416639129)) (node (lf 53332555767837) (lf 119860189937736) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 950335) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11342651527) (lf 3326245) (lf 93468420816916) (lf 11342651527)) (node (lf 56628003266567) (lf 1597504) (lf 56628003266567) (lf 56628003266567)) (node (lf 8412670170696942895236) (lf 963862685005905960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1062954524816015372) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842263877932630150) (lf 3277139) (lf 114360215797796) (lf 7600842263877932630150)) (node (lf 4094009357) (lf 136352529055856) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717255) (lf 954873077803057196) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 860290894329774122) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429642887) (lf 3416479) (lf 8560172049193664806954) (lf 14429642887)) (node (lf 12685041829) (lf 702645107706527768) (lf 12685041829) (lf 12685041829)) (node (lf 121510330785941) (lf 123157516910646) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122617) (lf 13154902084) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 270359) (lf 878301994170105896) (lf 8707755018878469062716) (lf 270359)) (node (lf 94902964506261946789871642) (lf 85766202294300) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9298167940976811344028) (lf 117661971955796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105583) (lf 6272631652368769122316) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 7674611223571009454092) (lf 1138823)) (node (lf 1564815) (lf 107214866432044) (lf 127556503011396) (lf 1564815)) (node (lf 35738221912093) (lf 85769423683612) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714698912) (lf 954876378217087054) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1812045835) (lf 3424567) (lf 1044916485195890708) (lf 1812045835)) (node (lf 3825541159) (lf 13825761358) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9298122875837170237480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1004423673115541524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3408225) (lf 101166210285606) (lf 10403094675)) (node (lf 1071961176664260750) (lf 9664036880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716465226540187664) (lf 117655261069356) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194641) (lf 1062972119552196658) (lf 7584194641) (lf 7584194641))) (node (node (lf 6107144219) (lf 13087408144) (lf 8707755013380910923826) (lf 6107144219)) (node (lf 93696104730989123407855638) (lf 1008889885857513496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 109958679560256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 14966931530) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 8117450174931155845132) (lf 4630814725)) (node (lf 15100813469) (lf 13087146028) (lf 1062958371496099910) (lf 15100813469)) (node (lf 516143) (lf 819747494782402600) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1117009263874408532) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559947) (lf 3178821) (lf 6789203550022498926628) (lf 15944059559947)) (node (lf 1044936279962468516) (lf 1008919577168183374) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012101) (lf 900819985864507436) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 1004413778584485924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876947) (lf 3309929) (lf 114360350015526) (lf 10268876947)) (node (lf 4362444817) (lf 900799095143661584) (lf 4362444817) (lf 4362444817)) (node (lf 102158438020456222141603906) (lf 900815587818078254) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 1062972119954849848) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 33537319477269) (lf 10939990040) (lf 107764488110136) (lf 33537319477269)) (node (lf 35737953558553) (lf 963853888912883736) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 1117009263874179136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 1062972121699680338) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1171591) (lf 3490077) (lf 8707908114877520871436) (lf 1171591)) (node (lf 10773348921001831055364) (lf 13087719478) (lf 127557442535506) (lf 10773348921001831055364)) (node (lf 1728707) (lf 783718701655769128) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1004384090159480844) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154255887) (lf 3359055) (lf 7305793448880598712356) (lf 3154255887)) (node (lf 4094009387) (lf 117655261069379) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 109955995140140) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1004400584578973734) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 3342709) (lf 7674674290458467172394) (lf 3691192343)) (node (lf 11289920815357025861650) (lf 9664593936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 7822257256844736544822) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 1062954528037240892) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682645) (lf 89620667170844) (lf 129754720993336) (lf 121506840682645)) (node (lf 136901614297241) (lf 1008889886931681304) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890978005) (lf 8265069196502723313736) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606779068) (lf 1062972122370768988) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13490069637) (lf 3195179) (lf 8560136008302017871892) (lf 13490069637)) (node (lf 88859811084653856798556166) (lf 117658683621440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1116985074618204200) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449944167) (lf 738671709124853780) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389081661512728588) (lf 3408215) (lf 115459727441956) (lf 10035389081661512728588)) (node (lf 59927477723173) (lf 6715299469142098378768) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297806) (lf 1135017065582231596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16913375466) (lf 945860936517435434) (lf 16913375466) (lf 16913375466))) (node (node (lf 31337759301653) (lf 3408255) (lf 108863060230186) (lf 31337759301653)) (node (lf 12685090965) (lf 85772107743256) (lf 12685090965) (lf 12685090965)) (node (lf 120960574963860) (lf 9150539923744552026166) (lf 120960574963860) (lf 120960574963860)) (node (lf 13872496543863466164280) (lf 1044942878508122180) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 221199) (lf 900827139132686376) (lf 115461338054716) (lf 221199)) (node (lf 103916399583387) (lf 963856087935975452) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 138552693194836) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 7305649320498383061004) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 286725) (lf 2023615) (lf 738667312487628812) (lf 286725)) (node (lf 1319063) (lf 981877088682983464) (lf 8707908141265799938108) (lf 1319063)) (node (lf 9224227824150620029098) (lf 783712104586002460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 138552827412566) (lf 1843423) (lf 1843423))) (node (node (lf 13490135185) (lf 3178801) (lf 7748542319452104507412) (lf 13490135185)) (node (lf 100617059360903) (lf 136352529055808) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 123156577386536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817677) (lf 3359067) (lf 8707908128071660404772) (lf 114909770817677)) (node (lf 3154468879) (lf 702640711002193936) (lf 3154468879) (lf 3154468879)) (node (lf 62127843434569) (lf 15033172012) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 1044928579018416170) (lf 7584210991) (lf 7584210991))) (node (node (lf 1261038683667218452) (lf 123158389325859) (lf 127554758180906) (lf 1261038683667218452)) (node (lf 103366442500244) (lf 756688304577249304) (lf 103366442500244) (lf 103366442500244)) (node (lf 12618104422856248672326) (lf 12482773050) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410315186360) (lf 122608700784708) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 8560090967907697573900) (lf 1335435)) (node (lf 2214830097) (lf 109964249595948) (lf 1044942873474957380) (lf 2214830097)) (node (lf 11658900736126696767532) (lf 117658213859356) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876645) (lf 9150566958536455831630) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3359035) (lf 8707610890496253411364) (lf 9597722763)) (node (lf 57728185999397) (lf 14362894422) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 819750793317302316) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1004393987374891044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 3539297) (lf 103365233573926) (lf 12013756563)) (node (lf 3154485265) (lf 79172353753104) (lf 3154485265) (lf 3154485265)) (node (lf 123709085524113) (lf 1117015860944044076) (lf 123709085524113) (lf 123709085524113)) (node (lf 8255348851) (lf 909832140437930040) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698127515) (lf 89619862257680) (lf 8707908135768241799218) (lf 14698127515)) (node (lf 135802102669463) (lf 9150368770466037219352) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398212635) (lf 15033172032) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1004418179583852624) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 8560181039900245147660) (lf 10000375941)) (node (lf 303139) (lf 95668450885678) (lf 13556940874) (lf 303139)) (node (lf 4362543137) (lf 927833887449907240) (lf 4362543137) (lf 4362543137)) (node (lf 1892515) (lf 1135024762163953750) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 7305739405685070168100) (lf 9887652997285959254020)) (node (lf 90067113590792198824411146) (lf 1008922875703066708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 1008906378532012076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 11006631972) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537345173) (lf 3342701) (lf 127554489745446) (lf 10537345173)) (node (lf 7583637521) (lf 1008885487811166224) (lf 7583637521) (lf 7583637521)) (node (lf 118211795902611) (lf 95665028333614) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 1004411581171810364) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51131384569877) (lf 963877532842246168) (lf 7674755362948341383224) (lf 51131384569877)) (node (lf 35737953443865) (lf 900803495874592792) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 123152819290176) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 15570108479) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8560027921910960783380) (lf 13355835527)) (node (lf 1026913085091496068) (lf 102265520652346) (lf 14764900444) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 9297978760649094119464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745239183) (lf 3211601) (lf 8707745998485074772004) (lf 11745239183)) (node (lf 59926403964965) (lf 119859854573658) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 119852807749676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1004418176765280294) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3473785) (lf 7674692304856976687146) (lf 10268893331)) (node (lf 16308986035) (lf 9150539902853831098384) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 927841584031465526) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730829) (lf 981891931620196380) (lf 7674728343549600366652) (lf 121508719730829)) (node (lf 1116994424628641944) (lf 756690503600504860) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139103053766813) (lf 116562057658446) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 129757338304620) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 91268860657676) (lf 155659)) (node (lf 1269911) (lf 107213658914856) (lf 108864805060676) (lf 1269911)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 138553095848026) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022584452) (lf 3162419) (lf 8707800032884510294036) (lf 900803498022584452)) (node (lf 8486285992611741450374) (lf 927851487487967304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 927833889731887144) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 909808494965243924) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3539291) (lf 8707628905994274553894) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 756683906530738192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 1008919572671741996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 122606955954218) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416393367) (lf 107212047745040) (lf 101167015591986) (lf 12416393367)) (node (lf 1499191) (lf 783709901133545496) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9150539925943575281722) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200363192) (lf 14966898758) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8560117989505461846028) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 113260637044780) (lf 8707800060372300988486) (lf 4362346521)) (node (lf 139100906021021) (lf 136349911810076) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1117005965339525198) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3350935) (lf 7231889378995314442276) (lf 11476787339)) (node (lf 128104447402149) (lf 15033983072) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 11677319212) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 1004406082002976804) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 3260771) (lf 7453367402570055188518) (lf 1220629)) (node (lf 7583686697) (lf 7895990169053459496976) (lf 7583686697) (lf 7583686697)) (node (lf 123159329751184) (lf 1135043453861691436) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 12819300408) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111115) (lf 878294296514854936) (lf 8117414170323392626744) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 9150404799263056248856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 981897974504865856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 114362028032080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 8707800028486463782924) (lf 13221666949)) (node (lf 1351843) (lf 981891932828155950) (lf 120960238452816) (lf 1351843)) (node (lf 565315) (lf 1008898681950535720) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1135043453861691504) (lf 1990851) (lf 1990851))) (node (node (lf 702640716170477700) (lf 3424585) (lf 828752499174735908) (lf 702640716170477700)) (node (lf 129204361715851) (lf 1117009268907638868) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410416439435) (lf 102258876825644) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 1062939679261188132) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295441557) (lf 3457393) (lf 1044926380800540710) (lf 14295441557)) (node (lf 11216124825265393434640) (lf 109960827043856) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 133605092909203) (lf 927837188266770478) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 1004418178241675324) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 1135014318682636312) (lf 114361557975096) (lf 85837127663781805736280076)) (node (lf 11511056563710617518104) (lf 123155503644696) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51133398294557) (lf 1135043453861691456) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 15839256684) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10268844167) (lf 3227941) (lf 747678909788897300) (lf 10268844167)) (node (lf 56628540153895) (lf 102265521045562) (lf 1062977063193772136) (lf 56628540153895)) (node (lf 1026937276696404162) (lf 11274813480) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 9396019212) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3162451) (lf 8707755005684329529380) (lf 11745222791)) (node (lf 4094009381) (lf 1117015865977405536) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300559) (lf 138546787123244) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144620) (lf 860285396771553322) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282159251) (lf 3219847) (lf 846770196219133994) (lf 12282159251)) (node (lf 12685090995) (lf 9150593946049359642640) (lf 12685090995) (lf 12685090995)) (node (lf 64327135043605) (lf 1116992771199598646) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393785) (lf 936856487451033668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414157133615939724) (lf 92369915838504) (lf 7674737350748855124028) (lf 8117414157133615939724)) (node (lf 33539064422427) (lf 783712100156801052) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053717661) (lf 13825343566) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 8559955859918876213260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 6789167508031340363788) (lf 1204357)) (node (lf 1237135) (lf 95668450738220) (lf 115461874925636) (lf 1237135)) (node (lf 33539064438813) (lf 9150422815860589019164) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450596896) (lf 16643981424) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 900812294652559492) (lf 3309875) (lf 9933062164) (lf 900812294652559492)) (node (lf 2751782949) (lf 1008916280780783688) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093634) (lf 9150539916047970631720) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 12819005460) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422773267) (lf 3277149) (lf 6936804525309719674918) (lf 3422773267)) (node (lf 131403384938639) (lf 837748699420786704) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1008922871206674476) (lf 62128917192721) (lf 62128917192721)) (node (lf 1076488969238724782) (lf 1004417078058942514) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635278484) (lf 107212047908880) (lf 8707709977384637136946) (lf 828750302635278484)) (node (lf 30239992635415) (lf 10200907800) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 954873077803057216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 1004418179181199434) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8707709956493916209164) (lf 4630618117)) (node (lf 6510092321) (lf 123156241842220) (lf 127556637229126) (lf 6510092321)) (node (lf 532543) (lf 8265105201110486532124) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 9150566961834990714964) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3506497) (lf 8560054952304818077732) (lf 13624500363)) (node (lf 12416524453) (lf 16912449571) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1116988373152940076) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 891802892548751396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 882796794214907942) (lf 10182981046450943836164)) (node (lf 4362444841) (lf 819734301314039824) (lf 4362444841) (lf 4362444841)) (node (lf 50033618231379) (lf 9150404811357684154414) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1044940129259290680) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944730714125) (lf 878301993096364056) (lf 7305793459875714990136) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 10201071640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 963886874261880896) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 14966997074) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 127552744914956) (lf 4764852231)) (node (lf 1351717) (lf 100066497396790) (lf 8707908152260916215888) (lf 1351717)) (node (lf 1614019) (lf 783718698434543656) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 127556167467103) (lf 1876069) (lf 1876069))) (node (node (lf 85771370446980) (lf 3162443) (lf 103365099356196) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 1008923977362178134) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 1008908577555300396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 105014367256612) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3195253) (lf 8560090984400371990570) (lf 7822122132367603810436)) (node (lf 11289668611578869858322) (lf 117657408552976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8929206032956583854226) (lf 1008901981559586862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 1004423675799896124) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 878297595318222876) (lf 115461069619256) (lf 103914386186381)) (node (lf 16711622839) (lf 8043708241229526974488) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 123158724870216) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 1564788) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13490266247) (lf 3162407) (lf 8560054943508725055508) (lf 13490266247)) (node (lf 56628540137479) (lf 113260637044800) (lf 56628540137479) (lf 56628540137479)) (node (lf 1026937276495052932) (lf 981877083783823400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1062926485121916940) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3342675) (lf 8560226089090658467876) (lf 1187857)) (node (lf 7315365933) (lf 138551552344176) (lf 7315365933) (lf 7315365933)) (node (lf 113813078204559) (lf 1008916274136809516) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371817700) (lf 1004406082405629994) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429905047) (lf 3539325) (lf 8707746001783609655338) (lf 14429905047)) (node (lf 12685041813) (lf 6715317487938654404632) (lf 12685041813) (lf 12685041813)) (node (lf 117112149942421) (lf 12214730806) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 13154115652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270351) (lf 92369916002344) (lf 114361826410556) (lf 270351)) (node (lf 94905178124558541550665754) (lf 900805692213264412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 119860995244116) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 6789140486433576091660) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 93467883945996) (lf 1204359)) (node (lf 1826959) (lf 4295327779) (lf 129755526299716) (lf 1826959)) (node (lf 68723839311917) (lf 1116978477548437532) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 8043744299713359953998) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 2885787659) (lf 3506487) (lf 6789149506826970382372) (lf 2885787659)) (node (lf 7046766631) (lf 13826023502) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 981877085260431400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1044916484390510612) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 3440993) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 1071961176664227982) (lf 927820693310373904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771728) (lf 1117010363385823276) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8657969257) (lf 860290895269298232) (lf 8657969257) (lf 8657969257))) (node (node (lf 6107389979) (lf 927831143100301328) (lf 114361155321906) (lf 6107389979)) (node (lf 93696104730989123407757334) (lf 83570400264216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1117002666804314176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1155205) (lf 3244301) (lf 8560172032700990390284) (lf 1155205)) (node (lf 10805780625) (lf 136350381572140) (lf 114362765934666) (lf 10805780625)) (node (lf 1564859) (lf 837761893560320040) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 8265123247394833252438) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3195205) (lf 7674647265562168016932) (lf 24740957921293)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 12214255660) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 1004417077119418404) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235091) (lf 3342697) (lf 8560226090190170095654) (lf 117108257235091)) (node (lf 7583834157) (lf 9664200720) (lf 7583834157) (lf 7583834157)) (node (lf 102158438002440724053245970) (lf 11677466670) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 105015709433912) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 33537319477261) (lf 13087473688) (lf 8560172056890246201400) (lf 33537319477261)) (node (lf 66524816023607) (lf 981868287690801176) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 1008923970718318656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 122609640308818) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1237127) (lf 3522845) (lf 6272631656766815633428) (lf 1237127)) (node (lf 10773348923200854310916) (lf 1008913531129298998) (lf 129756465823826) (lf 10773348923200854310916)) (node (lf 1613893) (lf 819747495453573160) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 860280996711710732) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301739535) (lf 3440975) (lf 7453367401470543560740) (lf 5301739535)) (node (lf 3020251149) (lf 117660831318102) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139655) (lf 524332) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1004410480183771174) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838675991) (lf 3252619) (lf 101166478721066) (lf 5838675991)) (node (lf 12550856883) (lf 8043708236831480463376) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045651) (lf 837769593765707830) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1062952873400983612) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638221) (lf 10940022812) (lf 12348981304) (lf 103914654638221)) (node (lf 12416524441) (lf 9150593950447406153752) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 954873079682203720) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 122610311397468) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11342651525) (lf 3244331) (lf 8707709960891962720276) (lf 11342651525)) (node (lf 88859811120682653817520134) (lf 123156241842240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435608825863) (lf 1134999473396121640) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 1004392886789505044) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956877) (lf 3424599) (lf 120957285662756) (lf 9731956877)) (node (lf 59926403915789) (lf 684626312492679184) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 13825065004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371817700) (lf 1004418177033715754) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 31338296188949) (lf 3441023) (lf 8707755008982864412714) (lf 31338296188949)) (node (lf 12416491669) (lf 702645112269930520) (lf 12416491669) (lf 12416491669)) (node (lf 117112082825364) (lf 963870383332311094) (lf 117112082825364) (lf 117112082825364)) (node (lf 13872528070710259417144) (lf 1044942872669577284) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 188431) (lf 13087604776) (lf 8117513251714218213436) (lf 188431)) (node (lf 138001394393259) (lf 1008892084880769052) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 119861129461846) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 7674584201973245181964) (lf 2056415) (lf 2056415)))))))
set_option maxRecDepth 524288 in
private def p32589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c8e184a50492114432b82e1261a40b404f8465117a20b443d92eca61b018488e805f00ba007c009863f0c7a3cbc798930b0442075c067928b00e60a7c621530b83be040c067530780c244741248657260d4c2612486570cee4324983c29b04b9122e03191c300a6007c24591bd260e19dc864530780a6018c8e1886b105a21dc030911d049219fc14d827d260a0c148af448b90e620dc462886b105a232433f845123be195c31e863b094a122c23385850ab6158c2aa91d6a60b18e431f8063238619fc030911d10d620b443b805304920a6c13e830305a94c0e3de8748a6030bcc8ee52ff854a097212dc4a104b54bf61529282a5b34b642b6856723b216c48eb52d991ea256496c87490f764762974c4dd25d2477a97ac2ff04bd4ba634d86e706a6093432b863f0c7a18dc797872b0cf218d433f868123864474036849f055a0a44440c76702ee0eca12dc881239202dc056915f205a096c968c2ed05ca477433a90c884b722048e492fd118a20dc43988c1106620fc056902d25d2195c04c825b0185220697486571102231441b887325a24ba444088bd105a235c2278637013200a400e84a52386126c26e84c90daa1b248af91dd015619d481690c905e21b548af80ab205a2304419883f089e195c04c92f501854ba67978f31006e00ec01e902d20f2432405492e90ce2473c25491da9103477c227865708d2156c31d8029004a3cbc79892e30ad2158c83c91d923ae155c0d792ff2386128c44091cf25d240b297fc0290c7600942ab81af0aaa18dc00e80151e5e3cc424d859101da08840ee819102ad4b468ed86710cda43248ee824725e2097a440c5a1089e026425291db110219c433680f72192477497886c901864b4426552fd889e195c31d8029004a02b4816803708d2156c8ef85690ac6476497dd1d70b62155a97cc8d712da22f297bc01d002a098c04852f5918a20dc43988c11066251445e882d11ae03dc04c92f5219219d48ee86c90dde132428784dd0a5a473a97ac0f7003a005497a928284b702b48168037016e457c12586370052007407c91cf25ee096c864867123b612948e184ed09354bde07b801d002a4bd614a8090a5df19dc864803504bd12e633991dd0cee4324978866f23b6195c31b809908a612e48e7871925de1bbc94e84c8a5e30b9c17f915f015640b2977c029003a137426f849b238512e633991dd0cee432404c8029002a12e483c92ef205a0bfc9788470a5e7155c8eb52f18ce64774364845323be195c2bc857723b2475c3dd85a325824a7426552ef8cee432425c90791e5e3cc405492e8897319cc8ee91df0cde476c32b8247007212e481680ab22be0b9c96f886f1066251436488db8e361bba25cc67323ba1b2404c801508ae0bfc25c8470910306bc2d0801d002a024414a808f01323cbc7988191031a088405880af2392457c229824b0daa22048de88db0cae19cc33b91dd21920bb401a84cb04b6235c4b6886a91b700a400a847291031b541258453052a132c46b88db105a20dc435888125d64324156911d05be4bb618282c8a5d700dc12582e50cd6096a974c01d002a029c08292e5011d4b9e22792e320f2009400a8f2f1e6211842328569006e476481681e3014e055c972c191031a0882971c667007615bc23452e18ace045409b52df8cd2097a96ec76702ee166a96dc22b0406184c430897b12354b662d085b123ae115439481150a814b5e09b92d590e24b4e4a4884a8973199401a824708a6477c12f886b10de20b441988d7125220fc4a284c90996031c06186f30dde13742e880f70a1e47648e785730a5a12e425791d723b6470c394867f0c694b4646b896d10794b3e0258472a59b057c3a792cb83121dfc964c857124a25a2963c209040e0c7c40183b4a58b1b7432a802905ad4b0e21d815d0ea20e7c3bf889b12f625824a1c7a10b7d025e05580ce812b025c00980948c47181c31146f588b6250a159c68f05660e8c03482908de31bd431386f0a5831b2437949438dca02dc26b47ab8f56101a376c71b0cb20bdc3de834f1112222c4178833128624e4376862b0d594ace0038005256545e68ad877722f14afe08e811b04414af617092a4a57719bc3399106a573223c4b68954a56f1c5427e52b588860c723f1c60d0e2a14023f0c7e10fe21f8a959c72b06b54ac630684fca55f05a4110529ba53621ea956c96d11ad4aae41688c8a553001c000868104f94a86003800525414a9e4b6887aa54b001c00186cb059122960b68220907720ec45252a3906a23d249bc82f126d4a861f5872b06b9225641a889490f321e44b78890a53f1bcc94ec8d7253725b44a0529990fa09f294bc96f10f10c662218318a52b20dc46d487d90f225bc43e489392da21da43fc89312be21fa949c921108f2544423470182e205d401746fd8e0218e437e417382e605bc017416982d2059c01752918f42069c2df528f80da0a42946c8a712f625c2945c07100f600ba944c2f305e20b6c8105287a2060be48005007a2120be480352858e421c748f05283848e096a940caab0a6e2a9a93fc9911506265c19a8a489323264452a8331135149f693b8a74a4f349e493d8dd70a2e2d3a93dc5110a0e37b293cce1116ba144c6ec499186660d244c8527794960ccc559527586660d2459a5273809611da938c2370895) (ReplayFast.packedGroup 6 0x156c2b192faa5cf1f5c37e482f905e21ec8ee52d9854a0b6c941487b8cae477c0ed8673237a096c94c88c5106e21cc33a90c9048e232497f482f83b602648ef8657105e432433b91bd089e096c94c88bd118220b4419892910f620fc4a291c9016e02b48af902d04961b2c01b82ed018618d437780f70cfe1c6497b91c3096a473a94cc44f08ca118401b855b205a02a4973487b90f61b240ed882f219219dc8de844f013200748ef865711ae24a426484dd2542470c33f84a50c6a20d4125929922be46b43de80ab0de60c0481652a18c7a18dc25a849aa53309341ba918e90f71b240ed882f219219dc8de91df0cae473c2548719106a1bac3de91ad253220b443d52998cee46f422791df117a4b8c950487ba3be195c364871903b620bc8648677237a12a441a86eb0f7a46b4227809911ae24a4264837525d2463a41ac44f0132009432b863d0c7625044a2882d1066235c46084cb08c216842ad856325e520be37381db0d36195c123825725e219e424584530d9212e425d84b3239e470c38c867f0dde18d4376c94112da24a225cc6c90971122e0ed91c9015a40b405b915f0d961a6c37382570cf24bc4123865725de21bc419894511b5076e8ef86570c7e18f431c848b25da4324123931f237a19cc02291dd005e076c83c803910f61bb488e8681261221ac438882d106a24a441784530d9218d2376d1df091618fc31e92ed21924c7c8de8045005e21ec15286ec905f20bc8e4487b8e521cac8eb812b231d21de3dd856d0e911bb697690c903b641e401c91df0916091c32b825d10d620b4494887b10e220d431f863d263e46f4022802f0ce6477431b8f310dda457c36582e710ee472422980a50c6a0b2433f830323860a4c259849d08e2151c96e48778cae18f431c882fa5b21362376c48b25da432498f91bd03b641e401c82470cae0974435882d111e18fc31e8045005e043431f863905ae0fa41ae8365231d076e245863f0c7a477c97690c9263e46f4022802f021a19cc8ee82470cae18e47978f31023e463c395932b0dda21ac436882d105e223c444835d07d24a64997915f05b221dc88e831126624afc816810303b6034243bc63923be122c97690c90c7e18f498f91bd008a00bc08f918f021a091c39586570ce6477499586ed10d620b4447835d07d24cbc8af82d9060604848eb932910ee156c340827d00b64cb2998c303008a3cbc7988311257e1c6c0c8834f01ee03e404784bb239d4cbe97690c9048e477c245863f0c7a4c7c8de8045005e047c8c7872b021a195c33991dd26561bb4435882d0242475c99489290ab6115436586350cfe4cb68e184b308e14a6631f863905ce4a62376c2471e5e3cc497a902d04b20bf437691aca6574bb415290c8a5eb091c01a92f4a65311544358871105a20d447789590a821d2498185a10f5e1eec8d691d90af207942fc531fa5da432401e844f048e477c32b9329008241e498f92e2a6534bb4864803d048e122c8ef86570c7e18f40179327263f231441b887325fd4c5612382e304bd4bb6245863f0c7a010c0178677237a477c32b92ed205a00dc98a931f264f113c971846920f2158c09091d6a63f19d48ee863f0c7a010c017810d23be195c31c88bd118220b4419888f128a4c7c1ba918f049a1cac1ae83e905ae457c992c6cb05da1bba98fc67523ba477c8d6931f26471ef437853158cea1c6c8ee52ed8cea477497691ad0e364c52990c239032d4c5633a9314a63f46b433a82f723b94c568ee930785ee3422982c105239d4bb6245863f0c7a010c017810d0cee46f422791df1e5e3cc43769079007615bc97681b525c6212e4618835109604da976c04301ad4a6616b915e8ddb4c2c0f092bf01fe033a245c48b1192477437691ad253219dc8de803b25430e0483c5299891623248ee86ed235a18fc31c8f2f1e62432401a902d2532457c98e82d6a533122c8648061223a0a6c46491dd0492018c8e1867f00a60c1494c92bc919319d433990c9007a46f2376c061223a0a7c32b91df00a6018488e8063238619fc00f848b0dda457c95090c90cee46f401b902d094a004c464882d126a1ab438c931491930bac3658003049218fc31d88c8a5430bac36580030492477c32b863f0c760a6c12c886b105a232643b887b111e09fc16592a1071e0fa41b6918e8ddb122c030911d0492195c37690c9053600f48de867323ba4c1417e82588ddb122c030911d00c6470c02f805d0026477c31f86391e5e3cc433b8675237a47742528037007640b483c82d506061bb40e8c0cf03a2076c110448b80c2447403191c300be017400991df0c7e18e47978f3109164c248de84a5260e432433a91dd25da457c464902d05aa0b5c181931d235a4c7c11081a5012e1bb607b829f0dd94c7e009810301a54c7602f805d00264c2c98dc3fd044123262458061223a4c248de9307219219d48ee80632386129433f845100a6195c23288bd105a232424484dd05f219d48ee824923be18f431c93190d92135c8e453198cae119445e882d125219d48ee863526221cac3de918f262f0dd48d652ed8916018488e9309237a4c1c864867523ba1b2c03191c3094a11448ef865725da46b417587bd26214c568e79313820a034a988c4650de64c3e460930d92be2512976c48b00c2447498491bd260e432433a91dd0d96)) (q (ReplayFast.packedGroup 6 0x182c2cc461f8c0e187a2e1c6090b8516fe30485be8b7b18242de45c18c12170230ec6070c39186e303861a8c43181c310536188b24e3a96cc67525b14d4622e9350a687094c9a146538ca64d8296ec60b25b9220622088808567094415953a1830a4e7e48f885392ca214a18ec28b05221a4c18e486390c6080a9cec03b08cd4cbe997846692072494481489d92ca22729cdc1a503d14e663a3939788ce23144ad539582262eba9c9c84d12b54e463398476a71f01b434c849e8f3b09543d1879d06d94e3607780eb005d119e2278466a717006c31e80d8a7131914011828ea70f11043af816b07654e162ff88230c254e062f4861ea1230ce419d8b4890b7208c2ea813126da216c9c05081a122159c2b19080a12342442b792168aab11742aa506da26215bc8365383849e010c9a9863701b14e061148413033607329bfc1af01c608829bec81b0c064ddc29b8907121225ec4ba891b11fa184c0fa858aa6f7206c2ea936d0456249c0e6885f9176217a9bcd37916160cfc5885379867a0d246285377833e1e6c29b85aca6eb1e8c20346178bfe185a932d21d212a15ac9325373888205ac1d75371834200ba9b7c91f12c725944b1536d8bfe08ac2ea8612970b4db49b78b87077e2e129b7c3cb078a317a9b6c3cd07860f245d4536b9b76370429b8dc4a6d31a3c35d536780c20104046532d8cee4cb29b2c35b2447223c45e5099a132488c2b29262975f113c01d8135265e119a2aac7390aa92e365d78b8c983f117422b857e982f363460f8c170822300a9b1c60b0eca124c2ce4555825615526c6cd8d19da104c66d53618c8a008c1484409887e10229afc04300c20232632c2410c3d220e4578882975f2ebc1e383bd18c92ebe63e83c11add2e365d78b8d07762f129aec1210aad4d6e00d802301194d6634b9352a6af43f42ae90e2a6ab0db401782cd035a102a9a9c06105214d46304860b0aa11a5e34b869310190d6e126835a9b1f0cd46a44d8d882e10746c64c339866363c2098dbca69f1e8c204534d88ba15529a5c67501b129e650089c1078e29e29a4c2510d1e0a32205c43f08154d1e21f87a308154d160d281eea6871b9405b82d6863f110c18f5019a04240641709036a0430bdc16e9020a683197435742c78496027c163533f86364cf6389870f0ca9118e22784629843092c04f82ca969f2d3c61080bf19e14cee7058e190b92384299cc16d0b354cde01b9332a66b092c05282caa667198c23448c59232231247ac1150072159c96f92d50269213648c884c84bb19a412388f511de25244b6887112aa0974998c3cd0e8d4cbe463884f915e213a996c05101b14a3e34c928ea657039c0855329902e112a993c5ff103e145c30a531f889e198c23253198cc21ef437953178cca1b2c125809f25ea0b24984d2a710d54c0638e90e0a5ff099c412880ca5f71164306860b093d4bde05282c8911f25b444752f39a0e1ba470a52f1825615621cec43b07394bbe33880d89dcb116403380f3093d248e22c860d12463b92976c3a1251d4ba633892d980920362968c0ad09a94ade3058701005e0684110529d8a2e142c5a941cb8bfe18540e5885b923a1e7e4ba885a84cf1e7c3ce865481b3093c13340d581aa005406c428f84a20a3a947c251251d16be0ce85aea393183407992b6928b02b426c44fd88b20c7c27e892380da127a46bc7a50a9216fa464c8b710f724944914837808e4afc01748338c0e17ac30f41f3809e11ca0f8c1f1040a07ca376c6350dda1bca416c56f022604da12dc65f04b9076e32b81db23b619c433790c9237a091c01e825b04be076c8ed8671219219b4980448b85fa097a12dc1db23b6477c4398837118a20cc8d6887b231e1cac435882d11ae223c33791bd0ce219b48ee844f219200f412386570c7e18f431d863908ca11a4993825b0ab6158c24591d72392155c36485a10996003c052835d22be0fa416b483390e620dc462886f106625140ed91db0cde46f42278671219200f48ef866d23ba195c3de82fd08d21bcc24586c9239121ee0ed91db0cde46f422791df25c60ddc83c4835836a17e2417c5270c451e3e123886b04b91e2e3c787f30f1518ce123825c8c634c3443744b991f625ec428448b8ade15a42b1907923b2475c09092e888d71eec37941db8c6646f433b86732192477424581db0c6646f433991dd0cee432497891df105e1ca48eb86310c5e026401286570c7a18ec25c846b0976155c8e785a10e32132c94e86ee8c67477c417863103b6195c22f883523b215a412d8461118223144198837128a21cc319902d0156457c976867511924b6241ad1df105e1ca48eb86310c5e076c01286570c7a18ec41a91c9016e02b497485b122be40b42ac92d1006e161497791cf095221ec23091dd11821c6441989450ddd4bbe8ef872923ae16c4318862d0cae18f431c84d309ba13b48e184a508ce121494cd2ab117920d60ed8633205a02ac8af845f23be20bc39491d70c6218bc04c80250cae18f431d825b253220d445e88c5105a20dc46b8873099616842ab857520f200ec976867525b34b6486452eda3be20bc395918f0c5e1a6c8ee867905c2195c977463388be477c417872b231e18cc318862f0c5a076c34d825b10f647749768678a5df1bcc3de9316a5db00dc98c8375060246b2974c63d0c76) (ReplayFast.packedGroup 6 0x16b2a18c2110b8150b6140831b0632200ca16542f85020c7ca16c217076950ae2a192dca6ef03cc9bb54298186509e42188c6a84b02dc16a542380964e3aa10c041262a00baa0fc48d09f1507698e9390a837011423853fb8d2a12729b6c22b02624fec9b654198486209c3115417891a1302a0ac9091239504e9ee8466a78f209c9e3541191f6246c30b4287850e0dac017540f80c200ba9dbc827276d50360d081a32515502e0659409819a4ada9f6c19b27d9501e0d081a3005d50160d48220a80705b42ce53ed88364fb2a00c15d03114ffe0d29346a7fb185c9fdd39f03154fe63b0880c8e671ccc40653f7926e21b294ac8b710f6185a433d29510cd4fd60cd8413039d4fce46784aaa7e31ff420553ef83364fb63cb83f8a7d71b74169501d85e24072452c60b11494fa64688920828b051409d802ea7cf238c49953e591fe16329f1c617273e06229f0c04b08e14f7e18c831f0e1e0b5a9eec875118d4f6e2ef861ea74b112c9d28188a7b31eb42e153d788f61d5c0b2858ca7ab05ac1d94977808e034242fc85f12ed4f4e3cd83f8a7a3056411053cf82d60ed29e6c061051d4f2e16a840ca7931a3c14753c7847a17b431053c5847a188a9e1c1a70b814f0634c849ca77f0bfc97a86310de54ef611c814903d54eee09881cca773039c95a53b78bda4e629dac8c90c294ece0b58196a6ff208c9bf53b1815a035a9d7c70508f613a2417c241105d4eb641588bca757090c30f53a98a4e4e9e1218622a74b215c45b5399847a187a9c0c47b09554dfe1e388baa6fb06743ca85370b594dde38a92b4a6b3039c04853558d1e4d4a99fc66f08dd4cce95188c2a6531e542d6531d92b22472441c88310d14c5e0af8184a62b017402f8220a623080c499530b8cce4e6297bc48d0b3916be3ca85aea5bf1f1c33087c8a5b709549aa44fd888613f20e8c04703a14b1e2ff92daa58b007498e52c3889e4c4218ec251063949c63a7937ca123110c99f502184a24d620e5c22b03952e3617a90208c27206c3094b8584a64b1243bc66110ed260e334930288d719842354981878a4b0a4bfc607270125f619b909092f718249bf49758c024dda4b9cb85171925be21b932891eb091c47a496d889e4cca491c60b1245259617f931692bf1b5497b45af8c0216ba4a8c20b258d249601c92de923319a498a425b848e096a486c03f261520b601d882c86af09341ab42cb84960b2a164c24b059118562ff8614890b1144242439f88760e7a13fc24904fd09ee124827a84fb092413e4279849209e2264c45309910e6e21d839a861f10f41874259848e096212fc24704bd0d76126835c86b309341ac48bb886e49c2225c43708951196227846488c3113c2304469889e11a229fc4550a7d121e228848689131144244453d88aa14f2273c60509cd218645d8860917322ec45c48ab917622aa450c8bb1141216645d885884072494101485d924a2172471c92511c5234e492890c915f24944694857924a215a008c8af00212236457888c90eb22bc43a4843915e210a44cc8af113123b648c88ec90832464420494f92a2253a470c95111c123464a888d0910b254444248f992ca23e247fc96511fd233e4b288ce92b325d44b9490992ea2422497c97b125d20e64bd8838920f25ec48348fb92f623ea46ec97b11b9229e4bd88a6913725ec44d49499292256248bc949122d22b64a488ac922b257c48a48e992be23a2445c95f111520fe4af883e91cf25bc47348a392de228a444c96f111124a64b68928905725b441548ef92da23ba3f7c9830fdd25e64be87ee926726043f7493192fe1fba497c9790fdd18d64978634925b24b431a492b925618d2494c9290c6921a6499863490cf24c431a420390ce080a432c86504052186434820290732184101401190720042418c831002120ae41580108917091c330848aa747013c2bc847687eb10e41fa43f788720fda1fcc43907f116b630085ac8b0f180c2c3458b8c06162a2c4c6030b111636301858c89d7181427544e98c0a13a2263c453098d132e22984ca898b114c262454188aa15029c8c5ff0c2518462ff8610a71f115c9c85385846e4e129c1c2ad27054dd621f9374928718244a1535f855a4d7a632c60718c94d4e1289352a4e7115c93953398c164ce29a7c43f269d4d7622e935ca5db1a649765327846a4c9a99ac6d526694b4622d92d0a5e31ce4978494588b62512971c44f25c54bd633292f4906708f441952a180c64a820f9c45703e54b3e22b92ce91af182446b47ab887e1eaa95dc67725754a462f392908637110c18d432188860c82280c60d0a010b4612982d085ab094c16a42d384a60b4a23ac45708e911ce22b84728b7718242dd447188ae11c223bc45708ed11be22b846e89b7116c26d44d588b61352269c45b09a513ee30684fa89f3183427c44ff8c1a13fa1d8c44107610ed622083b4876f11041db455188ba1542206c43f0819101e21f8406880b10fc202429184a20a42146c25105190a4e128829285af094c16b455988ba15622a9c45d0aa50a2e128828a893b116424e459f8c16167a2cec60b0b39166e305859a875f11041d743b388820eca1b6c25506d90b6612982d8893f116424f449b88b2126a24bc459092d126622c849889af116c26b44d988b613622abc45d0aad165e30585968b33))) (q (q (ReplayFast.packedGroup 6 0x3a2a7b5c5631ecf1ddc3a34e8b9d1604147d44e8b808202440318f8a8b433a5c4c1803d1d520a6c12d8873118a4b8c73c85a1299a3c322d0c03d1d520a6c12d94e31f6621cc462884d1d521a0421f8441022a159409b8467036a12a42d0836d002e009406881051f5d1686392844f1d52092443588ef1252150436586d50b423f94a7d8fa29307399c754829b1306096c12c80391d1653341bb952e9307399c435887110de21b495388931292222c49b8f671f021c6c7c08ea90d020a6c35589831f093d9e01f8ea90d020a6c7b88ef91ece1ab435584a11d521a0414d82db060a09f41a7834d04f6014c07b83bf0122023c1ef8f229ecf3dc477c8ea90d020a6c124872105b60c147b7827d12be041402d8f6b1ece13b425a852c9ee310fc22186dd1d69260ea718f710eee1ca4791836f06e63d0c7458567130554f617f928288d71b2c23546318c621bbaa9cc67f2a7154ee4308905291954e625395378e421ab2a9ac327067a351a9a4c3bf16713ba633f86ac9d533ba422084431d520ad49a455119ac60f146cf4ecb8cda1bea754cee91d963aa2441c6d511064cd27bec3c5079632ea765c2ad29713aa6a888ea91d96197c32e8eb09d973df43358ecaaa67190437b5341a9fa4d02a98c38d2a520e12a97cef905c63d0a754cee92a223aa4220844300c20a4ca96c6372a57190437d5529887e1104a93c11f06d954969648184aa471efc3a44d7d877635f2a90c9490e8d4e562b79394aa3300f4319886d282724dca644ed1a82618ca75dc63310e623142324ea99d523f2275ac0ab05b13aa67548f751f9e3ad414a94b89d6b00f475a950105e64a0c43689370e361ab42528f8a9d6b1104221867b2a313aa6a8084431d623ad476884a5297219fc14a871b0d5a24e49868ea91d761b246d48d4d064a1bba754d51f1d521b2c17086eeaa3f10fc221951d8dca02dc16c551b920624caa88cee92a22110c22086372a330184149551790d60962a8ac6cb12515446a888ee8aa271b542645511a9720114a5f82b108e6022c3fc88070f0a110479794fd2a1f2f4ca82d5051af1543600b8476aa1720ac3c7550992061632a83c5a3185154161de83c51b55232e95188caaa071814070820295fb2bf41df8afea5ab044c96a55018882110ca7fc69900da0a4aa7ecf2f1fae1ddc7e454fb8db62512a7cc8010ff21ebc3ec87490ce6156c23b54f7896611baa7ac86b10e621bc9568841261a1324061850f0ddd53cea09825e890b19fc24254f18b622512a77c063093953b63838930a9d71f5c0f38432a9d306d421954e7836a1ebc21954e58882110c69883c51745538e21f844129c304ac39c836ca9bf011423954dd8f5e1bda5d3cdcb078a35b259ac3bd29ba0c9419e8b35010a2e9aa6ecba1196e02141988b28a99b10fc22194cca9b733b41de8ccaa9b310fc22193eaa9af0efc1de94d687831cac08983c106b6225c447884d12aa4cc6998813487830f041e194d7826a4e4c3a354d58cb2236aa69c09f018d53461f586cb1841533e41f886ea99b02ac16852d5826a4b5412d533f81164cfaa65c039026a4b5431954c9894a19fc9a054c78ff2201c3c454c584be530e3a394c1929221c2a5fc045097a11caa5ec3e32977053c0cb54b98882110ca5bc061051552d621c8797125d52ce44d88b0a9634f7494154afa15e129485847378c86126c39b54ad84a6094418d47378a9e167a399c7370e651f263cb87c886d30da41c454ab8a4a1fd431154a98dba1bdaa53c20f0b8552963a7815f0b19528e021802ea88f08d406f94470c2d1f9e06f890111f6238448d84e90fce5242a50c8250f114c7640a931ca93f20a43c4549d81c60394017549b8bd620a49cc549983460684a4bc07900de00ba1fbc19b0f2e0fdaa4ac8232921524e113891b124220e442381b701f9524611a85130c2d523e3ab8165073d52360af874f0b15522e09781caa91319ac23341cf8336106c0e793eea90f049401748a18c2e51f44508926a90b05cc01783610765520e1b28408906f02ac1298836a90302ac06b547f878a51aaa3ec3c502ba1d441cf500385f20bcc801547b85f20bcc7fb5479a20e0bc482e52f3a5e63842a19c795286551de9a182530b8602cc0d582d70c9600ba943d28728eb0bcc1789058a8e705dc2cf547184620622a37c74f0ef551b623d9236a8d70574a304125825204941104bd58d4a12aa5becbd50bae2df2a34c143005d519e25d941aa8cb4f540b58377032d518e25f814ca8c3206c9f1c23127c5517e009801d01ad51760d2842b03d1516e21f81a5044138b60d2840a96df0a041904b6396c6392c5b8850d1c5d2d8e5b185170a1e38b25b1cb6f0a162d8aa1ec71501e613faa1ac16528794ffe05586dd05a94d1621793fe9bb7384c361ce170a22376a360c5ed047a4d120e7d435039d053636086370d8504fe09f814d005d516601f80cea8af150c2cd543f8e2a50faa2ac319042e0edaa29c6e305ad51460c48857113d513ea1a81cca89b05bc1d7544b86320b340b95449a62a023a1b5c36b2719511e273944591c22482a21c1770b394c769c8931d0f8d1fbe45087eea8834e3418f45bd88ba116c2de543f81e60c7aa1ec757073950ee8e4934326ed4f969f288dea87306ac11054378fe21fd42e082112561217e42f81cea86b21744545433833a) (ReplayFast.packedGroup 6 0x231c42188751fb638dc3bb8f3126ce0dfc764829b04b54d9e7ce80a1006e3bac0c982b126ce03dc06182f106fe3b22ab3c60b0c1a3bac9b08f8eaacb01040c982b12ac701840494e3b8ad23f6a71bcfdb006e197430386090ad211a446189492ac615ec71b8e3b0b921d2aab1c5690cba182c30481210ab21c943a35561809e4e3a425c6070c12173c2ea8e0888c7212c23155038c12183496853ef92c624c29b7c05b0d0e1222735c7291cd64b82485d36f0efd22ae395884f0cce113c41681130e921d1c112819d2a060d741ad85d10b5a106c0ae890b121e2274455886128fa01549f7555f80c64beaa86c7ff0fee181c30485f10be6079c3ed45538aa64d4431d950caabb182c306955caa6718dca99555d80c612cc24c555b8ce64e8aaacc4bb29bd555e2bb954a88d70bb423555558c16182430684d509a6009432485589d173a2c463555387021f7a26dc6090c1a02dc37284daaaa3181c30487af0bed553e21887daaa9b182430684d509a6005431c8476a727182c30495469cd74e4c3a4493b929224ea730c60b0c12043408a81131cd6398439c8558aa97182c30481210aa532c6395811308ce22f446388c3111e213c65855499cd63984aa3c45d25e155163eb81e50be9550e304860d2a831b6c269553f80c61262a85c7ad0362102a959c66712aa256c44788c52566119a981c6c90cc64c0aa81c72d0f2e0d72a7ac251049e0af29e0c06d278153ae2ff85d30e86184c9b7877aa9cf10b49a743d987b20ed2a72c3e905ad535e02d827ca8e70bfc492529f81421b24a7a4fe58d1a126a7a1c2fb1e853d7629a85c51eb93e1617d825e9f03070c9704f638f4216ea7aec5bb1eb3168c6fb4c358f7e30d27a6c6dd0df53d0e0e192d704bd3cfe36d84d69e7319041474f2b8dca1362791d3f725053c7e04d82029e1b02840614f098be2069c2fd4f05903a4c4277ec6c91df31c643774ef581421b242644eb59d6a070c4ad884d25c13bbe1d082909daf149424d4eb19aba4a0a745c84f02693a2605a80b708153a1e3b394729d07018c24f4e7981421b2494f84c88d8310bc3604e5b82320d741aa825e9abb4a5c4364d338b624d72658c94906ba20b459ac41b0e9109ae7ba826b1d8a19ac01e855b1fc621e633594e48c5310fca75426b84d63dd21aac88f10d50b16162886b0c6618a4312835b10f209ea162c893111e2cd2135ce5b1d8a1684736826b1d2e15bc7eb426ba99a09ac74194cd1dde044c335803d1d523c343958e8b087e21cc438884d129204dca73874884d73c6416d8cc31d5210fc2218cd519620d54162866b007a113c124826b04e2542a661c43f0882110c6ae8d330582330a73ac469118e21d412f4e698cd600f412f4e67aa0624ca72dc5a1071534dea668f0086130d7444c886881473aa421a830906164c4202ac249014601540084c09887e11046ad8d610842302259ac27b0c5a0d6a2d0c5a11d8a2cd41bc8eb129c60dd41b88d371cb63c8c7438f2b1e3e3ad4732c95b1cbf23149714e5b9a6e0dd459a83791d62538c72d8e671e8653347938ef89cb7397c72d8e89299a3c9c7414e5f8ff21b9c40087db1cbe39b4a668e651dea1ef422282f719dd399608a87290ade00ec754844305c20c1473294d7195539962208443194d397e7348f4d299a3c9c77e4d3786e20dd473c8f631e7e53347938f0c966b168476b8f81166a39d41b88f3906ea3d74a668f271e112cd67588b351a6e0dc47314d8d912609f269bc3751cca53647938e5e966b5364a71843f0ff2201c96c837906ea0dc459a8e831dfa3bcc77a803b1a6e4b8415c87871e0a1ddc6c64d378e5215bc426895b0e921ebc37e4b359d5210fc2218b351d0e3c7c2b782dd060a32c46558ca90b0210542098cb90bde2fba59ad2d91e4e3aa418287f90882201c22182b90f0e3d643bb8d49166a34da7c0cf8129b23be41ba83711e863c8c793cea908863c9a758c5a11d52110c7c286670cc23ac47c0837506e253647a18f231e4e3be27c2c5a11f0a198c76bcea908863b5c7f2837506e253647b18f3f1e1a3c9e16e8f268b4316843358f74aa5f1b2c37754e5807a3dae7b58632a683009400b80d2a60711a44c1d30f0ddd16864c18e970b423dd4a7193030aca3eca981cea9007a0a643198fe390e623142344faf804a035a7d4c7d70dfd16867ba89830b423dac74b94e3007a3f5c7d98f330c653e8e33686b89ed70a5c7544f338e52159c08a886b10e621c4477884d129214fc97081350e8e1d24112881125993ad62b387292605260e2d095290c920dcc1bb89831cce3c8c7a18eb51df20b8c75a8ef91e863aa42218f27860a111465549839d5200f44c1895d10ea3a2e14b8632930739b41bb83732a5218ec3248643023e538c12a89831d161dac75a8f6b1e023d4439287490ed6011c01e864f0c76190c754824912321efc171886b10e64a9c462846709420c147d1895f1e6e3ccc79386bf03c602b494580d09f473aa42218445060a53940a78d409ed700f47548fe31e7e0a643198873118a119c25086b89d6b10fc2218eb49d17538c4c195290e4a1d1c7eb49839fae158c7d945a184ae538c754829b130600f42d095290e4a0dcc12d887110da252449b8f6b1d521a0434d8e8b26813dbe2b187469ed739a473c8f6b1cc53a2e25484a509421a6c7548269057a)) (q (ReplayFast.packedGroup 6 0x15bc7ed48678ab6219c31d867726a22b0476c85671d812b06ab388670ab618ec9a88eb30ce65434022954d08e212ec56048678ab6559c237804509764e3c939954d10ce3b24560c65f1f3a39c47d58fd309be55cc75748678ab611bc25d87f70d3601149c7954d24e6559c22888db100a18343c28ebb0cb63e747388fab1fa6137c38c86c91dea38bc39f8ac110cd3aee77682ad26593ace7598fdf0ace3ee2759c56d0ac23efa757c2ff1df925de0f089769d4b1a9c3a34ea3911e0934494835d0d8a539274ecca10a0a323a74ac65f054a168c748d3f70c653a1695a82929d0300ec23388bd111e044c1ad947d175d3976a6086329c77078c2f94e13854e18ca6e7c2b126a52f3601e8ed0970b02ac16a4b638c161834a9f4ab78aba3d62496c03d1d751d2e33992ce8b47197c1529536809b3a6c2d18049009a095c7e687f70c0e085440286091ed2078c49695432ab60e041bc837f0be617dc06b94d30f0e539c2ad87af003a02ac29d8c1726ce3d3c77b8f490e521d2c22a824b0daa2554494867b0cfe4bec7a3492d809a168c0f187ff0fee181c304956b0bed21a62528f788b47001c738446b84961964a8a404d8ffe1fdc026846b2aa6168a3e0c681060a0e4413d45a388d601342d188691fce3f7c3e08f6490d321a43dd87bf170921a67ee87bd07023d5a2d1c46b009a1fdc7e6880506fe1e1c2d1871b1fce3cf43bb8d2f067e373a2d1c5a30c0e182499d45a39fba3f7c79a871b0eee393a235c04d000e3f343ff87f70c1618243068e5d179a3a8c74e86591d4a1f643dd92d11d22114c3648ab71572383c2d18e9525e23a14395892d261a384a026ce9b07021ffc3fb87dd0df9001e00395431d3601347648fcd1fa6001c434846b1ed22d8c7db87291fb52d8e7bc84db1e06113c7b4865904961b2c7db8fdb0ac64cdc45e892911b71a0433f956688d721a426d8fdb1e063de47e2844f0ad211ac987933690d33f6caa680bb1f9a21a440287f70f0a1ffc2bc87d90cee3f34aac821f0c0e0834306810b16c63eb43dd871b1c9d21a61bf853a83831ca43a3404d800e550c0038fcd001221bc98682f10cbe1824306955509aa134c00e86c50c824bec46d88750cbe091c7de8f9508aa19fc43487291fcd001e7e686070c12070474d80070cbe00d402682f1001221cc4208e811c763e842f980a1036a031a71dcfcd048e197c01a82f1001238ec7ce4e8190e623147b485791d0138ee36480a11ed255c42ad85792ae9260e30386092a8901367e6800910e62314aad80350cbe3da47404009806a197c17892fc800f070474d804d006e001caad8f78800f3f3401b80311ed2260c0038ec11d5e3dca003c031000e15e4abc8ec8800f196401b8009000e3db471d86c905f2236c4a089290e523e1a4c1ceb31da901364c1804d1fa53ace7c18eaf8af255e25c2c3811ec101360e08e9b1ed2181c3048eb3009a0bd475781e50fae17da026c7ff042a201402683810cea03641bc84090e762e1417a82df1ded2e16404821f0dba0b4c5c28285063d3ace0e08e9b2ab63ec475f8f251d653afe7b48fcd0cb61ffc10a8ebf07020de42048efb2aee11a445e88c71186223c4218949284e3d140614efb81324f9c77d4f458c0e183407b80f90a5e3e9c7a58f170e523d1275fcfcd0cb63da47608ebd0ac60284ab6846928523afaabbcf690ac63eda9b7c4df26dd3bee050809f1df53d163a4811908360d72792c3811e8a3f343fb880506fe1e1c79284450eee33b27d8c1c11d36260c7f395771f623e92abbc2f526cf3b647b2c3811ec93ec67d8955b1f0d3ec60508fcd0cba55b47d89367285303e4a14556d9f9a1974050955b0c0e1834ab6852f0ab603dca148468aadb3f3432e8f691d02231c421956c93073a6c0e08fcd130655dc2ad85791f4a3e1c38d82f9260555de7b48fbf0e36182c30482f91a32347429b8d2293073f340e08e9b1ed2260c17c95771f2e3af4026871b2af23db42b18d18aaf319dc23b55779f9a196436495771086251c46d55778142181c30480c7036a17ca4c1d57705f2260aabbc6c91f39260e0e08e9b0af2156c7e686591ed255dc7cb8f6d08aa1c6c4c19336aaef070474d85790ab63f347bc871b260555d6229886b10e623142348f731f0e38ec3948928aae725049568ef4aae3181c304887310de210498680c70de655be0da87af0be955b630386090c1a17cc29781b501ee0322ab5c3810fb555a632e9366aaaf1d4449754d38cba196c7c35427818e534c04c80a11df64f9e36e82d6a6cf119498bc4a91f553da62ba954a9ebb1b544944e819ef23f6c7db856308d138dea1384649c271c6c3754c2fa7ce13a20e0c1c11d352f36305860d0d0219fc74093611d19249e61785cb1c2507067e28e371f3a0704aab87f7100a1e143048fb70b4638320e0cfc51c6e3e74aab8fcd0c16182429d8f5d1fb61dcc7db85a31ed207045e68dff124e185a5e6c6090c1a37ac26f955d1f1d249e30481c10772247c493885311724d9c98b8bcca6cf18240e083b9029230a40e4844b1b4907060e08231185205245e64f698c0e18247044f5d9fb61ffc7db855f1eb914ee7ed87771e61120e29d848310553b7e47d858c9c77182c30686810cfe3b7c9b08f689c6f38dc7bc45a78b4e16949884e37900a1fdc3c28fc51f9a197401b8e3b08d2) (ReplayFast.packedGroup 6 0x1a6c401878704ca4364866910905ba0aa42228777217231f46e582bd06264342132c26323ea0b743fe87f50fb60994a9e82a921a651cc8b142658fea1ff43ed863d1016202419f834106520cec7409515161e315c0d28e2d0476039c20482cd0442048c132805f005d47d634d88030fea1e1c90591b30eee0aa41318eeea32f4344895cdcb064a3562868c33f06523522777cca3067e31f25c6c4072206098c34d88030fea1e1c3fe87db171a3bbc86890d3188211148ee50d3853e0aa489050d18ffa18f4a39840b035a06a4021940e9ddf51e477786a3068a33b2777cc4118aa105461f4b8da41646cc3bb82a918a5101e31c880b1dde1c6c5c682f705c2101c7fc90ad01560b5438a86f521a6442c96290d51e1e4342203c263080d449605580d29ddf3bbc203510f820a442c804c01d011d3bbe13191028fdf102c71681ad01ad101e203871b2011101e2038eef0fde1c8464450f38dea43ca777d0d90ffa1fd414f90a728e642e416e8eee8fdf101c87c90d90fde3fe416e90b90156442a3f7c7fd0fea1f6c3f7510b820a3d6e01f80d28fdf101c86c91f50ffa31543f78c3f0816102487c869b0cf20dcc9bc80451eb541fe11d81e8880f101c80cc721201332247afcd090e3f0cdc6d44407880e1c6c98384070e362e3417c82e119120a7c38f91252012442c0218f5b81564c4a38fd47322ce1c7c80c4b8d8e36342238fc7fd10121fd4a6844078ffa1fd43ed86390e3e101c17a82dd1eb60cec14f83712a8a2e348098f47221d2e363fe88090fea51cc8b394d117193d6e7ad8f5f06e255127afc7fd2a2a06949cd4f5b9d02329420c8c6a9d030cfc63f841918d1101e1bf86770cae18dc8fd91ed241641fc740803b0ade119c45e88bf1126223c49b950d080e44ac340951906521ab2203c67723da0dfc83f803b0cae482c2b784671186252445e888f1ebe3d6c3818269080e51948cb872b0226553238fcd090e3e1ff43fa87db29ca0d14351869b100655ae3c28cecaab3057c9f154e58ffa31543f78c3f273647d662a87ef187e0694a7247ef882a310238fc37f0cee195c31b91fb23da482c83f803b0ade3a0423388bd111e5434628867723da3a0431b920b06fe41fc01d86570ade119c45e888f2a1a310c44986390e3e1fbc895951906060cd438b852316151fbe1bf907f241619dc8f68f5f1eb6195c381826928e6101c8b69465187e465c1f987ee9d0312948fa47ef8e5615bc01d930b0eda1fbc740555580c6126aaa9c68109521ab449a893d112623149548464aa9b4c2c1ae835b0e921dcc3a88e810f2e1fba777c7db1ddd55163fe8409034a54f419b8dcd08463072a9ecca5083e31ea203c63906e2101aa86c37f20fe1ff440487f5053e54348954ff99ff20bdc17a90049ff33fe417c90d8aa333db402d91f5a3ea4a8627892a0a8e718e431b9472aa2b0cfc63f842317cd4de6802906926f2070c5f2539b86e210229bccc4126f21054084939b187d3bbe31c863700c24f347778313080e430485c947907d60d14667550d80c24084777838f232e53ae0898ef6a9cb31545f284211881534e1a18ceaa9a3408408283d526bd52fe49789610ef551e66968cd9082a33aaa39c313051e007416a44078ffa101c204831301660b52a32c63b0c6e0e84777801f06d9459e8b382f705ba46128b3d1fb05c2459a27ecee509f9396e3978e5a9107114c44153fd84624ff2143c255050d4b0e33192c29ecf196c7b347c1853e1f027a1c0351e85511e40894ea9d6b198475a4ef98cb23be23f3c5090fcd4b5601c92d4a88b1434a2354438cba5462a1cd00328f150a61ea9464a84f08b4a005021a972408273ac66b1ce9504601a953ca7eb00e43194ed18cba3b429d7c24728e53e060198f80a73b00dc23452c18cc64b0277ec6591df94e3e17594d0a6fb141c9d753678b9e4df2309c5ff0c254d4640d8980a5fb19ac97e50e985da43a21ecc16b07b10fde20d83f6a66f209c4bf5309889e4cda4afc24b12bd249612389249177208c45d4f6580863d92948c60925214bf601e8464a5e3460c182913ea5df0814108810aa5af19fc3409138a1bb129c25490dca5a3129c87552cfa59e0c9419589eea59f27dc1918a209cd7159c73552c58c7e18f431b803f00c6035c069849f020603fc95b50e9813e1b2c16450938b6213627efc0ab00ba01849628fdda7be0b42709c65d007a384a7dfc76728853ee6344868b10193ec633794be9f5b1d441ce4fa78156029c95a4fa58c2a51142744fa18c8a18f435c4737803e05c439b4f958d22126a7c3c80b1006182c0ba859d00cf019c1104b5396a62d6c2848dec96a7144c2828b5289d7038438584ea9f070d041a48cdc9ee7129425490e89edb1a0413e4f6585724bba7b0c60d01d208827acc22f0309271e12884590d32099a4e2c9c5138e19527abc91511e52f7e11b822f17bd3d2e2ea90928e1b1c3432a4f4981be143c38284e89ceb00f473a4f4781560b5a7a2c8250f093cf611f897b292e1824a1c4f358812083c1d74f2584524fd2592c33f06922c92787c4df1bdd154e30586091f8a15cc2a94e6b807239aa77dcfa509b63c3a77bc72b06b53bb640d823128225232768c4a527393afe2948faa9d7700e496b86328a5704142954eb3855a0242757c2b701252b0612389252612257a433c8671ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5407755998e421c7484d508fa11e1c6c84655978fea200c3c646d18da23422acac015003a024aac9c8110ea205749885591a2020a7c851558f845e1414850558b80c2017c1db4b13903608c430b40cf83ae033a585cb0b065e0d1c589531b82ba4f8a7c3c06b27be4c6c18c40ef9f2a125c00e80ef1f0e4f7c1fe831890fb21f413e520b901620245c695770126063c11080b3241555de4058809003a4c54905d20b171930ee1d1829096172c2c19a8c3a9fcb55dc38e8fe4aaef441c39090f8a7e7063c2ce44f189e201b424d53e98152075c06b520b87fa4f7a884ccdd068a310a879c52d20c7090431150099f062c6a7f2c71b21ed24ae00a90088da3418c90580c910064fa414a956d2aee1a6c35a958b21920ad4abf95850e4e1c54368871d07b22e4c03a8fe512550f661a483bf07b202145cc8b91076a05640bb8b9b0e9e0fd2495cb9319c2021458c892b1d9f11eca018ce492573d249f988de87b30f6458a46d190324424853876f0da11c9e696808517260ccc5c746d1a21219bc873869b0e2a1b4425191b521dd1b4638a83030492113c7698ecf0cae1c0c87c87232542252c877892f0d0e016c393827d252e24ac36986d121e642e2ac6ccfb19ba0ccc1df8cad050232f2ac5d5770d6a55b4207880303b65624881871d056a23341e583c5197643d41da92a12b0e05dc875871519ca11ec67048cd856a562434d81fc87eb11ec9c0858d11f623320fec70310063a0467695712b160ef438a8b8d0956332c68982bf119a0ec445388dd06a60d7c2748cdb03fa0fd2ac5c80319da55c41de87151996344c1da847b02ee347aab8d57119d9562667d83cb19b9561e66f8caf866632baa59d47d2966112aac2cf83172a021458d558399da0ccc1de8cb70502332aac0c3bf17214aee95d8777221155fe740957d810a2e82ab8c333196d55b63fa880328531acc3c353e9a0c6445c98093e92ae6021cab680c92416418c9808f350d46445c9f49573047e200c0a690cb078650a2ab6d11720c64c049f49573010e310488b920b20c6032498093e92ae608fc79a8803029a310c35090cb077e50a6a14956ca7d33cd4ab881daa6031fd440187889897312c1a28ce119ba11ec6724c4b988e312c62150fba7d2185a831d20b2aee0aec83150bf99da397c65d50638192482c1be836f2aee55f43378657222e053483180872ae5418e0a684a102f60f9c1c790690e3a518c9809063007642fa860d3a919d142fe98090fb2afe42fa834d0e7221241a4860803b2aff15bc395811306b6488c233557d87c231129d2c22f274955deabb9100aaf70ff405993deaaf30ff416b4c4b88f6312aabbc71b2205482e9058d08aaeb08bc850557397060d145c9557187960f34620556d99760d1461e43d987b22beaaa6c1230441551610b81692a3302ac18c551583ce160aa86c20903be539604b8318a7434e8430b54d188f61632a3cc7851d012bee5c9834915f54e169c28333068a30ea9c2cc41065e32aa989c23721414a5621780d6a1ab2c841a48ce2a18703a438b48c9a70a232445d50a190464a5445d50358bd21f627fcccdd066632b279acced068a314a790c77724d93a066768b2986922ca2696cd2d066a0ccc58c4d2d99560d245894cef83ce0352595ccef06922caa132c7f510061e12064c63d0c721ff43fa82651d02032469682f705c23cd47fc90c3215a02ac3ed82d5062a40d479082f705c242b431c8ff901560b5418990a1053a322281ac2f70e3a0cfc1a086e92626435279ac2e105ee0be43fa86390ffa200c33887db0f0e46c481a916b1e8e02ac16a831322520a74a3c94d104c63bbc1df8c6306be3cd2a68c26318f551e617b82f9206a1c7419f83410dd247e4989c105169934b61328e81019234b49895465829e0e32989c7f501921ff486b87db26263432485c90b0c2d503e3a787511a4233340bb939b85020ed2989c7bd2626433a9bcc28107b134b63fa87fd100619c43ed8787241633ac6968d2b26f211143de91e2a6f319c48d883c904c63142989c44519bd482e1318c44a2b3041486dd1591639032686d920b220a1ef406453078ea21dfa064c2f70ffa1fd43ed8d0c818b032400180c4a58b0454415520ba1b6435a8fac4b7236b018c7f25195867a0ce463d516f867e1ba419d8c7ea2b30d2466f5117a22e2c641a28b0a988b311466f5117868e0d2462050db84c619c433b863906fe434417c82f705c240d490491eb20fa45ac7a3837107d246543958113080f101c1ae50d1a1a2337a869c1a5081143466848c45868a3112740c2651d02440a790c03f101620241c68385023e4a2c017805f03a13a0633892689cbf20643a88e2d8e461dfc4b1894c971b039c18c48979242253c39144079cbe225a132c265080e2e3417082f70e361a6c31c87f510061e1c7168ff921b6430c85680ab0eee0aa416a8ca306260af2716c2630d36200c3fa878705c20bdc38d8e2d055231ec65183bf07961ddc6318b8b22de05aca3983b49c5b0b8417b871b22b251cc88b829f19112e3638d87f519d61a6c3fe870310061f6c3c38d2d1a562e3422294790f7a10848678c0104c638b46289473053e448a5c6c71b171a314413190db0eee430a5c6c817086e1c6c15483430d4e3c848da8b2719f21db43d88087125e2e7c458822f12dd09965c687f5080e) (ReplayFast.packedGroup 6 0x2c9c1968cb498c725f488b8c5129a62c9a368d5b100da1c547ca436b925614c438a82d481930dac36880c904c64a1a067c6390c6e4cac86140c986d6033c36880c90c72098c7ef807101fe040c63182b52b5a417e31e8639101620245c690079e8e20dc6a3c3fb0711318e7ef810506d6021403880890da2033c13186390c6e0af47f295a32b5a0af438a82810626126c6a38c632162129c6ce8d73077a2f1a7efc0c90da2033c1b58263007e18f44058809165a3f7c35a82b51f0e2c44a8695452b71401619f834116853f7e59695ab05793b9619f83411695318e86682e121552c360d4928a92e702b427d4951807e56921b5c0cf0da203241b587f51006315c38a89730ce20f9ca3989510f12518a4a8d223161a0a744be8c5701ce56dc0858fdf12a125ce3fa880312e650e49118787200e1ddc7774951847e254482f497392fa315c0738715101620243fa88030f0e0dd477781db1dca2c441d88973010e08fc45295b3021608842818159200a318c19b83c31ad9318e63d83bf18c5401619f833b0d4231c462f8c750ea20fd2772c8030fea1e1c77787fd101240849ea90a90d630cfc19d8c6e880f140c0498b870a4e518463c436b819e1b44064863d0c72202c404803f12fa315c772810501fe040c3378671080e40145c68b112aee3d1c055822106d605a404986b112e54016338866f18ae1c544be86390fea51cc03095a321de3f7c83080872b6646d48025061812642a43588eee9fbf25f419f833b18e2141c28595b3275231e2203c03f0c7a18e44058809219a433c86282e121563d1c0558fdf07d20fec0178837217a0434830872b080d3b9606486d1019e4fa401f863d0c72202c404897d18ae041407f81031fca3b948638b8d16223d1c055822106d605a482f90a585520a7485250c7a8e6351c3fa88030f0e19e477792bb0eee569a772c303007e18f432b86371016202486690cb05c242aca3980ab1fbe2c4484f802f04420a7c34081670e02024c77284a1218e1ab402d893511263db29f4c97d020603fc0828c570cee00fc31e8637101620249f48b8d162255dc055822102d21c040498ee509814fa64be810518ae1c5440187f506ea19dc01f87fd1012408403093d51102024c9b084c0a5a320749d252959ab20c9c5b85223a8f64332596d535067e0d041948b2ca3ab4a148ea871b23a542ee638850b18f142a68548337079a2f0a854cb8b079631ea834c0690521417e5c58c7b077a318a802c4a321613fd67a380ab0856035a777ceef066e0cec6e543e79fea4012067c0c906f61b4494386d1019e0aec62b897d0cde03241bd863d0c72195c081803f252a128404386b107ce0df41b7838f20d2417c5888b8d06d63d1a82fc2e128e643bc82f90a921764b8c08992231ded4a5615d95bd0299430e861810aa4172f6c23d8bd8819f1b44064837b019e4a1a8cacda9064a35321d1c05b1ed9033e064837b019e04147f280ff02060e8c03d808501120ac436886392b5a0ee431c8637101620245888b8d01de08847a380ab02b22c3c7f9d0f525a24402587c40f1b3a2f1c117818910a622d44b792951bc9033e064837b1fe61b4458780cea1df56d487350b1a1620b848774b3da73214ba067c37b019e4a1a279d59f067e0d0459e40cf9016202401f8f87032a063c29684f3044202a40674ff381921b441bd8ff3250d429e5b8833d1b953fce36880c906f63f94a9a871507463fcc04182b10fea543431195a101a602acabd4ff3856218dc7f94f87925600fc0678f869fe70dec7f295352b3e1c5485394392b6e129caaa8ff2a14f2c4438a837b101620243fa803f2a1a3e1c0c782210c460c5493c957a9f0f24ac4058809007e2434a2443a38da203241bd83a31f0e3ff608292869fe73ff417c90ee9f0f0e8c064837b0da20c8c38a852d161f12ec33c4b0da14e0be47f9432386460d04194833b161925f67c3897d067e0d0458743a3ab7603241bd86d118ae4654943807d010e039c31e880b1012040c13283e727d208841d1817301562e328cacc5701ce1c541bd83b9081e4654081803f2b52482a8cad5b318ae039c7f2810b2b6e088c1219195066e56baadec0e70ffa20243fa8103007e482c810806107ba024aaddc0c90da20dec7f28f86ab73088407580d2ab6f43e417c8ffe9a7f0cfc1948d3eab6b0b8485750b7a16e317619f83291a79315e62e833f06520cec62b55b3ab660cfc19d8c6cab67320c19b8d9ca16f352c1928d9c9a8f42dc8834c5d9a8e31ec1928c5cab6301b414751959d3a4652ad7cdb30a0a371a74ece9d190530ee0348c3aab5b2e1485c55ab862642e2ad4d4732173440c17090b4a00b42e416f9004a16f0b8485b55a785c242eaad2c0d32a3303aca8c4ff585f20b847fa55a3a1f255ec17c8313170a3ffaa59c81d045e52caad0cb5d067a36cc2868dc6aaf743e417090b2a8972d7419e85091b6540d63fe87f520692cce0af815d1afd2c46108957b06310c8ea258b1106462ccaa25c327067231721b5c36b042e512a1b5c80b1012200c110836b076d37166dd8dc50b9a3732acfcb51067a3672acccdc7064a355aa9ad53516920c945994d47866e0c8c6a351959942428463d4f87a32a25f45884ee58e2a202c404849f1dca00747c3537b833a4dea847d599211d567638a8528ab37494438d925281df)) (q (ReplayFast.packedGroup 6 0x2224449886d24824a0c082803d006a40a24b9c63f00ba090c31c86370e2e32ac29280cf22362e14182915c890318fc02e8ced217a02145c9824300f601c407b8295019218f431c86570c6e200c1e28cbb04b20ed44379485042e05dc445849d06960c0c38b852512e6033a0fec2b50d360a543fe87f50e06200c2408333104207f46938b9d196608bc1e587151a1e141c65c92d10312103c42a88570fb6253c4b48d290e461ef43c04cb982b205741da8cc683fb208419982b50d36200c28881fd197255fc9f1815902ba0ed46654cb9846e144441087fd0fea1c0c401890b0c2e428448f8921081e258c4a787db0f021c8c3de940f197107f615a869b088a0f640fe957e87b30ad434d880307961c9c38a83d88903091c31f863d0cae288c5c98ce919da08c440f851128fe185c65d891f076a214c467815902ee05cc0c184ab19ca026401c93f509023bb4962886aa18b0ccc65950518796560a823ccb3066633a2748c50b19e61c547fc48d590b2235235ac3d319750e8e3ed8cfc80bb42f4064825700ba0e8c35a905125123a4486282bc9d230bcc1788295208e095c35a94391d22413c25086570562404c34086ad126a224c89c8303165944e634084a125523a52748c4a10cae4a8425d90491a223a4477450c586262cb2828c0c900ba411c684504183124b243bd500da61a24dc356862b0ddd344601e803520810e8e064805d07461c545968715208e2c9e5938cb5066233aa1d1c0c900ba095c94383a291bf0c5c6ae8632874714b41d146b382ee0ed21d1c0c9217a017482383a30d6634ac5938cf91a22142431c86370e2e0c0c14a865710060aec15a955520a2237ca08886b10de224c4459241069a0f2c1df8b9f26f2332246fc2952086237c8065051a28248bc46fd0c5062d0e8e29680c9217a01749b89047164e33e468885090c7218dc38b8303052a095c32b88032aaa414415e83b92096504443592a7112648b41d1818f0b3a347423d922a87472c9c67c850925ae1c0c5cf88df074644f246fc50901be44e446f84e8a0a318dcaaa86390e2e0c0c14a865706260a041588cc920a25044435886f10da4a9c449888b126e43a4916834d22ba4abc8bd50518fea200c826902b0f0e41443bb8d2aa6e3411c5938cf91a221424296925291bf09ec46f8853284d4abe1df867f0d55417682e8721209d4a966ae8316a45b18e431b87172aaa0c0c91690e923060c4c18b913ea2b320644c05047a8ea436a808c03d0c6509f6808827d208d43164499516a0c7404c13e90489b1b36344354f87915e254a13ec47f08fa09f2396c72d12513ac61a48b1c963f33841a48b1e99df0d246708ce508f63d2259ecb9528fa32f24a3d3e919e6143c58d405d81921fd402e82ef05e60b6c5968715128e00fc06a80d3015645b467781df167a461431095a0928f0174422c33f06d70d0459f405da17a01741b58d0880bf1b2c02f86ee86d74564696808b007e1ad40699519056206548ea41d1807a43120cacd2d05022c5457d83c52ada3a0202fc941128e4a9c43a92a52505017602f8b2d0e2a14b431e80c9217a017c4228257165a0bbc17982db032a017403a81d10e2a13cca25836a832b1c5440487f505620654281927920c6534a422c05f165a1c5427980c905b60bcc17790bd04ae18f419f83411682141c0ca805d00ea0744296836b807e202c40491fb230a02ac18a890d255d065638a863d0c72202c40482b106d601d40ca818f03a20884296831523090dae4048f8729a647ec1b5916c80bf02ec85e80c904ae1c0c401805f19d62c9c67c8331046632d438a8d1101be142407e884511ba13a423c847b1a3a3ac4a01805c9d631c546888cf9164e037c2848703046602ec07e884511ba13a423d8d1d08f2200c9f982b10e2a344467c8b2701be142411980bb01fa211c490880929a65254692405fa17a032412b88031a5a402438a944900ba01d47ca93790a5a017a0e8c03f01524dc4a2c405f9a5a1c549f48303007e02ec14a82570cae1fd458a805f057a19bc3598e8110320744a6b83bf2376490401e8eb0a9af2c6467080df2526188c6745293846a185c94980fca483446c8e083178d0e535a0e8c2090472539202fcb15056a47546968317062601d438a93e9060600fc14a863d0cae202cab682591d0221ac35083bf254e48b48c18ce108f64904672945904724ada02ec03f101620247c3808f1256017402f81d10719512669687150a5a5122a69c03f011e24ac02e805f28b24f7c11e945aa8930aec8048d2d0e2a4fa4a2483e528f73a04a39c6a124a1512615882bb201234b438a93e9060600fc14a82570cae202c404808f1256014c02e805f03a2423c01c928310d6224ca24838f07b609e474086a1227d51261f08e8115f61a8440c83b9162a1d440ae877f12d225844b58857113622e4a13839d16320d4c1178f59089604bc207838aa7d314542838b1ea483257c04c80ad05921b2c9204b1599760d2458a52bb8452488e210896ea36b05642ce5117921222ca867d36d19c543364019402a18f315c9c28c50a18b52c497e50c3806a0314a679282a17b434485dc6b10e3f1c7c858d0d10d623222830c33f21753fc608286229fbf14dc9304b0b820a45020c5c7fd0fea1f6a0c3c18b03ea061a196cfef0e363fc20e6c1fb03990c8e1918b0b18a2) (ReplayFast.packedGroup 6 0x202c3fe8809020602ac7a3928b035208840ac8123161e1022196c4810c7e032485e805d019e0bcc178832d20b20ac45c6807b01ce18fc31e863910161ff4404810301563d1c94581a90442048c20486391fe90cb631f805d065a032406782f105b60bcc12b90bd0c6e120438a95550f1e0af418982812512458c8c6917f020a46142538d9d077a35ca3c7c6370e2a555418182950cae19bc15a888904ae0ad45c6807101ce18fc31e86391016202408195191e8e20dc94581a90442048c1c444818c7e032406782f105b60bcc82c8639170a4622196d0bd09020f844b38481019e0ca431f80c905e20bcc17790bd052a017431e86570c6e0aec62e807112e61c540738b8d2aaa0cb408188d511be00e43908633229a4a9491d432da02640dc824837d062e0cb444980390f1d237e31e8657020a040c46a9141245e00e446f4973819e0cfc194863f01920bc416d82f300ba18e431b871708fa25cc6a2852524ad317615890bc967b372472f8d6a9617141c6d849b3880208824b3c481217a0f84240863f0192033c4b390bc92e7140c390905d170a46324b3c231103e0ee419f82f3073612b430b891f10a651c40ae83d311a3358c3508d6e912f370c3508d98895b08c4381839b04f9120685e87f5100650a4067833f065218fc06482f105b60bcc177825700ba42f424084ad057a225c1899289231a04143909184912f1fd419f83290c7218dc38b8d450e5b14949d344ad8d3619bc15a872d112e2e34073871500e2095c25688d112ce0f146cf85071b69259e31e86391016202481891b30206401a468cd630a0e359a256c6370e2a5554038829504ae195c38184ad1b92090c468890b820a4162468c0e70216417c8fd44ad90321c8c4a688cf12c612b4457c751078a1dfa256cd631ace12ac256803d0c6621ac4499063062e2c2a44bc6390c6e1c5c6a28d491a6203a42928243078a042c5c291628e5b01ec03882950c7e18f432b863710060ed43598173093a1cb4a8c8889a026412468888de8e5b18e431b8717030e3512240c2db05e6095c3818231073609f434d82bd08fa0c4c9448105230911f619f8329216e1a846a4439b867e14442858c5d0e2a365213ec81f112e185a067c63f00ba42f404480ce848f142c67f41fda7c6057465d418b90464f8a067c0cf1a11061e12194aa82b7049c11040cf8c7e017485e81fd019e056c1998821195a0f8438a8cf30c0a02145ca83b919f60f4c65e875102ba08bc21b8703274a0624207885110ae062c497896919fa1ecc3bd415b99ba033e85e81fd019e0f840ad40cf819e141c657871519fd056e31f805d019242f40fe80cf10420ccc21b808502b655fc24080850cae1c0c30286a113660ee414a824707a609645c8886b0ea2224c3bf896912c2259c457889b125e253c2558723062e11f4363872d0735056e31f805d019242f40fe80cf030e090c19982b105760ee414a82570cae09f41e9825910d6224c5c680e7104201ec03882950c7e18f43fe815b199605749d2840f031634bc21084151806336c16681a529064a2a0adc22f104218fc31e880b10121a84966815b081e062c444818902b205741108ccd0166108466292b717e1222642a88d112e5056e405880925a205640ae815b044209e4588912884fb033c31f805d019242f40fe8187048618e431b87f52051061e1f081870e2a09f428385111a1d09f6042882106660ee413e957f173a1a8411b890b0ea20f4c5c8427d90420ac415d83b9045e09f469386a107a6331c3a8815d25951c9e964818884fb20841dc82950cae4ff435a803902ba056c941886b112609e48a386a107a6332a0c3c3330e4e55c4659851128fe0f4c65340cf8c7e42f40fe82b105760ee402e808500e20a54064818707b62e4c65d815d0d6a33a4121827d167a1c84067427d81ee18f432b863706061c540738b8d0696555467088871112224c4369283007200d446a827d0e36418a46ac80b1012041441b908e819f18fc02e82430c7218dc38b8cab167a149438d80cf22822e1418291848d6b207c28893e2830f07f431f90bd05620aec1dc805d010a03dc14a80c90cae2e4c67686a10d6a33a459e83030e2a0d2c67088890a0e21b4941803d007212b446a8186967b18fc02e82430c7218dc38b8cab0a4a033c5c292f10e3a4534182918c8d6b1444a3f86b483fb42f43fa8803285218fc02e90bd010a03dc14a80c904ae1c0c0fe82bd04d232dcac68b9519ba33ec8ea822f086e0ccc4108105195a3c3418982810e3632f459e8f3b2062458c3a8889b113a0024458893110d6112c36983f1254e308265bccb703b53c3631c865723c240bca08803510d621cc953884121d23c348b091cb0626509265bc63f217a032412b81fd057a1fd402e80850c7218dc65c8b9319da32dc1e2824319760a04814c7170a4a188a65cd0510e4e55fc1409580996f2e4c6748ced0462207c28886a10c2e247c4678973895a117c33c48cd9f7e33920fec1fd19e10f66285947e83fb18fc85e805d010a07f40ed833307b2141c24083cb196e1c5468944818e4e1c545cc43d9888a0f64466957e83fb18fc02e80c9217a021403d81fd04860ad431c848112e6140c38e8507019e4484670871519562e14182916292e718fc85e82b50cde017407b82950192195c31b897306061c541a59555110e))) (q (q (ReplayFast.packedGroup 6 0x1c5402e866d0fea200c0fe836b27521e1419d8c7d010e2e1c03e807318e219cc33a866d0dce1c0c63c906128fe08c40fa8c5f194e246c46e88cd09823efc0828c7502be101c3bb910505e2416a466c70308f24a84274925503fe1ddca30450784762e3c085436b867631c433a866d0dce18dc3fa8703100631b4aaa836b170e433463a8d2f095b141c40c86a10e463e1c9c0436b8fea200c697833b0dce1fd438186a106d612b463c41fd8cda1fd44018ce103fa021cab988cd0f0a3cd2466cc410d461b9c3fa870321820dae28581f483fb19b437387f510061e1467091090a0e310435286372aaa1c0c79a88190e46253446781fd2ae6433462584aa83fb1a9428388190e46253447f83cd195a233485f41f5846209f20cac05d0cda1fd440181fd06d60cfca3c836b067e07f419681f500ba19d446880830116065447083f5162a0cfc57d815d06922c1411787fd0fea4b440c4840f082610844288b171656226c3ee8fad0bd20d4ca73838b0352055a470d3b70df92346410833f0e2a1b9c3819009128e1a84391894d12c60fd458a8887877e4c1a1b5c1fd06d5065633a866d0772065415e436b86d6337a196cb2d1a5907f60fa805d0cda18e431b87f51006061c38b86fd0f0a07f419f80850cea19b465c832d10b30224678432d865a16962838cfe865b1b9c38183f51a161a841968751197d0d2e4058809081e2c449e893a483fb1fd4121807b010a19d4336826503fa140c310932b278e221c2f487d701ae0ac40128157071907f60428bb703fa02246c9432d903238b20fec32d03fa1fd431b80892aaa090c33a866d0c76200c1fa834b0b4a1a846b781f7112e187c2ce85970bd2177c0b8855683ef057423d87570b1a240448288e110b24df40fb8188910f090c99593c72a32035a2d2c7f5095b090c3119101020a0bc482b434b87720af4189834b230e0b6c880434b8d4236aa196c6750cda1b9c3818db510321a84391894d12c60cb43bf875107ea359a196c3b9078a0af41408d6683fb0c0c07b82950cda1fd4401834b110e224cab580851726022466e8303052a1b9c38188190d421c8c4a688cf09560c5c3c783f5197507d602e86750cda1fd440181fd03ea0cb43c28ee4865b0d0419f8b47165a1c545a0850b0e060cb457f808b09e614c4a39432d8a162cb41a0833f046251fc6538b3712360a0446e82bd077251840ff815f09d240a45a241f583fa0ca419f808903ea0e6c6cd8d450a0e1c546d841f583fa0ca419f805d0cda1fd440181f51a8a1e1404480851782366c37387031b921a841fa8d6b078a2cf20fac1fd00ba32dc40f807b010a01c4044833f0dce18dc381832d0e2a039caaa81f5095a2ed45e286a10e4625344b1877f0ea20fd45d444ad8112207c19f86e7095a4f8c0ae88d107eb19d43368ff883eb1b9c1968715103e17fc19f86750cda18fc31e880b0ffa1c0c1dc82bd06260a045ef8ba9176a2ee45e2843b0ea21a84064872303ee07d4111822b12a6252c1fa8b7b10f6238c4978bbd256e2e9427385a50346171426185c1177d2f7e19f86e7095a2f7c6cf947f1ac52f7e33986750a523dcc16d8967a2f612948b8432d865a259a0fec05d0cea19b437387f50e06200c5ef8d2d0e2a2c7c0fe9007164a1e14285808b15f608bc1a48e81197251fca308ca7162a07fc0af891b16462374274902988f23efa803c08b15f61fd44018ce928f22c6428b8d2d28fe2c547fcc28107a60af20fecd2d0e2a1fd43818803201249e40fe8b2519b651e20fed0090fea1c0c4018ce903fa2c6411a80c91d020f943c34bdf80ba19b440187f50f0a022402e86e70cda02140fe833319662f7c381959d1ff132ce7488cb319ee1c542838d0e9d2314447484bdf80ba19b43fa88030f0a2f7a7b9cf7321c12f7e02e86e70cda022404281fd104219cc33a87031ff21c54803957f17be33ec6938d1304fa329c48d88dd19724f8c0ff815d09d2332c25283d3237532e61dc8cb90579401e044805d0dce19b4042900703f9404e21090a0a00f1b9c3818cf119b6341a7fccff9208e336cab841fd8fea1c0c4018ce919ba2e4c40f8511046209f43508ced0f0e0f6c1dc81fc995b057c6564f0d86be539a6ccc15d1f5934be3c28eee9a2317042dd81ab2699336e350823704f92c263fe87f5081e10743ee85ed1611331659c833d1ad9330641193b51175228640d88a0996f19b41324cb5845a5142656c47b0e9e1632606cbad1b02303420e9574914308c44504ca7903e185a5d2c81f0c212e8e2ef85c0971f18fc31e940a961f07fc2744973998e330428593128f1f1a848ac4481965a34b4593447da18e315c9c28ceb065632d2196c329067e11f42568d44819f2e4c5c78333173d0326350827c80bb017431f80c928ea033a02ec78f0c6e18fc02e90bd0112120438a955501ce01ec0428071065a032406782db05e60a5412b863d0c72202c4048105020625cc18980ab1e8e20dc15e928b03520ee4092822102461c045878889067e2ed2587c2f3161e2f645ed847b24764674842923525aa159c91e4b0f867e2ee45de850708f648ba4b9d18d22fe461439084a7178d1e3e31f805d217a022424080c9019e0bc417982bb0f1d237e46f896786520cfc5d148df97860c945d2432d8c7e42f402e80890659235601e8468911301ec31f863d0c72) (ReplayFast.packedGroup 6 0x4de458a87510a1606641a48237077e2c8c6538c45123d066621d850b103e17fc3fe87031632339411a80df288a059465384c3123e246c47f892f1072162c0cc85ab0a6a170c673498f811232ca3c0c2470f02434404495848f03207c868870f0e261c5402e870310063a0458f8afb0746142c9bc878128064ce458a90d508f215343a8898f077e08dc38a8b1f0a161c3c02e87fd0fea4c4ca23840f1a5e2caa4c7cb1919ce08d406f85c71f490ed63fa880307c21e1a1d1c98f069228845128654862b15140bac59b0b2e05d424d4247a1a20c541da8ff30e2a01747c3824707453fce1dc8a4119ba0ef465e43a3989a08c440f870f0e261ff43fa870310063fcc0ae93a1025e3b7c66e8a272626195420783e1070e1e1c1b3869b19a207d420a86e707453fde22e84590b2d3fce76f8cbc9f0f43448048edf87c229021dad0d100ba200c14083db07620ed412a82171e693a467be94da862b0c5476f8cbd1d2251fc67d4edf8e2a434418a80891dbd3dce0ff8cba9dbf3a0458f83d916290c56868828100ba200c76f942d0762094c18a8f3586c60d7c99e802927bd3b7e1e990d09d9f05dc1db92dd1cbf095422e87390ca929063fa88030d6e1e3251fc13126f526c64d889b50ca928c651f8a410ca928be5178a310ca9391651b8a390ca938b63898715100638aeaaa94029b63010c06c4d83807e024a622c75702ca1ff440188ff113a31126b5c3e30f11359e1b193d49abf2334a464d2f8df61f6a696c7f510060f5c3c44cb78e9e23ec4b0877e98fb1a843538c50989b094c1288b8c98971ff440487f520421f96ac882a50fc931162c594350a6a30561a9873a8fcb0a5c8a347818a8a4ce23bec7810fca1df24c7c98f131a1952606c5450b2d301e02e86fa97bf151496e4bb9977255ea441c4791d9d0c3e441830e97bb25a423d81652a112f6e2e98d0c977f494490984a524552ee61798bb8971f2e3c85c4bbd85e643d2380c1650e012ee68c282db21f12ece20f93128f9350743e44ba9879655d2380c47b0eae1c025c7c2db05e646225a9c77724a12d468e991c1094a46ea1f3d28907cd2cf6429840f116a112a58bc5e727852c2640d861696030d7c440495382ca162a482d51927bd24062e58c4c91130a0415e47179a4e347c40f955887eb0fd47fb82db202d0fd617882df21550d2e3508e5e8193144406441ff82ba2064a3f94710e42215c4b49306832b2e2c5cf833717850176482805d032a34240c3c337191101760ca8901030e0224045805d03172c0419e8bc280bb017433687f510061e14480818701122cb438a819500ba19d433690a7120a0cf4444818b06960cf459681ff25a1062e19e8089165a19d4336818b03ff05747fc8b3883170cf45b6881d2b424f8a0c3c05d0cda1fd440187851202061c0c58715032a01743fa81ff07ea1c5c19e90f316011c5e38a87f521e62f0a380d3e509d10fd60428187032a2f420ffc63703161c54aaa86730cea19b440181ff09e6429c2988b53128e0bbc17883f5067a2c045b69379046e4d2485043f596a6371c6d98b491036037c94941ff8c6e062c38a95550e0602145e38bc317b22f845ee881d046e141430b891f123623fc46e83f524162f6c274874f03fe53421fac237103a1c540428bd90a0a185c48f896301ce01ec03886730cea18fc31e880b07ea2eb41df93072626104420e82ef05ba2ecc5bf94af059a08ec95b418b965a021446f418780ba19b43fa88030f0a24141178901067a065402e86730cea19b431b8803030e2cb45a890a70e2a2224aaa8b6111a22dac0c5834b236a4b421a5c41f16122dca0c5c33d16c22d445b6853116a6563c1778946830f2404482819500ba19d433686370ffa1fd40c3871501ce55540c582430dfa1c04444834b0fba17b40ed82b1171a254c1668717182e378c7178e4508f647c24a9c0e70c7e18f440587fd10124a2c9ef81a92a9a102238bc80b10121c5c05993d086971c54117840f0696378c7178e4502be11ec0c493a510a21f9476f434b881e2074968834b05022cca444cff912991c063fa824307ea25fc4a682430c6e1c54aaa80e700f601c43808159041e05c444492d11c2d25361e583bd1b05222631e863b0ffa1fd42078411083a1f7496d85ed08123052380c63f0c7a18ec40588091006167c092928b12f6155a0c5c1870e2a2404482819500ba19d4336880303161c0472586c31c8a208c0af93e3077a3fe46c14701900601740ca8901120a061c38a818b0c6e5554073817b0cea19b4404881d0796076c1588b8d0e023784444815f274a252e17782f520011c061e5881d01ce08bc3808ff91666141c9d2850305de3fca380ce2b11a239020c5c6372aaa01ec33a863f0c7a0fd42ce81590e021c5c72586c31b060ef40c54717903a0f2c9d281db05de0bd415895192001141e1e5817b2aea062ca3f841102b230346af823b28b5061e0388905045e2404192819500ba19cc33a86390c6e1c5c6a58d59030e20741e595990a0e12746aa815f259a4b440c582ef21b9141e1e581db0c7218dc38b80e900e20c94405850707a634d2283c3cb02ba51fc9688503083a141c60349479ee643da482c1951b5124060ca8d0891a3057c65688cd89720622203c5d7084223220fec7f5275106560fe833f032a31121b5c5e90b0507f60ca8c6308fa)) (q (ReplayFast.packedGroup 6 0x1c54401819920c22c2448e8959123e258c1b1833f00ba1ff43fa896b18ea2f7c639877d18fe09f4207872284fb200c0cc80ef06760cfc307871520c208c4584891d12b2246c13e873b17cd25ae3fe88030f8b25ac776427d81de0cfc19d87fd110631a4077805d0e0622e440f833f067617fc63f916f296a1e5c13e876d0f891cee30780ef06761c54401819920c20d8c19f87fd0e7614d47768c7517be15346398a3f18ed2a1e0778a8b214e2a2c077818b150e2a2c307871501de3314ad0947e90ab4c4c5d9840f10aa2dca545c0ef1dca03bc1a0833f150e1c5457f8b3707b22d02543c80318c60664521ca430112265a0fbcc4d01ce200c14083d303ed26a6543833f15e9265e077805d13524cf44cb80ee935326a44d3833d150126a619f83411329265e4cb8a83067a26a24cbc33f0682265a521c0ef00ba318c626933d148329045418337141d290619d833f13f128e64c58341141d1dee129825104aa51520c2cfad113e226c43d885712c2184c0c2856d0ef528de545833f15ed28be74184c0944f238c45b4a25811211f2344c6890d79287e010849a93630f546b341cd844a073422546b3845e20743fe87f502ba1acc7ac498f826208bc21085d912de073645a88b710a621740e640ef81de34224b9c217021525ae29a873a929f1a849354921848601ec07e48dd8dae1be245cc43110a9220e0d2842b06be102242ac7fd0fea1c8a0e6c1cd0309211e3fe87f52a9d20f6a5a8797083620ce4b887c68fd71a2435d43f787ee106c0cd944e8f6b1a2435c40ef81de561a3bec81f0e86174c2a2877d0fd61c6c3e1472786662fba391c7db0e2f1b5c37d470d891a30322d5c7110e191696278933c8a8b20443a1877a89e3200c0cc40ef81de342207ec80b10124afc0ab40efa1a203f4077880306970f84a4f40ef80ba434407e90db0696342c2d587f50e26022435c8243189a216441986a1103203ba1f6c28103ef3cd41d840ef8e1e1bec38987150fea200c66f8cff145a2fe41e5933d206a07dc6868d03084215143118597240213c4077434b9a16434486d80890696561440c80890e2a200c66f8b9719fe4de47168cbf1a061d445ee871686972064389805d21a203f486d80890e1e1c5438188030e461c9c35085a519be33fc21b822f079618140fb8d03074632fc1a5875102ba1c5c4b0896b113624bc45c8fad08960d4c1f687b519a60f6c686472781123134ac48a2719ea4cf439393b719f91c9e38a8cf30c0a20643fe870310061d0c0cc8cbd0ea205743bd8961113652d47d68cd106a6069421584088e47017486890db01121c8c6808cdf07961a8440c870f0e261c544018cdf19fe2fe40fb81311a060e8c65f815d0e2e4b247ac4723a1a2216486d46b3967a1f6a23fc71510064cf439b928a87b70694a7341f7996e32b20ccc3d308fd03f6868830300ba06642508cb301fa33a45928085173a1c9c389870f1c8a1c5468784a110061acc68d83db198e0ef40fb46b3845e208451c8a370e2a1ff43fa870310061acc39b8cc702ba0ef494593a50312103c42a894f076a1a6c15a8723171a1b9c16687db19ae105469447278e4e02145ce47279a4e1a8438984a110421c543878803045e0f2c39383a3259a346a393c3cb045e2084663815d0e4e1c5a2d5c085172d11fe14089b081fb03f486887f510060f961f0878881fb03f440f83030332128465990d10e1e1c4c38a805d10060f9411b8ca7123e233c4b1847f0b561c5cabf45ab945e12849bc83a317322e845cd86a1270111fe1818199094232cc1f2881f0e2a16ac748931b08fd1e063fe88030a8a1cea38bc6a1110d16ae02e87150e261c3c0cc83e506061284659817b0d7243444018281074655542d58d131a3e1c5c23d83b9088a32e48f88375076116ae11b8ca7123e258c40f87fd0fea1c0c3508cdb07962ea4966877d0dce103c3de87db1a4111fe11b8ca7123e258c3fe87f50e063a4466589730d42336c207877d0dce1ef451243e581fa43441f2808517250f9602e8ced0e2a3384389819909420c0c65990d10e1e200c1188b09123e23fc6568ce507463a447b943a3850205dcaaa83b71cbe3a1a07ed0d10fea200c2d580fd15f60f943c440fd8e2a03f40cc8303094232cc401871321a214c402e870f074616ac1ed8b15077a0f848e743db85020f6c4d840fd8e2a2c7c40f85ff060606642508cb321a21c0c4018a1f14462c6411a80df2922511448f891b1242214c46e884719de3d2423f85ab11062bec07e80a10d662c5421d815d1072060c0889493006620ac41e80c68d670a041ed86b28b571c540cc805d0e261284298830319661ae4a3d4199833233dc6748a431649091e1408ece8333434412381990b56021476f8b948b57402457d83e5148106661238781033216ac8688303131d16ae40187030fea1ff402e87150e261c3c86881990b56337c5918237194e247c48d881f21a21c3c02e957d12c610dc2ff87fd0fea1c0c3a883bf125e4c4c3bd840f0f6631146978d209647200c8688b23172a4de465e4b238332290e04490d0945f02145c84a258fb633324d8c363076116ae626881f0bfe28bc51889b10caa142c9bc8a25146a286c21b8237077e1d5c65393130df6247c48d840f12c624bc3bd87b30fb6290a0ccd0d10e1e1c4c38a805d10063a0458f8afb0746) (q (ReplayFast.packedGroup 6 0x525a2c6c05d01de01e439d44ad8e9e11ec587858c819303f411f81a301de01743fa80c9105e01e403780d909e21c547168f950fd63bbc7f880ef2b66017438b94390d621a9c63d40c981fa021c02e81a30d3a1fac077833b01fa01e406c84f10e2a039c6268eef148256cc6388c790d42032437382f3200604147f240c9847e202c38180c9095a08ac63a8be729322292358c33b2b6631c463a86a108f643b4179923a8d3f1b8416a469d81fa068c077805d00f203642788c4d14824cf440180fd034631ec02e87eb1362312a278c47d034703f404580ef09e20cfc0d1833d16e2200c07e8b2d26f22ce41df871516c21c4c27983df1c562dac24b847b238513c607e808b034603f407784f11dca200c59683410e2a2d04389805d09e61ed471586a1168a125ca3644f181fa200c07781a3165a4de4662808b16922cb438a8db301be1c4c381880309e638ac28487011b810fb605f948a8347021407e41a18e9e20f20c3c2f322d901d611c814707be07b403f80750342068c017824f04aa0e0a07ec0ef01fa0c940c38da887470d7ca73820f07650e7622e84570af50c5672f857e84fb00940ab42478422103207ec18701fa35320ffc20712e507f61e5898e83ef172c0ce92c6830f03f469f80ee81fb03f45e881ff01fb017413e81f70e2e40d407e8e1701fa07f402e83a304fa07dc38b870f0e261c5407787fd0fea200c6d48187048e0e749db8314873b1c5c12187f507da01ec15b8623221e4a1a18acc2d079604c43598d76848f377c123840f0fb5091e70e83cb103a08bc22588b511fe32b471a82471af6057496841fd874607f40fbc0fd03ee3842184c41d0262173c0e6427d81fa385c02e80ef01fa09f41d18da9045e313438987150fea200c1e593a9073a13c41848a371c62379499e831511a2391a184c3cb045e1c4c38a8803083e25bc45a88ff0d3a4cf418a83cb083e08bc4b788b5103a1c5438188030d3e0c240af93a486131c941e5841f045e25bc45a8963113a214c458881d086e2b647108add0c0a06646bf8b330ea20c2234fc8031bc231140cc8d728d3b2a6c5628cad1fee2b7a278c3cb045e0cdc3898715100629046528c8f2a7a56cc99e896f062a22d464d88ff19590e7602e87f501de03f413e83a31b520cdc9d48c891c320f2c40e822f0e1e1c4c401841f12de22d44b1839d0e861514a3787511aee091c701439d8796107c117896f116a258c44e88ff10a622c440e8437189a1c3c38987150e06200c6ef8acd159638745648cad267a181471a8725048e35ec3a8815d0613221c1ce892f296a3d6434e869f06110e8e07e80ef07460cf45ae43a381fa36a213ec0fd03ee1c3c38980ef00ba200c7258aed15d639346e38811267a107c19b83cb045e328422588b512c609f444e8803033236043a8815d073a31141a987811c8109f64088e390e861514a3787511c82091c6c040fd8fea09f427886c3048625fc077833f1b560174077833b067e09f427886c30e2e03f43da93b701de1c3c02e87170d62039c19f89211b460e8c077833f05ee0bcc17c82e10e363064098907d20ce3fbc83b80491fe90e8e60c8d9302621a8484d40fd8486039c2938089278e2f9c639807d01fa04c41d146c381de0cfc0fb8da68b4b017438b4507aa4a1dfa13ec0ef067e36b4077833f1b56017427880ef06760cfc46e86e90a0e1ed413e4507811231ba13ec27d1b2513c642280ee88ff0cfc59f43a38a4e02243f5908e87370dec943427d8d4249a20fbc0ef03ee09f45f0833f178909f60fb805d04fa1c54077839b178e2f645e18505066e2e2c1d18bad077e4c4c5d9841d17c622e45bf43a3939627342d2439b83ee07fe077833f176d07de02e827d0e2a03bc0fb86c303fe2bcc57a8de31c5e4cf46e58eef09e22534ac78bb3083a393c45c8c3883ff09f438a81f70d8608c402e871301de200c19f881f03fe2a144d48ee51b3e36d40738617123e23fc1cd8d6f27ae370caaa847f0b3a081c3be810b2a3202ac38b82ad17710e6e38a86c30e1e1c4c40183ed07460ee4aac8dc283ff3bbc07741f784fa1c54077871f03fe07dc1cd8dd907b314146f7439b81ce202430783d883ef0e6c38f805d03ed0e6e0ff871f01ce09f4307871501de2024283839b07b1141ead9860f1d3a141419b8db28737017438f8c4d01de290499e827d03fe42a43c980e710060d8c1cd958b0476024c01f810a87b3141ca3f8d6c8737206c4b5839b066e0f645d4439b9b8230743c0936d1b7507fe38f805d04fa1ed4077833f07361ac43c981ff07720f141f694731ac507fe3c9805d01de09f4358839b067e1ed438787130e2a200c3e2947303fd1f161d1946124a2057c44b43ed989a039c40183ec83ff07fc6b1479384fa1df6307959c8e3f08c402e827d0f6a183c38a80ef100649e42988b09123e214c4be84f3132e51cc0cc8cc5078a509c42a8b4884fb09f454380ef01121c7a39dc0d9020a1c5c943472385c242b21ecc41d17d909f6077827d150e0224777436788560d9a13eca8701de0cec13e833f01122e1a13ec27d01de0cfc19d8a870e2a02241ec436786ce434a184c1130f260c221eccc7107b2317a13ec0ef067e0cec521880304fa06645c3427d81de0cfc19d8a430c1e1c543fe880303320d8c830827d077222043e28c7484fb08c430780ef0676) (ReplayFast.packedGroup 6 0x176a68dc66d1fa1344e999853c9a1f19dc23944c58c0a180436484c4890b1814301848491d718142ff887111d64a0c28f829501ee0242488d2ad122133f6090802e83e7181430086030bfe38246f58dff03e6187424682070b3124563ae933891e718042ff88f3122a53742ed4cf78c0a17fc97e8cbd997a146a474c8e910dd331e30285ff198d33d6397835a8c2b207c30a4cc1846e3302679c04300c23aca677c4410ebe20321cfc74d10060e7c134831e99ab02dc795406d80da3352672c20909fd336e00c802701a5335e81d9045094a415a66ac6990935334e3b2859c87ff0ffca294cd18cd25312398c7350e622032663d2fd197a1462662c8110f2e4fb494687c6997b23a446047c38f2a17343e147a7881204b43d687a70aa11d6e7988f2f04411d663ad87590ca932e68eb91df0ac646f265bc3e307be0532659c3dd279d32b62f4861a99331d743c24c93891a4bdc647c21709fd322e11d907f0fae07aa24ec59100d61272643c75d0b39321634a880c99073ee435c44758cee11d224bd3c1063e1c5424b4c7fa95a00bc9c68061063d2dc614b82a3223d2d0e1288320964336ec9b58dcd1b8a1d0c9314b1b963631fc1a4833d1a312c6e5908b4289e713cc58d8f8319f12d965b8833d1a552c865b2833f164131fe67190051b7531d66768ee51b95287e3238a1e98df17343a1909898db018c0484c618fe21fec3c24139848204ce4148622800b04e4002813298bf1a3425b86bc8ad715ac2b2905498b70aa414f911898b319cc37b4b5196a232642e48c92968f0c4c5a34b61903e20546e64b518baa2d82587cb51161e46fc25191c4989719a47354c4580663ad261cc5c724e12d4e3358b52968b078c5a24b1f8f462c7a4b9c22d12e52e8e3d08ba283331d8c0cc4c0f878a36624bfc24112fd3036332941097f720a49d443678f4e0d9a58bc7a1162d1b4634c95b08b4f18042d3448388a2120a349c6930da12f4e0ff94ba96f71f5c1c642a196f60a9c15090a296f7440414c9146879b2dec1e68bd31b550f361e483cd176d2fbe3758beba61e11825f1c2430c412f4e1e38bd29733010c9a546b18d620cdc5cc4bdf95be2b9c29b8acc97bb337c58c8bf897b3480414f9126978f2efc1eccbc724f60f625e8ce7524392cf69ae85e70e750cae59e8bd11a960cac6ce4bd1865e0d1469e4bc7a4f638425e2c4a3095247ca5d9c67329bd2d1e0308b46925b19ac4964bad807a53ca5d5cb8726da31ca5cccb9919112e9e19583451aa12e861df8c60851b1a4c14641cd82620732423cc4118a60efc61e43e5908e16941f28b9b250e03ba5cdc7fd0fea0dec3ed4b99990e142c6424b03960637625cac0a52a252e469ee8e689713338c5fd841319a92e0681990d705ca45a25b0c5c717d50f961f28847a60203221f2c5a507ca1ff43fa88470fb610b4064847d07ae1c4c0738b6112092dfe62d8c73066632525bdcb8919160f2c6374b7787920f0c65d4b73822a15945d74b6d9cd24f7497e4b6b871a2bec1c243a1871a0e841c54b61a8be0a425a9c6630cba441a5a5c65f0cca19ac9124b478d260a3a5a2c0470aea1cea5a0c0171f5d2cfe394874895074be42644a4985ce39d24fccc6b08262fb24f8c9f113f22a0c1978a4893f30d141958a5493e3283c4f8833313f12cf662c8c6d0666320a558caad0a222ac234fc3130d3d2cee936856324bd253601d856f26151ce639c894c966756dc179904f05e256da598ce9117252cbe6d48da70a22364a595c5cb1bed2c961278261005d2c8e748958117412c7e216840a961f2d4425484a7236d2a2e5878a8a9633104c20e8cd2962b105c6c34b0f8796202a586c019004e035a56ecb0b1b362b746ce4b0bab5e14445854b0989be2a3a583c2630df52c0e2858dd095fb0efc1e58baa87cb1fd440183e501912bee08f815695bb142c6ca4ad982623d2a565d2050eee4802564c12b0afd2a2e60783bd1701056e0ad836c950f0db41c54a43a8ae17da51fc7430ba64c7251bc5e1273126c602d827e935317649dd49978bd21f724b9c22f044a2c1a4b5d1cf12c72d4c92a4617846e185a4a6c12b0aad248601f808e91a3234457e83cb078a2cda468cb4b16060ef459d48b991a2248459748979172225a468c94d066a0cc46e048b991a20d2445c494d9a860d246aa4897912e2db2490cb4506662daa468cdc70662355a443c88711a2372c1988d5891a349d46c74887910e2dc245cc3351a89225e5988333168d221e93a8b4a8e1b200c38685aa90ab04842bd48458032009c068483d8e424d4234ecaaf0d3a2a7a417d47f14b9202e5bd83bf16ed1fae8e191db094a46f23e4c5d70f91056e40588090246056a3e2c1ad16191e4e12180e90a4a042a225c821089512ae87d84aa8f030954093928a8efb2074225473b8242055a39bc691093d1c7e07484fa8e032eb41df8bc28dc325345d346dfab361c8438e92688d87452418291888d674eac29444978d22125a358cda91b4e142c6d0469d8a0a2a3226bc6df09ad16364058809034702a40538220819303240d1897d01dd13c6027857708ed03f682d82df231503260d180fd01de01743fa823f01920cdc19f808700de13c438a80e7189a3e54520933d0b1a042c34e8c9b0c460cdc19f8715191e320c23d8e9d24551a76043823f1016200c45287370152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8242ce88030fd100c630286010062081c1048241047a1674643880309fe386c6d78e2717ae30c40988200806304cc31187f30fea209c2ce8c8f00611c4638886230fea181430087a526c6124c10b87e88f4b190c32086050c02180c70f8559091e009426c84f88e2318143008603040e08249b18e1f091e1c4427f468b8ce21a2c3d287f510521fb602986050c02140c3d486b90d1a1fa627f8dea8f53000c7e547a58ce2140c30093a70e1b37545ac85151c1500c630286010062386a345c6010d16375430286010a2a37ac0748b588d17180470546718bfe19be3008e088caf13e427d8803042e167a2edc4f909f61ff4a184579a53e4bd229ec1b127b1147e7028e070e8637d2018c6050c0200c2283c7a50f521952278c6690abe1efc59f420187961fb40fc82010fd2141a243c0e909fd121630185ff1c0102d605a84d884fb005413e446d95622a520f9c68b0ec21952058cdf30e8637c2018ce270e8638a2001c003006207cc38c86050bfe146447292ab01623e320f9c4a71f1900c67ec8003006207cc7bb846d1f86176c7da446d83e6014c23684a129bd11b6001871900a63f6430285ff1f6a4e8c74c85670a7a23c4473851883e707cc7ec800300623ddc02984851cde11b47e1857324e511b67ec800300623ddc025871900a618142ff846d1226239c28c84a108e512167ec800300623ddc38c80530c0a17fca7b855b0ae63f0c243891311ce03e428f446d898a121a0f9cfd9000600c47bb805309e100c638c865b095232f4663867111ca239c95588bf01624b8c230931f0ac600c401b8e6f1f36116c0568ec71f1a3a647da824f0242018c01740b1894e1212001c46d00063f4422b80531fb20114a6f84770966156c0f985791f8615cc7c680b11f6915e602986050c02180c2ff85030b8a15f42bc8aa91bd637fc704870d19ca18722bcc6050c0617fc2a48543154a38046f4861d0b5633920f9c053008a11dc2ad8fd90a064e8c2bb8fc303e6146c479853d1f69146e36c86db0b7513162b68e9881631214465853c800711b47bb8fd10d36014c7ec86050c0617fc28180b10dfa000c28d80f70df61c5c36d84c501aa39bc05f8b4f1846507c61344c58c0217fc9e38b171c11000e32d86050c02239447392ad117e119400184c70df61b6c7cd449d819608ec085446d80a6128425494df1eed096e0218eae80a73f640298673093a3f443378fcb094219dc32b846d04b6506c7da855b0ae63e6c7e184c51222121a236c719094e128433b86570af22364763941b08da3e347da80630ab615cc7e18e6f090e0bfc01a891711d5236633b865704b7011439484a108e2156c12d8ec68af3129c25086770cae4f842ad8ec7128a1ca412dc53d11b223dc477857910ea255412d8e98928b18dc31c894527c23ed42a194ef1f1923662ed8fc284b700e412d46718c0a17fc262851911ce236224ec0530ce2195c33b8cf70e323b1c15282f3093a18142ff851899ef19cc7e848e9803e055a338c0530cde3f2a24ec8e904b102c630286031a0633c4a0b8cfe80a73ddc7ec849d0cae014c05886711f8615a423088bf11ce3f4465ec6050bfe1c6428c4671893a19d43388ec68163014c7ec849d0cae18142ff8cbd016200dc23288bf11ce146438c8cf71fa102c67ec849d0cae02c42b1853d2546230c23040b1997a02c467bc6751d8d02c67ec849d00a639bc30285ff016233dc97140b18cae18142ff80b108c233de45f88e719ed02c630285ff016233de28c87191fa102c631d86390cae181430088e511ce4ab445f84650006131c0584cbd80a63f6424e8670816333dc05846718e42331a058ce8f29e23a4a029cfd9093a3f2c3388053117a4bf4763405391de014c2b1853c80a7014c95684c50c76195c0588cf708c232f44614cf78ab615a47e18fb51a663e6a65ec917090e3f0c7da8f9b0aea34ca058c0530ce218142ff80b11cfa4b8c45f88e70e3a1462243c6010bfe347a058c0530e3a331a029ccbd0cae344c01e8d1b19ee4bf466388bd118e4ab443a92ab1f9619b47dd805301623a841a089248163396431f863d0c0a18042fe8041024200bc04c84c71f3e02b405a80b7016239dc78592e525d60a5404640538c0a180c0298063090e3e4a68dc5631a4d344e68d8fe10cea3b3265ec0f7197a014c03186050c0617fc67b851b11ca4aac2438f910ce23ada65ec0f70c0a17fc65e8cf70a36239c45f931f1a2619c47634cbd81ee195c30285ff1a4232f42324d2788ce4ccc29ec6010c061ca429e4d21807a344c68dc66d0ce23b4a689c03b006e00f431e85fd1cae3b347398e9f0cea040c07f8fe1106e1c7478382e11a11127624e8f7709523f2a12dcea504b51eee0818f608bb7180430187290abe176c7ab853c8bb718042ff87bb0abe176a4b6c0ad005d127624e8f76921b02a40d192e5020624822dac0ab005d127633884a10c7e18f431d86570c6e17f42518d1b1f1a395476391f500c600f44b68fb5093a243423492e30ab615a474c935d1f86010409085b5005e03b411092e503ba1cea486c637093a018c72a863f0c7a18042fe85ff117a231c9568875098a122c7cd8f5309ee243474c8041024200bc05a84cf04424b947048243011d243672a863f0c7a17f49d78e6f007e02b4486948692db180430185630e52344c4b64d1f8f76) (ReplayFast.packedGroup 6 0x3f2202ac4690d96198c72a8ea9086a3a5c1f993091492015476282751e310fce74b86cb0cc6117c72a8ea9086a168478c92e300ab044c395803b089e092445e88c71186223c494884f00aa252477b835d0d0620b409a87470e92066c1f982252b2511a65248ec50cc63aa43d28469060a4af495389410f051e96460930d0f071b2c170931907023d4213ac6cb0cc6117c2278ea904920de4a7185a11d2e3ecc01b809f2612045439488bd10564a9c494827521d11d862b185691f6616c47e047418c164fe2399c73306d91cfe2c190930afd1cf62ca849e8e2319a47c2470d8dc22f8237bc66b27391bce0208cfc8dd743fc2b691048d77039c5c692b504421c4c83443598e560fac1ac451f8cca147a345c9bf137a00ba338c11919e919be36d84d88c6347ac8f384a723c9189e3fd84088c4b0f146b487431ae118765918b308b73337c6578d088b2f094c1f38a288a5712a4295458f8cc61974333926e8af3018ca0385910441030601a825f299e03022a4c65d0cce49aa295ce370189147e01a82ff0af1141e90992550ac649221fbc3f7241d13fe322863d0d7513e6326863f0ded13de1298b4289eb4b7494744cf8ebe0eca266c361075d1096a0381e8846710a406084250f7208cc98842719d5209242218a23195609c441544c58066070c06344bd8cca18c460642c58d021ab213cc2c510d60034449827889631b2c37944958c5e18b424a86a90e7a1cfc5f744958c5e24f449c88c5261a11843a086ea89230144687423d860a08f2247c6070c1a14aa242ca8325f911b63348e5d167d0fde91c8563246108f604f823d0c4e189443e82c8847b4a0c11e886b0c564a9c164423d9b1a4a0a0fcc6d101e601b20f9c5cd12e906be48488fc8357177c4a14155835e06aa099c03f12d902c642f87c680a7090c30e40318a0e195426685c08007140c7ec8053000600c4099815503e6188c10480b1047a07e495884fb1f96200c24684f4847b02c4099850303e6188c1058209040e00c430d85dd02aa014c2fe8aa3154208f41fb88030b5615342cd43f78a0e20349588761099a1952058c1330062140c0f9861b0bba18146f381330a0607cc31182410062186c2ef93c502aa3f6430280b10eba527c1dc8605179237cc6d0898f184507ce2818031026605543f983f703e618146f386051fb204cc414882703e602c21fbc5dd28ae081c30e41f38a0605540f987f50fe6324a0f9c50300a600c40aa87f31fee08f4099882903e508f63218647092a13da0f9c6b90f510556099860302aa07cc4148e0483e718143018de9026600c4281861b0bba180c6fa81330a06188c10480310c3617749d3800300a63f6430181f30b1e472445c41f388de13147e584b109f50556099803100a63f6430286030a0605540f98743047a186c31185df0412388c0fc92b0847b3f640f987430266180c4138e0683f313142c741f38c0a180c6f48155026600c402986030a0607cc2ee839d0c361874a1b82050412090c26688d709fe2a945ab8e030caa14542478dd283e7180c6fa41558ed604cc0188fd90c06140c3fa861b0bbe177428f413383e604cc00184b71f9504ce281846d1fb200c425e81330b1e07cc27c84fb1006085c97b8484826712f423681f30062014c30185ff0a0615240998459091a12442478ad51c66141c2bd857f047a17142f185e5025e390c61b81f9099e0554a3441f98c0617fc56a81f90a7a4ac46c888030b5630541fb41338a92140c23685ff0c0604cc7004549897a11b401880530bfa180c2ff850308ba165c3378ad51c66152c2a485ab09f213fc26785b90b62082410e94210b05165e22e846d03e600c402986030bfe140c246848f15aa38cc2a485ab0caa13348e492b11aa603a42cb83351c8119be2a68543158e13da25ec1f3000612f47e545978c0617fc4d18b69091a153427b44c58ab611dc02784c51f8616c474c85671f6906ae0d5802e8b1f3ddc2b185691f6a16c47e14573904a35aa236c5ff0c0a37b20f9c0530c0a17fc0f98ddd08da537c2b9446d8b1e000c236458faaaa07ce2ff81f31bad13de2d584f909fe133410b8cd30ca907ce0f98031090a150c02984f708de15ce7bb84a31f1913de0f98031090a153422e80530bfe125427b84cd155a195227bc7a90a06472424281f30b1e014c27a92b101d217fc44b44f58fea1a243da82bb0f1107ce0f9848488db1a347e541f38062140c09981f310061ff427a94a70b3507ce2818133092a116401880530bfe07cc556850683e7000c7e58503026607cc2ca8031042e4ac4266849508b24b740b685fd0432203423680530bfa17fc27b92ff0f061bdc5978d75179e4bcc1de8f3a89ef014c35c446d8bfe11b20f9c503026600c42cd87fb047a4ac43d485030266014c2cd8031099a11642ff8aad03e508f610884f70b8500c62ff80310cdd04ce2cc8597042e200c27f4031847a18143008deb0ae6140c018859b040e188c3fa8133042e165c24687ec8ae700c428187f30c46081c2cc93a70c0215cc30286011bd515ce246870c806300c411ec6030c0237fa100c827195900c634585031fb2014c00186710e2200c4302848d0c0236bc712834916be0d140448c8c8063181430080310402187409986230ae61fcc3fa84c10b3a1aec10b808909fe36bc5af83491c4908063028601040e)) (q (ReplayFast.packedGroup 6 0x6fc119875b06e20dcc7eb8ec51d2e1ca43de866900723f3c7b5886b1e661a0449486c518b108ce0df843f088211146ad8419197506fe21f84411ae235842088ccc818f01d478c94e31f660dc41b98fd71d8a312c74b407580aa3dd40df8ec50cee08cc9d18ea90416084c10c821d037e3b14119837f0eb60e4440387f90f123f5c0638f5100aa3dd422b8801087e11047e087dd0f7e36146b88d6107960f242098bb118ce01d46084233837e3b14063835300aa3dd41c382b7265906fe0638f51087e110c0df8f0129b20b4ca668fcf0d8a39b433293bf0f7a3f5a0dfc0c71ea2045c754843f08860fac1828ca8822f0bf417181bf1f9d031e02a8f751d52086410e820b0426031c762811706fa1d6c1c8829904be3f3c11982ff05ce34dc736425f818e3b14754820b0426086410e811706fa1d6c14c839100aa3dd411994d905b63c02119c8070ff21e242208ccb187a1874a7e814f267d045e0638ec5022e39b412f8fcf29b23c041728a2b022e39b40638ec504be3f3ca6c8f0105ca027c02a8f750ce63a5c08980391d5209240228fd7124a21ac415805b04663e2a12fc1171cda031c7628e9700723aa421f844325ea1994435825f1e02547416982d11f321b1404c845304ee3f5a12fc0c71d8a045c7368ea9060a2592119c4b308e5045e02a8f7500963a5c08980c71d8a00e421f81171fae1cac492866910d621cc438884d129208cc7e794230c52156ca7c94e9026d08ce39594cd1e0201547ba804b1d5221dc3658fc103ce4ec406b8f990132114c13b4117a99a3c0406382db1d89031e02a8f751d52086410e87f90416084c220880707020dec7eb8e970eb6065c3c4872b02260e4477b888f0c3a25540638e6d299a3c041708fcf2846156c7b38f651f91031e16f8f0129b20be47e74055843208743fc820b0426110440380551f9e031ca6c8f01022e08cc12f837b0eb6065c3c482df0c39097e12f8f1904663a5c08b80bb00aa3f3ca6c8f01087e082c1098f5103d20ba40e183eb17e5097e1198e97022e02ec02a8fcf018e5364780845f043210fc10e87f90416084c220880729c60dc41ba8fd70afe42043ad81970f123d440f48c3305d2070c7be880a846701547e780c729b23c041c08f5104320874105821304bd045e02a8fcf018e53647808219043a082c10981171ea208cc12fc37f047b3c9c3ad423388be168402a8fcf018e045c73692d9056e0e1a08bc45f0b423c6406380551f9e39b4a6c8f011d52086410e820b04260e041bd86291fae3a5c2c1875b0ade0e4466140c79d8a09d478c803d0cd601547e78e551d5210d47eb872b060208f47a8838507160bec388886b10e24a9c4478949115a031c3d78745022e06fea6c8f00822f1cac1f5835918420b1c1ae8429084e0e5c1cc86cf0da60c3408b81bf1e09031e01e871110e62314335939d007a1c44439884105f601547e7843f0886156c1198f010dba0b6404c80c7036a064c13e42338ab619ac01e871110e623141f98fc110e222b4420886b111e4a9c17d82751e321cac72a8ea9086a027c1f5835918420b1c99a835d072e0e6436786d3061a3e6408b82330ec220d211ec2751e323f5c01e866b00aa3f3c7548219043a082c10994d91e020b9412f886b111e11a42b78e9706fa1d6c1c882991dee003411e446980aa3f3c335803d29b23c04172825f10e623149ce43f38ad24e72180cec5007a19ac02a8fcf1cda0c047a886291f8221e42b48fe2860301547e7844327fe3c0413a8f190e5600f433582e312320fac43588711cb64a9c4a48fb3266a3e6436d94fb29e21d84a918fc084eb538c7d98fd70e52158c22f85a1007a19ac02a8fcf0ff2201c13a952906e60ddc32187891ea20bec5d68cd109423e8ca7e4275a9c63ecc7eb856308be168433580551f9e086410e87f90416084c22088071d2e04547a18f5129b20dbc780875b032e1e24172861c84e70f2c31240559fae198c2278ea90492395421f8435088601542b18fb329c63c6439582751d8a00f41398f012a3a53347cc8e6d0d92028428f92f505fe4efc43588730f621edc956892910823bd434386850d06030c06f8c2e84e709cc7a882751d8a00f402a856f1d2e158c7d994e31e32198c75486cb05ce097c43592a7111e0c0477b800f060a0b22180cea904320874105821307220df43ad427384ea3b1401e80550ac63ecca718f190e56198c373844f1d520924400843f0ff2110c20787bd05fa122c3ed886b10de223c98692c11f32547c78086cb07d60d6449482731a7509d602a85631f66538c78c856f1d2e15a47e086e71d520864400821d0ff2082c10983810fb63d4413a8e6d299a078c780837f07d61d6c1c88c0884eb01542b78e970ac63ecc1c08f510f7a538c78c8663060209d47cc951f1e0212c494d938e84eb01542b78e970ac63ecc1c08f51060200dc3de94e31e321cac331844f1d5209243648e790dda4b0c26e867b0d0e1284aaa8f8a80ab198c227843f08860154780951d1f321b24a668e6d006e4c2405088bd118e230c956884f1292132c77a84dd04ea3a5c47786c91d52092472a843504ee3c64a718fb30e52045429f8b3f0b52120c4948747026a1d3ca5287b70d06546a13bc88f04921cac0898929105609dc77b427590ea3aa412492f51d8a0de478c872b12521a1c3408f8b23ea) (ReplayFast.packedGroup 6 0x452c34083910d5a24d4449827f001a03ea088c65d05ee043c232803720b60444356893f12722234986834d29aa54bc18186c5170a462a088c68122960ab4628410f917e4034460410da20a425c1c09204801f00143bb800f220a1ddc086837524090436180803b0eee0aa432e827109424694089810d263e03ec936410d894222f445f888f126e1ab4316868106b6452c1c7827681f7469415484a10cea0bac8a5868107221ab449a8893111e1f0413d835723160c0c1f493ea801f0014154830104e212cc250806308b2103c007811101f600fc127802f02fa043409787770cba04ac9308565175e0f14087417d825e0e1a088c301000a12d425b803b0eee19744b1811120b503ee01d812f0cba12d487a838301f64004088c0f905ea070c29540fb84aa00ec32e84a100c6116401f802f021a04ac1b090fd0aca119c46388bf109e24dc09b86ad036a1a04851928f01120342007c445060200ec00287790eee1dc4154865d04e212840318459013200940138465117a231c45f92a71076210c446893703721ab431586810cfa416c09980ab248e003c00181111d8642d485182dd05960ba41a883ef079e03ec0be83068223462c8a582dd12be0ab418186d0801f12d425b8962800b0c0413884b3096e1284031845904e60954880804306ea0de49359201212a1dd4333876f007615bc23388bd118e4a9c956884f108600141e2817f02fa043c0178111013212dc03184590372415c099800f248906e617a84c4822306e40888136821f04ac1b0857f1af5003e7e38fcb013202ac17f40058076119c45e92ad254e3f1c7e58baf000a003c086810f022206f40e1802f20ae02b4055924505ff461c36a84c905ba0b2c164870b060d09ce25b91a3060212dc250827305fe49ac333872b212a00ec2b78113272a119c1e2936485ff44041c0920084e712dc7e68271096a018c22c840f088a0c340208385049e0bfc63d829d228e1a643688273251e2d1c440936109fa50ec05b802f290a0474313430b81f2415a17fc40f070a093c186804104e212d425b876b00c61164156826301920c2c1d783b1042e05cc34a876305fd0c362078386861711148a383911ad90c0625984b7243a12cc18091bc860f0fc41648307262102be9f382d3015e0c7a180c4b30eee488217fc73d0caa134495842eb80860ab406c42e9871e0efca7f830306990b9e49692fd06762e42172cfa718fd0b8e3358bcc858f0a8c4964277855a4a3a139c6d1251e4ddc440936084e312d425b827712c6128425b84b3096a09dc13882730dbe1dac3908675058e415c07c80d901122c1c58e86dd05be461a163d2d9011203240698fa7065909d636d8b0684e3097c13a8271125a484a139c277008609d4151827284ef473c39091da84eb43d4390910084e725ac138c721125a487212fc2a90546440212ec15f119a529209ccbfb0272023211ec0e7063d08ce04780430579086636e8f4680bf1e6c02f41c78a22329c48f88cf038d07b6414872c838f14445ea409d82d641a2002d32f0009026e606886f111621cc420886b1126199401a82f901f21c7486180c3069e0d4425e800b013602741858229089218ac363827f07260e5498841bf89ea4d8208bc4d91e7233549bb84d4818f01040309565056a4d5404993870d7d028e140831e80eb1d7c659405f8456172c30a94150b5901561738665052e0c1438e805e80673aa410c821d0416084c03a8f1929c63ecc0198fc100aa3d440518e9706f20dcc762875b1fae0a64278866912ba21d408b8258814701547a880331f8201d478c94e31f6620043fc820b042604bc0e3856103da3f5c3ee857d1869015610980751e32538c40080330b7e3f0410587f90c3e3ecc7548219043a1104403837506ee0dbc7628fd71d2e15f43ad87890cd200e42af8115053211b4a658ebb0f5e17442eb82731c9100ce03a8f1929c63ecc72a8ea90432087410582130882110c7eb872900663d441ba837706de3b1474b875b0cd200e42b38115053218cc23694cb1d7621c40be817f04ba25242a087470f2a06743ba876f078a0f2c0518d3080673f5c03a8f1929c63ecc02a8f75043208743fc820b042611044038033018e3f3c3de81bf1d2e08cc7628371299a1d6c3c481971e020bac30e42338e52159c11940c7806601547ba80c7081e01d478c94e31f663f5c3948e551d5210fc21a84432ab63dc43a594231d2e3c04250855b022a08f4762838d0cd200e4119891905c60ee43dc87b310e621c44368f3319a223d44268949126e1a0414d876d181e04dc59a86ad113a1084a768d38847b3dc478080751e32086410e820b042608f2019c0c7081e3f5c03a8f1929c63ecc02a8f75043208743fc820b042611044038e6d04be3f3caad8e9703d2045401981c31f02212496988710e223b141b894d90eb61e240cb8f0115160ba404f827084bf3f5c03a8f1929c63ecc02a8f75188a3a5c0dfd5290c764e8a063c1bf0f5e103c02a8f750432200410e87f90416084c22088070fb6556c74b825f1cda07a40e18c0b018e1d6c3c481971515097e7eb80751e32538c7d980551eea200420787f90fb6556c74b85670e521ebc10c821d0416084c7b88f0104663b1411ec371047908ce33480390e9253047b541bf80ea3c64a718fb308aa01547ba8ea90492086410e820b0426))) (q (q (ReplayFast.packedGroup 6 0xb165a58b5321ce1964872429d807a52c4233427f9e4249a20bfd1bd23ba43245a9817e84b33e9ca2c4257827a065a09bc243021500d609b8257011200d40028259194609de6e583371a55096625b80350f15095e01a8005096e1e2c0e8cc7516ca3b945944035856e00d46314133a87e1bd201ac4b5006a12dc36f8f5e821f057c0c484b90b1102b60d4943b037d00d6031810f0d324bec15b92ed251e02b425a84b70dbe0f5c1bd837f01ce110c15b83b9096a12cc23c8c7b194600d4117825d19364b740e88bed026632945cd87e1277217140fe82050486539c65089f9119107f609280c502150746021824f08b208ec2bc4133a5ba14d411781fd2446325445b85832856234c2e29433193d043e05680e7096e0c7c40180f98fea1e1406440ad856e11f202ad0530ac6416a01ac089010e2e2a007c0051945002607c803500aa197405684b5096e128436f800924a643d400782f3007a3c8a004c4b7096a1b7c07c803500aa197405684a1021e440c8a4803d0d021ab4004893f20b221d40628b8f2505043e32e80ad094205fc08790a32002554c18280c5216903e601a80550cba02b4250806308b2093c021802f02661c6c07c81d1021e095caa98d4d2a32403a12bc0890e3609fa087c71b0cba0be4087809a83a304cc01a871b015a322207cc4b5227a00d4099871b00aa197405684a10d021ab449a893d254e224c46280f9096a12848c080c50136412a07cc2e101f104ce25a9253229200d4390845900c6093c021802f00aa197405684a10d021ab449e88c50136416405586c32aa5026e01b84648013168c9fb800880ab0154259921e80ab00d425b80ad0966018c22c871b00aa026c17c82e105ee04cc877901b22ca093c021837b005e1e2c8bc95191946022494a4133896640ec062c25300c6116401f85b48137015401a871b0cb212d405684b30942026c34086ad127a24e4476930d0266094c0e890e1018a3bf486f41d18266094c01a80ad0e361964250809b0d021ab449c930d096a12cc0318459008600bc90980b71dfa4842099c0ad006a1c6c04d865909421a043568935254e224c07c84b322e503e618286cb1eda002c16440c5896612d487084a100c611640998ffb2a5e03e4857851d09ba1bd204dc4b32261015617980350e36196405684b30942096443689370d5a1a048984035815a12d425984b7094211e4062825716960154a1c81d1242a44cc7bd8f7f244a40fc07c871d013600d460690c310e621bc94f88ed11164c3428e834f06a21bc42758a272575015625984b7018a02b425a84a100c6116401f829d005e094c02a825304ed0a76055827700ab4854899922500aa45d213bcb4b02fe463416d81d082ff0bcc0e840c5896a12dc0bf8277018a1b7c0559147230e0c146a6427780c6116413b824f2945031636f8a25018a2d7213fcd09064e2d720bfc45902fe09dc1278043271909de25b910082ff12dc18f9101008601740648edf01b104de25b84b50dbd044693482f920ad03161859250815b12dc3f2817f096612dc250827f015a031409b9225229a0a74088837f06f60dc484d926f240e469c01d8cb0826f12cc0bf84b7015a031413f84b50942487413b82c50596496438e8461117a231c460888f109e4c348f1837f06e2427490491a900760bdc08981370dde1bc420d862f06b90b2e14e9146858b0dec8a7829d23c509de25b84b3096a05fc13f80ad243a03142508277000a0b2c14e913f0e3a118446188c112924c343a382c50e5644a41ba91128597474c9428461118623044a4930d0e8e0b1439591b106ea464213bc37f06f60dc413b871d08c223049868bd9058b0bdc9914277a3f242348d087bd00761cac9cb8748818b03143318661059503162c79224815b05fc259829f015a196432e9134815b12d40bf829f05d609dc15484b7096609fc25082e905960b14227803b08ce22f446388c110864c348a89123228644b41b882f7018a4454a9794d52606405408991110c5618bc89d80ad1d450bae390871b22810ba614f8bd92262452417b87bd17d61bc213bc29f055205fc25a84b3096e12841bd8381000a316c88d906b04ee448c8909285092a2532062c0f903860312163c75f076d09fe16382e904fe41b48a3837f05524472174c2c705d244cc836837f18b50ba614f921c858f0b1c165d137053e489a163c27f22950b168a782a922460dfc837427f853a0a7c13f926b0ade425213fc37f23b505fe14a8b9902fd09ce5d38d41065e36ea0bfc4b70fc902be36e80ae811b199c9ca408195020d1c4ca4005860200140468081011612dc8ed817f03b60a7c152911d05d643220bfc1db094203640bf408d800a0c0425b84a1011a01f404481db01b209ca138cd2519420cdc6e3408d800a0c0413884b70942018c162804326be023414a91db223a197434086ad127a231432e846508c200dc01d827f23bd0b160028301094205fc14a8c6284e7476c86482a5125905c622c849302e209ca13fc5630ad241e481691d7168a476213bc6670cba478a139c59b0a9e19520decfa701a506e60be909f053e432a0bfc92d219105f61528b708223478414f912081f73e9c06b4005860212841638004801f4944162913c800b00143bb9105000a1ddc007810d088a0aa4180865d04e2128484b8379234a0444936867505d6) (ReplayFast.packedGroup 6 0x11e45c98cdd038e33a2018c0050fca01b4111809500c6360c3c98e1103f600143f28223012a018c6c18093008a0104aca847d032a4f049478177037e01b43c986930d3207e42218b6300c6116401882210216140c08b81a7050e07641d0428783e236a499d840f078e330208bc2311c3236a461683c7202500c62cd879304a20814084823b2562045c14e854d0cf200c20fdc6fd050e11f43f28005251e06fc111806301260114020869308862d8c7a282a50b0607ec6ef8e3d1b761a9c19b8bd122010a1e23e87e5000a4a3c0df869308862d8c14386fd054b1f443e5880c853b290c2fd42878fca0014111809500c6360c04980450082160c1a2806d0f2611e40fd8bbb1b72365c0e3c231038d09de118823717850996221823f00f2088409280b318fd088e00287e527824a3c0bb81bf0b3611f4036937703f209442218b6300c61164111823f18c5088e11080b30de60f540cb41fd8e62155a0dfc6950ece53ba0dcd21324aa15bc845417d8d4e12aa090c17d214a06e2002c47d096e04840028c6301ce099418f41718dae1b64406412d82ba0f14a384121800a0316062847c81f319ac14e40c598c6032411e40ad862250149f34005800a318a01cc3a91365002692a908b247e43d45609180800b116403184b504a2540434c92fb00fa022494786d101ce0014a03823b0442042c0658172800b022436880e7096a00145fd82430192042c9dc8b410189001600480890da2039c03e808700c6094425a8459015a001401c873b023e04740df943b00bf539c37e4005815a017c044928f0da201f41288009096a12cc0318459024203e406493b9000a02dc9a193b10de60a1c3d192ef08121f5c2bd400581121b44947805f024203e406493b9015a021c031869925f6094425a8459239213f40df88810ece1644a2b86f30aea0b340028377182e0f347068927235d048637e8008815b017c00480890da24a3c031869925f6540425a84b3015a1bf417f80f901924ee4090812b101a1d9c27e80b70e7d04ae3e5858282431f442c140f98ebe5282056c05f001202245cc928f00fa12d425b8063015a03e43af810f904a1e3207cc063096e12d4004807d01122e6402f80ad0da24a3c34c92fb04a2116406493b901f200bc9f381a91e1903e694786d10d320b3405b80b3287613f40df88810e721e845bd85c0815b4a3c368825108b21e2c06493b9015a220496e812b005e0b34219838c815b4ee434c92fb08b24d8427e943b016e0a1c1c4405f801202245cc86d105fe039c947808700c61a6497d9501096a12cc25b847907724bb461d83a500be009407c93b927ce06a41108223048608ec17584fd015a04b429a8f0d0e7e1e9c20783ff101a0f5c40781210596043c1648276821f043c0fe817103f7499415286eb20c9043e19b88bb116a22dc464885310ba2df4a38810f03f62fa464e89a919210b2e17482cb11922f6c5be810f1a290b2e5fa90cf172509de6df8bc104ba37220b8cbbb021e36da090c5b10be902b601286d1251e0e9407c93b927ce0f5c09081a925da0ee423c94e702860df420487ad0bea02b4165817116c207f419d8b211b9505c619b833f2a7a05c2056c27705d20c041a28d1d015a0652180cbf51726338c5b0936c85d7022402f8009096e0baa17fc6d70dba4ee2175c025251e4b7409483a50da203e49dc93e71e1a1bf2174cbff19d22e74694898f1a2d07f65d58be682e30cdc5a888c880bf022494783a50da201f4031869925f6094425a84b708b200bc07c93b9016e13f4044928f25ba1b4422c806300fa094401783a50d3230ec1dc80e7010e4beca8084b527720afc16681fd048608ec0b882cb00be0cdc19f89f91176208c5c58c6b17da22c49b6819b114e32541fc94570f36327a02fd2dd0a6a12346d4833b103e31c45f38c69170e4db4285819b18e6515c02f8c7685970b246e3833b18f10b2619b833f194105fe86b82f1206505c696e8535091a0ee40bf817084ef313c6208be5080e31520bfc17f10420d145c18c4f188e30fc5f2936d0a16104c6248cc128ae24020bfcbf519d233846678b93103e4db4285819b19c6515c02f8ce682e331445cf8cd9180233ac69284130336216c9bf8d191162515c45393d31a4502b612e8d2a807300bc24e8156801312d425b86df0012342201ac0391d29003ea1f84d70601002601a84b502e22ee459980c5268200d425a817117722ccc062827702fe110c00780e70206002413486991876248c1108125015905c613b817f0886003c1658035096a018c22c82c900fa039c0048699187605c438a943b25624ddc05b802f03521eec943417182fe0b2407380090d32003c13b8c3b00fa0b2c01a84b700c611640b8802f05d2031480c943885d34ee41f381030b190b3e167870f277105c613b817f0592039c00481bf00c61a6497d8443006a04940819286801305fc1658063001250fc18f88030e6e1c3c02e8170859325f413bc00f01120ac40049341006a4a1a0bfc4b7096a1b7c23e808905d5003e164800f01120bfc25b8035001e05fc15e400f859200d425a84b7001e0ba40028276801f12d425b86df0592003a180c6f506350bfe002888682ff12d425b86df0502022c14a82c9006a12dc25984a1000a1c340bf42eb965a2c9a174cfe505464752165c25100560022164c4b70f15)) (q (ReplayFast.packedGroup 6 0x9ec32288bd118e223c43a8671021a0e3c6e787e4818f031c13cc2a1145904363359010818f29d406382a3145a0cfc1928279021a0ea41aa83d087530a8c0638a2d064a09e4086827b08b2117487e90eb0ce2224449b94c922020d5615a8a4084f309ec22c845d04f243f41d490ea84f319ac01e82792021043613d845d21464514335867106aa4042063ca2d14ea0cfc50783910546031c51683bd067e111408682b52295043613d845908ba0f4487e91010812105408c865d175e04321e8ca2d0052192c22e866b05b64044435886d111e24dc1f8925d230e046439783d087e300a4325845908ba5324355923122fa18b408c83d185ae0fa41ae42a384f628b4014844d08ae116422e920f242e438c08c872f05460f441c783912262194c15a8a75243a0b6c19f867f0cbe45cc3558ea312690f4622b82a304f6438c22e921708b2483c516867111224a5c49b88a307060f4489883b7056a487433f865f067e1aaa1dbca4114590a8e22b827b0546438a063ca2d018e0a8619b8a748273199c3958671113225747b740c785421cac1dc835304f61174508878b07120edc1f88667018e428c8a290110ac6530a063ca2d004618f432586450036194c06393890ebe12fc09c82c92942283c5058a01142a1be428586e924a50fc631e84570c8a116422d920f242244c40639389097e0b241f843b787720d4c134839113ea0b0e3af83b085430a8422b845908ba0a54161920f242e487415a913107220ea6249867085870a54150872b04f6199c16185630e8e25544ae888f10ea19c41c8901121460ad488042c3852a09ec22c845d246243f492e803d056a18cc8a2886b0722224c1c142a18e560ee41a9827b08ae116422e838505420a541619231242e510c87e42a186a609ec1dc869b0f160e14207872b08ae116450882a70542438c20484150ca63d9c1c792b285870ee434d878b08d209ec22c82950752158c1618f6721d6257443a8e12875309ec516802908ae438c178903b086a25da161c563299224ec7b3427ba7163d9415b878b04f60ea41db846d0eee11a41c082c309161232236c3b7075209ec9c582ad08ba4984245914a876f0ea413d846d1eca15249c582ad08b2117492e9237228e1a1c24143a984f63d949c582b70f160ea41c0837508d246943bb91a287530ea413d8f6527160adc3c59201240a464c3bb837908d10ea61db827b88da28b49c582b71eca00a422b845908ba1fac8eb91df0ac609ec8c7837906ea307c8d68a9105ea1304885902c84f711b49c582b708ba475c8ef8563055a44747b291db0d02116422b87eb0f16152413d8397092a46b41c083a9183e11a404589c30ee64e9453a4495945a4e2c15b845d23ae04648ef8729055a44747b291db0d0211648e184570fd611b42a482950052113416e915f1d4629d449a833f1dd1124e4489297070512369c582ad076e449a245c46d0cba1a04241c39104f50b0e22e83b723f909ee1248a2d27160a54014864b089a116439786711122225494b8635070609ec161830305aa45f2236ca2d2716115c15b91bd1eca487431e864b24421e2c3bb8469070247a417b86fb243d11a61bb8c1f159d0fae08c83eb06ba21fc99a44558946137c04d92f91de9114e0d28404886b115c22d921108b2483c044810524261c7c2538b0887f31284011801b08b2024421483f9238640b425193048853115c22c8cd7020a109a1fcc01b0942008c04983f90121109e5df84a3095248da20ad0eb094a4402204c45d21fa15942b1810c87ff2a9c138815687f30214250863d0c8a0f8c35f43f3902a07da1f8ca0109be484a1f7c63d0c963ea494343cf87ca4ee21e6ca0508f628021dbc44514e90ea622b845d070215fc1bb8a90874b0d1419b8a3c87431c1c382839994960b2454f43958e9a1d3c7fb8aa68727115c22d845d2422158c92143838d0e26c21bbc45708ba0dc68409221212e1594930436194ca3a1c570435b88b2116c291871e83d3051c0f443598a4a1c7a183c2eb060e27b21abc5df06010d460978c1e869f1bec1f3434d94be3a1c56b433b9d0e2972197ca2d06822aca196c81b0c210c361868aef103e2bd2186c81910362bb2174c45708ba0ba2183c30715e10c2e4ec8e8713c90c1e2e58ae8860b18f432586fa8603116c22e8f6285d70bac2e885d715c50bae4f485c913cd0ba60a9858084cb178413242c98e2a0b22165c47b0fce4f5a164c45908b603cc280429d88ae117413b42878eba3fda13bd25b2436158c933427188b211740b6859884cb069c2de4223959a28cc19f8a7a83f703cc3f141f986be133a0ecc79526ce20443a189071065071e1ee93b2832b351c1c641778472516a08bc415147d00c69e0943f2a7d00160028031029a1a34a77847d23ea50fc9aa80f326ee1c5462f81170c720b5c1eb8b00822f2d8c22c80152b2a05dc6364031800a11f408b8031216105de0bb826525b9045e5b1806308b2010c636809301ce125c0b6817d022e01b20bed43f1f2a0c7a08bd3770e2a4a3c13281bf0b3500c63f2822303f600c408b800516c611f4221806d251e06fc7a2809500c6360c3c98093008a1a4c23c8679138e2034407827104ee4a1c67c8d2b02fa140c9778f0d2875045e002806d012a018c6c18116806300143f28223012a018c6c1803100da045e3c983450676) (ReplayFast.packedGroup 6 0x2ae45518aa710221d0c30181a085d3021435f4203840a187c0c1c11900b6060c3c8819f04ba016c5578ab9154608ac51f41198232117494880290036035c10181190f420c04114c3e90046006c22e8a2d04f60fbc20b94771701080e08c845d252227820cfc41314e9046621c825d05d22aac300879b04520d3c1d2839d033e1e6c300843904ba016c22c845d154626742e7822702322acc19d88d3040625d40ac8599154d0e96281802d004600a400d845908ba149c5598a8d10320e8419d86a11206238c2568aa71d0e09c452e868b0ea24fbc457439d85d24edc4f0434f84520ba41a78a9f059249fa1a7c525153d08a655582e9104e4f1c114862114ea09041a741cd903a07321a7c25d103a016c01680230052006c55189e10d16173c20981cd87960732114cab305d24f1c4f0822914e90cee40c845908ba0e8449983398e9e1d4419d8aa6845308a41a4899c84531714174825d048608a405d932b24f908a62098229005a008c014801b1e4a1e7c1a288b313fe1df404283cb0d150c362e38aa2860b14dc4a942e9861a10e412e805b08b211741748aa3155e2acc1d08aab133a30e42ff85c70f364c9c1828aa6862f1d4452e42e987d20ba454f8605061a10e412e805b08b211745518aaf15660e845558c390b8e142c3cd8aa7174a0c16743891b2aae2972174c63d0052192c22c845b05921c7c16c8a2d04f604141a742a187ca0fb212ec64f0c7a192c3228af514ea0cfc518418388b611742e18f090b7504e622c845b08ba421c84484df210503761f2823c80b72ad40c1813904e2016c0438a2d1342022c19c8a0480b7016c174813904e2060c12e80dd15260a8418289a100b60e74569881b13ca06742e583a4860b060c09c8271010a281453a833714690a862888ade8273116422e81391d0e097406e845b05423e84182865706160f4422b8459177e26eca3f8a58860b0a84011801b145a09ec04783051ff90a8622c845d02723a1c12e80dd005a008c014845700363fdc2cc8803042e0a842608503105e1a2a150c4ff056a022418f927e8273060c55340dd8306016c22c845d02722b5c743827114be27241e280dd061a2bb417489e90542215c4b4877f0d421a8c54b808914150a8613889c9044a116422e8e872802297a06ec2711392116422e8e8714be0f140ae839d15c6269411680dd10a2062206ec9a501ba1804150889b10720c5c7d6819f06a60f6c53643d187f20f4454d43f98a0a2a7a1bbc82712fd060e1bb818287db116422d82a28307060c05243a5945a0fb460f425d874a016a0c1c05b073a09740af83a503062b8a1d2c45708ba17a42bd431793d20a844d2819d01ba20e212ec05b07d629d40af874f0c061ebc2ad844d086e2074117818920820974966885110a6196c33f88fb291a14e459f895512ae2524449893707f20e9425086a7094a0c5c4c48634862f008c22b801b08b61e6449886cd0e1246e418b8093056244ba1d2c3a51dd10fe619f8a2c830708c422b845d183e15ec09785c503064e7c309439d8bc60c02174c5ef05d10d8607380a2869b0c9419f8a5480b70ddc02d42eb859227c202dc2eb00b62aba09cc45908ba1d3c3a8834c80b704e402d43518c061804569430b8046006c04741398bd60ba206ec0df01ba04e202dca2d04f618f4014864b00361be402d42eb814a0d441758a75080e0f2c55a42eb85d60d844d542eb85d627ac0a9846885d708c41a888150c1e17fc22b845908b611741ce885110a623ec48f8b132722140c2e2858102a60c2c175853d0b7a16ec2ed89db041e1fec4f194b50b3e138ca5289e4873b116422e839d1d0e0fac1b089e502be51c21cec12d14b90d860a98c1e86a3273c57c839d06a208c440d85c52722247c429818308b211740af815d06c10c2e22c845d0e9e1d4418543f18e16399a1f5c3cb14e90f4622c845b0a06142c38f8a8e818f115c22c80c68753208c40b8af087331cbc1f54377829e307a1aac20f032d0a8e0748500854310dc53a424d847e4caa09ccabf0592294208cc0df01ba0e62063c4c1011613fa052c02d004600a400d868a80b7035c943405585b60bc480f4011802209ec516845708ba15ec151805506ee0a749ab837d05de115c22e91fd0aba47a202aca2d159e0f8453a833714050046126827b0052113422b864508b2116c22e82a3014a004487190f121fa43ac88281190cce04e42b18747071e25546e790a30d0e24a475186d52169004651682f108ba0294151824d0052192c22684570c8a116422d80550022483c908921724420464334874712aa223c338835d071e0fa46e782d7226245cc3438f5c80230a8c22c845d0cd600f4008829505764044150886d2462504c92e4055805a115c00d845d0ab60ddc0c9815703c6015481d401188ba0294151824d0052192c22684570c8a116422d805b241e484490b922102321d1c4aa895d111e19c41ae838f07d2373c16b9131002245ca02dc45d014a031c1fc8467117a231c447805a814b1cbc395926080b70a8c12680290c961134322845908b61174985924724c248e408c867106ba0e3c1f48dcf05ae452c8c5801180b6029400842a3818e09ec22b845d219246f48eb91df0cd600f439785630e8e4c2c4ad895d118a21d49ce810d052a0fe2150c02908ae006c22c82a108ce10a40698cd68543)))) (q (q (q (ReplayFast.packedGroup 6 0xa0408b80b1075202f428080c7023102f600181f9041e0d7c014864b0179046655d8abf03ee278a058c00307720d7c16182811322000c1dc835f05860a0408c8a4d0162046622c845b06b1045e06883b900061d7c0bd8a75078e016c070834b00060d7c161828108ba116c29e8117149e0ccc573411780061d7c1d183a906be0b0c140826903f2083c0ac845d08b614f422c8e8706a208bc21b83e9022e2b5c528898715e21c2c3ca80c713d20c1c0ce84211072218c43281a1064a25c448488850ea61d5496f830f0b5d031e014864b018d045e001875f07460ea40fc8159086e07dc001835f05860a040fc820f0052192c16a84050856275c19289d481c3000c1dc835f058607e40ac875f0746117421b845b0a7a28244c58a15102e038450581f713a610ac9c5838481c3000c00d8bfb2ac50346001817b077203dc068835f05860a049ad40d194ea0cc419e8a18818f10ac16a840480b729d41de805b14c60cfc50d405b94ea0ef41e3805b0772000c1af82c3050227fa05ec7fd279502c61998ac480b7016c1dc8003005226440588a5503f20d7c070820f05862b141f687fd0d3e1032058c3331495016e522833314c5000e12e80bd07d6031c4f0805b154602c400183db06a602f4068825d022e02c400187a31106297208bc23110361d440ae8184816302c453540c7816229ac016805b017a05ec00d81b502ae0344063845b08ba14f455185f315b103460638aae817b045c25080c7000602c412e805b005a008c014844d08ae006c22d845d14d62a8c4c28aaf04461a2c29e830d04e22a9c0cf874f0262267411a8613123e23fc47c81390b1627842f980d102c2058c90c9055006e02fc05e88311056046441f88bd23fe119426286670ae104e60588a6b034a000c12e874f00b6088c55188ff060a3c3452e4131822e008c00d802d0052021c3454117818e02c402d802d004618f4014864b0036116422d845d026229ac55782230d1614f418685f3022e05b42cf87f30df6000c3d1842d0fbd04c6098823b018e000c058825d00b600b401180290c96006c5358aaf04461a2c546843f268a0694150830d153e1a74196891f11fe0b5407388a5154e067c1ca847b0b0d04c6098830b0472000c0588029003629ac069842f034a07a2098c9e1018e02c412e805b0052115c00d845b08ba29ac5518aaf04462a344ce80d10a7a173c40d819d0a2617cc51680bf207a15ac0e5411788ba067c92d40c7805a008c014801b018e09c4345845908ba031c74380030162097402d8a6b1546088c52e8117078a278453a881d061228b208bc7a3104e10bc2f687dc818f000c31e84570c8a116422e8117278e2a9c0cf81af153e04c40638a8d08f6483491485090952267417492328263278402d8aa3005a008c014801b0d16055c0988138835f000c08b8223278e27840ce819f154e0d5c1a8825d005a008c014801b08b2116c164871f09f6292c559899d01b610f411381af151a031c345815f2a7506be12e845d09421a8428a8fa12495045e12e845d022e067c54f852115663e8454686a124b9045e08b819f80b606bc5514117800602c4014801b022e29ac5468527033e278406986c0833f149c4ce8029003611740da80d1145a02fc8294117822e11ec553411788b2117491840039572088c0ec811704ba1d0c40880030c0a116422e87950f86067c1018fd512e2139410941d983b2045c2e6822283b307cc0ec811704ba1d0c7ea819f0006080c27288110c0a116422e87c712e2084e19c892e8407115c22c845d07ed07ce08b825d0e86080a0ecc7950445000e08b825d03b207cc55781170006097440d8ab90ba6084c196891d12b21f0c11142138426088e058845b08ba29ac29e8aaa8427097400181170ba60cb448e895910361e543e38203945a09ec17e910483e707cc250811704ba2ae43a18ab31f42253a0f9c1f3153e148454641f388b2116c22e81f30cae2a7a0f9c11704ba076408b800308ba49340d7c1af2501000e02d80031545068621e83f0800706bc0d080030a06097422c845b08ba2ae455588110e861e540f98537154e3a1c32b827114ba2a7c052843b0ea20f1427094be83e7117493041d98e862ae20d7c0b108b6117429e8a6a83430e4c0cfc45b248d0466058811883071fec3ee4119885a287208bc05b044502c612e811900b6116422e8117016209945518aab0e86060c7438fdf154d060e02d8aa30232045c058825d04ca2aac52e875103062a9c138860110221e5c21c80a5078a15144b0892f07422aca058c0b113c1045e02d825d02322a8c5578a750f2e08dc08b4183860a06bc0f9411982322ae2058c1b500b6046412e802d08ae006c22e8183016217e40cf841b15562a8c63781d907fd067e08c81b500b602c42fc818300b60a7456840b1823202c43cb8ab883072ae42ec8aa28163060c22d845d0342067c3fd85bb0162116c22e85c3040a16ec0d08623020a08a20d0c1b50052006c22d845d0fe216ec06b8228833f046421c825d00b6116422d845d040616f42e185c50ffa02c41f6819f15722a8c54f88110e86181466287c7057e25649dc8a4b0e1606844bc8e87062d02c62e2819b00b6046412e8ab915462674408841b0e86089c05880bf1459080e22c845d041e167c1098609040617142db880d0e06068608c825d00b6) (ReplayFast.packedGroup 6 0x9e6324863b0df509c625d852884cf19cc37d42658c0e30ac303884b1bf106660ae8080822f3fe4140819904c2098c08b81af000508ce1198094848f04542b2853e8043003c0108335048d006612a82510031097e11c93bd02920d5209ac5d1026909762a18598848f0c9c51d406780d6019a121c0b70dca0b52078c0f1005d06761ea93b2826b0674994911725750006000800d026908de3338e650e8d08d63488c848007000ca20415580060552118c003084908ae0018c7e8453000ca0442278006501a111c0030eb1084e0018b248407000c3e241f9800650320fbc0030f0107d600185aa83e7000c79e41e98006525a0ecc0032931072e001949c828b000c0a2413f800604fa0d8c003106d06be001933c834b000ca1041a180064b6a0cfc0032121066e001826682e7000c0b94169800605a20c3c003251500be001802e830b000c32a416f82de0b6c80e416fa1660b7c7ff407d800601f4172810a82cb1cd42d9855882c72524969933082c3093c12887e48137113c04d8037275904e612a8251058d036e11580da818f18ec06341318cc6115208cc8230c2d045e0b784cc81d34b3c007405180a211d2070c0030606003c9c640df8c0222aa06dc8150f91031e3218314816315d459e408187964b42015c3bd2965009e04080b1004e00ac00783331441009e013802b84aa094c06393750055034607492b0818f003c04080c70582034412984f901b645b2063c0c70102003c1928a6681b7094c127808101a2003c16082f32159031e063825504a610140d28b0c818f0344063808081a30344040825504a6107c21180db08a62772068c081001e0c9454440819442003c1998a3a804f0ca40074019935a4dcc4f9400f81a2003c00c8c4d01c2045c28689a68033034400c8c4d0043269c4ca833f1319006606f808113ee034406f94ad10061dec52b80d1001e037c08c813104a6094418c8217295a1ff440487f501ee009c221863f29ea47d400c808b14e6320c1658c8714f9006601080191372023ca3f86b7150904c61ef83e1137251fc5424119804e29da06fc00f0102034408c834907d2045c506802b01be08d4013825104a652b418c88030e061ff410882170ef6298409883b9077a0efca7a89cb15e6022c8fa8c8715320b2c56d4131904610dc45d8cc1116e171447184e909ce11e4261859d0b822b6c572875702ca169a08cc0d1069209541288253295a0c643fe824714dd045e0138ac2801f003c0688aeb189a268c1a48a7e810303446268081134e0d0c540408181a231341a2808081c3003c0688027022e03844d14117801e034401385170a1e2af2070c50b133d036e5108a890832299a015ca3b15021044537402781e61c5427b400f81a23134a5687f5001e4e6412785ed09f2336c2cb400f81a20944013800f01a252b41288253063208243fa861f01a23134a568251287e094c18c80db0412200c3bd80e104221ff410b87f50b8a0954129840d0c462a744ef8a691336296c29686050336089c0158aa5096a1672015c25504a61034534843915421944015858502ca4d3443085c3121e25d455440e18fea187c422824f0bd213e42cb40d1948e285c19f8a528163094c05880d105b6061a068c24f04a61c8c86c40c7849e094c5c040b18c7e193437d40a58f421f72049c4f907cd00460d8801080b702a4085402d8d1e0ad49a940298076199c1e040238d02197c14d86ae8037145c58e401184aa094c3d6840c800728b4001833f14e9000e1db82950046006c001876b0c9e00b422b845b08ba09ec143801106da14f41f091d7219246f4335803d0c662b7c5ef8ae710e2156c29c89490e8e477a008c0030ed6004401483b70036115c22c918f2332466c15d91a3094a2a6a014c3b700061adc13d82950036000c3b5845708b20f8486491bd2386510c8ed402380060f5c53a8023139a116422e8e8715be057c00d8003145a1d7c117818910a600a445a8a71082252844b78af68053006c001876b00220d7c8c7402380462a6c04583b68047000c03a83dd08b2006c31e84570c8a12843f582b50d79006e53a801b145a0cf44ce401b812627c404982eb00461284001863d0c8a006c14382430d7a00a200dc09305d6112422380230036193c31e864b0c8a116422e80a5135e27044e482a90776141425589b708f6016a052c093014a0bac001845d122a08fc014c0e70886008c1dc80030ed600a4325845904f6004412f9597079a4ee418f82d71f1e466c01c8652814b000c22e891501260bac224844700461a6c51683371402282c1e685050955024e042801b136a0cfc4e6405b9d0e2712011c05b0126022401140938046016c00d80851375016e011805b065e266202dc08b00360292011c023145a09e451c402394ea008c4fe83451535008e043801b135e0d144e6401b816205ec1dc800314ea0f1c00d8bfb06b6022453c8a0b141e1c1428580230d3612fc0fa8a2d04f62ef2011c78b0005006e0bd801b0046024c05883b914ea016c014864b05ae031c15a8b8d24ed031e014864b05ae000c53a8a2d2b2e4ee41a640b180b605ec1dc80290c960b5c9ad927f14ea50b41de80b0817b0e0c6ae810c8163298c1a4899280b729d41de8a5d01a2000c3af805b14ea0f1c21b845d08b614f40bd83b908b207e41af83a302b2083c10b82c301c2)) (q (ReplayFast.packedGroup 6 0xbf417281b503ce39841634057806a199c086803b0ade119c4618949118e213c45e88ef00021a6c03181150e524b8459f8b7302c6091c4a682250f6e4b32006c0350cce043401d856f08ce231c43a8001275e003402b809b01861edc02c809e818700d4333810d007615bc23388c3129200043a48f65057d027e30691f5008a00d43de82fd013e136c1618131017b3d9475c409f9d560dd4778409b849200d4333810d007615bc23388c31292231c42788bd111e018c2fe872b011a044c77b882d072e0d743a48225087609b40db93ed01363c7c4544059806a199c086803b0ade119c463884f117a23bc46180010d36018c08a872925c22dcc123894d02c606ec9664057801a00d4333810d007615bc23388c31292231c42788bd111e183400091f5008a0c247c78131041a00b41c794eb0586136c011c2e91dfd003601a8667021a00ec2b7846711824c34463884300c6027c99282ed068e030a000c063006a00ec02285031f9a1974ab488c7118623044278949261a000426184db2a86540c011856f06120032011c0350cba01147f38e7b1df61c64992400d801a1a8c7e98f03264a39c2006c0012a860114281803500763f34ab488bf126e197446d810d0d5208dc38c872b058100067ce8fcd00c6000414f9566800300340008023008a18347874023808a140c01a803b1f9a55a445f8937117a4aac46d8063021a1c643518ed50046559c43384df1fce122411b800b0c5e1212000c0450a0600d401d8fcd2ad222fc47388c7109e22f495588db00c60434390829f2ace3bac43384df0912147400080f702f64d7a006c063052a08545cc80bd1f9a018c14f8e51008a140c01a803b1f9a55a445f88e71186252445e92ad2556197446d8063021a559c43384df1db2122415f800b001a016402b894d0e92131c16386a307e6146210ac063052a2e6475e80bd9f9a01142818035007655a445f893711b604342d1406380c600d49718fda80c73f6c0318f650179083677184db1db502f605e8ec880c7043445f893700c63e3c01a8667008a54e47e64063806a199c022955f00c60b5433d95371f99043601a80450c16183408640bd808a00d4305860d017a043625084a32a7e3e3a05ec92d00690116306860b05361284a9f803508be07147e28fab1f1e123c4348fcd1fb60284182804481433d9413d4045853600d422f860d0c161284a9f8f8f10d23f3410a821f0436083405e875b05763f6c3338fab091e39c401b810d05323e74050939d118e210c061804501ee025214cc29b006a117c306860b094254fc7c788691f9a085410f821b041a02f43ad82bb0c1213541f19594821b0a6c01a845f0c1a182c250953f1f1e21a47e68215043e086c10680bd0eb60aeca318faa817b3f6c01a829b09423eac247845f0c1a182ca9f8f8f10d23f343fb880507721e24a3180351ce2182c304829505720ad47648eeb021a02f44398391118a3c6caa38fb70ac61bda05ec035053202f214dc29b1f5612d425f8f8f1f9a0c1c7db830f061a3f6a187c1c51f8a3a6c0038e71020a078c06a430d806a158c32e8ed10617231c461884f12920c22183c29b1f5612fc7e684b51f1e394c01a81c51f8a181c30586090a6a3da49c98fdb1d363c6c01d856f1da20c1c39588bd118e230c4a6888f109e25243bb80df29d620b4a3f815d044a357c71f4309806a15bc01d812f08be07147e286070c1214d49708b3f0afe55ba183c03527263f6c0468f1a8537181c3068ebe84e300d414d82e28387018415a93c8808b07147e2821b0c0e08344028609297a15cc2f840359ef2070c7d587f7100a3de41388fb10f0a3f3430686092a8255747c78f9d09be0c1c01a8ec925b20adc390853b1c5d00d60e28fc51ef201141388fb11f9a236c33984730942556c01a8e9a860f3de4138955d1f1e183430495411f3a137c7bc86070c1a37b40e1821f041a042c94e8dee84e33de47d88fcd11b6070caae81c50c1218342a98fdb1f1e3edc7e98fab08a21ca438c8f0f1f3a136ca8184d31e0639c436282ed060d070e303860d04e103060e182fb01810c1e23589411df10c162b1856f1f6e3da474d4301838a3f147608f691cfd0bf67a793931e210bae395839129d64ae47b342e9a7263bc2172c1c52aa23f12154d2e3117a223c089872b29d6199c97182a911860f14a9042d58c161834346849e8597551c7c442c99f4e00ba163c03b08c50afe394872b057e3b02161c60b0c123c54aa38f968583182c3048f1d2a8e3ef215fd3931d590aa6971803b1d150a86086866b27ba235214ec3c91af90a1e78a8f1709be3c4a13dce7105e23b22132c01d0121071630381c51a0e0a1c70841c5838a18242e5829c838b071413d82a102a6181c30482651c1238542e68df8854309ec0e285c50ffe1fdc304860d0862054c3ef954b2a8255847bc8fb7156e3e72132c2650ba6171c70742659bfa17246fb41c58b8a083410a826503d6071413dcbf9185a0cfc60c41c584ca3a6c0e28e7084cb099430485c50c0e0a8499d827b1a0e0a1e19f8da684f7181c30485c504ca0a8499d860904f6182415485c9050d0aa619f8dac85431ffc3fb87d8853b382c6828287867e369213dcd050b923432132c5c50ffe1fdc37e87dd086209e42e2860b0c122d042ac857d0c12099413d85d5165509ee61485c71849) (ReplayFast.packedGroup 6 0x9c61568038831709c419f818a84e32bfc1a08bc284db073c1a088d084cf45a416f903282ff073c19f82668093012401c80891b6218dc9e6404982fe00e4024826d049340cc17c92028093022402480e704d23aa4013824882ff05fc10d424b84960ca4138424b84963072138cd39082e3012133c20d0652099a0bfc17f05ea0bdc01c826d121509be41287da84db19d4069417f82fe086a133c3c51a61092e21184171b9a4d1c6c5417f82fe0bd417b803901ce092c8278137055a0014a1e86b08497039c1348ea90072009c02482ad04934e0c0818db10c7201747d3822b277205cc7a382478352003211cc3b5019105fe01c8675011236c2056c291044e05cc0064039807205fc11a80ad008e2542056c17f046a16947d38f5b1f4e00fc115844302064ee410c80ad0352048c9a786fc808f039c17f804683fb0bfc1334039807207f486b422186e22c6a10fc47f16b9041e40187f50f0e032203ecfa71eb5015e6ec833f1b2500e617982ef0072480a015c02b167100e611086dd046a087c0738047007205fc1108235043e015c37e80ab0432110c01381030406061c0568123269d015e18980ab0886009c01f810300c2360c1158169015900e611a821f01ce088436e8039008f301c18f4039843e0224110817f043208d410f80e70dba110c03e86fd020e1bec31b8047041e41a401c934e808f02ac11a844300ae003406b8401008e0e2a03ec0ab04320c4c0738443004e00fc081807d035202b40b9812320d24d3ca9942378a0214ba10fc17f043e0882069c2ff0df5012e02587171f4d012e02580d2846b34fc8ca422185b60bbc8b4421f807e449210dcb2d0112315a10ad52b0d7108366a483291b9507f617b910282ff252c0bf41f782d24c820f1c0b303ed073e37087010e190716091800c82eb1d740ba41c187ca10ca0ddd249233e46048fb8399247d06de0d681a9005d06d62ca93fa83630ef41e58d78834b098c37f41a3847201bc0ec800d01c603fc0a281ea8233144408c4177888205ac006414baa161ce209ec13d029603820b8c23f01ce00320b1c14f071a3d943c54131859a06b49f892b4825b209c9ed4125848204560b6819680d301a4032800c8227206c45792c90259019e401869501a2126a000c00100cd04360008234815b000405640df800205c206dc00103f9030e0008176817b00041524039800200e2050c0010e65027e00086ba8137000448640978002320a046c0010345018e0008cee80b3000497240578002516a026c001036101160008124807b00040d2403b80024c5201bc0010d2d00d600090208053000495f402380022032006c0010441002e00080670935001e1fd835f1d0900060068ec90002002c7b28006801b1834000800b000e47d401a8045006e19ac0068e8d09461194463887505e239a2006c035001a39d4000800b000e02ec050400d806a19ac0058037021a119446388751cd24bd417d855b038a3f147b480351676260c7aa400b801639c42ad8001038a3f1430386091c763a6a005c0450a0600d40e28fc51ce2002c335803d001a3da40118fcd262e0b8ca4482a71186252401481931e5a3d0429d81c08053008c7e6800b006a0114281931704e2559c23c82e3052a3bac01f845f0982558a011c045006a18348fa802309463e3a011c60d23ea07147e2800b001a3da401a803d007e20241719489117a223c0118f89052e3b841288061005a070c1c7867100523c4a011d50300463e72014c11f0591008e0058035007a522445e92ad255607147e2800d03c600fc02284df26de2e5401194811db5008e0228035001600f4a4484df117e239c0068809043e070c95a81c51f8a078c01f8045006a025c07b82e70a3900360008e9a801700d4005865d0cc6199c7e68ed905724b647f3400b801600040268ec88017011401a860d23ea002c25180bc801718348fa9503007e000402280351012002c01681c3071e003475c8ebd1cfe0c0423084df117a223c9568671172a3ab4755811f015608aa006c2b525d1002e30691f5001a002c05e400d9eca3a9a005d5031eca011401a8ebd08c24a649b740019fb6000401a8667021a00ec2b7830b08cd000600580350cce043401d856f08ce22f495692ab0c1a00048fa8063052a0114304800d00520b0478995410cda0b0c04d936f00463b7412986dd0d1e0614392894d0ed64da2014c0350cce043401d856f08ce230c4a488c7109e22f444780010d36018c303860b0c121cac046811300523bdc416835d129a1d2421d8b35044a204406f92cd01b638fa006d2ad2556183400091f5021a0114305860904aa0d4caa382c11f12550433682c301364dbc0118ee70dba00b434783630309002e01a8667021a00ec2b78467117a4ab4306800123ea182c304800d00ae002c12586cb00b2026ca81954881370114281860b0c120b0c5ca828709be0b2a02cc0350cce043401d856f08ce230c4a488bd111e000434d8063089e1cac04681131dee25343a48929102209bc4c0400b801a00d4333810d007615bc23388c31292231c42788bd111e0714005872b011a044c416835d0e9208940e7400b80ae00d4333810d007615bc23388c3129222f495692ab0c1a00048fa80450046136c16186c900b21d243168f8f09be1324005848880b3015c0068035021a15bc0e28fc50f7a))) (q (q (ReplayFast.packedGroup 6 0xde0b48246805703fc081803f03b2032c0154007806e001c62b404b801e0ca4025403780ae1e2c01b40678a0a2b741928d4e80af0f8401b4053ab320cfc1948d44806f019c0038053006e015c895810704fe0be409b405782de001c85b80570221019e02980370279015e19f86a10419014e01b8057020a1b7c0294057800e1202029c0072329012e0078325150100de003848102de2ecc0b7800700a600e437e87d3216e1f343eb804b010a00dc156838106ea10b49f580a902de001c85b80fd00ae019c0bf807d037e01fa054c0c900460ec40bf8e6305be3bca01bc071057a09a475480c9004605bc00382bd006e0a4c0df818880ff01fc054810d05be45d4154915680ff060403f818505be454c175910c830b408c175900a830312940c082a922aa0b7c8124181a0e60b7c7f5405382de001c01c86fd00e2021412d804b085a4fac02a404b8072001c0c086fd0fae04143e987cd02de42dc3a5807b00e202140648431276203440c2817f0882012c0294185961e012c7948f3709523dd20c0c0390dfa1f5c08287d317c61f34038816f010a096c00390b711be1d2c05d807b0192103c21883d306fa4ec413580d100962efc5858ddb064a0cfc0cc8d3482df001c10d413d873600e206bc08d01ad04de82b877720b504be11d81ea8003000424c4007800e42ea092c7410eca0612086d03f0552409a083d02d05f24772070c1b1078a3592003c039000e0dec181800f047209841c08297055a000c18f823d003e082410b8197046502a683b82df1fdd01fe7f482df20e101f62b7856d2435019e83a82df1fd9015e8af82df2059012e086849a808f0c0c0078443059a0ff4015c1690019001e025802b000e011c01f95970379011e015803f05625692003c007250e032403e802b809600ac023878b01120ac411e805d29bd011e081807101ce0c0c0078443019208f49dc8fa7050a0a046e7804d030e011c1c4404b800e4a1a015c00700564a1a023c1e3038900ae02580710112039c181800f088600e40828103015600ac02381e7045200c4a1e805380a62f1a025c2392771011e0448056805702ac03d80d6800f019c015812f057a0a0c1408285020e011c2508039000e4ad41048217009604f40cb404b820e4ad410484a1007224840b788290095001e03f80a9000d01fe495808f27ce01046a3402b825e0af4140828504d2011c033802b00fe09a4015810709421bf401c87d308861f34011843104b202a495a816f01c204f409283690ed102a621687d3088602a418893e700b200940508388800f110c05483112952016431d8389000e0db401293e6805707440c5826d0055019e0fe812f057a0a14042807b05060a0402386fd020e00e43e984430f9a008c3eb93b90152039c109842d08624f9c9a1802501420e240ab8067021200340c085930af5019e07384a1287604dc03383d9128e0bc48219039094a41320c4ccd705e2440487184a521d504be1f0822a80974b9c30f402b8056092c3c7947d02ba32d45a44047808e19cc02594de815f02bc18d404b807208e40c4878b0072011c339812f009608e40c48ff9011609b47a683f483130ac41b786fd16220c6ca7380ae825f07f4023c12f09e606243c582b1008d0626097818909e505be9bb92790a6205ba0c4c12f0192062415e8283050a3fe4221803901ce4ee404281cf04264324178902c8427040c10c804d000e0e220c4c2b1047a13ca097c12f07c21e2a0c0c443062202a49f3800d004a05e2097c22b011201dc0458213057a0a14140812e80ab015480082df216904be0c5826d07ea0c4413481d10056092ca3e889b12c2227c42b875102ba032401c8189163604bc1c4800729c215fa097c12f02a625cc0c041898a8a06244b9822d08622d32125cb37068235b2115c0c905620c6c057803907f60ac4588805e84270224041821307c2041c0de42138106022406481bc805700e4207833d067e00aa054c3fd01664f9a024c83d1141010e3e687d3004500e61098027007201240548249007202a40248443008633cc9c1956301b2039c144809d02e218e402e92b501660b5c0d4822a8493010c06c805d00060c7c00f9358842702a462b41b58e2e0c7a0d7c70f035e0d9c16b410f9ada0ca4698406b80d606d2054c0391eca043c0548249021e0bdc054827a821f02a4152826701520b741528286815302a41388b2c8153043c0548271009200e40828213216e459c14d84a909220a62087c271165a041405480490e960a9c125807100720adc1318275021e0324024874b04960344a959554849718c45e291f9094a47ba0bfc17f11bd02a61388b2d020a02a415382f705ba09c40248039042646348b384a9092245da109c071004e02ac5c282d10dc6080c10940a9820a09c49ff80490e960a9c16e803904c2098c15b82b9088a1c5c58386fd0c821b6c36c80d10fde555405493c707b20afa054c0d70152092a15fc9672305043e033810f2a66237406895548573456c8b084a922b90a9e1388049216d09c61388239047a087a0e7c1cf067e54445da42a58072098c7a64049843600e4024829712fa039c18f805d1b610a7e56591ac8427084ca4182d0853745ac17092068533459417091ec852f022410fc21f067a0d046d4428785ea407a0d2d3750f560692024c271009225f213dc2f520b1) (ReplayFast.packedGroup 6 0x9e437e80210052209c0528521030a015c33a8379160e09841bf8f4d033608a43d587dd26ba17b430c801304fa055c01f811d023632e40268441036a03d202bc6fd00520084a968009104e061413c8057008212d403b8b6b15f6055c158811d269e027e07780af090101de0528827132e17a499b81430ff615ec103859d0ab1015e37e93b7005314bc01486751e9a08c2014c52f001254b437e8279013e091402b807703a2010413482b105263aa41c280f300521e740d0409f8a5e0024a9682790282015c03b809f03a20ac4075838480af008408b848080130024631404ba6ee0c8a004c0c9001219d415587171e9a012a004c6fd0012209c06483d32a5a09e4010838b00ae19cc37d8f4d0452052c23b822b087e2c7c06f8205041e1da410e862280af0e2c37e8009014a0dac05f4009819209e409586731e9a00241558130801304ac33986fb0db63d3406483d30716015c003801b0012120202bc6730df61b6c7a687172a5a09e437e822700ae08443e88b1f027904ae0648279025619d41558f4d026104ae06483d304f21bf41c58221056201dc0418481287e062c09581b9163504ae09581c503410886064852f05620746a1f848081930e345cc952d00421bf41c6867503360e1c13081d1104e265c0528477017f1ce4110403f81aa08b414f8b89007e02fc064902c845b36f471e834916cd07461c686751e9a09e4116838d0cea3d34118852f031625ac0e84231a6ee1202116c2af026304c424041858ce64e8c0c241b585020ebc10b81b4814b209c2ef80a4826704cc12140eb86da03ac149422b802e013c543421d895e166209ec36d29c2005c09e40578db212bc1138211042e087420580df29c2015a113c2270a65019694781fb00c907d607681f5256108a6413819b132d00261818008844f12bc11b41c98392541a111c3e12179058e0b190f481f303e487a421f896a14ca10dc089217900067b08000824715ec2ac88550b050126134804881e34ddc66a81fa80cb1b44145828d00ca1402076c0ed01e103e607c9212818f0dcc06340a1824602820c1c7f303050776359852c812f15449a680971a2107560ee81d50019086692792550ad2484a0c2c19b0fb9059613b81850ad205920c2c185244102760b6859b0fe60272009c01311d102763fd8803013907c6a1e928f03e105962af92168297052ca7040a98db613bc054413782ca04da05ac0b5162a306210acb75077a2fc205cc2170171043e087838c84270e14a93838c81c30384423420d8d4a34aa05fcc25017e2d520fec61f104e1bf20f8c71501e60c820d9c401036507ae9a191c883cf048c0d041e381020caa016c02d03bf11f40ebc0ef0479069e0ef81d70019049e220944d0247048c093412f834e179409741e1988633ec3518cf8839f05fc5c6418b839e062a0dec0ef0379073e94e8b5d0a1a37ba0c4c3d90311071608f8ac8837b4ee423e41b781de4ee205ec3e5017906c69bb934303f506be32086390d7906a61398b7e833f092423e41999bbe32041a28d9683172d6c6f6850f1c21006e684801b1a0d06265818dd6830b15749304181a4262db487a407f9b4637ec5e5807f1be905fea5c8061296e039c18e417987ca010a056c55b0159045e1e98116814f0784a8a401d814e00720b9c0270461000ea568002818f1924063413182de067a075c0eb026105c6221817082df3134010409f810601dc0448021005d026e221809e803b007404d40ef800e03ba07ac0f50019059614e8d69078636f20b1c2a12425055600a8264827b15f423b4137992e2e8463940a981520032093c1270019049601381ca8227080c05982d880bb01742c140db810227ea022c04501b50446084810100190276092802280d3027411f806902e20a3a087c389085a0db2086cd0b19be2fe458c829e820f3434210931282070f8c0b140fd808a155a07dc1a903d103865bb8ced0776332a039c22700e500fe6c48417183500de01f8d83006e00ba069c02703de07c402082268173083c05c81728193104420e83cb16f102d6208841d182502b62aa83708153055405a4097804a3cfa040cbbf084e483c253921c80ff057c040407d805201142bf4073836e10ca033c169005e00a40cb405d82ca15fa02ac75d02f10136a87804d15fa2eda026c0e12a09001e003821e80970c6c2404039816655e2003c007009600e40268c568073001c01c807e80a702cc16b404d85fe3b2a01cc04d01ce110c02580e9000e00e4029823b0196075c0668067063e2e3402e81ae80a7014c026804b007e01cca4093b9171a03243898d2d0521014e02680e70886012c07480070072015411d80cb03ae03340338053063d019e347806901590156026804b000e014c01f80fa80a70174344404d98ae012e0428007009a014c04482bb000e3d94054866d009600e402a86dd2952088c3e9878880a70134003866d01a6001c026866d0072237c15d808900f6040c08286fd25ce1f4c3e6862100a600e43e98789298e1d7c216843100fa035a029c053000e1a6c01c840f0192465c35c809702261a34220810f090e019c5d440a9800e19b410a407f9eca4a1a026c04d250e3d94003404d800e00e47b282b5057601c408180ff046a110c5c68905009a351a03ecb4128be10cc0bc875d2941019e02990b70a22019a02bc5990ed1)) (q (ReplayFast.packedGroup 6 0x21c042814d00ea017411f819702ce011c02c823f032e085c009810a80b301a4008401982ce095a008c23f002601bc00880e700f20064181800f00ce021c02c818d003b00740854059802208fc009806f01ce01e400c8303001e019c042819d00a3039c0e7810b059e0b347a3403580b60162008c0870002506c042801300220232016c0ad0711006604380850026000411f8193031e01cc1ea80350606039c0b8800f00ee00b400c808100a211bc31b86390c764d4c029832102b607041c54073831e0f54046830301ce05c4007807700e6004c126808d810a021c19540738116241200cc0872aaa18dc043953f2aaa287c320864300320272034c087196d004e0198005847e02340378079010a021c080800500ba019c0ef81bd0d1e02cc0344005810a00140808085047e004c0b688a51f7e01ca009c08700f200042388101010a023411f809b0146004c04c8176814704040518059011a021403c806f047e03a403380b301bd028e000808d010a021c080809b013f1e2c1c480ad026e1fac0cc409b810a01e411f80d90c6e026c0cb819d20d2077a04dc23f010a01e4037824f00ce016404cc0b3037902361ef818f0222063c1ea807381d2027a02ec6470c7e1af2018c251049e04844f7402d83d607c200cc001047e07cc07e400d8e4e3002000c0010292003404280790032032c07481f6803300340008149047e03cc043823f000205240068115025e097c2f58529006a00c4078400d800202c400680a7004e0322006c18f010a003497780b4801b00040c78101018602141ea80a2800302c411f8001001a11040b5808d00de01e4042808701fe00b40a68019049e01f4017402d82d611041ee813900cd006600080ff001a05ac11f8441011a0f54009c07900de110411f806704a202141c7823f02f6049c090801903d10036042802d029e017400080ff010e0214037800d004e08fc0c780730156004c0458fdc80e7000404280b1020a00440438085039e0caa006c14f00190196008812113f50036006805d8002021411f819702ce03a4023c08503d202ac06f4011800a0202006c001017602c411f8193031e01e41bd826b01ad000611f80010022009c006821701c6039406a400d801a021403c934b00220004a32400d800208fc006816b297500360428079000201bc00880b1047e003406c814f070e15fc31d8197038a538c0b6805d03ce11f2006c087010a01e40088027000202c411f80f7000e053c0818197029a00340708169058a432c817907b236202640604011802204040394011802201941bb808500f210cc23e823f02ee011c04d40af8242036a032c01100ca11040b5811100e501960328073800208fc5e94065810e021403c8011047e14a401a816f02e2026ca1f8169016e019201ac08508f900461078001047e52ea006c0b903c231f41064001831e00d40b88011049e021c0428079032602c411f8cb7006615fc00681110396151c00081e2806b00441278193016215fc09481e90166021404383d5049e05fc0cf401187aa004401a823f266e021c042807900de063c0c983b9016232dc2c1857f0bba14d40578073016900461ea8085031e02d40088027010a063c04fc077014500d60138079031e064c058823f071615fc06381c506da027ca7181cb00ee2292008c3d5031e064c05885830afe00d42fb8433087e004201ac1930162160c042803481e707fc0cb40b1810e1244058814f0712537c31d8085047e06740cb816706da065406fc1cf08f9035609f8196819300cc01540bf816606ca05ccc5318fa310a058c085010e01bc1ea94df0c6e0a4405840b582e211f201ac7d50f9e00d40ef409fa9c6027a058c08503bd02be0b089d113ee281c09a8a128147077c045c085296e4d4c0bf81710c82014a008c0110115027e12a9547011708fc2a5897b03d101de0d680fa80bf34946958b9f28d63322001c0ef18c6020c1588481013e0c7c001821106ca017a02bc0ef01461202027c7d7001100de13e873b128619ba010c3d32179006e3c5810c802710fc01b40098012022c631400998c6004c004804f06f2098405780210e76001c33a8f4d034a2c1c36d86fd0036209c30d85c500ed006e00d81ba80430024009804f015e035433a83791e9a069458386db06fe0984a9682790dfa0084114814303ea062c02b80b10172013405a91aa80af54b401086fd0452004c13c86db0012050c0fa818b01aa3d349d185770306146c02b804d01bd02e6058861d239d02c605c8881075e0abc51740af8cea0de47a68b070db6098437e827900424f1c0a98141162e07d49ae818b000e06ea027c00900821bf40278009015e004c100827d104e188c104820515f62daca7382b127be1202027c0af01aa004c00482790dfa008405f8183016219cc02795610aee1bec7a681430a361b6c0fa80070316032430e80df06e606ea06fd1ab2056471c8e881c92399032606a802107a602e49cd8480816302fc14a8013094202c205fc01300121284aad800700360602057c2950026002437e84a1278e054cab080af0163001c00d821901f102be00481532ac2054400986fd278e0a5413c84a10162001c00d850701f1029605a8bdc80ef337c5fc8bdd1a162e5c0e68d0080af02e41d9403f99be3ac4684402997ea30041a48b048027318c25f80092a5a) (q (ReplayFast.packedGroup 6 0x3bc85e80050016005c684800f001a03dc073823d044a337c0018269077a112c45a88b7113a21ec1cf948f1a06527c683811919e21adc0049285020d004e003800100232e5c07790bd000a342c00b8d09047a09a41408cbf0f1e2162007c011002e31740074011881e42f40038017001603dc0528d09001a337c0018821084234343d1826f01120042005c0170002005400580071a122e5c6838cdf197e004c10d8cf0802705741de86b48017005c0058015217a001407380f70002001c04480ef1a122e5c0078cdf000632fc1418285077a004c01891d4802708ec2928013006633fc6788829293628dc8e1804508f605d46814015a17a0014140800e8017005c00090bd001602249db8015002342f400280071a122e5c6858cf1001e1a841348281130232fa005c017000242f400280ef06c2001400380ef1a122e5c65f8d071a16012411e40018002005a004c82500623262001c007163a002c00486fd00065062004c21b1766000c36e82530dfa3d3433a8009217a0a54158813300224fac08983e529ce03441b98189003d004685e82b101b90026018878b1e9a094c0088009040642f2008c675043600c400086dd05a64f9caca8889009a076a004cf4d0cea09e4a9686fd006242f4004807b00e23c3421680110525000e0018f4c802f001c01f4015802a208440b8e18802b36a44098dac801706dc0024009857a42f2001c00b0042000c004800b0cea19b431f863b0c6e0af4030801525ce14b41c2838d023e010401780ed00ae03aa00ac66d0cea000c15e8061002a002400580170082023c0c881fc802f000c004800b0cea19b431d83890902222437e810f0a5a00649bb40158012002c299401184260e141b284030341000e37e800b0012005c0aa8095000619d431f863b0a6614b44138241025a187c9738b7b070a54c401e80bf0095002685e800b0902004437e866d0f16002c0278003002a12d404186730cda1e2c4138c650012103c30f8207004618ec01281231f7e001c00d40258cea1cec39c8388804715ec0b2859900fd005625a80110a421bf4413866d0f16002c027861f040a2e8c37a820b0412081c00480030cea18ec31b801504ba03bc0218b6f0ed1005629086fd17463cfc012801503561f344138c65012e00dc7df810e8023004400586fd0a5e19b43c58009085a008c10f81fa804713b40d8401b8f1600a2008c481001742f400882b100161bf2008c6fd0cea19b485e82bd04d23aa43c5801125ce01c403d821b0202042431f863b0c7218dc21687d302f2077400d82930ed20f3c0d880390b2a044200dc2691d520eb40548046802342f4038807b0202042400080030ce619d4336863b0c6e00445b582bd004e0e14a98807d01d60d7c003801a80231bf485e82b10017037400240038dfa000c31f802d0022002c001823b086207ba008c1050005002e00181050006000437e93b70bce00d464580330f961f44973823b0cea18fc281814102a20f940e580bd0022056401d803d0436008c294806b000e0a8c0788e8900a20e141dc83a70016017c40f802a80a30eac0504035800618fc016c1f92179000e01a80030059011e40181bf0a0100d637e866d0f164edc2998431001100a630e81da8047018c02a400d801a2dd40008028803b1d7ca17400d8052008c5ff8047003a30045fa834517ca008c5ff8c01103e03bc006823d05022fc401a931a808f30045fa8345008d008e011800c806b05ec10a8bf4804700a45fa8c0100460d145f2402397ea08bc0118bfd02be05ec077823d050209a45f8821528a2523a011c051006a300c0298b05001a07b441484a10eba03bc221802303ae01b4643949f05663182029cc0106922fd201ac03500a32fdc6008bf506920d14582804781122f9201acc010d42300440c80ef17ea00341a48345160a2f9411e8269050226045f84027804e0e341c2811f030d002e01593e3001500c685e82b5001d007e0dc8162802f005c00f809080430084a968dcf00060744296402d91c214ca008c23b03de05040a880108057001c67490c51a4900765fb851118010066012836527cd004e2938ed6801b001c0068bf4801f03bc11e80048017001c00080ce800b001c2dc400180020214754826903bd000600781470026021c00780050196033400081f7010a0172002c001047e0214002808700ba01bc009810b001e08fc10b80e3028a065a000c00f00020214043801300160414015941b04a2093c032400b8026021c042807900de003c000823f003200740c6813b0022034c0d181d30c8e094431f824f1ec2002c23780ae803b08fc00c801301e5006600781470202004c042807900de003c11f8173003210c400e81d9114a08fc080800f010a01bc03c8173086200740ec8177010e0004018802d013e06a4947817c806302149c181de803b094c12780930061006600094668027003c0c7801301fe00ac0d380268027063c0c9800f047e0f541f1945d010a022c062401183ca04940ea400f806600640738013047e01e40378303001e00440c9803500cd004600980190022039c181800f010a021c0a6823f00f201bc0e3801d00a2019a00ec011010a021c0a6823f038e0064181800f035e063c0b8807700a6073a00cc047031a01640438011010a017403c8013047e00640f481cb0039011e02c80110386) (ReplayFast.packedGroup 0 0x80070022088c07790bd000a004c00e800700022e5c65f815d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32589 : (runProg 6 (evenMask 217) (s32589,get4 s32589 0) p32589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3256 127),(R (R Z6912 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),Z4224,(R (R Z7724 u44 44) u108 108),(R u15 Z737 15)⟩,⟨Z1490,(R (R Z5085 u86 86) u120 120),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5803 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u68 Z182 68),Z3524,(R (R Z7132 u44 44) u108 108),(R u68 Z182 68)⟩,⟨Z948,(R (R Z4542 u96 96) u120 120),Z948,Z948⟩,⟨Z1774,Z5270,Z1774,Z1774⟩,⟨(R u49 Z2598 49),Z6108,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u68 Z386 68),Z3721,(R (R Z7284 u44 44) u108 108),(R u68 Z386 68)⟩,⟨Z1096,(R Z4748 u120 120),Z1096,Z1096⟩,⟨Z2029,(R (R (R Z5383 u38 38) u86 86) u102 102),Z2029,Z2029⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6330 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z586 u4 4),Z3885,(R (R Z7469 u44 44) u108 108),(R Z586 u4 4)⟩,⟨(R u90 Z1331 90),Z4919,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2187 u122 122),(R Z5647 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3097 u44 44),Z6562,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3273 63),Z6944,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R (R Z4270 u86 86) u96 96),(R (R (R Z7762 u44 44) u108 108) u122 122),(R u79 Z757 79)⟩,⟨Z1516,(R (R Z5148 u38 38) u102 102),Z1516,Z1516⟩,⟨Z2504,(R Z5825 u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z201 1),Z3579,Z7177,(R u1 Z201 1)⟩,⟨Z979,(R (R Z4594 u38 38) u102 102),Z979,Z979⟩,⟨Z1818,(R Z5307 u120 120),Z1818,Z1818⟩,⟨Z2664,Z6163,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3761,Z7341,(R u65 Z441 65)⟩,⟨Z1181,(R Z4792 u86 86),Z1181,Z1181⟩,⟨Z2061,(R Z5407 u86 86),Z2061,Z2061⟩,⟨(R u24 Z2878 24),Z6451,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z645 79),Z4028,Z7615,(R u79 Z645 79)⟩,⟨Z1369,(R Z4950 u86 86),Z1369,Z1369⟩,⟨Z2295,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6624,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3378,Z6999,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u79 Z791 79),(R Z4308 u86 86),Z7801,(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5197 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5857 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z268,Z3635,Z7225,Z268⟩,⟨Z1025,(R Z4637 u120 120),Z1025,Z1025⟩,⟨(R Z1865 u108 108),(R Z5344 u86 86),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2698 u120 120),Z6212,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u90 Z491 90),Z3810,Z7381,(R u90 Z491 90)⟩,⟨(R u24 Z1198 24),(R Z4851 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2108,(R Z5457 u96 96),Z2108,Z2108⟩,⟨Z2971,(R Z6492 u122 122),Z2971,Z2971⟩⟩,⟨⟨Z686,Z4092,Z7653,Z686⟩,⟨Z1402,(R Z5008 u96 96),Z1402,Z1402⟩,⟨Z2345,(R (R Z5740 u96 96) u120 120),Z2345,Z2345⟩,⟨Z3197,(R (R Z6674 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3460,Z7041,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z904 90),(R Z4458 u120 120),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u90 Z904 90)⟩,⟨(R Z1733 u38 38),Z5240,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2546 49),Z6052,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,Z7250,(R u15 Z320 15)⟩,⟨(R u24 Z1080 24),Z4692,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1980,(R (R Z5365 u86 86) u96 96),Z1980,Z1980⟩,⟨(R u113 Z2739 113),Z6260,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3858,Z7431,(R u15 Z525 15)⟩,⟨(R u90 Z1264 90),(R Z4880 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2143,Z5597,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6528,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z714,(R (R Z4156 u38 38) u102 102),Z7685,Z714⟩,⟨(R u90 Z1435 90),(R Z5054 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2378,(R Z5776 u120 120),Z2378,Z2378⟩,⟨(R Z3228 u122 122),Z6703,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3260 127),Z6921,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z4236,(R Z7731 u122 122),(R u79 Z744 79)⟩,⟨Z1496,Z5115,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5807 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u68 Z186 68),Z3546,Z7152,(R u68 Z186 68)⟩,⟨Z961,(R Z4550 u96 96),Z961,Z961⟩,⟨Z1788,(R (R (R Z5282 u38 38) u102 102) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6126,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u68 Z397 68),Z3735,(R Z7292 u122 122),(R u68 Z397 68)⟩,⟨(R u24 Z1135 24),(R Z4765 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2037,(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),Z2037,Z2037⟩,⟨(R u63 Z2821 63),Z6342,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z3962 u120 120),(R (R Z7481 u44 44) u108 108),(R (R Z590 u4 4) u44 44)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4928 u38 38) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2211 u44 44),(R Z5656 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6580,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3296 127),Z6972,(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7776,(R u15 Z761 15)⟩,⟨(R Z1525 u26 26),(R (R Z5160 u38 38) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2511 49),Z5831,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7189,(R u65 Z225 65)⟩,⟨(R u24 Z988 24),(R (R Z4602 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1830,(R Z5315 u86 86),Z1830,Z1830⟩,⟨Z2668,Z6174,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z450 65),Z3765,Z7350,(R u65 Z450 65)⟩,⟨(R u24 Z1186 24),(R Z4797 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5414 u86 86),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u49 Z2920 49),Z6466,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4040 u120 120),(R Z7631 u122 122),(R u79 Z656 79)⟩,⟨Z1381,(R Z4980 u96 96),Z1381,Z1381⟩,⟨Z2312,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R (R Z6634 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,Z7007,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4328 u96 96),(R (R Z7818 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u24 Z1624 24),(R Z5201 u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2534 113),Z5864,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3642,(R (R Z7233 u44 44) u108 108),(R Z273 u38 38)⟩,⟨Z1046,(R Z4661 u120 120),Z1046,Z1046⟩,⟨(R Z1894 u38 38),(R (R Z5349 u86 86) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6216 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z498,Z3823,(R (R Z7390 u44 44) u108 108),Z498⟩,⟨(R u24 Z1202 24),(R (R Z4856 u96 96) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2115,(R Z5462 u96 96),Z2115,Z2115⟩,⟨(R Z2990 u26 26),Z6504,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z691,Z4108,(R (R Z7662 u44 44) u108 108),Z691⟩,⟨Z1412,(R (R Z5021 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2351,(R Z5748 u96 96),Z2351,Z2351⟩,⟨Z3201,(R (R Z6678 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7051,(R u65 Z128 65)⟩,⟨Z917,(R (R Z4478 u38 38) u102 102),(R (R Z7846 u44 44) u108 108),Z917⟩,⟨(R Z1737 u38 38),(R Z5247 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2550 49),Z6078,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3691,Z7258,(R u79 Z335 79)⟩,⟨Z1084,Z4708,Z1084,Z1084⟩,⟨Z2002,(R (R Z5369 u86 86) u96 96),Z2002,Z2002⟩,⟨Z2768,(R (R Z6274 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z543 79),Z3863,(R (R Z7439 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R u90 Z1271 90),Z4890,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2153,(R Z5601 u96 96),Z2153,Z2153⟩,⟨Z3068,Z6536,Z3068,Z3068⟩⟩,⟨⟨Z718,Z4176,(R (R Z7692 u44 44) u108 108),Z718⟩,⟨Z1447,Z5067,Z1447,Z1447⟩,⟨Z2386,(R (R Z5790 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u63 Z3235 63),Z6891,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),Z6929,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4248,(R (R Z7743 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1502,Z5126,Z1502,Z1502⟩,⟨(R Z2475 u44 44),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u68 Z190 68),Z3555,(R (R Z7158 u44 44) u108 108),(R u68 Z190 68)⟩,⟨Z967,Z4564,Z967,Z967⟩,⟨Z1798,Z5292,Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R Z7306 u122 122),(R u1 Z411 1)⟩,⟨Z1167,(R Z4781 u120 120),Z1167,Z1167⟩,⟨Z2047,(R (R Z5394 u86 86) u120 120),Z2047,Z2047⟩,⟨(R u127 Z2849 127),Z6408,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u68 Z602 68),Z3992,Z7575,(R u68 Z602 68)⟩,⟨Z1343,(R Z4939 u86 86),Z1343,Z1343⟩,⟨Z2230,Z5694,Z2230,Z2230⟩,⟨Z3124,Z6591,Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z6980,Z35⟩,⟨(R u15 Z765 15),(R Z4284 u86 86),(R (R Z7782 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R u90 Z1545 90),Z5167,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2521 49),(R Z5836 u120 120),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7193,(R u65 Z233 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1847,(R Z5320 u86 86),Z1847,Z1847⟩,⟨Z2687,Z6194,Z2687,Z2687⟩⟩,⟨⟨Z472,Z3773,(R (R Z7357 u44 44) u108 108),Z472⟩,⟨(R u24 Z1190 24),Z4809,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2081 u120 120),(R Z5432 u96 96),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u113 Z2952 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4058 u86 86),Z7640,(R u79 Z660 79)⟩,⟨Z1389,Z4990,Z1389,Z1389⟩,⟨Z2326,(R Z5728 u96 96),Z2326,Z2326⟩,⟨Z3182,(R Z6652 u122 122),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R Z7021 u122 122),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4356,(R (R Z7824 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5205 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z5886,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3656,Z7239,(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),Z4672,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1913,(R Z5353 u86 86),Z1913,Z1913⟩,⟨(R u49 Z2717 49),Z6226,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3830,(R Z7397 u122 122),(R u90 Z502 90)⟩,⟨(R u24 Z1208 24),(R Z4865 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2130,(R Z5491 u120 120),Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R (R Z6514 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z702,Z4122,Z7669,Z702⟩,⟨(R Z1416 u26 26),(R (R (R Z5026 u38 38) u102 102) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2358,(R (R Z5753 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3217,(R (R Z6683 u44 44) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3493,Z7072,(R u68 Z173 68)⟩,⟨Z934,(R Z4504 u120 120),Z934,Z934⟩,⟨(R Z1760 u102 102),(R Z5260 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2571 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3699,(R (R Z7267 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1088 24),Z4720,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2009,(R (R (R Z5373 u38 38) u86 86) u102 102),Z2009,Z2009⟩,⟨(R Z2777 u38 38),Z6300,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,Z7446,(R u79 Z551 79)⟩,⟨(R u90 Z1316 90),(R Z4901 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2159 u44 44),(R Z5607 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3080,Z6546,Z3080,Z3080⟩⟩,⟨⟨Z722,Z4196,(R (R Z7700 u44 44) u108 108),Z722⟩,⟨Z1456,(R Z5075 u86 86),Z1456,Z1456⟩,⟨(R Z2395 u102 102),(R (R Z5794 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),Z6899,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3269 63),Z6935,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4256 u86 86),Z7755,(R u79 Z752 79)⟩,⟨Z1509,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1509,Z1509⟩,⟨Z2495,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2495,Z2495⟩⟩,⟨⟨Z194,Z3561,(R Z7169 u122 122),Z194⟩,⟨Z972,(R Z4578 u120 120),Z972,Z972⟩,⟨Z1813,Z5297,Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3756,Z7333,(R u1 Z426 1)⟩,⟨(R Z1176 u88 88),(R (R Z4788 u86 86) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2051 u38 38),(R (R Z5400 u86 86) u120 120),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2871,(R (R Z6430 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z618,Z4012,(R (R Z7592 u44 44) u108 108),Z618⟩,⟨Z1356,(R Z4944 u86 86),Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R Z5711 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3138 63),(R (R Z6610 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z6994,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R Z4300 u86 86),(R (R (R Z7790 u44 44) u108 108) u122 122),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5190 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5847 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z244,Z3619,Z7200,Z244⟩,⟨(R u68 Z1012 68),(R (R Z4620 u38 38) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1856,(R Z5326 u86 86),Z1856,Z1856⟩,⟨(R Z2694 u120 120),Z6200,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z485 u26 26),Z3795,Z7363,(R Z485 u26 26)⟩,⟨(R u24 Z1194 24),(R Z4835 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2095,(R Z5443 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6486,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z677,(R Z4078 u96 96),Z7644,Z677⟩,⟨Z1394,(R Z5004 u96 96),Z1394,Z1394⟩,⟨Z2339,(R Z5734 u96 96),Z2339,Z2339⟩,⟨Z3190,Z6660,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3439,(R (R Z7029 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R Z886 u26 26),Z4432,(R Z7831 u122 122),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5212,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z5947,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3663,Z7246,(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,(R Z4681 u120 120),Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R (R Z5360 u86 86) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6232 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z512,Z3847,Z7423,Z512⟩,⟨(R Z1257 u26 26),(R (R Z4871 u38 38) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2135,(R Z5506 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6522,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z707,Z4140,(R (R Z7678 u44 44) u108 108),Z707⟩,⟨Z1428,(R Z5033 u120 120),Z1428,Z1428⟩,⟨Z2367,(R (R (R Z5758 u38 38) u102 102) u120 120),Z2367,Z2367⟩,⟨(R Z3224 u122 122),(R (R (R Z6687 u44 44) u108 108) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3500,(R (R Z7113 u44 44) u108 108),(R u68 Z178 68)⟩,⟨Z938,(R Z4524 u96 96),Z938,Z938⟩,⟨Z1765,(R Z5264 u96 96),Z1765,Z1765⟩,⟨(R Z2593 u122 122),(R Z6098 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u24 Z369 24),Z3710,Z7276,(R u24 Z369 24)⟩,⟨(R u24 Z1092 24),Z4732,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2024,(R (R Z5379 u86 86) u120 120),Z2024,Z2024⟩,⟨(R (R Z2801 u86 86) u120 120),Z6310,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z562,Z3880,(R Z7452 u122 122),Z562⟩,⟨(R u90 Z1322 90),Z4909,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2180,(R (R Z5623 u38 38) u102 102),Z2180,Z2180⟩,⟨Z3089,(R (R Z6552 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z730 15),(R Z4212 u96 96),Z7715,(R u15 Z730 15)⟩,⟨Z1471,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1471,Z1471⟩,⟨(R Z2399 u102 102),(R (R Z5798 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),Z6906,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3257 127),Z6914,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4228,(R (R Z7725 u44 44) u108 108),(R u15 Z741 15)⟩,⟨Z1491,(R Z5086 u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5804 u38 38) u102 102) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u68 Z183 68),Z3525,Z7139,(R u68 Z183 68)⟩,⟨Z949,(R (R Z4544 u96 96) u120 120),Z949,Z949⟩,⟨Z1783,(R Z5274 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2607 49),Z6110,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3722,(R (R Z7285 u44 44) u108 108),(R u68 Z390 68)⟩,⟨Z1129,Z4749,Z1129,Z1129⟩,⟨Z2030,(R (R (R Z5384 u38 38) u86 86) u102 102),Z2030,Z2030⟩,⟨Z2806,(R (R Z6332 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3886,Z7471,(R (R Z587 u4 4) u44 44)⟩,⟨(R u90 Z1335 90),(R Z4921 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5650 u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3115,Z6564,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3274 63),Z6961,(R u65 Z27 65)⟩,⟨Z758,(R (R Z4271 u86 86) u96 96),(R Z7765 u122 122),Z758⟩,⟨Z1520,(R (R Z5157 u38 38) u102 102),Z1520,Z1520⟩,⟨(R Z2505 u108 108),Z5827,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3582,(R (R Z7183 u44 44) u108 108),(R u1 Z206 1)⟩,⟨(R u24 Z981 24),(R (R Z4596 u38 38) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1819,(R Z5310 u120 120),Z1819,Z1819⟩,⟨Z2665,Z6164,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R Z7342 u122 122),(R u65 Z446 65)⟩,⟨(R u24 Z1183 24),(R Z4793 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2063,(R (R Z5409 u86 86) u120 120),Z2063,Z2063⟩,⟨Z2880,Z6454,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z646 79),Z4034,(R (R Z7624 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1375,(R Z4955 u96 96),Z1375,Z1375⟩,⟨Z2300,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6626 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,Z7002,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u79 Z793 79),(R Z4312 u86 86),(R (R Z7803 u44 44) u108 108),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5198 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3637,Z7227,(R Z270 u38 38)⟩,⟨Z1027,(R Z4638 u120 120),Z1027,Z1027⟩,⟨Z1871,(R Z5345 u86 86),Z1871,Z1871⟩,⟨(R Z2699 u120 120),(R (R Z6213 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3811,(R Z7382 u122 122),(R u90 Z495 90)⟩,⟨(R u24 Z1199 24),(R Z4852 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2110,(R Z5458 u96 96),Z2110,Z2110⟩,⟨Z2977,Z6494,Z2977,Z2977⟩⟩,⟨⟨Z688,Z4096,(R (R Z7655 u44 44) u108 108),Z688⟩,⟨Z1403,(R (R Z5009 u96 96) u120 120),Z1403,Z1403⟩,⟨Z2347,(R Z5741 u96 96),Z2347,Z2347⟩,⟨Z3198,(R (R Z6675 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3462,Z7046,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z905 90),(R Z4460 u120 120),(R Z7839 u122 122),(R u90 Z905 90)⟩,⟨(R Z1734 u38 38),(R Z5244 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2547 49),Z6054,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3686,(R (R Z7252 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1081,Z4696,Z1081,Z1081⟩,⟨Z1983,(R (R Z5366 u86 86) u96 96),Z1983,Z1983⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3860,Z7432,(R u15 Z530 15)⟩,⟨(R u90 Z1265 90),Z4881,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,(R Z5598 u96 96),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6530 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z715,Z4160,(R Z7686 u122 122),Z715⟩,⟨(R u90 Z1436 90),(R Z5055 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2380,(R Z5786 u120 120),Z2380,Z2380⟩,⟨(R Z3229 u122 122),(R Z6706 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),Z6922,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z4240,(R Z7732 u122 122),(R u79 Z745 79)⟩,⟨Z1497,(R Z5116 u96 96),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5808 u38 38) u102 102) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u68 Z187 68),Z3547,(R (R Z7153 u44 44) u108 108),(R u68 Z187 68)⟩,⟨Z964,(R Z4552 u96 96),Z964,Z964⟩,⟨Z1789,(R (R Z5283 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6130,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3737,Z7296,(R Z403 u88 88)⟩,⟨(R u24 Z1136 24),(R Z4768 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2038,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6343,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3984,(R (R (R Z7482 u44 44) u108 108) u122 122),(R (R Z591 u4 4) u44 44)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z4934 u120 120),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2212 u44 44),(R (R Z5660 u96 96) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6582 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z6975,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4279 u38 38) u86 86) u102 102),(R (R Z7777 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R u90 Z1532 90),(R (R Z5161 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R Z5832 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z7190,(R u65 Z226 65)⟩,⟨Z998,(R (R Z4604 u38 38) u102 102),Z998,Z998⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z5316 u86 86) u96 96),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2669,Z6176,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z452 65),Z3767,Z7351,(R u65 Z452 65)⟩,⟨(R u24 Z1187 24),(R Z4798 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2078 u102 102),(R (R Z5415 u86 86) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4052,Z7636,(R u79 Z657 79)⟩,⟨Z1383,(R (R Z4982 u38 38) u102 102),Z1383,Z1383⟩,⟨Z2315,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2315,Z2315⟩,⟨(R u127 Z3165 127),(R (R Z6636 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R (R Z7017 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4336 u38 38) u102 102),Z7820,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5202 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R Z5869 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z275,Z3647,Z7235,Z275⟩,⟨Z1048,(R Z4663 u120 120),Z1048,Z1048⟩,⟨(R Z1896 u38 38),(R Z5350 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6222,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3826,(R (R (R Z7391 u44 44) u108 108) u122 122),(R u90 Z499 90)⟩,⟨(R u24 Z1203 24),(R Z4857 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2116,(R Z5470 u120 120),Z2116,Z2116⟩,⟨(R Z2991 u26 26),Z6508,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z693,(R Z4110 u120 120),Z7664,Z693⟩,⟨Z1413,(R (R Z5022 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2352,(R (R Z5750 u96 96) u120 120),Z2352,Z2352⟩,⟨Z3211,(R (R Z6679 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z7056,(R u65 Z129 65)⟩,⟨Z922,(R (R Z4480 u38 38) u102 102),(R (R (R Z7847 u44 44) u108 108) u122 122),Z922⟩,⟨Z1752,(R Z5255 u120 120),Z1752,Z1752⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3692,(R (R Z7260 u44 44) u108 108),(R u79 Z340 79)⟩,⟨Z1085,(R Z4710 u120 120),Z1085,Z1085⟩,⟨Z2003,(R (R (R Z5370 u86 86) u96 96) u120 120),Z2003,Z2003⟩,⟨(R Z2774 u38 38),(R (R Z6276 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z544 79),Z3864,Z7441,(R u79 Z544 79)⟩,⟨Z1273,(R Z4891 u120 120),Z1273,Z1273⟩,⟨Z2154,(R Z5604 u96 96),Z2154,Z2154⟩,⟨Z3071,Z6538,Z3071,Z3071⟩⟩,⟨⟨Z719,Z4184,Z7694,Z719⟩,⟨Z1452,Z5068,Z1452,Z1452⟩,⟨Z2387,(R (R Z5791 u38 38) u102 102),Z2387,Z2387⟩,⟨(R u63 Z3237 63),Z6892,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),Z6930,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4250,(R (R Z7749 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1503,(R (R Z5129 u38 38) u102 102),Z1503,Z1503⟩,⟨(R Z2477 u44 44),(R (R Z5812 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u68 Z191 68),Z3557,(R (R Z7163 u44 44) u108 108),(R u68 Z191 68)⟩,⟨Z969,Z4568,Z969,Z969⟩,⟨Z1799,Z5293,Z1799,Z1799⟩,⟨(R u113 Z2633 113),Z6147,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3743,Z7329,(R u1 Z414 1)⟩,⟨Z1168,(R Z4784 u86 86),Z1168,Z1168⟩,⟨Z2048,(R Z5395 u86 86),Z2048,Z2048⟩,⟨(R u127 Z2850 127),Z6416,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4000,(R (R Z7583 u44 44) u108 108),(R u68 Z605 68)⟩,⟨Z1349,(R (R Z4941 u86 86) u96 96),Z1349,Z1349⟩,⟨Z2231,(R (R (R Z5708 u38 38) u96 96) u102 102),Z2231,Z2231⟩,⟨(R u63 Z3126 63),Z6595,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R (R Z6987 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4288 u86 86),Z7784,(R u15 Z766 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5176,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2522 49),Z5839,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,Z7195,(R u65 Z237 65)⟩,⟨Z1005,(R (R (R Z4612 u38 38) u102 102) u120 120),Z1005,Z1005⟩,⟨(R u68 Z1848 68),(R Z5323 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2688,Z6196,Z2688,Z2688⟩⟩,⟨⟨(R Z482 u26 26),Z3774,Z7359,(R Z482 u26 26)⟩,⟨(R u24 Z1191 24),(R Z4810 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5436,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6478,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,(R Z4059 u86 86),Z7641,Z669⟩,⟨Z1390,(R Z4999 u120 120),Z1390,Z1390⟩,⟨Z2327,(R (R Z5729 u96 96) u120 120),Z2327,Z2327⟩,⟨Z3184,(R (R Z6654 u44 44) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z88,Z3434,(R (R Z7022 u44 44) u108 108),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4358 u120 120),(R (R Z7825 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5206 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),(R (R Z5934 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3658,Z7240,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z4676,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1918 u102 102),(R (R (R Z5354 u38 38) u86 86) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2718 49),Z6227,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3831,Z7413,(R u90 Z504 90)⟩,⟨Z1235,(R (R Z4868 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2131,Z5495,Z2131,Z2131⟩,⟨(R u63 Z3030 63),(R (R Z6515 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z703,Z4124,Z7670,Z703⟩,⟨(R u90 Z1422 90),(R (R Z5027 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2360,(R (R Z5755 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3218,(R (R Z6684 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3495,Z7073,(R u68 Z174 68)⟩,⟨Z935,(R Z4514 u96 96),Z935,Z935⟩,⟨(R Z1761 u102 102),(R Z5261 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2573 113),Z6091,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3701,Z7270,(R u79 Z346 79)⟩,⟨(R u24 Z1089 24),(R Z4722 u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2013,(R Z5374 u86 86),Z2013,Z2013⟩,⟨(R Z2778 u38 38),Z6302,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R (R Z7448 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R u90 Z1317 90),(R Z4902 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2167,(R Z5614 u120 120),Z2167,Z2167⟩,⟨Z3082,Z6548,Z3082,Z3082⟩⟩,⟨⟨Z723,Z4202,Z7702,Z723⟩,⟨Z1465,(R Z5076 u86 86),Z1465,Z1465⟩,⟨(R Z2396 u102 102),(R (R Z5795 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),Z6901,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),Z6936,(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4264 u86 86),(R (R Z7759 u44 44) u108 108),(R u79 Z753 79)⟩,⟨Z1510,(R Z5141 u96 96),Z1510,Z1510⟩,⟨(R Z2501 u108 108),Z5818,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,Z7170,(R u1 Z195 1)⟩,⟨Z974,(R Z4580 u120 120),Z974,Z974⟩,⟨Z1814,(R Z5300 u120 120),Z1814,Z1814⟩,⟨Z2647,(R (R Z6152 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7336,(R u65 Z434 65)⟩,⟨(R Z1177 u88 88),(R Z4789 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2052 u38 38),(R Z5404 u86 86),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u24 Z2872 24),(R (R Z6432 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4014 u38 38) u102 102),(R (R Z7600 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1363,(R Z4946 u86 86),Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R Z5713 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6611 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R (R Z6996 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R (R Z4302 u86 86) u120 120),Z7794,(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5193 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z5848,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z247,Z3620,(R Z7201 u122 122),Z247⟩,⟨(R u68 Z1016 68),Z4632,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R (R Z5341 u86 86) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2695 u120 120),Z6202,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z486,Z3797,(R Z7376 u122 122),Z486⟩,⟨(R u24 Z1195 24),Z4836,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2096,Z5453,Z2096,Z2096⟩,⟨(R Z2961 u122 122),Z6487,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z682,Z4084,Z7645,Z682⟩,⟨Z1399,(R Z5005 u96 96),Z1399,Z1399⟩,⟨Z2342,(R (R Z5735 u96 96) u120 120),Z2342,Z2342⟩,⟨Z3194,Z6667,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R (R (R Z7030 u44 44) u108 108) u122 122),(R u1 Z104 1)⟩,⟨Z887,(R (R Z4434 u38 38) u102 102),(R (R Z7833 u44 44) u108 108),Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5215,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z300,Z3668,(R Z7247 u122 122),Z300⟩,⟨(R u24 Z1077 24),(R Z4682 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1923,(R Z5361 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3848,Z7424,(R u15 Z517 15)⟩,⟨(R Z1259 u26 26),(R (R Z4872 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2136,(R Z5587 u96 96),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z6525,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z708,Z4144,(R (R Z7679 u44 44) u108 108),Z708⟩,⟨Z1429,(R Z5044 u120 120),Z1429,Z1429⟩,⟨(R Z2369 u38 38),(R (R Z5759 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3225 u122 122),(R (R (R Z6688 u44 44) u108 108) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3517,Z7115,(R u68 Z179 68)⟩,⟨Z939,(R Z4528 u96 96),Z939,Z939⟩,⟨Z1770,(R (R Z5265 u96 96) u120 120),Z1770,Z1770⟩,⟨Z2594,(R Z6100 u122 122),Z2594,Z2594⟩⟩,⟨⟨(R u24 Z373 24),Z3716,(R Z7277 u122 122),(R u24 Z373 24)⟩,⟨Z1093,(R Z4735 u86 86),Z1093,Z1093⟩,⟨Z2025,(R Z5380 u86 86),Z2025,Z2025⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6320,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z565,Z3881,Z7454,Z565⟩,⟨(R u90 Z1325 90),(R Z4910 u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5635 u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3094 u44 44),Z6557,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z731 15),Z4214,Z7716,(R u15 Z731 15)⟩,⟨Z1478,(R Z5081 u86 86),Z1478,Z1478⟩,⟨(R Z2400 u102 102),(R (R Z5800 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),Z6907,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3258 127),Z6915,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4232,(R (R (R Z7726 u44 44) u108 108) u122 122),(R u79 Z742 79)⟩,⟨Z1494,(R Z5091 u96 96),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5805 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u68 Z184 68),Z3540,Z7143,(R u68 Z184 68)⟩,⟨Z950,(R Z4546 u96 96),Z950,Z950⟩,⟨Z1786,(R (R Z5277 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6120,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u68 Z392 68),Z3724,(R (R (R Z7286 u44 44) u108 108) u122 122),(R u68 Z392 68)⟩,⟨(R u24 Z1130 24),(R Z4752 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2035,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2035,Z2035⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3938 u38 38) u102 102),Z7472,(R Z588 u44 44)⟩,⟨(R (R u90 Z1336 90) u122 122),Z4924,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6566 u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3291 127),Z6962,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R Z4272 u86 86) u96 96),Z7766,(R u15 Z759 15)⟩,⟨(R Z1521 u26 26),(R (R Z5158 u38 38) u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2509 49),(R Z5829 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3587,Z7185,(R u1 Z213 1)⟩,⟨(R u24 Z983 24),(R (R Z4598 u38 38) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1821,(R Z5311 u120 120),Z1821,Z1821⟩,⟨Z2666,(R Z6168 u122 122),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z447 65),Z3763,Z7346,(R u65 Z447 65)⟩,⟨(R u24 Z1184 24),(R Z4795 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2065,(R (R Z5412 u86 86) u120 120),Z2065,Z2065⟩,⟨Z2912,Z6456,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z647 79),Z4036,(R (R (R Z7626 u44 44) u108 108) u122 122),(R u79 Z647 79)⟩,⟨Z1376,(R Z4963 u120 120),Z1376,Z1376⟩,⟨Z2303,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6628 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3392,(R (R Z7004 u44 44) u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z810 u96 96),Z4320,(R (R Z7809 u44 44) u108 108),(R Z810 u96 96)⟩,⟨(R u24 Z1617 24),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2532 113),(R Z5860 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3639,Z7228,(R Z271 u38 38)⟩,⟨Z1037,(R Z4640 u120 120),Z1037,Z1037⟩,⟨(R Z1892 u38 38),(R Z5346 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R (R Z6214 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z496,Z3813,(R (R Z7383 u44 44) u108 108),Z496⟩,⟨(R u24 Z1200 24),(R Z4853 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2112,(R Z5460 u96 96),Z2112,Z2112⟩,⟨(R Z2987 u26 26),Z6496,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z689,Z4098,Z7657,Z689⟩,⟨Z1404,(R Z5010 u96 96),Z1404,Z1404⟩,⟨Z2348,(R (R Z5744 u96 96) u120 120),Z2348,Z2348⟩,⟨Z3199,(R (R Z6676 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R (R Z7048 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u90 Z910 90),Z4468,(R (R Z7843 u44 44) u108 108),(R u90 Z910 90)⟩,⟨(R Z1735 u38 38),Z5245,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2548 49),Z6058,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3689,Z7254,(R u79 Z331 79)⟩,⟨Z1082,(R Z4698 u120 120),Z1082,Z1082⟩,⟨Z1989,(R (R Z5367 u86 86) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6268,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7434,(R u15 Z531 15)⟩,⟨(R u90 Z1267 90),(R Z4886 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6532 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z716,Z4168,Z7688,Z716⟩,⟨Z1440,(R Z5057 u86 86),Z1440,Z1440⟩,⟨Z2381,(R Z5787 u120 120),Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R Z6710 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3263 127),Z6925,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z4242 u120 120),Z7735,(R u79 Z746 79)⟩,⟨Z1499,(R Z5124 u120 120),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5809 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u68 Z188 68),Z3551,Z7155,(R u68 Z188 68)⟩,⟨Z965,(R (R Z4556 u38 38) u102 102),Z965,Z965⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨(R u113 Z2623 113),Z6136,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z406,Z3739,Z7297,Z406⟩,⟨Z1141,Z4769,Z1141,Z1141⟩,⟨Z2039,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z6346 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u68 Z593 68),(R Z3986 u86 86),Z7486,(R u68 Z593 68)⟩,⟨(R (R u90 Z1340 90) u122 122),Z4935,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2214 u44 44),(R Z5661 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3122 u108 108),(R (R Z6583 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z6977 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4280 u38 38) u86 86) u102 102),Z7779,(R u15 Z763 15)⟩,⟨(R u90 Z1533 90),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z5833,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3602,Z7191,(R u65 Z227 65)⟩,⟨(R u68 Z999 68),(R (R Z4606 u38 38) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5317 u86 86),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2670,Z6184,Z2670,Z2670⟩⟩,⟨⟨Z455,Z3769,(R Z7352 u122 122),Z455⟩,⟨(R u24 Z1188 24),(R Z4802 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5416 u86 86) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u49 Z2930 49),Z6472,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z658 79),Z4054,(R (R Z7638 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1387,(R Z4988 u120 120),Z1387,Z1387⟩,⟨Z2318,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6640,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z7019,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4340,(R Z7822 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,(R Z5203 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2536 113),(R Z5870 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z284,Z3652,Z7236,Z284⟩,⟨Z1063,(R Z4664 u120 120),Z1063,Z1063⟩,⟨Z1911,(R Z5351 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2712 49),Z6223,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z500,Z3828,Z7395,Z500⟩,⟨(R u24 Z1204 24),(R Z4858 u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2121,(R (R (R Z5478 u38 38) u102 102) u120 120),Z2121,Z2121⟩,⟨Z3018,Z6510,Z3018,Z3018⟩⟩,⟨⟨Z694,(R Z4112 u120 120),Z7667,Z694⟩,⟨Z1414,(R (R Z5024 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2354,(R (R Z5751 u96 96) u120 120),Z2354,Z2354⟩,⟨Z3212,(R (R Z6680 u44 44) u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R (R Z7063 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z925,Z4500,(R (R (R Z7848 u44 44) u108 108) u122 122),Z925⟩,⟨Z1758,(R Z5258 u96 96),Z1758,Z1758⟩,⟨(R u113 Z2568 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3694,Z7262,(R u79 Z341 79)⟩,⟨Z1086,(R Z4712 u120 120),Z1086,Z1086⟩,⟨Z2004,(R (R Z5371 u86 86) u96 96),Z2004,Z2004⟩,⟨Z2775,(R Z6292 u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z7442,(R u79 Z545 79)⟩,⟨Z1287,(R Z4898 u120 120),Z1287,Z1287⟩,⟨Z2155,(R (R Z5605 u96 96) u120 120),Z2155,Z2155⟩,⟨Z3073,Z6540,Z3073,Z3073⟩⟩,⟨⟨Z720,Z4188,Z7695,Z720⟩,⟨Z1454,(R Z5070 u120 120),Z1454,Z1454⟩,⟨Z2390,(R (R Z5792 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),(R Z6931 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4252,Z7751,(R u79 Z750 79)⟩,⟨Z1504,(R Z5135 u120 120),Z1504,Z1504⟩,⟨Z2478,(R (R Z5813 u38 38) u102 102),Z2478,Z2478⟩⟩,⟨⟨(R u68 Z192 68),Z3559,(R (R Z7164 u44 44) u108 108),(R u68 Z192 68)⟩,⟨Z970,Z4574,Z970,Z970⟩,⟨Z1808,(R Z5295 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R Z7331 u122 122),(R u1 Z415 1)⟩,⟨Z1171,(R Z4786 u86 86),Z1171,Z1171⟩,⟨Z2049,(R Z5397 u86 86),Z2049,Z2049⟩,⟨(R u127 Z2852 127),Z6420,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4006 u96 96),Z7585,(R u68 Z608 68)⟩,⟨Z1350,(R Z4942 u86 86),Z1350,Z1350⟩,⟨Z2235,(R Z5709 u96 96),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z6596,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,Z6989,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R Z4292 u86 86),Z7785,(R u15 Z767 15)⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z5840 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,(R (R Z7197 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u68 Z1006 68),(R (R Z4616 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z5324 u86 86) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,Z6198,Z2689,Z2689⟩⟩,⟨⟨(R Z483 u26 26),Z3793,Z7360,(R Z483 u26 26)⟩,⟨(R u24 Z1192 24),Z4811,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2083,(R Z5440 u120 120),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6480,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,(R Z4060 u86 86),(R Z7642 u122 122),Z671⟩,⟨Z1392,(R Z5002 u96 96),Z1392,Z1392⟩,⟨Z2328,(R Z5730 u96 96),Z2328,Z2328⟩,⟨Z3186,(R (R Z6655 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,Z7023,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4360 u120 120),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5207 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z5935 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3660,Z7241,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z4678,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5356 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6228,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3842,Z7414,(R u90 Z505 90)⟩,⟨Z1247,(R (R Z4869 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2133,(R Z5496 u120 120),Z2133,Z2133⟩,⟨(R u63 Z3035 63),(R (R Z6516 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z704,(R Z4128 u86 86),Z7671,Z704⟩,⟨(R u90 Z1423 90),(R (R Z5028 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2361,(R (R Z5756 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3219,(R (R (R Z6685 u44 44) u108 108) u122 122),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3496,(R (R Z7077 u44 44) u108 108),(R u68 Z175 68)⟩,⟨Z936,(R (R (R Z4520 u38 38) u96 96) u102 102),Z936,Z936⟩,⟨Z1762,(R Z5262 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2574 113),Z6094,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z349,Z3703,(R (R Z7273 u44 44) u108 108),Z349⟩,⟨(R u24 Z1090 24),(R Z4724 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2015,(R Z5375 u86 86),Z2015,Z2015⟩,⟨(R Z2779 u38 38),Z6306,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7450,(R u79 Z556 79)⟩,⟨(R u90 Z1319 90),(R Z4905 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2169,(R (R Z5621 u38 38) u102 102),Z2169,Z2169⟩,⟨Z3084,(R (R Z6550 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z727 15),Z4204,Z7703,(R u15 Z727 15)⟩,⟨Z1468,(R (R Z5077 u86 86) u96 96),Z1468,Z1468⟩,⟨Z2397,(R (R Z5796 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3250 127),Z6902,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),Z6939,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4268 u86 86),(R (R Z7760 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1514,(R (R Z5145 u96 96) u120 120),Z1514,Z1514⟩,⟨(R Z2502 u108 108),(R Z5820 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u1 Z199 1),Z3575,(R Z7171 u122 122),(R u1 Z199 1)⟩,⟨(R u24 Z975 24),(R (R Z4590 u38 38) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨Z2655,Z6156,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3759,(R (R Z7338 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2053 u38 38),(R (R Z5405 u86 86) u120 120),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u24 Z2875 24),Z6444,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4016 u38 38) u102 102),Z7603,(R u15 Z622 15)⟩,⟨Z1364,(R Z4948 u86 86),Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R (R Z5714 u96 96) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6612 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,Z6997,(R u1 Z45 1)⟩,⟨(R u79 Z788 79),(R (R Z4304 u86 86) u120 120),(R Z7796 u122 122),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5195 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5850 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z249,Z3632,Z7215,Z249⟩,⟨(R Z1018 u88 88),Z4634,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u68 Z1860 68),(R Z5342 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2696 u120 120),Z6204,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u90 Z488 90),Z3799,(R (R Z7378 u44 44) u108 108),(R u90 Z488 90)⟩,⟨(R u24 Z1196 24),(R Z4849 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2104,(R Z5454 u96 96),Z2104,Z2104⟩,⟨Z2966,Z6488,Z2966,Z2966⟩⟩,⟨⟨Z683,(R (R Z4086 u38 38) u102 102),(R (R Z7647 u44 44) u108 108),Z683⟩,⟨Z1400,(R Z5006 u96 96),Z1400,Z1400⟩,⟨Z2343,(R Z5736 u96 96),Z2343,Z2343⟩,⟨Z3195,Z6668,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3456,Z7034,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z888 u26 26),(R (R Z4436 u38 38) u102 102),(R (R Z7834 u44 44) u108 108),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5219 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6032,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,Z7248,(R u15 Z308 15)⟩,⟨(R u24 Z1078 24),(R Z4683 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1977,(R (R Z5363 u86 86) u96 96),Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6244,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3849,Z7427,(R u15 Z518 15)⟩,⟨(R Z1260 u26 26),(R (R (R Z4873 u38 38) u102 102) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,Z5591,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6526,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z710,(R Z4146 u96 96),(R (R Z7680 u44 44) u108 108),Z710⟩,⟨Z1430,(R Z5051 u120 120),Z1430,Z1430⟩,⟨Z2375,Z5764,Z2375,Z2375⟩,⟨(R Z3226 u122 122),Z6696,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3519,Z7125,(R u68 Z180 68)⟩,⟨Z940,(R Z4530 u96 96),Z940,Z940⟩,⟨Z1771,(R Z5266 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2595 49),Z6103,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3718,(R (R Z7278 u44 44) u108 108),(R Z375 u4 4)⟩,⟨Z1094,Z4738,Z1094,Z1094⟩,⟨Z2027,(R Z5381 u86 86),Z2027,Z2027⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6326,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z568,Z3882,(R (R Z7456 u44 44) u108 108),Z568⟩,⟨(R u90 Z1326 90),(R (R Z4912 u38 38) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5636,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3095 u44 44),Z6558,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4216,(R (R Z7718 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1481,(R Z5082 u86 86),Z1481,Z1481⟩,⟨Z2401,(R (R Z5801 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6908,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3259 127),(R Z6916 u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4234,Z7730,(R u79 Z743 79)⟩,⟨Z1495,(R Z5099 u120 120),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5806 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u68 Z185 68),Z3545,Z7146,(R u68 Z185 68)⟩,⟨Z960,(R Z4548 u96 96),Z960,Z960⟩,⟨Z1787,(R (R Z5281 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z394,Z3733,Z7290,Z394⟩,⟨(R u24 Z1132 24),(R Z4757 u96 96),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2036,(R (R (R Z5386 u38 38) u86 86) u102 102),Z2036,Z2036⟩,⟨(R u63 Z2815 63),Z6339,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3958,(R (R Z7480 u44 44) u108 108),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4926 u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2210 u44 44),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3119 u122 122),(R Z6568 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),Z6968,(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4276 u86 86),(R Z7767 u122 122),(R u15 Z760 15)⟩,⟨(R Z1522 u26 26),(R (R Z5159 u38 38) u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2510 49),Z5830,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7186,(R u65 Z221 65)⟩,⟨Z985,(R (R Z4600 u38 38) u102 102),Z985,Z985⟩,⟨Z1824,(R Z5314 u86 86),Z1824,Z1824⟩,⟨Z2667,Z6172,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R (R Z7348 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u24 Z1185 24),(R (R Z4796 u86 86) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2074,(R Z5413 u86 86),Z2074,Z2074⟩,⟨(R u49 Z2917 49),Z6462,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4038 u120 120),Z7630,(R u79 Z648 79)⟩,⟨Z1377,Z4964,Z1377,Z1377⟩,⟨Z2304,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6632,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z7006,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4326 u96 96),(R (R (R Z7811 u44 44) u108 108) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1623 24),(R Z5200 u86 86),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2533 113),(R Z5861 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3641,Z7229,(R Z272 u38 38)⟩,⟨Z1044,Z4658,Z1044,Z1044⟩,⟨(R Z1893 u38 38),(R Z5348 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z6215 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3817,(R (R Z7389 u44 44) u108 108),(R u90 Z497 90)⟩,⟨(R u24 Z1201 24),(R Z4855 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2113,(R (R Z5461 u96 96) u120 120),Z2113,Z2113⟩,⟨(R Z2989 u26 26),Z6500,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z690,Z4100,Z7660,Z690⟩,⟨Z1411,(R Z5018 u120 120),Z1411,Z1411⟩,⟨Z2349,(R (R Z5747 u96 96) u120 120),Z2349,Z2349⟩,⟨Z3200,(R (R Z6677 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7050,(R u65 Z127 65)⟩,⟨(R Z913 u86 86),(R Z4470 u96 96),(R (R (R Z7845 u44 44) u108 108) u122 122),(R Z913 u86 86)⟩,⟨Z1736,Z5246,Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3690,Z7255,(R u79 Z334 79)⟩,⟨Z1083,(R Z4700 u120 120),Z1083,Z1083⟩,⟨Z2001,(R (R Z5368 u86 86) u96 96),Z2001,Z2001⟩,⟨Z2753,Z6272,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z539 79),Z3862,Z7437,(R u79 Z539 79)⟩,⟨(R u90 Z1268 90),Z4887,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,(R Z5600 u96 96),Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z717,Z4172,Z7690,Z717⟩,⟨(R Z1445 u96 96),(R Z5062 u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2384,(R (R Z5789 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z6712 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,(R (R Z6927 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4244 u120 120),(R (R Z7736 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨Z2454,(R (R Z5810 u38 38) u102 102),Z2454,Z2454⟩⟩,⟨⟨(R u68 Z189 68),Z3553,Z7156,(R u68 Z189 68)⟩,⟨Z966,Z4560,Z966,Z966⟩,⟨Z1797,(R Z5289 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2624 113),Z6139,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,Z7305,(R u1 Z408 1)⟩,⟨Z1155,(R Z4773 u96 96),Z1155,Z1155⟩,⟨Z2040,(R Z5393 u86 86),Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6348 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u68 Z599 68),(R Z3988 u86 86),(R (R Z7573 u44 44) u108 108),(R u68 Z599 68)⟩,⟨Z1341,(R Z4937 u86 86),Z1341,Z1341⟩,⟨Z2229,Z5691,Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6584 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z6979,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4282 u86 86),Z7780,(R u15 Z764 15)⟩,⟨Z1536,(R (R Z5163 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z5835 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7192,(R u65 Z232 65)⟩,⟨Z1000,(R (R Z4608 u38 38) u102 102),Z1000,Z1000⟩,⟨Z1845,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1845,Z1845⟩,⟨Z2671,Z6192,Z2671,Z2671⟩⟩,⟨⟨Z459,Z3771,Z7354,Z459⟩,⟨(R u24 Z1189 24),Z4807,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5417 u86 86),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u49 Z2932 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z659 79),Z4056,Z7639,(R u79 Z659 79)⟩,⟨Z1388,Z4989,Z1388,Z1388⟩,⟨Z2319,(R Z5727 u96 96),Z2319,Z2319⟩,⟨Z3177,(R Z6650 u122 122),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z7020,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4352,(R (R Z7823 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5204 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5872 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3654,(R Z7237 u122 122),(R Z294 u86 86)⟩,⟨Z1065,Z4668,Z1065,Z1065⟩,⟨Z1912,(R (R Z5352 u86 86) u96 96),Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z6225,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3829,(R Z7396 u122 122),(R u90 Z501 90)⟩,⟨(R u24 Z1205 24),(R (R Z4859 u38 38) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2125,(R Z5485 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6512,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,Z4120,(R (R Z7668 u44 44) u108 108),Z695⟩,⟨(R Z1415 u26 26),(R (R Z5025 u38 38) u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2355,(R Z5752 u96 96),Z2355,Z2355⟩,⟨Z3213,(R (R Z6682 u44 44) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3491,(R Z7067 u122 122),(R u68 Z172 68)⟩,⟨Z926,(R Z4502 u120 120),(R Z7852 u122 122),Z926⟩,⟨(R Z1759 u102 102),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2570 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3697,Z7263,(R u79 Z343 79)⟩,⟨(R u24 Z1087 24),Z4716,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2007,(R (R Z5372 u86 86) u96 96),Z2007,Z2007⟩,⟨(R Z2776 u38 38),Z6298,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R Z7443 u122 122),(R u79 Z550 79)⟩,⟨(R u90 Z1315 90),Z4899,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2156,(R Z5606 u96 96),Z2156,Z2156⟩,⟨Z3075,Z6542,Z3075,Z3075⟩⟩,⟨⟨Z721,(R Z4190 u86 86),Z7698,Z721⟩,⟨Z1455,(R Z5073 u86 86),Z1455,Z1455⟩,⟨Z2393,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2393,Z2393⟩,⟨(R u63 Z3247 63),Z6898,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),Z6934,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4254 u86 86),(R (R Z7754 u44 44) u108 108),(R u79 Z751 79)⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨(R Z2479 u44 44),(R (R (R Z5814 u38 38) u102 102) u120 120),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u68 Z193 68),Z3560,(R (R (R Z7166 u44 44) u108 108) u122 122),(R u68 Z193 68)⟩,⟨(R u24 Z971 24),Z4576,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1812,Z5296,Z1812,Z1812⟩,⟨(R u113 Z2635 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3746,Z7332,(R u1 Z423 1)⟩,⟨Z1174,(R Z4787 u86 86),Z1174,Z1174⟩,⟨Z2050,(R Z5399 u86 86),Z2050,Z2050⟩,⟨(R Z2855 u120 120),Z6424,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4008 u96 96),Z7586,(R Z614 u108 108)⟩,⟨Z1355,(R (R (R Z4943 u38 38) u86 86) u102 102),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z5710 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z6608,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z6990,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R Z4298 u86 86),(R (R Z7788 u44 44) u108 108),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5179,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z5845,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7199,(R u65 Z239 65)⟩,⟨(R u68 Z1010 68),(R (R Z4617 u38 38) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5325 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z6199,Z2693,Z2693⟩⟩,⟨⟨(R Z484 u26 26),Z3794,(R Z7361 u122 122),(R Z484 u26 26)⟩,⟨(R u24 Z1193 24),(R Z4827 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2084,Z5441,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6482,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z676,Z4072,Z7643,Z676⟩,⟨Z1393,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1393,Z1393⟩,⟨Z2331,(R Z5732 u96 96),Z2331,Z2331⟩,⟨Z3188,(R (R Z6656 u44 44) u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R (R Z7028 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z864,(R Z4426 u96 96),Z7830,Z864⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z5943,Z2541,Z2541⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3661,(R (R Z7243 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4680,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1920 u102 102),(R Z5359 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6230 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z507,Z3843,Z7420,Z507⟩,⟨(R Z1256 u26 26),(R (R Z4870 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2134,(R Z5503 u120 120),Z2134,Z2134⟩,⟨(R u63 Z3037 63),Z6520,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z705,Z4132,(R (R Z7673 u44 44) u108 108),Z705⟩,⟨(R u90 Z1424 90),Z5031,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,(R (R Z5757 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3223,(R (R (R Z6686 u44 44) u108 108) u122 122),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3498,Z7079,(R u68 Z177 68)⟩,⟨Z937,(R Z4522 u96 96),Z937,Z937⟩,⟨(R Z1763 u102 102),(R Z5263 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z6095,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z353,Z3706,Z7275,Z353⟩,⟨(R u24 Z1091 24),(R Z4728 u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2016,(R Z5378 u86 86),Z2016,Z2016⟩,⟨(R (R Z2800 u102 102) u120 120),Z6308,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3879,Z7451,(R u79 Z557 79)⟩,⟨(R u90 Z1320 90),Z4908,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2171,(R (R (R Z5622 u38 38) u102 102) u120 120),Z2171,Z2171⟩,⟨Z3086,(R (R Z6551 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z728 15),(R Z4210 u96 96),(R (R Z7713 u44 44) u108 108),(R u15 Z728 15)⟩,⟨Z1470,(R Z5078 u86 86),Z1470,Z1470⟩,⟨(R Z2398 u102 102),(R (R Z5797 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),Z6905,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),(R (R Z6941 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R (R Z4269 u86 86) u96 96),(R (R Z7761 u44 44) u108 108),(R u79 Z755 79)⟩,⟨Z1515,(R Z5146 u96 96),Z1515,Z1515⟩,⟨(R Z2503 u108 108),Z5823,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7176,(R u1 Z200 1)⟩,⟨(R u24 Z977 24),(R (R Z4592 u38 38) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1817,(R Z5304 u120 120),Z1817,Z1817⟩,⟨Z2661,Z6159,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3760,Z7340,(R u65 Z440 65)⟩,⟨(R Z1180 u88 88),(R Z4791 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2054 u38 38),(R Z5406 u86 86),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u24 Z2877 24),Z6450,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z634 15),Z4018,(R (R Z7613 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1366,(R (R Z4949 u86 86) u120 120),Z1366,Z1366⟩,⟨Z2241,(R Z5715 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,Z6998,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u79 Z789 79),(R Z4306 u86 86),(R (R Z7798 u44 44) u108 108),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5196 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z5853,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,Z3633,Z7220,Z261⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z6208,Z2697,Z2697⟩⟩,⟨⟨Z489,Z3800,Z7380,Z489⟩,⟨(R u24 Z1197 24),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2107,(R (R (R Z5455 u38 38) u96 96) u102 102),Z2107,Z2107⟩,⟨Z2968,(R Z6490 u122 122),Z2968,Z2968⟩⟩,⟨⟨Z685,(R (R Z4088 u38 38) u102 102),Z7649,Z685⟩,⟨Z1401,(R Z5007 u96 96),Z1401,Z1401⟩,⟨Z2344,(R Z5739 u96 96),Z2344,Z2344⟩,⟨Z3196,(R Z6672 u122 122),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3458,Z7038,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z889 u26 26),Z4456,(R (R Z7835 u44 44) u108 108),(R Z889 u26 26)⟩,⟨Z1712,(R Z5236 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z6042,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3683,Z7249,(R u15 Z309 15)⟩,⟨(R u24 Z1079 24),(R Z4684 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1978,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6256,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3854,(R (R Z7429 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u90 Z1262 90),Z4878,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2142,(R Z5595 u120 120),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6527,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z711,(R (R Z4154 u38 38) u102 102),(R (R (R Z7681 u44 44) u108 108) u122 122),Z711⟩,⟨(R u90 Z1434 90),Z5052,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2377,(R Z5771 u120 120),Z2377,Z2377⟩,⟨Z3227,(R Z6700 u122 122),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3521,Z7126,(R u68 Z181 68)⟩,⟨Z941,(R Z4538 u96 96),Z941,Z941⟩,⟨Z1772,(R Z5267 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2597 49),Z6104,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3719,(R (R Z7283 u44 44) u108 108),(R u68 Z380 68)⟩,⟨Z1095,(R Z4740 u96 96),Z1095,Z1095⟩,⟨Z2028,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2028,Z2028⟩,⟨(R (R Z2804 u86 86) u102 102),Z6328,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z577,Z3883,Z7459,Z577⟩,⟨(R u90 Z1328 90),(R Z4918 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5640 u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3096 u44 44),Z6559,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4220 u38 38) u102 102),Z7719,(R u15 Z735 15)⟩,⟨Z1482,(R Z5084 u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5802 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6910,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32589 ok32589)
