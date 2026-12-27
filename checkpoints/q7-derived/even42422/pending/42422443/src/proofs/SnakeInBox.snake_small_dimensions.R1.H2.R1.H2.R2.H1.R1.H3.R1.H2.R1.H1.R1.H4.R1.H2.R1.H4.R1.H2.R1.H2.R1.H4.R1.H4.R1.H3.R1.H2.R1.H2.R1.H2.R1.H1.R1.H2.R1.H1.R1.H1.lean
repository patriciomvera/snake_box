import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 134148203708436) (lf 57349)) (node (lf 6510092321) (lf 14631329882) (lf 118753162035260) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 113261375242286) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 13154902084) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9740061023700435124228) (lf 3309881) (lf 7969876235535350530084) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 9150368766067990708240) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327403610195) (lf 8855365002464456196160) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3408225) (lf 1062942977796014122) (lf 13892968591)) (node (lf 1071961176664227982) (lf 9150422815860589019164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 8855446081551400173658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 91268592222216) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 14496235600) (lf 6107389979)) (node (lf 35738222026781) (lf 117659019165736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 122608700391444) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 115458116829196) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3457297) (lf 1098993765584617492) (lf 1597575)) (node (lf 1368227) (lf 1008919579315667022) (lf 7969939303522319876164) (lf 1368227)) (node (lf 14832672909) (lf 9297996782744185028662) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 14496292952) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3195205) (lf 8117540260117842952228) (lf 11476770955)) (node (lf 102816082665643) (lf 136349106503696) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045589) (lf 119860592590926) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753663541480) (lf 122610042732624) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 3195245) (lf 127555295051826) (lf 79724123619464)) (node (lf 133602945163411) (lf 138548935098396) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492374438441861204) (lf 882810539452432392) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643491687329514818043960) (lf 129751499767816) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 11274838056) (lf 134155183489116) (lf 51129237020685)) (node (lf 1564855) (lf 7084333445201925619756) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 14966620196) (lf 7047258181) (lf 7047258181)) (node (lf 1007711) (lf 882782498147827724) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 1368103) (lf 1008926176385433690) (lf 1098993765584617552) (lf 1368103)) (node (lf 113813078204559) (lf 1135007169977679926) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 1004411580500721714) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743115) (lf 3342667) (lf 120957419880486) (lf 95117487743115)) (node (lf 24741897609229) (lf 9150666003643397701648) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 123159932829786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315699) (lf 1044956066809110620) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509573) (lf 3375481) (lf 13556596796) (lf 46731190509573)) (node (lf 65424633258023) (lf 9298239962830412316700) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1004393985764278284) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 8707854069482969071624) (lf 2056315) (lf 2056315))) (node (node (lf 120957017759884) (lf 13087653934) (lf 111055640952888) (lf 120957017759884)) (node (lf 680003) (lf 105564659515436) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1044940127917113380) (lf 16443547813) (lf 16443547813)) (node (lf 2023615) (lf 882795691481792532) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 134151425392676) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 6862945479326081286160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 8043744288718243676218) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 909834883244310596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973579) (lf 3178841) (lf 1044926379995037734) (lf 1140973579)) (node (lf 129753983303844) (lf 9297933718055750565916) (lf 129753983303844) (lf 129753983303844)) (node (lf 16711885015) (lf 9298167932724164952142) (lf 16711885015) (lf 16711885015)) (node (lf 16980582645) (lf 9126969352) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159239) (lf 3506559) (lf 134153572876356) (lf 12282159239)) (node (lf 1531963) (lf 819747496795750440) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 972854491702034444) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9298289549712696230074) (lf 747674507715854348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 963872585778118714) (lf 134148203872312) (lf 1826977)) (node (lf 12027736550504854511682) (lf 1080958476085788716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 11409285162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050865) (lf 13556596756) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 90119) (lf 3227913) (lf 990899676335603732) (lf 90119)) (node (lf 15100813469) (lf 16107724912) (lf 1098993765584617532) (lf 15100813469)) (node (lf 13893197963) (lf 123156980039726) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465768) (lf 13288333382) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731907719) (lf 3506491) (lf 7969885242734605287460) (lf 9731907719)) (node (lf 92919873962120) (lf 102264245534736) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132995624981) (lf 1116998268757901376) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084186193) (lf 1044943972181205062) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44531361898505) (lf 3514795) (lf 8707746001783609655338) (lf 44531361898505)) (node (lf 63225878437907) (lf 8043645193033766928412) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 9298240000213807661152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 93467615510536) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 16375513168) (lf 14698127515)) (node (lf 68723570860061) (lf 136350717116456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 14965932052) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 129751768203276) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3195157) (lf 1044956066809085972) (lf 1335443)) (node (lf 10773096719422698307588) (lf 117653516222499) (lf 9002956971651933814852) (lf 10773096719422698307588)) (node (lf 120959836651660) (lf 9298023804341949300790) (lf 120959836651660) (lf 120959836651660)) (node (lf 15772246187) (lf 14967079004) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3342661) (lf 9003001990056021557284) (lf 11476885643)) (node (lf 129205167038635) (lf 9298086833846011674640) (lf 129205167038635) (lf 129205167038635)) (node (lf 103367511432038939215151174) (lf 138552290541646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679251) (lf 972892974609006674) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3342701) (lf 13153894456) (lf 1204243)) (node (lf 1458340) (lf 981870486714220572) (lf 1458340) (lf 1458340)) (node (lf 15101305051) (lf 909801897895477256) (lf 15101305051) (lf 15101305051)) (node (lf 136905775554777) (lf 7969795155348894924808) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127537679366701088780) (lf 837764099630121004) (lf 945853783786061874) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 9150368781461153497132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 891817740586237988) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 945832893065330700) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 1135030262339436640) (lf 8117540285406610391122) (lf 88859811120685952419553314)) (node (lf 999912930287337614) (lf 105565599039546) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127639725) (lf 1099000916571226162) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 3211601) (lf 801731996895559718) (lf 11610988683)) (node (lf 59926403964941) (lf 6862945485923151052828) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 1099008066416705644) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243039678052057092) (lf 3539321) (lf 14764703804) (lf 1243039678052057092)) (node (lf 855784546461073558) (lf 94569274638376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827035) (lf 14966423564) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 76969572204556) (lf 8255332411) (lf 8255332411))) (node (node (lf 778273) (lf 837769597188259894) (lf 127550328635448) (lf 778273)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1062972118612672548) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 990882084149297172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 8560090981101837107236) (lf 11208302727)) (node (lf 1384489) (lf 756683907872915472) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 9298167921729048674362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960527) (lf 945863680263340100) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3359067) (lf 97867943788586) (lf 5301723147)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1008923970718318676) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 6272631650169745866760) (lf 2023543) (lf 2023543))) (node (node (lf 14563942537) (lf 734172510832263184) (lf 118760544075846) (lf 14563942537)) (node (lf 94905178124558541550665770) (lf 9297978760649094119464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564909216) (lf 1062926485121916940) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 68727329366077) (lf 765688906225369100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 1062964968028782648) (lf 1826971)) (node (lf 127008023109831) (lf 8265123224305089069100) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 891817740988891178) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018081) (lf 14764703764) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 115454224498708) (lf 1106053)) (node (lf 12953329809) (lf 16913031292) (lf 1099005860212703292) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 9150512897748741242926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 14966931530) (lf 8255283307) (lf 8255283307))) (node (node (lf 11342585993) (lf 3375425) (lf 7969903257133114802212) (lf 11342585993)) (node (lf 127554691580040) (lf 8265006115321614434320) (lf 127554691580040) (lf 127554691580040)) (node (lf 51133264076869) (lf 8265123235300205346880) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577380161132323209296) (lf 945866978798223434) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907356971112272592904) (lf 3260771) (lf 9003001993354556440618) (lf 82209907356971112272592904)) (node (lf 12550856883) (lf 9298023790048298139676) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 120959097626716) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 9127297032) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111115) (lf 89620667334684) (lf 129756465823826) (lf 14698111115)) (node (lf 68723570745373) (lf 1008898681950863400) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 127550328922132) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 945832893065134092) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3326229) (lf 91270471270436) (lf 872488965)) (node (lf 10773348923200854310916) (lf 131948912214051) (lf 8560280149878373056580) (lf 10773348923200854310916)) (node (lf 129757137633420) (lf 119858981978166) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727060930661) (lf 15839256684) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559947) (lf 3260743) (lf 8560054953404329705510) (lf 15944059559947)) (node (lf 129205167022219) (lf 1080943082922999824) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311441748167) (lf 16107044948) (lf 119311441748167) (lf 119311441748167)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3482023) (lf 14093533240) (lf 5570453523)) (node (lf 16376021156) (lf 1134992876326518812) (lf 16376021156) (lf 16376021156)) (node (lf 139103053766813) (lf 990866691188293640) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905641238745) (lf 1044909887320457224) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736230924) (lf 94568939421740) (lf 972875381952970802) (lf 85837127663781805736230924)) (node (lf 12953567392) (lf 100067101294636) (lf 12953567392) (lf 12953567392)) (node (lf 15906709733) (lf 909817291058266148) (lf 15906709733) (lf 15906709733)) (node (lf 2105567) (lf 7969939272735994298380) (lf 2105567) (lf 2105567)))) (node (node (node (lf 882795696314450053) (lf 3211559) (lf 108862657576996) (lf 882795696314450053)) (node (lf 96218610196615) (lf 6862891436130552741904) (lf 9003002015344788996178) (lf 96218610196615)) (node (lf 62128917192783) (lf 9150449853951027707962) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 129757338239032) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537279629) (lf 3162451) (lf 1062940778772758566) (lf 10537279629)) (node (lf 59927477723149) (lf 8264898035527627112476) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526963769431) (lf 138554572243056) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250681428) (lf 6272523563778688778248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3691175955) (lf 3391869) (lf 108864805060676) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 8855211866882985787432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 882810539720867852) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980599019) (lf 90169349013516) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 927841589735833654) (lf 972885277557686328) (lf 188431)) (node (lf 1459221259480481796) (lf 119858310889516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 1004400584578973734) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 945847186716147732) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3195187) (lf 945846087204667428) (lf 11208417415)) (node (lf 31338833174537) (lf 6420241635954756255760) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 12885590080) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194343) (lf 1004421477313478724) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3539291) (lf 108863060230186) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 819740899725983772) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 1135030259721961556) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986896951) (lf 738665111048454152) (lf 7986896951) (lf 7986896951))) (node (node (lf 14496743560) (lf 864780748316999696) (lf 134153707094086) (lf 14496743560)) (node (lf 138001260109995) (lf 9150422822457658785832) (lf 138001260109995) (lf 138001260109995)) (node (lf 827459) (lf 122606552645652) (lf 827459) (lf 827459)) (node (lf 114852675792889672658419772) (lf 7969759128750899150860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564815) (lf 13087801408) (lf 1098999263142838328) (lf 1564815)) (node (lf 963883583311200390) (lf 100067235512366) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196222757368004648) (lf 1044928579018416170) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17248821441) (lf 4026990612) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 972892974139195412) (lf 1597573)) (node (lf 319523) (lf 963883583041880142) (lf 972885277557784644) (lf 319523)) (node (lf 15906611403) (lf 9150666020136072118318) (lf 15906611403) (lf 15906611403)) (node (lf 16040960235) (lf 14094426194) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3506497) (lf 1044925280483409956) (lf 5033271307)) (node (lf 58827026571307) (lf 117657408552976) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 9298239982621621616704) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837160) (lf 1044946171204460618) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389081661512712200) (lf 3260777) (lf 11946033202) (lf 10035389081661512712200)) (node (lf 16308986035) (lf 119857237147676) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 738665112055087112) (lf 68725987057749) (lf 68725987057749)) (node (lf 66527500640313) (lf 115457848393736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025429) (lf 1134996726765027356) (lf 129756868477016) (lf 33537051025429)) (node (lf 516151) (lf 9150593959243499175976) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 860280998322323492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 76971183144972) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 11611185285) (lf 1008923975214694486) (lf 9003074065242245660740) (lf 11611185285)) (node (lf 61028331806791) (lf 138550679928886) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429734148749317144620) (lf 16375513183) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652990688889487364) (lf 3195211) (lf 107763280150566) (lf 9887652990688889487364)) (node (lf 8633913990596238000266) (lf 8265123208911926280208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441649815) (lf 123159664394326) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 990910671653404760) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 3277173) (lf 15838576696) (lf 14161240211)) (node (lf 31339772796951) (lf 8855419025868775440412) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353181) (lf 1099000913752653832) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410315284696) (lf 9002956938666584981512) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 990879889489084556) (lf 981891932693938220) (lf 8707836078174203740210) (lf 990879889489084556)) (node (lf 1597507) (lf 102266124582956) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 945846088077295652) (lf 16443613413) (lf 16443613413)) (node (lf 2056415) (lf 8707836057283482812428) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 118758262374436) (lf 2617319431)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 9003056061838852423768) (lf 100617059360903)) (node (lf 1513271053890756686) (lf 131953878499386) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 129749620613180) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 3359063) (lf 7748515307749944885286) (lf 11610988677)) (node (lf 130303739125925) (lf 774704903452196892) (lf 130303739125925) (lf 130303739125925)) (node (lf 1549304248486510676) (lf 1117005965339295822) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139104933028083) (lf 7748263089678137262088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1499287) (lf 3359103) (lf 118760409858116) (lf 1499287)) (node (lf 66524816023593) (lf 95668786282536) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095471648) (lf 1004411577950584844) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16846315707) (lf 738667310071709708) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 1008906383028650038) (lf 972888576092618808) (lf 1319067)) (node (lf 125357547602052) (lf 138550008840236) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 1004421475300212774) (lf 16040911015) (lf 16040911015)) (node (lf 8657969249) (lf 11945787412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122313) (lf 3424567) (lf 90165322678308) (lf 1122313)) (node (lf 57728185999397) (lf 774698306382430224) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089988771729391762) (lf 131954281152576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040943791) (lf 1044942872669577284) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3293533) (lf 127554758180906) (lf 11745222795)) (node (lf 131403384938639) (lf 102265050841116) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 9298140915524447191126) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 8560027915313891016712) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 107212048072720) (lf 127556905664586) (lf 1946378251)) (node (lf 1126004372998078618) (lf 8265006128515753967656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 1826836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792886373586534460) (lf 107761535320076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 688163) (lf 107757508788284) (lf 4362346525)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1564728) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 120952453529620) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 107757508788244) (lf 90117)) (node (lf 1319069) (lf 15033720928) (lf 120952453726268) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 11677630510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 13154115652) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1188972292462395396) (lf 3326265) (lf 8560172045895129923620) (lf 1188972292462395396)) (node (lf 128104447402149) (lf 100065222246416) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933972369429) (lf 981890277923520576) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 909835982755938374) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 909820588183748650) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 9297996768450533867548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 9298167939321234718810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 747672308961034248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1080953530431176720) (lf 14764703824) (lf 10537361555)) (node (lf 68723839311931) (lf 119858042454056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 122608834625556) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 118756651761676) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3490065) (lf 1044953867785797652) (lf 1204363)) (node (lf 1400995) (lf 1080977167783411747) (lf 8117513256112264724548) (lf 1400995)) (node (lf 15906414733) (lf 105565330604086) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 14967046232) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3227973) (lf 8560262117887677497380) (lf 13624254603)) (node (lf 96218878664843) (lf 138548129792016) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 123159127523406) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663525096) (lf 120959097602128) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87970662170764) (lf 3244397) (lf 129754318340146) (lf 87970662170764)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839366271999406669852) (lf 891817738707189768) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445145505848) (lf 134149546344456) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569877) (lf 13087604776) (lf 129757942218856) (lf 51131384569877)) (node (lf 1564847) (lf 95669054717996) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1004400584444756004) (lf 7047258149) (lf 7047258149)) (node (lf 974959) (lf 7969876222341210996748) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 30239724216359) (lf 1080987066810892384) (lf 1044953867785797712) (lf 30239724216359)) (node (lf 131405532717199) (lf 8043744286519220420662) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 1004413779524010034) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940491) (lf 3359055) (lf 127554489745446) (lf 9731940491)) (node (lf 59926403964965) (lf 9298239956233342550032) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191327264458147414166) (lf 131956025983066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 1062970465587028060) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243008891726479364) (lf 3424633) (lf 655420) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 9298275991627431346204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 860280996711710732) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 9003056017858387312648) (lf 8389615707) (lf 8389615707))) (node (node (lf 270363) (lf 107214061338670) (lf 115454224334904) (lf 270363)) (node (lf 1614019) (lf 864785692092792876) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1044925280483532836) (lf 15369543845) (lf 15369543845)) (node (lf 1958111) (lf 90165322481684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7305712384087305895972) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 8265105217603160948794) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 107764957970500) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3211609) (lf 9002956955159259398182) (lf 1140973575)) (node (lf 1062944631225090188) (lf 7084333436405832597532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950553) (lf 9150666037728258162766) (lf 16711950553) (lf 16711950553)) (node (lf 16712114405) (lf 74770817384456) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 3539327) (lf 111063962566726) (lf 14429642887)) (node (lf 33539064487979) (lf 7896026211044618059816) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 990868890211549196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072701) (lf 7969741114352389636108) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 981886984287633466) (lf 972892974139195448) (lf 1269911)) (node (lf 12027664488512300269574) (lf 1116987273641623596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1004400584847409194) (lf 1908841) (lf 1908841)) (node (lf 17249050849) (lf 655380) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3260681) (lf 1044942872669356052) (lf 155655)) (node (lf 1319057) (lf 16644595832) (lf 990910671452045372) (lf 1319057)) (node (lf 15772377291) (lf 131953073193006) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621449384) (lf 14966898758) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11342520455) (lf 3522875) (lf 8117459195324550135844) (lf 11342520455)) (node (lf 127554691580068) (lf 105562780467216) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135158341) (lf 1135012667535818816) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242088) (lf 1062958370959122502) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 3539297) (lf 7969885246033140170794) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 8265006121918684200988) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 8560054936911655288840) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627475) (lf 13087506460) (lf 118761349382226) (lf 12550627475)) (node (lf 35738221912093) (lf 138549740404776) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 115455096930324) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975724) (lf 134149814779916) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3227925) (lf 1098999263142838292) (lf 1597587)) (node (lf 10773348923201055662114) (lf 117660831105108) (lf 8560262135479863541828) (lf 10773348923201055662114)) (node (lf 129755929673868) (lf 113261912113206) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224444023324234301610) (lf 15570821224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3162439) (lf 8707908128071660404772) (lf 13624369291)) (node (lf 102816082649227) (lf 963849490866536464) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366625961301253300994070) (lf 14362001492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679219) (lf 1004421478253002834) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 3285391) (lf 13288128568) (lf 1543675923)) (node (lf 16376021156) (lf 1008892084881096732) (lf 16376021156) (lf 16376021156)) (node (lf 139103322218715) (lf 105012487913480) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905775456473) (lf 8117369107938839773192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280084) (lf 878304193461829676) (lf 990889780730855474) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 9297942734051098345516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 891802892548751396) (lf 7852564549) (lf 7852564549)) (node (lf 2105595) (lf 972854491232206860) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11006312484) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1117024662070427760) (lf 8560262143176444936274) (lf 88859811084653856798556166)) (node (lf 1071978770998050958) (lf 864793388674187322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906726061) (lf 107764957872184) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321394720901) (lf 3244369) (lf 8560090982201348735014) (lf 86321394720901)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 630578715964833800) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 15570108476) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 7600833269868454576168) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827031) (lf 1004400582834143244) (lf 1827031) (lf 1827031)) (node (lf 8255266875) (lf 882782497342128140) (lf 8255266875) (lf 8255266875))) (node (node (lf 221207) (lf 12214255651) (lf 129749620326456) (lf 221207)) (node (lf 1613893) (lf 113261241024556) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1099000915631702052) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 1098968476816801812) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 891802890870915108) (lf 13355786375)) (node (lf 31338833174565) (lf 8264898028930557345808) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 9298239979323086733370) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927759) (lf 1004418178778546244) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154239495) (lf 3391835) (lf 11408965674) (lf 3154239495)) (node (lf 25841409253391) (lf 6863008536317934354460) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694859) (lf 1008926169741606996) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147495) (lf 90169080578056) (lf 8121147495) (lf 8121147495))) (node (node (lf 10738647176) (lf 774708755769425936) (lf 120959567364166) (lf 10738647176)) (node (lf 94905178124558541550665754) (lf 7084387486198430908456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1099000914021089292) (lf 843877) (lf 843877)) (node (lf 68727329235005) (lf 7231889365801174908940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 12885426211) (lf 1098993765584617528) (lf 1237135)) (node (lf 118211393151111) (lf 9298140892434703007788) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 105014769614890) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018049) (lf 15570108436) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 118753162035220) (lf 1138821)) (node (lf 15100813457) (lf 113260637093966) (lf 7969885260326791331908) (lf 15100813457)) (node (lf 14832722117) (lf 1116988373153251374) (lf 14832722117) (lf 14832722117)) (node (lf 7315742795) (lf 655423) (lf 7315742795) (lf 7315742795))) (node (node (lf 756683911430455428) (lf 3408193) (lf 8560199067492894195748) (lf 756683911430455428)) (node (lf 127554691563656) (lf 8855301925681393827856) (lf 127554691563656) (lf 127554691563656)) (node (lf 64327672078421) (lf 8855446067257749012544) (lf 64327672078421) (lf 64327672078421)) (node (lf 13577380161132188991568) (lf 1004418179181199434) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389073414974177288) (lf 3309923) (lf 11945836594) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 113260167282716) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 860264503768612872) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528306077753) (lf 107761266884616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 963859940924637212) (lf 134154512400466) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 1116985074618368040) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 129749620613140) (lf 1990851) (lf 1990851)) (node (lf 1153060609204256988) (lf 990868890009927692) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 6567788577942053109796) (lf 1409359877)) (node (lf 11611218085) (lf 131954482479188) (lf 9003002007648207601732) (lf 11611218085)) (node (lf 1695823) (lf 123157516910646) (lf 1695823) (lf 1695823)) (node (lf 62129722662957) (lf 15838576735) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 15944059559941) (lf 3293511) (lf 97867675353126) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 1116971880478834704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804250415315) (lf 16643981396) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 1062972121699680338) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 3506545) (lf 14496235576) (lf 12013723795)) (node (lf 1999012) (lf 8043744272225569259548) (lf 1999012) (lf 1999012)) (node (lf 16980386013) (lf 1044909887320743944) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185305) (lf 9002902895471056437256) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572230797) (lf 107213927120940) (lf 7969876243231931924530) (lf 121506572230797)) (node (lf 140750441922720) (lf 819749695819005996) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 1004413778584485924) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 8117513225325939146764) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3227943) (lf 111061680865316) (lf 1105927)) (node (lf 127005338443943) (lf 85771570872336) (lf 8707908153360427843666) (lf 127005338443943)) (node (lf 53331750412305) (lf 9298023806540972556346) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 107764957872188) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 3195219) (lf 91264834306086) (lf 11611021453)) (node (lf 11068532865973856059404) (lf 9150341751067296202780) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526963769429) (lf 138555109113976) (lf 66526963769429) (lf 66526963769429)) (node (lf 13724918087124272316500) (lf 76974940848136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 3416479) (lf 111063828348996) (lf 5838921751)) (node (lf 35737953558569) (lf 9150359772062875484200) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095537232) (lf 882782499154460684) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980599003) (lf 738667308461096972) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 927848737836482614) (lf 990899676335603768) (lf 778263)) (node (lf 11953940565910645915652) (lf 123156845821996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 972868784883023892) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 1044925280483213348) (lf 13355901063)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092909203) (lf 117660629778496) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194319) (lf 990899682979577924) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3178845) (lf 11409162282) (lf 9731956871)) (node (lf 96218744414351) (lf 9150404801462079504412) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 1117024657037197396) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 7748371176069194350600) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994446984) (lf 13087408144) (lf 13556645962) (lf 118757994446984)) (node (lf 138001260109979) (lf 9297996775047603634216) (lf 138001260109979) (lf 138001260109979)) (node (lf 827427) (lf 122606686879764) (lf 827427) (lf 827427)) (node (lf 114852675792889672658288700) (lf 97865930522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826959) (lf 963875884313002048) (lf 1062977062656868408) (lf 1826959)) (node (lf 1035941177349128326) (lf 8855256906177794457646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 1099000916034355242) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482761497348356702400) (lf 107756703383572) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 990907372917112852) (lf 1138823)) (node (lf 352291) (lf 981897979403911246) (lf 990899676335702084) (lf 352291)) (node (lf 14832722061) (lf 9298276001523035996206) (lf 14832722061) (lf 14832722061)) (node (lf 16846266603) (lf 14093639762) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3522881) (lf 7969939285930133831716) (lf 5033517067)) (node (lf 58827831894059) (lf 119856431841296) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610133) (lf 9298276011418640646208) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 1062960569982378058) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724190736521) (lf 3309929) (lf 115460666966066) (lf 79724190736521)) (node (lf 16308920467) (lf 123155772080156) (lf 16308920467) (lf 16308920467)) (node (lf 53332555767837) (lf 860280996443275272) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943320) (lf 118756383326216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143888187405) (lf 774711505823563816) (lf 134154915053656) (lf 18143888187405)) (node (lf 516143) (lf 9298275998224501112872) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004396186398179364) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 972854491232043020) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 15369347237) (lf 1008923977362178134) (lf 8560262136579375169606) (lf 15369347237)) (node (lf 100949364644900102929465358) (lf 927841584434233398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314407980) (lf 16376389748) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605194) (lf 3244363) (lf 11140726822) (lf 9887652997286160605194)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 1044953867785855064) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 3309941) (lf 16375513144) (lf 14161436819)) (node (lf 65424767508531) (lf 9298140883638609985564) (lf 65424767508531) (lf 65424767508531)) (node (lf 1135030266232520860) (lf 76972189450252) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1121531563521933528) (lf 8560262102494514708488) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120957017759898) (lf 1135001675037114412) (lf 8560280139982768406578) (lf 120957017759898)) (node (lf 565315) (lf 837764094328520748) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1004418176631062564) (lf 15906676933) (lf 15906676933)) (node (lf 2056383) (lf 9002983962463372509196) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3424553) (lf 120957285662756) (lf 4764803079)) (node (lf 127005875364007) (lf 8264843985735028801552) (lf 9003056064037875679324) (lf 127005875364007)) (node (lf 1513262256791076880) (lf 136351925076026) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104127590573) (lf 891820491177246788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 3408215) (lf 7969876236634862157862) (lf 11611119757)) (node (lf 130303739125901) (lf 8043555121041219354652) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956297300) (lf 1135020364117213262) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16712114419) (lf 8559919828922833928200) (lf 16712114419) (lf 16712114419))) (node (node (lf 1761431) (lf 3383707) (lf 120959433146436) (lf 1761431)) (node (lf 1405158271937331240) (lf 6863008542915004121128) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 106390194929471083827036192) (lf 909832137485139980) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16846250203) (lf 7969732107153134878732) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 13087752250) (lf 1044946171204288568) (lf 1319063)) (node (lf 1630279) (lf 927836086876094508) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1044957720237375526) (lf 16577781959) (lf 16577781959)) (node (lf 8657969217) (lf 458772) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541129293831) (lf 3178809) (lf 972867685371576356) (lf 22541129293831)) (node (lf 57727112224777) (lf 9150359758868735950864) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970752647314) (lf 136352327729216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16040911055) (lf 1062957277017636932) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3342685) (lf 129753781469226) (lf 13892706443)) (node (lf 855780147877691534) (lf 837755298235498524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407855819) (lf 8855446079352376918102) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 8707601867903835865096) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 963859940119330832) (lf 129755928952906) (lf 3959660571)) (node (lf 1126004372998013082) (lf 9298023796645367906344) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 6375800852) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 108861046964236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830173) (lf 1597524) (lf 990899676335603772) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 864786791604420654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789388457) (lf 1826872) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227907) (lf 134148203675668) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 945863679390810132) (lf 155653)) (node (lf 10805813393) (lf 15033983072) (lf 972892974139195452) (lf 10805813393)) (node (lf 14698537163) (lf 117659421818926) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 14966882372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1188972292932182022) (lf 3359035) (lf 8707745998485074772004) (lf 1188972292932182022)) (node (lf 128104447402121) (lf 819734302656217104) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 1008911876090396736) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946281) (lf 122608834707526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3473761) (lf 93463857561642) (lf 1187857)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 9298239996915272777818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 7969741112153366380552) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1134996725959720976) (lf 15570108496) (lf 10537361547)) (node (lf 33539064438813) (lf 123156577386536) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 111057050353684) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 120955675049996) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3522833) (lf 1062968266563715092) (lf 1335435)) (node (lf 1466531) (lf 1080977171206242382) (lf 8560235113882099269700) (lf 1466531)) (node (lf 15906611341) (lf 864791189650931766) (lf 15906611341) (lf 15906611341)) (node (lf 16846250187) (lf 14765514844) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3260741) (lf 8707836070477622345764) (lf 11476787339)) (node (lf 129204361732267) (lf 927820693713305616) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 131955220676686) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 134153237332048) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 3260781) (lf 134152364916786) (lf 87970662170760)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 1004411577682149384) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955257345633878072) (lf 7305712368694143107080) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384569869) (lf 107213658685480) (lf 134155988795496) (lf 51131384569869)) (node (lf 1581121) (lf 783720898799976492) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 882810541331480612) (lf 7852630117) (lf 7852630117)) (node (lf 974943) (lf 8707745985290935238668) (lf 974943) (lf 974943)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 765702101975515172) (lf 9463472261)) (node (lf 56628540203047) (lf 1080987068958376032) (lf 1044956066809086032) (lf 56628540203047)) (node (lf 131405532684431) (lf 9150593966940080570422) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 122607492530226) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049483) (lf 3490127) (lf 129753513033766) (lf 95118293049483)) (node (lf 33538124898317) (lf 6346436651858344083484) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798002144061571222) (lf 136354072559706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1099000919389798492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 14093533244) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 6715389554328785485864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 12818939916) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 738667307118788620) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 963877534318641198) (lf 118753161871416) (lf 270359)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1062954526426628132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1958079) (lf 945846087204503572) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 7748434241857140441124) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 8855446063959214129210) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211023) (lf 122608700489796) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3227993) (lf 8560262118987189125158) (lf 3154255887)) (node (lf 129753983303820) (lf 95667980976156) (lf 129753983303820) (lf 129753983303820)) (node (lf 136354476007638) (lf 9298239990318203011150) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980549861) (lf 882780298318872584) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429905047) (lf 13086916643) (lf 13288210502) (lf 14429905047)) (node (lf 32439015923739) (lf 8264961092519480180776) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 1044912086343999500) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727732084845) (lf 8560036924712169029644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 1008908582051905594) (lf 990907372917112888) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1135001672419541036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 122606955462698) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050817) (lf 14093533204) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 1062957271447273492) (lf 155659)) (node (lf 1581217) (lf 16912449571) (lf 1044953867785797692) (lf 1581217)) (node (lf 14698504331) (lf 136351119769646) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 13557555274) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3309885) (lf 8707755005684329529380) (lf 9731907717)) (node (lf 1044928033423917192) (lf 7600923328666862616592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 46734814781461) (lf 8043744292016778559552) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992464) (lf 1099000917913403462) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44532435656717) (lf 3162467) (lf 8707755008982864412714) (lf 44532435656717)) (node (lf 11289920813158002606098) (lf 8855301932278463594524) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 122606552866852) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440295481) (lf 8707628889501600137224) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 120960372670546) (lf 14698111123)) (node (lf 68723839311917) (lf 8265069178910537269288) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 122609640030228) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 76969840934924) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1099005860212703252) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 119859854393428) (lf 8707836088069808390212) (lf 88255274378863047984037892)) (node (lf 129757137682572) (lf 12214501430) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941613) (lf 15570108511) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3211591) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 129205167055019) (lf 981863889644453904) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151126) (lf 14630469716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896979) (lf 1004423677276291154) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 3375473) (lf 13556596792) (lf 3422724115)) (node (lf 1999026) (lf 1080949679992766492) (lf 1999026) (lf 1999026)) (node (lf 16980353243) (lf 1004418174752014344) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283625) (lf 8560090965708674318344) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 11544059948) (lf 1044932977064607794) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 6863008545114027376684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 1004411579561197604) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 990868890010124300) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 11006345252) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 8707836095766389784658) (lf 88859811120682653817520134)) (node (lf 1071978770998018190) (lf 8265006138411358617658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091621) (lf 122608700391480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743109) (lf 3260753) (lf 91264834273318) (lf 95117487743109)) (node (lf 59927477723173) (lf 92369446043676) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332287348821) (lf 138553498501216) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867109) (lf 6051162634893771505672) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243039678521843716) (lf 3219847) (lf 15838576700) (lf 1243039678521843716)) (node (lf 1107989974220161174) (lf 774711500521963560) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 105012756152332) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 76971182817292) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 12214362166) (lf 134148203708472) (lf 221199)) (node (lf 1459221260487139394) (lf 11543412780) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 12819152934) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 11140382740) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 909817289648832548) (lf 11208351879)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 9298276008120105762874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449731119) (lf 972885284470063172) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3440987) (lf 11408998442) (lf 5301723143)) (node (lf 11142328850567594852390) (lf 7084369465202851627036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104576584825608357357961242) (lf 1135026961187029076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 7231862342004387381256) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994446984) (lf 819744752043212816) (lf 127556637229126) (lf 118757994446984)) (node (lf 94905178124558541550600218) (lf 102265856147496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 105014366601236) (lf 876645) (lf 876645)) (node (lf 68726792364093) (lf 7305676342096147333132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 12886237248) (lf 1044956066809086008) (lf 1564823)) (node (lf 127007486173319) (lf 9298167914032467279916) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820840) (lf 1004418177033715754) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17248952545) (lf 15838576660) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 120952453726228) (lf 1204357)) (node (lf 15101075617) (lf 113262784577614) (lf 8560199085085080240196) (lf 15101075617)) (node (lf 15906463941) (lf 1135002771931168814) (lf 15906463941) (lf 15906463941)) (node (lf 7315742763) (lf 1564752) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3440961) (lf 972867685371740196) (lf 1138699)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 9150593972437638709312) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107241) (lf 972888576562495562) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 3178857) (lf 11945869362) (lf 10035389081661512728588)) (node (lf 16308953267) (lf 10469670940) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 630578720997998600) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528305946681) (lf 111059801817096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 120960775323736) (lf 8043618171440365453450)) (node (lf 532543) (lf 8265123222106065813544) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 134155384815636) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 1044912086343680012) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 747687701855387684) (lf 2483101701)) (node (lf 11342749829) (lf 136352529055828) (lf 8707908145663846449220) (lf 11342749829)) (node (lf 44535523139655) (lf 131953610063926) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 15839518828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3342663) (lf 11140530214) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 1134986279256752144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441748119) (lf 16912449620) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846332147) (lf 1098993770618060882) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 3539313) (lf 14764703800) (lf 14161207443)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1062954524547579912) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360920) (lf 8117513223126915891208) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506840682637) (lf 963864889196724268) (lf 8560235103986494619698) (lf 121506840682637)) (node (lf 140750441922720) (lf 9150404810258172526636) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241477) (lf 105014366961700) (lf 15638241477) (lf 15638241477)) (node (lf 2056439) (lf 9002956940865608237068) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 11006509092) (lf 1006706695)) (node (lf 100616656707719) (lf 7600761199080276983824) (lf 9003056058540317540434) (lf 100616656707719)) (node (lf 62127843434513) (lf 12482936890) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 122609640030268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049477) (lf 3227987) (lf 972868784883204134) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 9297915703657241051164) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12691900407449987498068) (lf 1008919572671791182) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 13724936101522781798484) (lf 630578718380752904) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237139) (lf 3441021) (lf 13153992772) (lf 1237139)) (node (lf 66524816023607) (lf 9297933724652820332584) (lf 66524816023607) (lf 66524816023607)) (node (lf 106389051217826615441096736) (lf 891817738975625228) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980598971) (lf 7231862344203410636812) (lf 16980598971) (lf 16980598971))) (node (node (lf 778255) (lf 107214598209590) (lf 1098986069003108408) (lf 778255)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1004411579695415334) (lf 15638257831) (lf 15638257831)) (node (lf 8658034785) (lf 1098969576328445972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 1062939679261130788) (lf 13356032135)) (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954113218) (lf 119859653066816) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194287) (lf 990899676537126980) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3244381) (lf 118758665027626) (lf 11745239183)) (node (lf 131403384971431) (lf 9297978754052024352796) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 8265123247394833252438) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 7969732104954111623176) (lf 16712130803) (lf 16712130803))) (node (node (lf 14496825480) (lf 927831143100301328) (lf 118760812511306) (lf 14496825480)) (node (lf 855786745484361882) (lf 105564391079976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 1564692) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 9395699724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 1008911880586788928) (lf 1099005860212703288) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 102266258800686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 12819251250) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 115454224302100) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 1044950569250865172) (lf 1204359)) (node (lf 417827) (lf 981897981551394894) (lf 1062957271447371844) (lf 417827)) (node (lf 15906463885) (lf 7084387493895012302902) (lf 15906463885) (lf 15906463885)) (node (lf 15906726091) (lf 14966997074) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3547567) (lf 8117513238520078680100) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 13825114190) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124990184) (lf 1099000918181838922) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 88520417976457) (lf 3342697) (lf 118759201898546) (lf 88520417976457)) (node (lf 102816619585683) (lf 131951865233436) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 12818907144) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 120955406614536) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477269) (lf 11274616867) (lf 127558113624156) (lf 33537319477269)) (node (lf 1581247) (lf 6715398563727063498796) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 12819136548) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 1044912086343712780) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 93469494558756) (lf 4630618117)) (node (lf 15369281669) (lf 1080981569252753494) (lf 8707836091368343273546) (lf 15369281669)) (node (lf 100949364644900102929432590) (lf 1008906378532257846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590572) (lf 122607492333618) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 115459861659686) (lf 9887652997285959254020)) (node (lf 1417261) (lf 9150593946049359642640) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 136353804124246) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 1062968266563772504) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788618670227) (lf 3342709) (lf 13153894460) (lf 945853788618670227)) (node (lf 31339772698647) (lf 8855446047466539712540) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186392) (lf 8707836055084459556872) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 990879889489084556) (lf 878301994572759086) (lf 107756703416376) (lf 990879889489084556)) (node (lf 581699) (lf 9150422824656682041388) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 972867685841567780) (lf 15906676901) (lf 15906676901)) (node (lf 2023663) (lf 9003001976861882023948) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 127554355527716) (lf 4764852231)) (node (lf 127005875298439) (lf 8855139796094808195088) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271052884099088) (lf 138550948364346) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 15906676909) (lf 1004411581708681284) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 9002893904764476096550) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930391) (lf 8265105228598277226574) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549875) (lf 8707493781512778776584) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159251) (lf 3408255) (lf 127556503011396) (lf 12282159251)) (node (lf 1405189058262908968) (lf 7084369471799921393704) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 141302345474265) (lf 105012756348940) (lf 141302345474265) (lf 141302345474265)) (node (lf 16846250171) (lf 9002749775282748817420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 927843788759089210) (lf 1098989367538040888) (lf 1319055)) (node (lf 56630687948871) (lf 963864884029325356) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927)) (node (lf 8657838145) (lf 491540) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061023700435124228) (lf 3211577) (lf 990882084149493796) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 95667175669776) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 138551351017536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911023) (lf 1062957271447494724) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3318163) (lf 134151828045866) (lf 11745222791)) (node (lf 1071961176664260774) (lf 8264979100320919928860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 981874338628845584) (lf 134153975529546) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 113260972589096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 107764957872148) (lf 1925349) (lf 1925349)) (node (lf 139105067245789) (lf 111060070252556) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346513) (lf 14362001443) (lf 1098986069003108412) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 8855301942174068244526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835899561) (lf 1564732) (lf 136904835899561) (lf 136904835899561)) (node (lf 3285391) (lf 5369200660) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 972885277557686292) (lf 548869)) (node (lf 12953329821) (lf 16107462768) (lf 1044950569250865212) (lf 12953329821)) (node (lf 15772278987) (lf 119858445107246) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 13289119814) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1188972292932182020) (lf 3391803) (lf 9002893903664964468772) (lf 1188972292932182020)) (node (lf 128104447385737) (lf 9150404794865009737744) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327672045651) (lf 1080969471202066496) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695761) (lf 1004418178912763974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 3490145) (lf 972870983906459690) (lf 44531361898509)) (node (lf 32439284424723) (lf 864776895999770652) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 9150666047623862812768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 8707610875103090622472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 15838576720) (lf 12550643867)) (node (lf 68723570860077) (lf 131952670539816) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 12818448404) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 127552744914956) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3178773) (lf 1098997064119549972) (lf 1597579)) (node (lf 1351717) (lf 1135020366734786638) (lf 8707809066472044118084) (lf 1351717)) (node (lf 129757137682628) (lf 8265006136212335362102) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846250155) (lf 14764728412) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3293509) (lf 8560280132286187012132) (lf 13624270987)) (node (lf 102815948431499) (lf 9150512881256066826256) (lf 102815948431499) (lf 102815948431499)) (node (lf 48934106587207) (lf 136353267253326) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255348851) (lf 134155384815696) (lf 8255348851) (lf 8255348851))) (node (node (lf 87970662154376) (lf 3309933) (lf 491576) (lf 87970662154376)) (node (lf 16443138213) (lf 8855364982673246896156) (lf 16443138213) (lf 16443138213)) (node (lf 12839492374438441811996) (lf 909832137216704520) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905775554793) (lf 7748434226463977652232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85835946946058649289785356) (lf 819749701120606252) (lf 134156257230956) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 8264925065921484406828) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1004410480049553444) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 8707754992490189996044) (lf 909407) (lf 909407)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 7969759141945038684196) (lf 11074084997)) (node (lf 56628540137479) (lf 1117015865977405536) (lf 1099008059235991632) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 9298276005921082507318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484331) (lf 1062972119552196658) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3178833) (lf 134151559610406) (lf 10537246859)) (node (lf 59927477723179) (lf 6715371533333206204444) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061472918) (lf 138553095848026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 1062977062656868447) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678521843730) (lf 3506553) (lf 14496235580) (lf 1243039678521843730)) (node (lf 135801968418983) (lf 7084324435803647606824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 9396019212) (lf 1843423) (lf 1843423)) (node (lf 8255332443) (lf 9395404812) (lf 8255332443) (lf 8255332443))) (node (node (lf 270351) (lf 981891932828155950) (lf 120952453562424) (lf 270351)) (node (lf 1663171) (lf 9150449846254446313516) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062939679261450276) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 972867685371379732) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 8117369123332002562084) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7600815242275805528080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 9150593969139103825978) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210991) (lf 945863686705791044) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3277145) (lf 8707836071577133973542) (lf 5301739535)) (node (lf 129753983254668) (lf 8855220867485170778140) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 981902372551442516) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863588) (lf 1062924286098046984) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14563860617) (lf 119859854393379) (lf 115462009143366) (lf 14563860617)) (node (lf 67623924949035) (lf 8855256902879259574312) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 1062954524816015372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329366109) (lf 93467883945996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 1044950569250865208) (lf 1564827)) (node (lf 12027736550504384708614) (lf 8265105209906579554348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 882810541734133802) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018097) (lf 14496235540) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1098986069003108372) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 16912449603) (lf 1098997064119550012) (lf 1843361)) (node (lf 129207314800843) (lf 138550143057966) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 13556768842) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 3350935) (lf 9002902910864219226148) (lf 11342520453)) (node (lf 1044928033423917192) (lf 864770298930003984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135158293) (lf 8265105220901695832128) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242064) (lf 111063492853834) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035172900632860393480) (lf 3228003) (lf 8117540263416377835562) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 9150449837458353291292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440164409) (lf 9127264264) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 127557442535506) (lf 12550627467)) (node (lf 68723839311901) (lf 8855364989270316662824) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 120952655151124) (lf 1925315) (lf 1925315)) (node (lf 1153060609606910172) (lf 882782497342423052) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1089541) (lf 3293461) (lf 6272640672762163413028) (lf 1089541)) (node (lf 10773348921001831055364) (lf 123158389325908) (lf 9002983993249698086980) (lf 10773348921001831055364)) (node (lf 1062970471896088716) (lf 117659958689846) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722712109) (lf 15571083368) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1155085) (lf 3227975) (lf 9003074047650059616292) (lf 1155085)) (node (lf 129204361715851) (lf 1008885487811330064) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215052822) (lf 15033172052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332435) (lf 1044950569250971730) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 3457393) (lf 655416) (lf 5570207763)) (node (lf 16376021156) (lf 1116978477548601372) (lf 16376021156) (lf 16376021156)) (node (lf 14832853149) (lf 972852292678778888) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283609) (lf 1062924286098341896) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 97861904072754) (lf 85837127663780156267462668)) (node (lf 11806492703664705568800) (lf 7084369473998944649260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 909832139095752740) (lf 6778560549) (lf 6778560549)) (node (lf 2105583) (lf 1098955282677628940) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 107763145932836) (lf 13221798021)) (node (lf 100617059377319) (lf 6420169578360718196752) (lf 9002984000946279481426) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 122609640030264) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 3342673) (lf 1044926379994841126) (lf 9731940485)) (node (lf 59926403915789) (lf 756690504942682140) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 6124949611188743929864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 3375485) (lf 16375513148) (lf 1237015)) (node (lf 1107989974220062870) (lf 8264916056523206393896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 122604942196748) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 6125057699778824273932) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 13087719478) (lf 945863679390810168) (lf 778267)) (node (lf 1459212463387459588) (lf 117659287601196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040927463) (lf 14966636582) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 882796790993436692) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 90165322645540) (lf 13355835527)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 113262583201856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194347) (lf 972885278027612228) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3490139) (lf 107763548586026) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 100066027552796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 1080987063388209236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447))) (node (node (lf 14496825494) (lf 837759150552727568) (lf 129755660517446) (lf 14496825494)) (node (lf 102816351084699) (lf 8264979106917989695528) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 90166329114644) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419804) (lf 765688907835981836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826967) (lf 12885450816) (lf 1062970465587003448) (lf 1826967)) (node (lf 1035945575865442498) (lf 6863008546213539004462) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 990885382885965866) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17248952513) (lf 16375513108) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 134148203872276) (lf 1335429)) (node (lf 303139) (lf 963883580894396494) (lf 945863679390908484) (lf 303139)) (node (lf 13624713357) (lf 9150566940944269787182) (lf 13624713357) (lf 13624713357)) (node (lf 7181262891) (lf 778320) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3473729) (lf 990882084149657636) (lf 2885787659)) (node (lf 32438747504683) (lf 9664364560) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610181) (lf 9298167925027583557696) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 990902975072010314) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 107764085456946) (lf 10035389081661512728584)) (node (lf 12550824083) (lf 117658213859356) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 74773166194696) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621024345) (lf 9127460872) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1286173) (lf 981891931620196380) (lf 127557845188696) (lf 1286173)) (node (lf 516155) (lf 8855446054063609479208) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1004393987374891044) (lf 1597603) (lf 1597603)) (node (lf 1056887) (lf 1062926485121597452) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 747687703466000420) (lf 4630585349)) (node (lf 15369314469) (lf 981902379597906006) (lf 9003056050843736145988) (lf 15369314469)) (node (lf 61028331806795) (lf 136351656640566) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314408036) (lf 16376127604) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3162443) (lf 11140562982) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 8265105194513416765456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415303) (lf 119861129461846) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 3178869) (lf 15570108472) (lf 12013756563)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 1062924286098661384) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 8707809033486695284744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971467575436) (lf 981879287706239020) (lf 8560262125584258891826) (lf 87971467575436)) (node (lf 140750441922720) (lf 7084387488397454164012) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241445) (lf 945860936114782244) (lf 15638241445) (lf 15638241445)) (node (lf 2056431) (lf 8117540246923703418892) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 115459727441956) (lf 1543577607)) (node (lf 127005875314855) (lf 702640712344371216) (lf 8707854113463434182744) (lf 127005875314855)) (node (lf 62128917192721) (lf 123157785346106) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 127550328922172) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246853) (lf 3277139) (lf 1044926379994873894) (lf 10537246853)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1549291054346977364) (lf 1080977167783460942) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13724936103172250566740) (lf 7305541231908302716936) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237127) (lf 3539325) (lf 115461874925636) (lf 1237127)) (node (lf 66524279136297) (lf 6715398561528040243240) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 891789698409218060) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846315739) (lf 7305649320498383061004) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 945866977925742648) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 136350985551916) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 8658034753) (lf 11408850964) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 1098968476816965668) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 94567664025616) (lf 31338833158153) (lf 31338833158153)) (node (lf 981902380672499858) (lf 123158187999296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3277149) (lf 120957688315946) (lf 13892722831)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 9150566962934502342742) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130791) (lf 8117306057544056471560) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 89619862028304) (lf 120959835799626) (lf 1269787)) (node (lf 1126004372998078634) (lf 864783493069537320) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 778260) (lf 942187) (lf 942187)) (node (lf 114852565098911132447113276) (lf 9395732492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830097) (lf 13826023502) (lf 1099008059235991608) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 8855274920576303972398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 14966734898) (lf 136904835915945) (lf 136904835915945)) (node (lf 3187075) (lf 118753161838612) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 1062964968028782612) (lf 1335431)) (node (lf 1351843) (lf 1008919577168183374) (lf 1098986069003206724) (lf 1351843)) (node (lf 15906611397) (lf 102266795671606) (lf 15906611397) (lf 15906611397)) (node (lf 15906726059) (lf 14497079384) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3178821) (lf 9002956954059747770404) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 131951059927056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 117661569302606) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663541484) (lf 122609640030288) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720655664502898824) (lf 3178861) (lf 120958225186866) (lf 720655664502898824)) (node (lf 133603213631667) (lf 136349911810076) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 9127583752) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950812216) (lf 127552476479496) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 11275624488) (lf 129757136912476) (lf 33537050976269)) (node (lf 1564859) (lf 6862972516317008347180) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 11006631972) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 1098955282677465100) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 765702100364902436) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1135024764781297750) (lf 990907372917112912) (lf 8412490009117514285188)) (node (lf 131405532717255) (lf 1116992771199762486) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 122607492366386) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997286160605188) (lf 3293515) (lf 118758396592166) (lf 9887652997286160605188)) (node (lf 33538124898341) (lf 9298167898639304491024) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164759) (lf 138552827412566) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315731) (lf 1099000919121363032) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190509587) (lf 3252619) (lf 13288128572) (lf 46731190509587)) (node (lf 30239992635415) (lf 9298167905236374257692) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 738667311078342668) (lf 794719) (lf 794719)) (node (lf 1153058410180968664) (lf 9002983960264349253640) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120956816408716) (lf 11678277678) (lf 108856349261880) (lf 120956816408716)) (node (lf 614467) (lf 9297996777246626889772) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 990882084351082532) (lf 16443547845) (lf 16443547845)) (node (lf 2023647) (lf 11006148628) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617434119) (lf 3244331) (lf 129753378816036) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 6715371526736136437776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271053890756624) (lf 1135009369000935482) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980484269) (lf 909834889686761540) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3490135) (lf 972868784883367974) (lf 1171471)) (node (lf 95119165653132) (lf 9150359765465805717532) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101272279) (lf 9150593980134220103758) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028069) (lf 738665108095533064) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 3473791) (lf 129755526299716) (lf 14429642899)) (node (lf 1405189058732695592) (lf 100066832859176) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 123709890961569) (lf 1004418175020449804) (lf 123709890961569) (lf 123709890961569)) (node (lf 16846119099) (lf 91268860657676) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 102265520816186) (lf 127550328799288) (lf 1564833)) (node (lf 47834057990151) (lf 1008900880974118956) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 12819185706) (lf 15503777959) (lf 15503777959)) (node (lf 17249050873) (lf 13153894420) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188959098322862084) (lf 3277113) (lf 7748515306650433257508) (lf 1188959098322862084)) (node (lf 10920940896786378440712) (lf 783705505637187600) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933972369477) (lf 8265069192104676802624) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3375457) (lf 909820588183715882) (lf 13892706439)) (node (lf 1071961176664260750) (lf 8855274910680699322396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855771) (lf 9298167937122211463254) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 6272640657369000624136) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 981891930814890000) (lf 14093533264) (lf 3959644179)) (node (lf 35738222026797) (lf 11274977320) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 107758515421204) (lf 1990885) (lf 1990885)) (node (lf 139105067180253) (lf 9395896332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830161) (lf 14362894422) (lf 972886377069330492) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 9298023799943902789678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803241) (lf 1826876) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293443) (lf 118753161871380) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c9cac903128725144a153938a7e07ec28d8556a4a31754301485f8b86217a919d02b2466123492853918f5a1ed43c4538f877601040a4886107a511e6361847895bf2ef45878b0106fe2b7a904c185018a06da871c7e10caa1e2a86ec54b10424dec38084c69fab3f54871848d21b947f66ca8eb7091a3a02800d001241212348fe538da2c23fbc246919288f304ec23c538b8a7e1f742ab930f24e94dc61e386290b312ef69b88bc707022ef29c4c04b05ba08fa9c3c589004209921bcc39f06f14e160ec81e302d54e0e0f081ef02d54e069b9937f8406078c0dd537da6ee4dee0348264a6f315242a58474a6ef17742ec87c6a6eb0a841bb430d843a0c329b9c20302d54dc61c2838b18a14dbe1688f50a6db1d541bc4fc9a6da3f142428fc8a6db127c246909ca60b1f84982536b879211e29b4c5c900b617c49b3c08326cb246c406c8fd10194d8e0ac834ea6c30f142e983f2a6bf08842ea826087670e7410683b2a6bb039417841bd840a14e40de437b873e0dea9adc39f0eaa0dea0dec18703794d6631480ad05710c061d18300a6af0e7410383b0a6ab3d9c7bb82c71f114d4e2d085f0a6a30bf49a7c67d0cf2166226cc4a709b10f3e1dd83cea69b086c04b829e90bb0b2442e534b9e1e042c7ba53498f6a1eac39e53478f9a1dca9a1c15b09894a761df8617253a4d0a9a2c03d07a94d0e10d809b053d0f562d383d490bb169c30a83bb0436025c01e829f10ba0f52453c8fd114d49ee0ec81e302e5219e097803f091e4b249608148905f23f44174861915220c6447883090bf013c11f48538b0a161c3b048218bbe49ea3ffc4d30aad1bc63f8856682a3115c0ff87d90a7e199c1cd80e506c223fc482895b126220ec4338959104224bc99f82f1022a045c3478691052a172c02c8097006218542ce829f10c2217c47e893f0ffe243c429800f0af209340a886f103ae1ea40bb874106f54d063f8821507694cfe333839b01ca0bba99ec0f502454cee3f283b4875b1f3c1ca8201071a0eb299cc6670c6a1a3a99bc7d107554cd629f87d908ae1562999c21107694cc61dd85a707a14aa604b92eca48f16949545239a6321f7c3e3486f878a15342a583f68ad31fc42b4429d81360a72093c94b10dd048609381dd024115a62a382150ad1487690e85ad0b5248e290ed0850b4a421a0bac175243a16ac92341758b4a169c90f417182e2076c0ba532f827611f2996c03707a201fc995c80711414ca62db823ea6170e549855327806e0f42992c02d250a0c841a653238b6e4c8616b9313809608fa986c3950fb24c349898891263f256c433531d920220ce4a98832a637056c0b953198ea21d3c2cc423f843e08fa131c22104c549ee110927a876f0e743f583b6a62f073408a53158cce1a42989c66704860bc2225c54d0202112a988c53f04024c2c2ac930f9132241e4848906a61b0e641a9930b84020eba984c74d03020daa983c39f0eba4c1633787c6a60715241cf875f0f8d070610a83b6837f06fc0ec81c0a5cf15e4973863ca603168c11752ff8b9a018c1f352fd845a020497dc845100f253440352f98cea1a7a97bc2cd04611cfe3aa87c68e771cfc3d6873aa5eb1f843c452f39246211a978c6370aee1b52977c21704f608ba976c031021602e2975c7f7113d4ba62bc92e7923e252c48652d5842e00ec96a52e5859e4b8e34392e18c2618e296fc615059218e296ec20d02dd20b6101816e8ffb22943fe882d02954b6e1e8863d25b3228c491c93f12454b463b486d490bb4b4442e52d78ffa24e436a52d5859e08c2969c70502ca0d3245bc8b725a3252c44f52cf8b56010425183d4a59b1a5c34a87c6a597123c097814aa59316b411852c78e0a059426252c583f6075c2ab883b12b623fa961c14b2583212495fc92b1059204645b894b10214af6393872d0f8d4aee0d080bea57319cc34f52b783ba076c18087bd069d4ad633a8300a55b028406e46a38a8e15a231fc72b0e661f1a31dc63f0ada18ea34ec69d0f5e1a8a49bc6130c792166437894b126d213e2f892ad109d04260848858889719fc22552a187460bfa3c9c54d0cfe113a3c8c7910f561e4a003c00700064a82959c15902d54ac62a6844a90b300cc7f1480390062162957c857116723f445948ab929622da3fbc7f711554ab64a58914a557252c42e48ad915a22e2954c7690c794a9e0ad81f49107200c44148d78ffa235a952c007000217241f249178be21fe63fc891690eb1ff443a48ad8ff222b2951c7111f154a8630983fea53f22ec49f88d490a321444a68870a53b0ffc94dc80110c14a6645b894b123d4a5e3e68690917f253442842fb87460bea400c801117d4a564a5884ea5270f0c1ec5291927e217a947c5cb0be14a3608c928b920a4a264988820a50f057c0b1802ca50b05840ae802ca507055c0aa802c876b0e741da52818ea60624282527f81ca045a93ec69f0b621a8293dc07504c949e62a48405089549de442895b129d49d61ca83aca4e702d408752719ece0b3c87d526f9ea2417c164903ca4db0b3c7c5422d842e08b2935c7b30f56061c1bc5269a29a1a1c8a552678f661ec4932c06d00e207d2931c3bb09320f3a7a2d26324ca00c401a8f44a4cb498c76f803b1d95498e0198039007e3b32930c2d1058e3d9a92fc2c7059a40f292ec2010755) (ReplayFast.packedGroup 6 0x15fc2948474a7f315649fbc90712654fd633a92a0a7e719fc95053f18ba6181a9f7cfd12719209608b88250d214fb62db8fd2a7d7235c45253e98e8613b29f3c1eb02e54f962ab93e38eea4f8649c8900a7bf4cd49eed28b022d4f6e13a905ca78f14d42b353a5914e20fa42ed13921d644a442e8f74a743243c47f539780ca019c0fa528d88ae4a3499a537d83ae24429bac1150d1e20964128934a6df19cc22653638b564f1a9aec6730d314d460738116a6731f3c28e8556a66f122c7ef532d8cae4be2993c041278d4c9633a82fca623222c48553058ee616943ba4151873e054217cc3a305f14c061d09324a58b14fc96252db87764b6a17fc22105fd071637681c4a593134c9cb52bb87424d8a95bc3a326a14aa6110937ca53b0eec99650dd844243723ffc7d50ffd49ce3e69338a4c700e495d525d872a4c424b1c1f724e525862a493a492bf15049d0495d8ea24c124adc09b2539254e166936e92a30e6c9ae494d87464dd2378c5470de1252e1ca933690cf085c43343d587760f524a2c3bb264d0a7630b829c927f0b24954493183be4ada0e0c7ed0381242601f92c891fb085c980430b843a0c2a114c21704510ebe1ca83ae85df0e6c177429f84360a7a201c3bf080523be0fe927e8ab314fc2ac43e1877a0f821f3c3bd07cd0d0e1cc8342849b0864126424984320922125c21904950bc61cd82f087ff0efc1ff434587320d121b4c39706d10bb61cd82ec845f085c117422b842e08aa118c21704610c3e10e830e913b0e5492e43ab872a0eaa1d4c39507510e9e1ca83a687a30eec1e844698082498a1e6c3bb07990f061e0846887c70ef41f143e5877a0f92232c3c108c911b61e0846c88cf0f0423344ef8a8213ba21dc545087520ee44e883a9137227444d488b913a222a436c89d10d9209644e882483af24240eb4837921220da462c9091189223e48488ee90472424411484d911e213240cc88f1031203e447880e91f323f447c481791fa205a497c931125d21a6498886890cb24c443248dd928a237249cc95312a123ae4a988ea910f254c443486392a6218a487c95b121d1fee4ad87fa91d3256c47448d992b62362461c95b118522164ad8884925724ac49c48f7925623da473c92b11cd21fe495887e91eb24fc47a48cb927e232a45dc93f1175204e49f881291c7253447148c9929a232243ec94d10f921064a588408feb252c3fa48d1929623423d4c95f0f5125664b187a8922725743d4491192c21ea2487c9590f5115e64888578921b243c2bc4841921a15e241fc9130af1075e41f81d6907b20f40eb483b9082075a3fdc83b03ad003e3fd800e8feb1fd400752f7842e169497b436b872e0daa1b6c39706d913b62a084ec8953150c25444ad8a8612b2255c543095512be2a184ae887b151421e43fd877e0ff2200c3bf08010fee1df83fa88d70f0423545578a7e155a2a9c53f0aa5155629f8554a1b3080486c53ab85064eaa9cec39f27390f661e183d8a6f708849bd53438a964d0a9b8c22326e14db61cf936c837b03440de533583fe4cd2985c7dd26154cbe361932ea59f0eec96752d58b524b52984c39726114bfe1de92fea56b0e8c95a52818a624a0217ec3a305f90c0e1d18302889f153422742b384460aca15bc223056d0ad611182b48a0315242804411878e1042224c54d0891111e2a68446889b1534226434b87420d2a1a7c3a1069d0d461d0835088eb0f2423a437d873e0df21bbc39f06ed0dd61cf837484cb0884132426184420982133c22104cd0ae611182b888fb0f2423e4477879211da12fc22104bd0fd61e283f48993152c26444c78a96131a262c54b09890d261d08348869b0e841a64325844a0c9215dc22305750fde1e283f687e70f141f943ef878a0fba1f8c3c507e111ee1e4847a8983152c26044c38a96130a1d8c39d076115962a38564a77719cc93c45098a921422282c5490a09140e2a485028a0f152428345638a8e158a2b0c5470ac1159e2a38566a7130f149dd53878b7a4e229bcc3c926f14d6611193588b2f165c9c353d9840e4cea963c54b258d4b4e1d092d2a7af19d435053d5824a01b413142ff84be09942ec82fea7a701041e953d18296218643083d2a79f4a0c0b7485b928a216a46fc90911bd21e64a28878a79b19d434d53cb841604929e4c187036d4f1e36983d3278b229c49d4fd5825a4e3a7e7cfcf1fa94f0e10383b4a78320bc49d53bf8bba175439b53bd8c8219342cc42f98f8e0be40fa53bb80ea177c1fb53b981fa03e401643d387760f4a9dbc0190b0208fa9dac5890042098a9d9c3a10df605641a650d98a7e1f742ab50199fd245240cf8f849fa33f44240849b092e4012803c381275d3f467e8848f0916401a7e8d0190946488223cc3c908f13f3e7e78fd1094643627e7c48f09163f3a9d8c38b275f146c9c553ad874603d495a53ab843e1754994801104c94ea60fc8381274f05ec0d55223891e488a912c4a3091e48929d2c19101e207d20e2c7d50a864e8423188e911d6256c4a988ff11b61ffc0e284aca74716c43034839913a20e29c5c20127154e860c0874d08c613b29cfc20b02d54e763aa8376a62f4c5c0d4455b8a7e156a1ecc04907b143562a5854709c93f4e2ea86069ec73f4c86a819f1ec54e6e338866f0b314e661d0815906914e5e29f87d50ffe)) (q (ReplayFast.packedGroup 6 0xe5c3a2890eab0b07740f29506ab071f6ca26c1fd28992a56ac18a951946115454e4a9588ae114454a5583953e32942298cc8a8c7010c1e69463045956062c383f32af955fe111822105f955f623984c8aaf71fbc1d954a58d825292abcc7450ee955de18d813d0d6e0cbaa72c02d27725392abac03f0451501e3f69406aae74a8418082a504a61662ab8c2132adf1fb4351556d83ba4ac2ab5c827029155a60f18508a95303bca5455678f5a1ef434d5565841a0ec2ab1c03504ee16b4ab0c0832abf4bec117555d80b200dc041932b079d556e0c9875f0a094f863e793e0aab31fa439c555781e203cc0165555830a060caa9c08d011200b2aa8c20f28731f8ca1c54bfa83a0eba1b5c17b0e8a0daa378c533297d085610a86f0a97f1f8c32f878e876f07fc22994be842308441db554f8a3a06b2aa6c27720b9552e2d783d2aa93552489c54478712511aaa4d05f04f2468aaa3cf0f226e09ec8255545a50a00b4189834caa870c5c1bc554184220ec2a9fd28302d52af66658abd199d54f62288b1caa7707ec0be8511282f505c2ab55399f0e0b3c82e55379eea0b3c82555358d9e4b2256dcadb17d614445704adb8a1e147456d5533a0b246641678f82aa6318d43bc552f82ca1322a96d06124da469aa95c6ed0e3d54a60c181b6aa4f04e409a81f4aa4b1ebc1da55238e86144c9a34ce3873e061c0fa4cdf830e0dea560caa1199e11546534abd88a2329a553caa71a0e2b042298ce2954f2a9c22b845519bd2a9e55e8451154d548633f81010899547e5509519aa32333aa8ec2c11b39546e8268f77058243b2a8cc45719950db61b68887910e224aa8bc0a12a29535ea6b83d0aa2b187c15b541b8402506aa20c74d288151d62969474aa27332c5508453194d182e0fe933f0fb64c7c44883ae8c1318242bd860aaa234a2c08a54bb8fb207fca5d54b3a9660452a87c04501b9543602c824ca9ff19fca7f550b85f607ac1a855098e861dd2444c8890355541e06d81b6aa0b0594263550382b6131a9f0c55727c21dca9f1c7cf27c554069dc8300a9ff040418054fd852e4cfaa7dc187037553e6225935927e5103620681910a0d53de0b8808f279d53be20294eea9eb02d49ba54f3831a07d2a78c079022d53be3d587af29db141ca75c1e52561537e1da87ad0f5e537aa74d4450359222641b8888a88f05ec3a294470359539e2d083d0a9cb0a8c95054e382fa13b2a70c1e50a0d537612782fd05f61ef4a6e4801887a10ec2e488010801537e127830129bb07ac1a754db8bbe01d41fa417f82fe0daaa6cc2a127e704049f954d78be253563fc88a0a94f0e7ca5354d3a7c2155aa68c1e50249533e1c594c2a85f1d4ca1754cd8caa1a7aa65c15902dd50461009410a99303c409154b9854e52e2a63c8dd120553164758900a98749d40d694c1906e2262a5fc0e7022952f6a3183d2a977199407393748a6f1f8c29b532d8fda4cb2a47c7e10caa4be2a45d48f05420ed40ec81dd291552e618e802ca6671fbc999548782f6521aa5bc183030a00b2a5ac18b03e9521e1c49486a677084499d54b3a51220f2a58c18726b5528633380e511fe241498f9289125e4cfca508114a95f1eb43da878ea95b206449454ab8dfa1f1aa54c66d0875529e3ac8379294b1af43e34207840e1fbc1da54a38cda0bbaa50c2c90d1d527e2f8883f8ff22112400c801107d527601e80bca9371d741bd54998ea614ac3c754978542512c0f2935aa92b0e3c3e89274a927039408a54918a3a1f3c2ac47e58fca0ecaa47c2a10f561ebc1bd81e528954c56482892f251223fc98f80e50cce4c544a88275022d523614a933ea917512ca44c7b706f5521e3a2836ca90b1fb42b354838c3e0ad2a40c5bf25254a9e2a592a6a8ff1fb49e3547d8fa251e2a3dc7ef0d4151e693a877528ef24e4449531b89be4c6aa3ac75328e70624a175405a80a1a3a490c7f9124151c61fc843aa8df02d4a2f546d8fc614cca03546b85f60c0433c82b8a8d316bc0219467879a51961179463909a22a2a30d28b0ab5517e0728297022a4cfca2ed31f1035516e048820b023e51660f5816aa8af4a141a754198a3a5062a2ac75f0a1150660fd8457016a4cd4a0c8905039a4a2408a40cd8ca21662060c0cd018200b2a29c6570d39047e048820b023d514622b9410a89f05641a6544da4ea507408a43238eb2062c191837ca8970a849505449882210aaa23c775288b20e44ab544383021d341b65441830213ba9f3c1dd27cd50fe0348262a7c74f8c2ac543d8baa098aa1dd41d24e914de10485370acd50e62998566a78f08249e354378ba6111a9f8c67301ee1a8493e93f1089950d60c48506a42f123c90b543382fa145ca18c74309dd50be2028506a85b16a416792d528574bcc31e541983f65062a14c2030371509e202844aa4e71d149398667052e500e496931f110a500c1775425880a1e660c9875f0a0d1a4e3de84c68d1b1a4c3cc868ca84707e4a10c7db24e9507e07b8122a83b208c44c486581ea4a8216ad27505aa219444b541b8fba49d2a0cd335282f4c740d65415920e21aaa09c0f527e950463ee9275261e1562a07c5b30c0d50364978690a8174f1436b54098cbe034c2184935913624d2a03c2130acd50169fb855aa80707341b65401a72e024a9ffc17d0e864ff623184eca7f7) (q (ReplayFast.packedGroup 6 0x16bcae482bd057e0b346a195b31acd37166ce8e01008616bc6e2884b114e379e2d7804307a1371611882bd057e568c6ef4dc18c2a18f24a4c89b129136de3eb871f1292226c1d74daf8fae0eba5dfc38f177d36a62be8da58b1a1b9a401c803115136662e995d29afb15d418645719afa15c46ce4bbd9bd2249c31e45719b322ef42b895bd1c0235d470c8dfd1b9a37a449d4d99864e38da5dec3271c6e38045de8e309b0f0b5cad14bbd8ae22ef46a24d6d8e262b7a5ded5bd1779355602084a3025e34f60a492bf114a4b3a5decdf91bfa0b749c386c7073e1ecc3e0839d1aea386402084a30d5204bcb0482870e6e38ac3898bbd0da64f040a545718ae216ac70045719afa56f41cf83a11b0e38dc35c8325064e04a46db8d6d091a01042d085a70ade15c46898219073e0e8435c8325003a0c9c6e08d3d1b8a35546cc8149104e23441e084a5083a36bc04d87f500c656546d44d879b4a0c9c73f4d7dab7a344c1138d870b3639dc2d785ad0b5235447338e7f1cf61ae46aa8e4b1ca635f46f3826b007e396c15f9575109620bc0a48489090639cc73687871cc53a8e30a86389d1f016413695609cc71cc43734d879aea37e470095bd1b0e397e2468e189b0f344c0218d869cb704a475a4deb871230726f4c8a7259d373624786a925a1361e13594669abb1c4c3694d5b891a0f4a6aac39f0746187cafa4d2b859e08b2691c09909d21002690d2f30c71346e02d962a9a275814b0c85a31a26348c6908d1b009a105c21096271a5608b4423884512461fe46aa8d4d1d1e3a8c49b876729023a926aacd232c52346e6e695df1a56346c7034d2bac3258146e6826904f634aa68dd6191a36348468996050b4608b442287f91c2a35362e48d1d8d0e17ba68dce311a8a348c20a841f1a42344cb0296190b4637341d083a31a36562c034826904ce08b42c28843109622ac40b8d1d1bbe56a46c380971b9a577c7038d5b1c193476691841f1a42344c1cf83a30576025405e8e25034a37f268dcd211a265814b0c85a3073e0e8c68e827b2bc608b442588172be602e468d80952c1d346e6908d132c0a58642d18dcd2bbe350c6f48d1b1bd6016c13d810b25f934866908d229a6b02049b285ee9a430f2cb028dcd1a9a34846aa4d239a4634d46a28d4d9b9a0af4aed96050582377a69acd132c0a58642d182311a265814b0c85a31096229c1e88e009a47348c7004d27ac0e212a691cd231a26349a695d58b1a39349eb0296190b46571cb0296190b4608c2691cd131b9a3804691958b04d25814b0c85a32bd60f42691cd131c02373415e95db2c0a58642d195df07a2227c4558d4d1a46346c1618d35083a349c695809b1ab7185c21a83fe9a9b22a44268d132c0a586413d88fc9a275814021803b1a2635546a68e009aab373415e95db2c0a350c16196209a9b58140218dcd1a43108c20b95ef2c41344eb0280350076010cb0c85a31b9a344c6aa88b5109a08ac13482792b1635342118d209aab3734b0c9605006a57c401d80430002577c6aa8e5b1aa2107472f962b1cc535566e696192c0a00d4af8803b0002577c21184151aaa3574b158d5a9a273734b028043005e0e841d18d1300d2099c2bd92931c01344eb0280350076010cb0c8dcd2bbe34846898d231a6a105c69592a51a4d58ae21a83e4a54b10d400388ad254958a62118e30ac4f3734aef8e06ac4b17242f75623915a0ffab0cd6191c5558166e696051b3958866e682bd2bb638047188ddf08460b046a2561f8d6e4daab0ec5b32525586e0978148ac330e846e683a326be0a14b045617901a020aa32d46507a158562c682baac271cc43004eb5825e0e7c1d095bd064a1ae475a56118e121802b07c61f05755836ae3822cabb70e7c1d083a3056a576c159560b85b256cab02d6052c1307b40ef816aac0f2034afb56058502562a73bce770b4616846d24e779cee16bc6e0560386a630fab00c5b90f0e1b9aaffc4f108e957f62518fd4abf3010cafc822eabf700fc13b9560abf321143fc9598abef016c04155f581420aeaaf9c097017157c6aef83a10746171c2e4826700d2348aaf7c7bb073e1f141d083a3057a57bc2c2862b04ce006c15955ef873e0e8c15e82c3056a377aaf6c58504cd57ae454884d11f957a631480ad0575579e01a88fcabcb185c1ff4d879d4606846c355e382163852af0c59f2bc14bee97d8082ab4304b4ad055e18d56572aaefc3a1074657762ef807504cd576e2c2801b04cd5766421884b108e22ac40b892307fe02e422a8638abaf16bc02195c8abab53040d555c38132570aa5ed4bd04610f862e483e0aba712c4ae8c06b07e9573e04d86170801573645383d2ab971c4424d86d2ab9308c4ae3c84b2b8b229c1e855c39096570640b80bcab7f1adc37355bd873e0e84addc13b0d860c92adcd5a70171568e1cf83a32b4556de02785c3252556d60279292ab670e7c1d19482ab631aac09695b106aa56b2ad7c6ab025a56bcad8c30d10ee20bc0a455af86ae56b60a493c10da556ae1b18c2116e60d4c62955a9812e02f2ad3c813108d56962da9292ab47028415955a182924b0447e559f8b92567602d83e6ab3700fc0a492c1045d56662e49352ab2f12c4acac5d307e9564e3588131078156462df83d8ab1f1aac369558d8b6a0f62ac5c3a107465626034825eab0f) (ReplayFast.packedGroup 6 0x13344af94c50aa9348e485889b2615343e74e96311be52ac6355830c93fb16849c74941807e4b0c11747178e2e2446b238e04907f0b3c41f48d991b2250238bc7170e8f57bc70e47178b4235e46968041025e39fc1e946ad8faa54ea233ccd719de114c55841d78502024a074cd791a5a03a46e985a103ad10e6274954b1a4503a6b2380e91bb21ec42a3854b0f7e178c39b84e483af37449c740e983de078426580e91ba635e46af816c81d335e472485a11b9e343c1de856b0a8e152c29e854d1a5a0f4c44f88a9114a1fdc46888311256239c7268dd11bba375c25383c108ce27f464f8cb907ce1ab43a380e900c2051426c871702fa07ec0eb87fb122223fc21c85589bbb152c2a483c9265e57bc6ee4dd18a961524097812d1bae35646e84e4d9c92373c2d08d2d07a622a4418889f0fee15ac2a3854b0a92393465b8cb907ce144400581449c9b373c2d08d2d0a9615242538dd707924cbc7ea8dd09c9301046bc4ddd9ba257846ee4d5f809234b46af4da783422c526afc4cb0f621efc2f194810e6a32cc6ee87111bb134e6150935a9a5b357caf78d39007e168c696848d1c9e09e4a324d2d9abe57bc69c803f0b4634b42a3854b1cd6120c7388e4d04f208bc6d388450ff2168c2b585f09abf34b47028d39007e168c6968dcf0a8e152c2a484a3093247f46ee8ebf07924cbc23b93791c9204a400e85870d4a357c186833504ca09a4afc8da78e1213926afd5c510ed34e66968d5f1a723a046d384a31b953a060f7854b0f7e15247568dd31d0239aa756c1ef0a961efc2a484a323fa3774740c3c9265e4de49c1834d0b0e59ba69ccd5f0f8607bc0f487bf2bde36ec6eb821f0b8234e49c14d5f9a5a12342478da71ba63a049c185c1043e11843e181ef03d21efc69cc04700d20a04193823f069a04f42cb94e504bd34b6696857f0b7e170c9bc8d391b96123c6dd4d399b9e34b42bf93790b7e3ab42dd8421082634e42478d5e9a5b0f646964d5f9d3a35ac76482cf2cb534e62d18d5f1d263a7c75984352cb24b92696cdcf0a961524ada8ec5084258dc9778d2d091e591c69c52ef9e8a4bbc6dd848f2c8e372a977c5a304f657dc403884525dd3b16b2696471d5b5944762848f1d59594625084891d6d59362a585492c6f593423b4e8d806657da6e7c54b0a9a382c9c48dce9cbb4b046a04dd5825e120c0a446d3891e1b4a6b9c8071051350601f81488ad707bc0f0816f0ad64e0a692c279045d15ae69296290b9258ec7438d731baa3504097856b0bc6052495f88a52cda1ec43df95912c6d37562e485cb091a123c72e95911d1935066a0803f2ca1350601785cb0b9258ec6ea80691af20a0401c80411a82397442f95a181a6024a692c5cb0b92171c0f787bf069a35ccb358dd52b4200fc01996511a4a59be140937aacd7171cb35566d87a63972ad0cd7303de1efc1a685c90b96171c3d885e3270658ec6ea8e4126f609a414096512b42435439b95ef2b223a1c2468e5cacd7152c2a683eeabcf09ecaf34d418a9615346a056518a961534b28566981420ada45ac80f1169599e0219464a51b07fc9464d059a0a2d02b32c2c5034a02f2b31c83912b1598645488192be5341668285111a11527ea4f822cacbf170c1ec565d886a5902b21d6431141596e2ce8ea71d1a4b8c21a9659923e22ac9524dadac7636b2b2bc1972cab1d8c29d56538c3e0ae2b28c5cb0b92365c9c48dac9b0708043ee83af261e43626b9c54b0a9a172c2e48d732712360ab27cb1f0a22332ab1ec54b0a9258f2b26c0152525518622980e703fe518408b4e5d8a9615342e585c91ba64e2472e4e8d8a9615346ee93891d19592e2dd9292ac93187c33056478b7e0f649c1564584f223f2b21c7f90bd51ff63fe83ceac83018c2e683e4801f003cb1fc8bb254921be035886eac7b11dc9bc80150afe4a4ab1dc54b0a9a57aab1cd2d7114958de39b90d4ac6b005423b4815817a205495f814cac67163423e4ced8a8e15245988ced0a2233c2b18c5490a9a58be0568629082158b695f88a5079d58ae0978d3d808234f2076c01b01b903a607480ed0fe958a62a585491ab1589e1a6834f062a588612b8598a94711a473fce7f115103be07794a2ac3307ec9fb855891c7238c450560f8fb619940fe8455281b50341d756078fb2115c99a93f7a7ee1a4208fc0d3023d5036a068896ac0b51dc3b955f1ab8a246aaf7c6b726f1352e6af8d4b1ab30f249974d419ab24e246a055eb80d60fc2594c50f1651578e3af819306f551e63e8874328f154f6a9e8b12abb31f9c39e473f8fc21cfaae5d4d50bdd572638c82730be1571ea93936aab53167cae5424b80c6092aab0c2cf12113c361608f0caa9715dc235552fa5aa026430995d8a9874b0c96a54bd909a4b52965c71109a935360cf92ca907f16746a6883f0459519e219845ca857042c05f534d813202e2952c09925494b462e4805b07c94a9630983fe9a37172468d4dcd9b9a067c49d882f25953ad630a82c926993a962e5950c9cff20c40a44e7b8f6a1eb473bc6e50f1539ce382952e9cdb0a9c0c783749ccf010caa54e638fae396e1d589490e3d394e2d686ab045e0c3409388429c9752543fd88909bd350ac1174dc583f2530a41ac1ad0e46250c41a4d678b5e010c1184d518b5e010ca5e4d439bfa36746e28d510086)))) (q (q (ReplayFast.packedGroup 6 0xaea648c51519215d562d996ea993316d4b754c4f8bae0fba340c57b0d012c3664c8b0d0712313aba9c6dd21c51c96b708724824b076c09257518446087c171574f84660a4aba6c7d70fb6333aba5cc7318f6133c638574989a23012ba3c0d302415d16172837905755d0e2688c72ae8316c4b7546818afa1a02b45c5a72d155bf62c496fcae671f143db87c30f5e5ccab9fc7c50f865cf604f809d03e95cee02680dcae7301bc1f957378c460adab9ac0a903e95cce9bb8266ae63080c9c081bb011e022c0c18185005a5cbe10f822506515cb6048972b841651649e55309860a4c22a68c1d929a15ca6188936d2e4f078c1a6572583ca0df2b82c1db2e095c8e00d83f2a74314fc9d08e70ae4314440be92c4aa9f076c1a6531d8a3a4c74aa7571f8c460ad2a35c01b01fa51aab8ec04b25595c6e3db87af0f1610943c6568786325a1aa85c22304420894a8557198f7a0594b8c8e73078a4d3c110822506a15c6633c867d0f7a0f24b6f934f04420d42b8bc4e32ae15c564d789ad0b315c4e2e78604ae23108c34e56ffadfe05c280fc1ff08a6156a4a5c1f9071e252c4a4901eae1f109434e570d8b0e1634340570ba3fa1322b84d313047e011c0904161869a0d2c0b08262aceb0ddcb3a8378ae0f063c15b412583d60492b82c1eb02455c0e3298788ae03194c34e56ff82b61392b7ec58f0d015bee30c8660adf3061cb7bc31106f15bd6110822506955bce3119668ade3561c3a283892ddf253c3b956ed8a864ffc3a188eb1225222628f836b071205ec44456eb8b9e1802735c67b1cd55ba618c8378a03f1f2c367871ea01b407c23f900cadcf5a54b40931aadcb061c9b656e38a7610bab6cc7af0f7a5b620b1c4c50982058c1f956e187920f1426056df844a0f243618598a9bf537c498c24f12615b765e9845117955b6e18a834cadb31b6c39b56d7862a513ab6ac74d030213b23cbc22304425a12392d287098d1c8639287970e415b4e0c4847aada30e0c3a296cf8d9e1dcab66c0a5056d5116a2281aa96c7250ca95871f0dde2d8a1b4c74506d1534ea699578a7ab50fc9ea54358a6250d2b65c7d50ab55b26327869cad8f0c4496956c582a612b2356c4cb0d594c7698e8556ad8701ac22456c18f9e14642ab56bf8a521582b5ec7bd0f5e1cda44ec51d071e2272b12c5070a0206349b5555f8fb2156a03ed55f00f94d9602d93652c495aee09b81f4ad731db43b491f08ecb1d9448756b78b061604a9f56b58326062c23d56b382ca0d3ab58c043045d5836021960c82234a2c088424b8b9a092ab57c1f9071e252aad3c8eb11251b2e3658840838700ec05d95a7045906c60be94e92a1106be0d781c303615ab63848608ad57128c6a8567f87e603f417d4a6dad4201d4b3f4a6794da299cb54c45114d55a9e11b8292ad4b01c413256a380ce1322b50c07504c54cae9958086990332042298c92ad3f0eacb4ec9490e455a6e02c968aad3301cc25c83f4ad2f402c740902c81db00440764803900659aab4ac4df2a055a4e3d787bd0dc617f439b4eed80663bb2459c85711664bfa44ed0d9261e22729b2d36501015a462e59670a7431d349d0568f8046037205fc24f257502ee05f800301755a2e01b968aa74b4e94967568d80d64d82b45c0812d134cac4a25687830e0de2b42c0f505f55a0e10281b6ad0301ac1f9567f8cfe47f2b3ec03d2b97572c1e8567b8296003405e5679825a2ac2b3bc01b056d59d605482b69cef1edc3d78e76ace7060c09e56718b42535aa61c03b2985571eaf795c6a9cb55fca725573a69e55ca980c59326014b6e2d392da9abb167c6ae45558a1a155241fc03b107d599604b96649ab701046ad4d1d8b3a3472b37c03d07a137362d28dcca85700c4a1554638b5e518aa9cd539234554c63e69530a9771154a5d554f83f6553a939c38724e5071626881c4a553562c95452c38b9e4b0a738c1fb1ce134ae01d8d2aacdb00fc117566b8b424f4a39fc39f0e7d558610b95609a9b00e46a6565b807a0f4ab2cc5a7126d4b8e2ce92e2aca308340b5549383fa524aa0cc391283151460ff9450a7ff14549ff47ff8a7e1ffaaf0c2852bc13b160b08ec4aafb0e2ca114ea584ea3a92a4ac6fd2af90dae1c4836a8de31d54378549183f25252a39c1fb292150be296942ea637083c98d53458a5e51ca14ec3bb2689086e10d829c83830e740e04909842e242244ec7dd1139552e023954aaa2f0b6ca8b528181ee4dba6edc549250103a60748ddaac9b07640f28122ac8f16844a256378b560f4aafcc40901f61122692c5a100863492a82c7052a0957862d987311fa557162e785d10f8d56d63fa884304515606050809d254155366608a9b08a63282aa5c287265154ee0c48504a9e708242b154cf8f7a1edc362939aa98b104421354658b121604300537980e60fc2997c1e303b606e2977c01d02be5602972c62108214b0e30c85b10b314976297847aa3fb175c1f9502980de07d2762c255069d3ab613e954c9d3b460478d810b1f053a0624e84a3205139fe2a680f703e939c6288855699fb14fc2a18cfc9cd719dc2cc4e4d8a521014724d4ef0ace07640ee85070f6e4ac26f9c1fb0fba533a6eec7dd24b910f607384550cca10f26ecc6b90dcd374e05082b892c3082c4b095530a9253ca6e8c7eb0765357e10981228aab) (q (ReplayFast.packedGroup 6 0x606e3db87c30f5e1ef411092a92a8a282c4d1835913e15f6e34a97dab03316ec1ec58178dca0cca870d4c921c1602e3c38332a1c3412c89b8f752252168c01d980b21c222a4be2884d21d60b041185815a4de29b2c09c26f216929b687087b70f861ebc3de82212552176453697c52a8a0f1c9385811b02209e41399038b023428c13590e4a3bf175c2cc50cda3be4334137906ea07f0b3c81f580b87a2379c01e8f52acc300f4b3083d0a1c344dc82590b5301644a284cd0e104d64262bf4d7a10e2a1c648d25271a25244ac82590eb225e44b46f38617013610d4bf4526f808e5e8a774d26f1dd249c41608f88afaf603c26997d6b01f32bc65984d119556036bf69041892e12647f74f6b9766090c5d24f559eaa0b3c16490409eab3dac1618f5490b7216c44a580b84de4952c04c0a906de04dc0ca578baf164d3a921c06b23f9437e84a90df04de490a641cc85160e144464158078a2231d2c02c0692fe523d647a88a2afdf02ac27e8194accf0b0488252558b5e599a816d255091a40b29c6d33d2fe5427e0c7837a9f974e3484f8fcaa71b122c2518fc497bf16ac02084a317bd4cdebf7933727193116622914aaf4716f411f56ddadba3fbc24e8fdeadbb128424f9160abcb41548c2826f21753116826826f216d2e5628d851517292d861aa8b6096c71f5c1d78b6311292de65bc835306b23112a10c5d904c14fe63ec93f90d1d44065ad8381158d43fe5ba8b8906aa2d7a49ac9352f494346787913704ea42d281dc5cf0b6e18127cbc6130c2a43fa785d38b17093bfeb6e8bd49db73c2c1398efe9d9f3b6c1398ece968f2d1c5a9835516893cbe3db87af064e1e2a783cf0720ea3e5c77d4f079e5e3e5c1358f069e5f3cbc13690d09f2f09dc138903a9e7741d47cb82c122013c1679d8f0504de3bd2774d26f058649c2768ced105920b3c774540b896204f264acb7d170a11445c34c2796ea2d241c58acc973324d4a104b79992a0d5c6134b6596f22d941aa8b98a20f08040fd8b04926b24d4bd1507b813657925ddcbc315b20e045dd4f9b9f3641ec160910697c33d447df81a120b52f7ea0583d097b72f845ef845117b5600e2d590acb0033fcc7fd848b1fe95ffe1ac8357175d5ff613b8f00aff704bc246938eaff316b48d357f78b4e168485557f58b4616a42d79234afe717641314e77a34e128c7f6465b8cb639da8f5d7f3094612348f557f3a3aa123c8e7509f891a427abe3c26d2f8d5fc63438f20a1eb43d41619198a337466c2518fe6afdb45848ac849b1fbd4f6e9ed8f1f2fda3baa9edd7f127b640c2bf8c27b04da430aaa3d5471d5b3ab478f82791dd55fbe9c6848f0946455abf6c27b04de3c02bf5c6a90da95fa645b83fea10f41fc7e0848f210d3c267908eeb05863c22bf3c6e10c0d5f960fc86ed06b25a7abf1ccb1193a114465757e1a30e0b0c87957df8bd2332a390c5e90e415f763728788afb7173cbecc5b10c095f5e2678cb8afab43e48a582bf20b95f4e8ae8d5120b95f46272815b09915eae37297aaaf9f1edc3d7878b1cee5eae36e939a96df0e04bd54ad196f22b441c08b6eaf9b2e245c284d117015f2e5038a09269d5f265c48b7f09a62e12768ced105863b32786cedd1e1a3beabe3c05900f95f1617a9736af2b1ebc3de9794af8716a403ec03500f905ce9418172a657251401b932aaed30894bb45775aeea0ca2be0c04109464d8abdfc6c32ee93b9601f8ee4af7b16a411757bb8b4e4872bd8d055059e3dfa87dd0fb2f615ee637285c4af6f417487c82c323455ed687782c3209d43c682882c321e1497ebd68b0517820e1462450fba4be43ec15f905eaf6743b4164914ca4c30b1493090faaf6343b48a682c320995ebe3db87af0f1d30d6667835518695eb6bd6838b07022ee2bd6cad706fe2be2bd5c17b1b895bf633d973f0146056cb7e56ffadfe05aa390c7d70e420ebabd4d52708ed406e3de85d702c6313a804d01b09164022bcfcc772f3e31e2bd3c0f527955e963ed83aeaf471f6c3474d6da28646248c28d6d225d4cde99b8fe4af4344cc8cb871323355e7e2288c6ea80b1f64a02579d84025e6e3ee855b261e506abccc7af0f7a5e5e3708736af2b1b8439c5793880a1122bc8c7db0d16589e49a9420ac435bd4b134165adea0594b5996db2c415c1e9ce970726d95e3e37684a898d331a41c1838f15f931a66348381167d5e36069842a8eeb1d140bd8774af170a8418c939ca88b0a8417053118e8605f428b84ec8eeb51143ba4c6da8e64c44a434b4396860e0c1c78b0096872d0c1c08c6ca8530624a1457898d9e134c28c93e0af0f114c637472192921c82bc2c223043e0b7abc1c06304995e061c1838f14a154ae4a4952aaeff08042ad577d8f6e1ebc16e878aaef7196c2cc577992721dbabb4d76900595dde149828b0116099a088c1110ab15d4e3db97530caa39dc9cd5775827611eab93c3112e4e0de2bb9c319065158362d7960caee31bbc5f857418d2a5d02bb7c3150d895db6119828aaed704ec73954d38a3a534abb4c7c50f8604ccb5d576784660b9abb2c281069d5bf61fa8448992f0f14b7e4c4d961631341c48c96aec70e0c57c57618bae0fdab7ec3c72dfa5d7e07b844899271f543eb8c92ad3f1f5cb4f575d8f6e0de4bab575b80b64bf601a92fcaeb33b14aa257578c46) (ReplayFast.packedGroup 6 0x99293bc7cb0e8a521c93b877288bf117cc35c8cb114561a635a86b30f8d54ae0fe87d72a560ebac33c1f7072202d40d6586583fa618e1c69274a9eb07dca7a58618fce4be2c2fc1fd06fe49d2c2eccff0706318ac2dc379027a1d7c3ac84748a57083c3f192d309be4b1c2b2852b2f7d61662d88600835f124c24d81aeb0af37ec6fc92cc8deb1bdc37a8598aef708cc19946498c925deac2ac7eb27851a3e33284550d1d52fe0fe94beb0a70564c28c20f02dd4a9610987f1076920469a68811254952fea5f8116b09f1bec05f584d8ce6612e3f686a0b08f1f64c2358498fa6115cc238903120a250c497871b0f461a42c23c1ff08ae156a043c6f9098d021604380010109611602695a4b087056c0b740678a6a019c0df581397820d645eb5719b0265c6413c82732061610630e8410b07f0fbc627983d8bb61f1ac1dd5c50c0160e6c058608b06f17541445835885a592c2145833a9b60c0433f8c4eb0631fa42718564b05f4cbc0b7582daafe00b49dc8069060160ae1108302b05307f493a5827a97e0452960c03f045e4b040a15821891245faabbc5932aed019e03380db0a6a51fc29b98212e6160960fe943b021d55de2ca9577005936962dc8da50cc160861e383c30b1e16043308426b03f15ecc0dc06f088d605635b8474b01b45548c1849f1fc5602e14485d50c0123d62c386008a4f23d4293502da05a48daa79c53529e55fb6c06919b2fd90856a1d8118841326b44d7802c80cf082410a8066afef161cb9c406781a2035c0b8809300ce05bab6ed6dd22b646842518fe8a98b5fdcc0a8fe5093e455a10ac0d101b6031c06b85350412151c2b387af0f66085442f97a3047e109c2be96b7280260740c48410842b14d410485670f661eb406880d70a8e08540499401003a01a40c392bb24cf0ccc5b1c3290d720c9210ad47f0a6a085406882090ace1f2427184cb09be14dcc0592b321fe499c5c48a6516fe2dd436781fd16c5499e10492b328fe14d406d856709c6137c29b87af0c12031c06b93db29b6607c933806d030e062422694c504c24a849ac981b0afa187c9498426a98b14dc06d80c701ae14d4a3f857b0b0a608c94994c4b03f4f6c95980db018e035cc0f982104ca109cc11c57b0b0a1982c10c221078654fac0fd3db0442031c06b83c72a7d6076049806500d61132ac1c4552b05604e89b9813209501be1fa806f2561606ea7d82b8b02f01ac0495815890a12247ef580fa31e45742468feab01731f46688aa31716334c65f81fd06b217a4376969dad3a0ebabfbd15b231a12347f441b183ee0e4405a81b0afcf186c33057dd8f6e1eac34d5269a4d2450abebc7b70f561a7aa54c5f90be64c62435c0ef2952231443557cb8bea17ec98c47178e2e38babddc20f09c65ee63f486a2af5f17fc0a6c7e70d41051e2d7848d025e566a002c14d000a051abccc5d30c0956d610b826d00b256d2b0cc7d92c315e562e79612aeeb0e0c5645745834206947ee51df878a477ab9fcb6d159a0e045ba5543815a57a4aa1802c98d32b2c5bd838916d52d061c18b40989b31a4626571585ea6012584c51b0a1a2c22b7ecd011a12145c59e56db8a36143459c4f2f999a31dc1c78b1a94db3e1c16090f88bb35b6c3db85d914da082c17382e51e5e188c091964d01ea03c4ba256db81a61762b6bd28312c1427e2d0966e9b9b00e46e641c58a1a0712153c2a7213d5ace2d797f6ad4718b4bdd4c938fa6324ab50c6ff2db54bbe37e92ee9a5716a469556878dfe5b5aa4ac7592d0d50d63a99434a79f1c14b59538d8bbe5a820afc15f292949c603596a294db197c2ecd72b2e5a1764bca8a6d0b9e552cc0b8606a1c3082c9384abdb01e5f5c66584cd197929b61058a6d0bb249c2536cabd2e561edc3d78a6d08425f741ec4a6dae5602242ec8abd0d3a0474022979526765cb43de80c321c25ee49c68a6ca1c3087c9db93ce8bb351b43db87af157a5cb42ec85cf0f161b94bf345d9957a5cacb9687b70f5e1ef4bcc820b0bb2564442f878907b21084296857b0afe048cbba80f72e725f422ecd0e12e56059cbcc8abd26765cb43de971521c25e6455e933b2e5a1ef4bdc85d92df95c66861826b20b91766b95972d0f6e1f0c3d787bd25521764a1f96d72e321392b8acf2f069a43fa9c6d38d2dfb4aec87fd0ff192f325c1ab835918454e363db87c30f5e1ef411092a90bb250fcbe296d72a8a19e4b8a97cb1346282c2f497b6a1c3132c55e869d157a44e489b933b225e1a1cbd78c791992142c6c14abda8da2af264bcc3706a631ea55ec6532e56602cb96933b24de5f6cbcc981521c2082c3de938d25762af4a0f972d2e564cec93797db2f32602cc0a90e1271a1ef495d8abd0cfe325c044808d0416046cb7e976906512af687f8abd2bc94e36b958089011a082cbcc933b2e5a1edc3e187af25524e34c0d81592e7d6056105842324e35c140b750e1ae5a5f6cb95926f01120234105981521c203c4b7e80a10146490c9384abd957a0d64bcf580bae566064a36972d2fb65e64b95926f0c321ef4194980b0ce219cc32696812dbe5f42c05d72d2e5649bc194822530160224046816704161f143db981d2c9a048c73f80f101ea325c016842902761414972581dae5a5cac93797db06520224046816704165e643de811b2e7e5da41e483c52fa1))) (q (ReplayFast.packedGroup 6 0x148e71083e31c72167c68c8e0287c7000c1f18e330846107c20a85231ac23a540ea88b9119223841ec8d2e8a4738e429188bd118e22ac46981d51ac6128469d48d39d2e12846c248bd8006148c1ec8e39117a128469d88e11a2d22f66b188e11a61148e0018e3907b2148c23288d311aa232445d8d4711c2075469445239a8e0f642a1852303aa3a4469488e1118e1fdcacf88cb1d05148e1ec88bd117223dc46488e11a620f642a0853f0a46068468b48e18a8a14fc47d48cb896232aa22dc5450a82374cb34879908963282026c04d25250f8e7198423083e10540018e390a8a14fc1f184931ac63a5c0ea88b91192116c08583d91a610f8e0018e390a8a14fc1f188e111ca22ac465845b1a8e075408583d91a5123ee085845a91e7167c47982dd05b623ec1e8889f1156100c6f048fb8086367a479c59f1a8e233e01e81d5116f22dc1e844038a8a150404d86170805170e34385450a7e1164467884d2bcd135e2a2853f313a116405dc8c91171000e00184d7017514963f3869889af16d42dd85250d3a1a1c26b45258b7638ca26bc5450a8214fc6528cc91c9a330a1f1c5430a7e4b2a04ac5450a7e1a1c04a84588177000c71c84d70b8616d46e18d65007616ec76382cf0b3615142a085430a7e0f5c4a281971ad23b043b3852511e623ec3fb8819109a02f4a1580bb1a560024699810504d20f8cc0b8e889ad3150429f852f0a6a33024a2cd6500763b1c1678945082654bc74c49459aca15142a08ec1085a25145898405163125160d08d9089af000c2e185b51b8616ec763859b1c7215142a0853f009a108420b8ec11d321d9cc4e88bd117222ac47b88c9123e149422d8937032e041415e82c3255a37c204ad4bd119d000e0018e0280f7151429f868708b2233447b881d094235fa001ce390b3601ec26b8003012a01046c7849d1a320f3444f894511a2119204ac0030b364fac04a83d1128b227c45087f711920f8426a8eb11d163af42588d7b1213109c202883489ab151429f9894812b150c29f84970e2213541e940038b7a166c2a285410a7e251444f88a911421fdc455884d11920f8422c890907f20ff41fd8003012a026c2bb8d691b7236ac7044db9857a359a6d5c59b27d6346470d8e210afa12c46bd8799057237bc24e92550bd24d8a6bdc5410a8632da6b4c5bd1b3d25166f383cd093a36fa484ce090b3634642de8e0f1c4225146b4909d121236e26b4c04327d6386a4a2c5410a8612c441a8405196d20d62a28543193d135e03d8e390afe166c2a2853f09ae20d401e8d1927d60f4444f88a10fee22ac46483e103aa11643438d690b7a36e46d58db1128a36f26b4ceb11d163a6c75e894589e212c423a48359c72166c41a848b1213119446b88a5079920d671c807b09ae24242128e3900f6135c484850b0afe166c2a285430a7e25141f08d19106a128c96788a1119211643438eb11d7a3a2c25884751a6f14a46744d198a8614fc24b8711079a135647184d4928b166c2a285410a7e22bc3fb88cb1176227c22c83d10d0e000c1fe8ec2906b151429f883508b21a1c6c948358b3615142a088c7119222ac45083d100060ff441a49098a8a14fc69f85bd1ad21a1c22c88c911424b3c69d44d780f6178c11385c509ae10946a344d78b36010c1e8889f1156075420c8e0e83ab15142a0989680f738e40ea8e2d0b6216dc4a2889f1152389c455884d00f634dc68c989d1a52106c68a95611a2d01ee45088c9113e22ac2a2853f1c66627422d8459021601ec69f841b1b6101ee26b807b24a920d620d8d8489af00dc454884d25ee142c45288e71062166c3d281cf03921e6c2a1853f1af6128c48495fb0c6a2f7c72c84d7106935eeab18d7a9cb3128c00249458b36251469b8d1900864cc2713ce271caf12742518d8e9c4f229447b8e33103a389a0eace391c5a16dc0ea8d9e903b150429f98a083ab395cc47986d0086379c454884d25ee229447b883100f215040e781c903aa14fc72c810f103a20ccc5386351aee128c29081ad0009629e6f388a9109a24246bb4e59aac235da72bc0790f4e07240ea879b314e623c6f3986d1152213472b85b11b26242434589331046043c1658e589caf629c6f388a9109a01e472b8d90b15309a492a4e578f4e07240ea879b12121a2c4998823021e0b2c72b53eb89164faac53d8a71d8e16f46e153eb87a64fac2324ec39d8635a420d8e9a88cb15042a186a908c9629e2d885b71b8d61ae2a2853f08b661ac1e658a5814600b2c51c0a1005962863b38520ac33042cb0c48b191ce22c2c4fc09d01464ac2c4ec5450a82184c1fd589b8102203c46743e18a8a150c1f0589984f259b2c4bc09907f962563438458b1271fdcacf58918a7e1514651588f8a8a14fc6f3986b08b561b62a2853f30d96236358830cb1170b64a8a58898c261002b0cc0310101531e332851b08a25862043c4e1010d12beaaf94c7095d621e28e838f28a1075e023806903ad6216b8f95e92561620e1d086fb0f8d033632280ccb0f701d4c3d5881841e158ac3fc5f90be61662c3ec7ed0ce6159c0ee844ca4cb4994133587b8bbe0fcac3cc701098d61be33a92b530de0bf2c3bc5850afa181ac3ac01b01f2099495a58738d7e1aec3e358718dfa1f1c35f84c8a13b1274245909cb0df03e415c586d9bce61ac22c54878baa) (q (ReplayFast.packedGroup 6 0x109c026842c8903150c29f8cff147228ec2a08cf530ba0e345f395e305521bd4981443f9c9a10fa22dc5d32ba110fe6bd807b887e150429f807b1981110e2dc85b30d3101ee03d81dd09be1a8a21fc07b03e214f4001843f30d207ac0f2853f080a3934a178447078a0fa422d84e10df21f1c262875b09e61354221445b80061b9c2dc85b30d32000c2d985b90b8216fc29f8ccb1992116c73e8ec71b8e17a492a445b800616cc2e085bf0d0e120473c4443884e16e45018598887f01ec0f580030a7e1ef433d8677088a131c26483c90d6e10fc26e8a0308b510fe3de807b03d61114264847100061adc1e4844311ca03fc07d81dd03ca5804726942f103a1b9c01685bf08560114b7f407b8f4e49e403d87a72f2612e425880030f6e10fc28481d91172386c6bb848d1c0522e6ac8816a903b160c2ca86e68f4f207403d44d58b7e4a4c00b859888db16cc373445b8dc616620eac5410a8639847348d53026211b494f81d480f701ec2a0853f19820fee10786a2812b0f1c45e407ba4f201ec202809480f7000c1fd86b70f7a5b8433b867b00f6166204ac0030b7e17042d9845b0902398404a8e7889031204c4e8e991b621a1cc3644819156227c45c88c909aa379c6e1445b800616e471943fb8f7a292447d407b8a7e3934501400387f6116c3d396bf08b61e9c294800307f6116c3d389450f5638e42a2856303b2141c2408c9c80070fec22d87a7193e1eb44a2807b000638e42a292930a5200442b181db098e4d8447b8c9c993f15142a18c9f128b1e9c726845a91ef3aec24d8d9089270634016448191ee125c24984811cea13c473448f79cde122c24e8ea909e23ae2466c7df0e711fae205852d0c8e109a3d3c5450a7e328c22d83fb00f6000c71c87a70a7a07243cd853f119a0f24479846f140632bc73588f709760fa43ab8599081e112c9588c0903ca07c407b85070f8e2a744a28cc91ad250bc66686cf19961fac63b8f2f2f2260a431688910c564c7ca4649458a7a14fc4ae87e7199a1b3c66548f79cd6111c226840f03d661e42cc48cd88b610142a1853f128a116c1fd8e3911ee233428481e525621ef43d78ce90d9e1ce467e48cd88b6150c29f8945147228ec03d80031c721edc3ab84470ba62334674494588b60fec47d89450f7a29263db843f2ad213124a2c45b128a07ac93c494587f623ec22d84c50f6a249693c890983ca110428448fb898613040f587bd089923e6107956e875753041d548e18fc614cc2b0445b89ae0fec71c854108b615843f488e088b7116c26b83fb0a82150c65b86f92ab1116e26b85331c72150422d48e18fc6116a45ec4070b310fee45e85410a7e0fec66048cd9d5e123c6c848c7888e11243de81eb09910fee47088bd07f6000c2a1853f119a23e41e488fb121233fc52488c6921323841fd89090a5a2392484c8bd11f2150c29f84b1197123ee2a1853f2562111c0f284b1285e33fa47cc8e107f622f446685030a7e14b466648f78a06150c29f852d19fd233645e85430a7e32e471c88cd0d9e22f429f84e1199523ce2a1853f1971239622384490f6e5382281c5010a061edca7548e18a8a14fc45e8ca291ab064ca2a48d38a5a1402466c8bd119714fc65748c788de39aa45ed7bb09be38e445e85290a82150c67b853319ce1b3c67c48bd89be35ec1fd8e4909be20d23abc7570eb61662291c67325610fee2a18545117a101464f88bd080a15141fd852309ba329a291c5450a7e22f42028ca287f722f420283fb00f638e42a288c70a463272463c8bd080a624445e840507f6151464e853d00061c244638e390a8a1b3c65448c7a8721f8c3a981df2e0660ea45ecd7b103b137c26b45c381ee1132291cec1094236421fdc5410a860fec65b85450a8614fc294840519b914864268d2a88cb5bac30085d308990fee1fd8e390a8211941fd84d78a8214fc660446589ba14cc22dccad198e1b3c66243fb9c720fec27885450a7e14a42028cd50946122c6c543fb89e238e42a2853f082614a42028e6919aa123c6bf43e38ba21bf42cc43e18fc21a7a04ac68709ad01ee03d8e3907c20f8c701407b80f60f8400183d908424a4c209804f07f61a1c26b80951b610fee68a85c31a7d01ee03d845b07c2000c1ec92931a62013c1fd445b87c21a1c71c80030a8a14fc22d85c308b2233447b881d09424a4c0278d6e88b7000c71c845b09420f6468b445b9c72167c1f086870ece207447b88f9124a24ec978407b9c720f841f18e751c720f841f1807a87f7170c6df43e38d0e167c26a84d7119222849679331007a34ec6c283cd093a4b3c20d8d8e87c338e41f183fb1cfa0f842518d9287c3167c73e8d191d7a150c29f83cd113e1fdc46883e108ca3a2c75884b11af634dc48443fb87c6148c1fd8e028807012c06e43fb883a109470785450a7e38e42cf8e57079a228446484590d06229447b889f1156000c2a088f307f6100c306845b0cc237bc3b185208a470f8c45e85231c0638e42cf84a31c1e233c69d452387c6380c45e85231c72167c1e6889f0fee23441f08465118e351c2a188cf11963a42463cd57119e3a0a45ec52307c638e42cf88bd11a60f3444f87f707c2382471c8d470b3e61ac0858d1f0b3e0f3444f88d108ca231c70d48d387c6380a463c5410a8612c4af5840519cd22f620c8e571c05) (ReplayFast.packedGroup 6 0x12347e34f55893251a2797c6b708f53b1e3de87af0e793b0ebfa96b3210a167484146df8db21b7c2cc4cb999723ec42458fba9d83088c03583c5008a628a75ec76917bd3aee37c84c49d73402c24d92369d631f9c2494e758c3e39d2757cdd906513aa602083d09d37195c9374e99850208fa74bc03d1d2b16842e595ca9d231f843504e8ba0e61c4483b4a6394c60d5452f4e8985ce02841704e8385ae59a273ec041025a1264a514e798f5a1ef43504e75aca60ad40528300843741ec94d821a9cdf010424f93d09cd319ccbb04e61a312460424b91549cb703d41804e5981ee148a72bc15b0df213842624e498ca61a7a71cc61f05b6374a719c1ff2d9538b63f093cc9c4f0564b5245f18d5617c2430c86100093886930935492a7254c82f82cb1f11386e27897be9c1f0c9c9694e098b965722701c5c1047d37c62fc86f49bdf161c2bf86009bc309949af806d254111ae468846a9b8f1fdc9684dc38d6e13c423d4dbfad0e4ecc194832d0b821b9a6dec6fb257536e628d8ddc842b07f41c580b5042936c6a0e81129b570e04a114d9f82f60e240d643eb8ce60fac2264d87856603ecc424ab19b0e350a123c12704321aac09688410fea091c558468f9132231422a866501ce51c407384551132225c411892f022a1a3c057862d0859364e2a594aa9b23161c2bf86069b1f036cbb34d8b81ea361610280d1024535fe23884c89af752941924d778fda35be32b869e9ad303d46af87ed280e109434f4d6588aa2e6232dc65b2f15358e2de8292838f1aa409795ac823343ac8898363224d044e08981c7023135860f183789aaf1f440be85171b89354e073958286db0e04a11817b06d9351e33986a09a7f1d64b744d3ba8424d7c3504d3785660294b9a4d3386b24c2a698c26b04da3c3a697d7fd216934a6370873a9a3f1bec39e4d198cce345e3ec984708ae4fda68ac7d9308e115ca504d1183ee51ba67fc4f308e9327e2d48c9e99fb47acc004cfbaf7e39ca67cc131311933de2d1822a99eb1ef4c02834e99d317dc2fe859899cf10a4c20843099bb1684c014cb988fe125c7da4cab8b4216ac92c4ca1a3a2478c2468ff6993f00ec167952e991f16142be8600991b088cc154c638bfe5762630c3a102ba5aec621c6fb06992f9e1898348966b52dc0db4b33a7361a6a55bcf55221242141608fa4949300e40cf80bc947716a46908d2a94731cc4a074a0394064094916848d2499280e80684990906489a4aac6490f15233637088cc922b0d4c484c243216923eeba28f4703463dda479c3cd278a35722f8c5cb066e09cc2f88915252a049c126800b061907ce0f9854703c215340918a9491d70b64bd148db857a552a467c7312fa1232e245965b278a5faa41ac6a908d506360c6813c8fe34e34080987a8f4f14740fd93e08f4b611c98797a48f43144c4af479b8a2a538a3bac8eb11b5124e9cd86a080f707eca0b400380f6124c26f800310691dbe2e983ee89af1adc9a14493800615142a08ca100f6083c03d85290ac506460c88492897b0114c52443f864e0de20e4d4e90ee501eec48800380f6072426b87af0f56101422392b1087e12f40ee800302dd14f63f387e10dcd072629e88f28007135c0e4807b0f5e1eac001872f29de10143c18447256210fc37381dd01f612c42bd936b2ba60054b5b453d9c9a135a281c2850c11135e26b8d7b0903137c0ad98508393140c29e80030d8e01ec35c84810fd21f8c3f884cb09be1eb43d2854103921e6c2a18cf9191a33dc3b78e5b0a8615043ba8c8c8a7b120429e8d7a8eeb0d54a278c428edf15042a1838f07062ccc9358c608a7b01ec00186b70f5a4d0a281c4d70903000c35b807b0f5e1eac202843f888e2424958407b887e01ec4654443880a53b221fc07b0a8207567268cac839f0d544a5407b887e1204384807b000615042a1853f19ea280c0ea81cf166a110c37385bf0b72101421344438d6a1adca9d41cf8a8614fc67f853d0a3e34440e7867330d2110c37341cf8a8614fc2a08cf50f42073c0e48cfb19fe1b1c20294250a06318c35b83890dce28e42df80af0851075603d85430a7e280c67f854119ea120438480030d8e1e943d081c90f36142c47d862d2c021dbc35286b50d6e25544a78943110a1e9c59a8405083e109428488d503ca318c9dd8389288e1dd41b58cfb03aa1264246871b1d22179c46747a78d6a150429f85430f4d23ee03d85430a7e280c67f854119ea000c36387a1039e072447d85bf0b664d7467d850b080a14bc2158b35015e28e41c48c6309ab064c46a847909a928e6a74934691f7142c24087090006280c03d85430a7e33fc2a08cf50d8e1e8437386b50d6e1014297850911aa2cd40f28c6327760e2467d934712ae226ca4888fa9407150429f854300f633d4001852d0a8214fc2a18cf50ea61014b1286b70a0525160c984d58ebe0de2240c43f0a8601ec29f8481166a33f400186e119fe13541c788fb8766323a26ac07b087e33f429f854309022cd400186e119fe147c51d86db14721b8c735854119ea1b1c3d0879b0ee6255c44d84052562077407b83b5156e60a46474481887e14fc03d854319fa28e451d854119ea000c36387a103921e6c3708cff0dc61b6cc2a8e6b191e120426a88f792ae22f644d92748f4f4d1467a44d58ee61dc4285862d080a))))) (q (q (q (ReplayFast.packedGroup 6 0x154c47f890f0dde273c73989fe907747441cb8a0b1ab628540e289d30dde4e84a9d898e830306043a68541072e282c6ad81ff08ae611c47f883b0dda15544de483b9ab6611c47f854114160f141e4883b145639cc4ea86ef137b243c33286671ee2285241dcd5b308e23fc2a0850d107626f4377890f0cca199c50c9455138926f66ad984711fe07fcad8890f2c0e1c343d294aa9077356cc23890b11fe07fc1e283c92b4256c448786e90992053c41d80e501ce26f2ad8c6650cce26f64e99455137956866ad81ff29560d543d254c186aa4c2a4ebc3c507921bb437789d69f5f122c7d74537804e006429b946d1cb7197c06e45d98bb2396a691cd232efd52366ad8e331216226c3ea94ab30be506c98589db07160d543aa898b2df2273a9dbc97308a6115c4fb952f14114e9e11982de9ce31f54738539fa1d6412c16191389a2b07fc68a530fa1d6412c1608f74a47707fc9ee522f8f9e6194987901ea4430c4419451ff81224e7a51bc6652981150e2a18541146d47461e283c72ebd46de1c493a693a70f141e489d31ce628624dec3c5079226f473989c4917f356c10e8063117d46ce1c6938aa363036c0df49d7946e39cc4eb5197aef224027e8d3d913e135963328d649ab7356c4ff8fd1099a27ea8bac3c5078e1144baf89f6a217412cb06912891c7136c47183ce9fa33f4450250f58fb61a427e8cfd113f6133cbdd8a0aa08f080c0db8fff83c605ba7e8cd5b13fd3dc6a2a89c29ec75754c144d5b899626ca0d5c1f902fa06aa655c7430fa21dca51ac27728d126ce1e283c92919221e443836a935f02d46e249a5843a269416582bf1ee12696031821d1eb60b1482348bfa1ea4162438c2b921f521460f487c68d63416413590be8b2f16bcb58457386c20c3a2b6c6fb06950a6619b859719f1018e0b8821d057a552c031873b2f4215b2031d133043a0af49db826902e2552c1e285732b260a6419b806319f248ec2cbc871117e409a14cc171043a0af49db8281217d018e03185a10b960cdc14c45738792462a14cc219043a0af49db8269004e163c1dc83c50d6233e44388875117e15e4813824905320ba415b910a80c7087415e8171276e0a04134954b07860f141e49213244248ac8e890db0b92018c2b9832723660cdc67c8851049915ce0b8821d057a0f0c8e8954b245648bc39d87130adb3f4451a421d843a57221efc0392b6108768ba96b32b4205c410e954b050e5b2a10ec21d2b4215b439d96b31fa226cc1198657134a483210ed6b307be26bc04c803d015e05c41dc83c507920c9c2b68fff240a47fc8d8812f091a356c10e889f1152049c3fa883119f2018c0a583351ec60a042cb456d87be26bc04c856d103222a4b5d965a8adb26bc5248fe687bf5acc0b885a107be0a1c8cb43dfad6626bc01e809907be5684b6593b687bf16842b9856d07720f141e48cab249648ec1939023236e12341ef56cb8b02162432b8604ab4326bc05783c3078e10aa4d7c9af004205c47c196b3276e0064ad056bf830e0dd2b5dc3c91fce5724246918aab270c9c88e49afad6608cc4d75175878e45d298acdd113e10ffe3e7972082a3054422b931487bf04c41e7889f115623443fa83ff07be564ab59d5c92bae4162b44c5a70c2618e448f89271156229c00383d0ab930f0c8ac55ad806a16a4690822ca63b1f3c98e4d6186220d2c1a487b51ac1318e37d8c62ab3f624c44f5583ad12020a927c7b50f561ce2813c5cd2f053f461e183c91fa248bc813848d249d55be3da878aaad308cc14443b783fe1f74ab4855b1216226c48292892ade54bc4fb83c3078e0edc50880af0caa10aaab7d52f2ad21f74ab7982913ee009c2c782b7076e00ac0108027003243cc1628208aadf28443f0865325f155a6229952f13ed54ee4698027078614e40688ce6aa5f0f141e3941ca9d707fc22b93f8a96b056ca5a4d698cea35a24d2c9a5146617a451a54e98bb22192a71c3c3078e034429c842ea9c355044f848258fa6039c22a86650bd22092a60c5e92c0d367e0578d9e94430f141e4853f0a8615145108a1909be5232a5ec7bd05f952d61e283c909be130a46ac3c70792276c46a8a0094971f944f84a4783b20ed2522ca45148e1f645254a458fa61f5452254abaaca27c2a51c7f529432014041548d82b6130aa38c20f306151be1c4957891a70f1c1e4875311a5515633f83c5078e040422748cf8fc21e3c3db8791295e1a6c1e283c9119d511e06d842ea83b19cc223479382021e4aa0bc2030375232e2d588caa81f27547398a2aa7ef15ec2c385f316654fae3a193ff0f961b3c47496ee8307060c0dd53e38d7e11d29f0c82129fd0da647f888506d14bde1018ce2a5e30e0cbc452d182b613840b752cb8f8e13ec930529f8f0a1dfc3e3529b8b7231aa935c6e30e754986c39847aa49b1a7c35085d3274549062ed87052ba1433e12190cea44f146c03d51eb88a22df28f1c4df0ad1405e80b848d2481442604696d6a13b14740fd93e2a13702ac20850858bb61be4ae850778ce6490a109c2132f71186630c861b0f8d296622b8a58a01b197432585989fef14ec6734fbb85e652d4b294fb185420b7a635d34f0b32187c9504b4189e214ea2e2c6e30b892c365868b4115fe0e3c6354b4187022d025cbc2af0cf221925c7cb8f08a62e5a7d2d0812136) (q (ReplayFast.packedGroup 6 0x348a031c4e330a500ae379883a804f0dec19240218df61bc200cc36900c6156c10889f104d200ac0108027003202442c78209078a160450443c580c6356c0b884e3140a08044fd83c91cae041438483c3078a45d4aaf979b120a24bc2a18f1922ce455c04286cd101e18b448e95990d191b361e283c922ce016c1e191572d1646422a1c9ff1ab60f2423185431402401c1c1898b1bb628422c7c063042227c46ad809102e2138c50289fb2762262c068945a8b0317fcba7455ba95625cc031858109c628140ff93b713f60f2472b89ff1ab600ac010802700325e6c2ad82090b1e28443ef88d30cbe28042aa89db0eaa1b843c5458f87060e3c4ed898b030e080ca83455b9ab625cc0ff93b72f36156c03c93b1071a262c508853927011606a55817100f2018c2ad97bb1409156e4b981fd1ab64edc3ee855b0d9a24144fb928928aa23bc4e0436986d2160403180210032024c2c4c4e302e116061b480630042006404989a3140a4c540318d5b13f60d4c4e793b302b20c449b989db200e262a1b4c36900c6268c4e783530e410da603185810b121bec1b487e92e2e138c302873c86d3538403186fb1ab616042c48a05276636f41008305276a515418889f713f6276c1b48a090c0a1144378979b070628421b4c9db1ab6009c2c79413052a0ae41b4948f14210da610096c107060da23d0c7e70bfe1cda390c21113e1091e33382468de31f7cbcb46cd81ce114c9ee901e8cd734c46974669915641ea2c9ced11e190f86477945d12a10f1e43e8844876f1edc3c6424784820bc210ec39502fa392a0dec6fb069d06063e7855680f700dcac140638302018c334898b00f6282432981bc80f7356c50586cd140a01ec46a8e711216226c33483c50792091c10e84e5267639cc4f894c1139d091e6ad8a0b0d9a281403d88d51ce2242c44d86692afa292a0dec6cd004e163c1e283c9119e06f43de86752fa20adc45f41bd87c219a20c0c0630cd201ec0de89da80c7018c123866900f614e40c083b71355091e3668669141628144b993b72919018e4c586cd0cd2356c0138019048e139410e8063057a03741e386532a650f1e6ad817100f208743668a45078e5154a558a95042a25ca1e3c0270032356c10e82bd01ba018c2c782b7134a3e6a123c7210de21b342c98027078600641e283c70792231c54a866b01ba10acb00802b0042009c00c89fb12e6082405a82468cd726cc378850b0e4219ac33488d30cbe1e82335c6cd141619ac5028973141228dc4d147a1878a0f24a32815b09921f044d98e730056009c2c482332e9e0a2c170977702d20bcc1508195254d1c861e283c902b613243de87ad1c9219a2378c669004e0f0c00c83c7084e396c21446cda96a1b3403d854313f51b36334807b005600840138019079251b429989fb11aa25cc4ed80670de203744c582090a2a02d47d946c988c612b40e593e88cdb1b3436493a48cd319a44fd466b878a0f1c1e484e5118e27da334c5930b021b9c1e483c3266d150e4ff846311a914de3aa90e287bf1bbc1aa871e876f061ca0b424787860f241db41d386b21c8203dc07b00ce074c4c5407b93f6282c03d824714090ee63a2820125e10a6e41d87750f41091e12383832955091e3a29789040252aa03dc07b1421074e03d8a1103a6147c4fd41d392fe074c0fd81f903ee28bc4f892a512f1074e0e98a2112fe285429b8a0b0f96091c4e194ab05361994334866b07be25fc51994ab12ca0e2450587cb0e8a05ec6ad83b91216255c2ab8773260a51bc51786c9121a35a44918979135e18e21efc38911790a6e1c487cb0e8a05ec1cb89592de220e444d888b0d9a06b48db96af07be0daa123c3890e8a05ec1cb83c3078e19b44ac8913107224e40d6946f015e18b421541d392fe14dc1c48a0b0f961d140bd8397077251548e8952f138625e451981f701ca199c2a181d312b25bc441c886d11161b340d691b7267e0bc41b58097007204ac14d82472ad5150e6ad83c5078e0f249628a2f1c9a231c22385430cc64df24bfc5930b0201ec3738a0b07860e2436783c92001259e2f4969e80f7234c03d418187860f1c32f944680f7060403d474b8fae257c45e88f08a6f282c1e283c9131d0ede7d08faf1f5106061e183c70a6610a429b842680f7282c0c0874b148201ec4dc896714821d8c1db957b13e10ede6ad83b712fd259e32a88cf87860f1cbc6407b8faa356c1e183c70ca654bc50e88cf12fe10aca718427015e265c285817b070a01ea467cd5b203e242c44d985f29551d2e0c08a0513f6194c1b080270b1e0f0c1e3850d0e9614e421780db0572233c6ad821d00c6443c85082c324ad1d2e4ea898a830328245228763072e282c6ad83b9030228b44b38a4113ae14fc4de8a1d28aa47444e3897f0cce07fc22b98471a2a346447f94050bca179c48787490e964b9a4dec53f13ae0e5c33289bd121e1d243a589c5132e27565258d5b200d274e32f9766938b114433289670ec63f446ad977f1216226c482892f04020ee493a94050d220dfc2f285e725cd26f62288d5b11fe4e4cbbf8fd1132d06060c08a049077118cb624181948a282c6ad818112e6474441d8665142a071428694ab13a60d546c1483b907627ea4c7c6ed0dde503a41dca45030225cc41d84510e9a15041cb8a0b1ab60f141e481c50a1a) (ReplayFast.packedGroup 6 0x1d7cb7b4ce983261d7caad847906f1337605a944c991b281c0dc4c6b815a18a415b4be784064e140db4b9981fe00b259ac649055239ec2cc4b3381aa03144db4a4bad6a4db2523c17d27d2569cb574a45a71a112cc3d4a4388ae07fc9ef4a4188aa5aa2000c0010016052251fc04304ee4bec2cb4a3d8b16160c3034a37ad7a1a6a519c7430a1e243c47f8180945f16ac993495d8b3225743004a2d899a5e72459c8b3204d28ae2ea82210b661cb495e98690c4e1662513c0330105175e2eb983c804b0094015401980323ac2512c0192211288600c9542943f00646354a1d80324a6a36fc0190dbd286e00c900c8c9300643244a1980324fda50bc0192a01285600c8df09427006467444bd803212f24aac01912a91d5e00c875687c700641f14a1180322cca0c8c0190321282e00c8b34892700642494a09803260b2503c019296d281600c97ca94030064a5446f580321bd24ffc01928ad27ee00c987e819b00640664173803205ca4fbc0192ed127d600c97aa93e70064be749f1803258820b2c01902c927b600c975293d30064a5c49e780325d624f2c0192a7d278e00c973093c300647354961803225824efc019299d277600c92c293b70064aa949d9803255524ebc01929c9275600c955693a30064ab949cf803255124e4c019269d030600c80c0938f0064a7b49c580324ef24e1c0192735270600c92b6937f006491c49bd80324c624ddc019250926e600c9282936f0064943402d803200b22ccc0190b3126d63b3863a9367169c94e49b19e9e0b2481749ab8f6e1a82428c1e710a1261e0fd8986935307ec98e47758fa21dd24b2c38f12c9269e33390f4934b0e3c6ab47a584021e924d1c5b32f292666050975c92fb16544be49978fba5dfa4cac6bf19fd0fae07f83ea932716bc66e49918fde4be24c7c5a3313126360fe97a482bb05745f3498b8006385a4c4c01905d2007c9dc411183fe04424c3c7cf29a5260e3e896d093031adcae3497d8dfe4c02335c66b2062412c1388eea92f75f8482a49758b4e18da4b9d145090a44f24b8c0f7256125be7b382bf1ea125b610f82212e31159e107856692d71f8ca4c4969806a56d23cbc8bb20f51bcea8885588a8b0894110856c878b076c1da43678b06162c3024341844a08849cc408782b6021a19fc5e3051d007e4df801f067e1e5c4ba83c508a6261c4c1433f803e26fc1a082250442088c3cb957f264a0bec3de86630f5e1edc4c180df03ca0774a85837d076a25bc3ec821f044625c4100833f12d60dfc879905505862e6219fc971040225bc4b6853f06ce0e641128221044646bc882833f21a50d9e4b98968868326fc1a089ed2afe088c11082fb06cb0774a924341803e07fc082853f137e1bcc11082230fba0d942a2897b12fa506c1b3957f05f61ef433180df2a160d044e8497b86ca0894111868fa2320d8c8794545930e281a1b2c9bf003e0d941128221044655fc99282fb0f6e5c944f343c58de60884111932514490d963ee81ff0de608941b2941128360d9c4ee83c514361444287898d2dca289a1b3c50b0d1d0d96379821f044625ec4ee836513525e1417080af0c5a52ea1b2c21f04460d94a5d82c7059a41121b2c21f04460b141659044803f007c4df86f3143e261c52186650a8a089411082230f2e55fc17d898112ea1ef43d787b701be07940ee950b06fa27644f28341076a27d21a0c399044a088411187db03fa446487990bb067f0d941b3833f06824df24c3c22104464c924c2c7d130c925fe4bf821f0442433410f8221213125fe10f82210bc643341398279206d25d600f89bf0de625fc4ba898092ff007c4df86f308ae115450f496992e225bc1c0896892fb5144a08897588a225d24bdc22504460dd41bb81e50f6e32324bbc1fd1ac91dd61c198288de7040433f8c8c803f019c00f429b843e160c110858b05121812012c77512bd007e4df957f0442088c17d81dd0f5e159c4df87972afe0884a7f8223264a0bec0ee87bd2a1608940f287b706fa07ac3d786630b2a00a400f821f004a005c35184cb287214a423d897f130e0a6c37980dd084a0b8214dc98512da25bc4be8977053625ea4c3ca2713a2284c50b89dd0536286a379c98b0de6261c4c4899513220a6c4cc46f3931e278c4e489df13ce27a41cc86f30f9a5bb24c7c21f0b061644111898f05be19824c7c21f04463ba4ba889b71376269c4d8829b8de60a6a4c5c21f044628fc4f08993071207dc4c58ee92ea226d24c5ca3d0c5a35949a089f292ff1ef4b854979acce3e624b9c0db2f09259628b8caa878b064c1e24779844a088c9ce40f38032082c07980892aa60304a6440f3803204849e580f301811dde3bc87950eed255e14b866728061a2a48ec7b50f5a291c1bc465b8032196a489c5af2f8d23ee2ea828526f523be25894da91ab01042d595ae91a70de41ba86272cd1233e13a827b2071231e394872f0f8d22fe97583d0917b333458d85171981222ea6d887da4824aea422c49f091a479241dc5af0b42417241cc6f70bc11c8602480928d9b1f44b0283a88d1b00643ac875d30fd163e28a851f0a36340a2c0c8fb2031156e339814c8a873e6490181a11ff90f260fd81f903ee2a421e2c22504461d7c1be43c383d605ba1b4c7db281900664fd801907860f24108d129226212347ed42098fba))) (q (ReplayFast.packedGroup 6 0x152459f907b0f1210d46cd40e983e6390c1dd81f30b56010425183d31146248c02e80e904d20184b188b3f0c260f7431b8bdf0d065ab21f2c1f30b56010425183d311522134ab083cf07ca0f761dd83dc87cb07cc2d5804109460f4c452892b00ba4e0c36a85770b1e236c96d43dd8ed238fa1e7ce4303e50eee6aa81f280c333ac6f6405d81d207cc02081e91c5238bca7388a312460174b1884191caa018413981f30b4207846f28d4f07763942030c05d1caa07a4714841907f207840f980411c5e539c45189230b421c5c0308ec91ad6343c1ddc68725bd01867178d2d00c207cc0208e2f29ce229449587131aba1aa41dd406183e601847218e3d1c9d0eee0f48e2900ba10640f081f3008238bca7388a10ff216842b585eb145e1a1c3558b3a80c307cc71785a12ff501767088e2f01d24e0c02e80611b9e09bc6d6406183c207cc0208e2f29ce22a4418889f0fee15acb2e83ce80bb01749c180470f861ec40f0869903e6010471794e71146248c45087f90b4215ac07482690776153471a868725c6184c31b85eb057a08fc2bd85c110de38ec705866d086a288a02ec1f3008238bca7388a9103203a413493831c2201749c3926f1a920af404c8a491bfd01761ee8e2f01d22c8c68681e103e6010471794e711422324452892b113e22ac3fb85a10ad603a46e787171a5a10d46e583e50b1e0024005806100ba56a4be086d507fa1ff42f483ff08b10f760f081f3008238bca7388a91062227c3fb856b01d209bc6e783cf9a5a10d400083e481d307cc02080e9079e539c71743cf81d221840f98041079e11a4967848d07ba36246978dca87bb3afcaf78eaa81d30f740748d890b9903a61ee88a10ff2227c093886103e638bc2b585a10bde368471793830a8e0a0471d8dfb01d257bc1938e1d1b4637da2a3d383008e0784343854724de08fc2e08ec88b9b22a4418886103e601046e595ef1b7612346b843dda70636346b78d8d10c2244470581f30b56227c1dd93830b1e36cc6e48cc107ba0a146cb82190b990f76430858f03e616ac44f83bb0a9615345be8b81133a0f744204db390c21fdc0f0938303d238a42a684191b6610d4b2e8d97050a2df26c6c8a10ff207cc717856b26a61c4c6fd4d89a70635beaa582870a8f07843e187b10a8e15345c28b7d08a235bc5c34d3d894634f239ac287270d078639a85470a9607842728ea090c349540f941e183e60f2c0f0886108c236242468e6490c30784384854b0a92218423a86a51af207ccbe08ea690c307cc0f48e290a8e152475b8d8d0b562f7c02084a30ec63a3c43041e18e1207ccaf781e11c5e1c5c2b585a11af20104bfd8e4f04e6535a0f0c73103c12446b1d93828f7f01a4142943c8e6b132c0f041f383d238a4702841f03e5129ea65832483e71f0c3d8869f03d238a470284a7084207ca253ce050e6a3a84253963d1d3d1cd6702891127061ec42a3854b0f7e1394ac68736894f38149c1963b1d0a129c39a958d1c5d1cd626589111d4e1ec42a587bf0bc61c4439a8cbc971b115c5c64f67a5aa00ecadc4f4f8b0e15fc3024eb39866090c6044c2f89a25d241218c2e8b9b17344204e93acba10d4b1f88ae9d1f065c29d4e5583d2106c7144e3f9caa58a471f4e6b806a3a3a732cd891d4e3a7cb158e6490b31aac19b967910b23572723c3591685391669f85989c8716acafe4e418c861a7a6f1ca8b2f022a8a675d6291bc5200e40190269163008c15c44d999d622c426c4e3dac5238f221cc8ab11a210e2711d62d029135c66dd961b1ae1368e19b8cf89b3735647434d818baa1812680d633082133beb278cc499db010443047fd80821ff2675c4a725fd20d6c44800d106933562688cbe8b1f1aa4355858f1b75330630986151b6658c46cd4b3f8a9615247218d591d252cee2a585491c8e35647594b378daa15dc923458fac52368a0f7ce6b164107a62c781ef03d2151c2a586e109c92c8e1378da083df2c8c0f78e2296530d64b014b238b1e1b840f447b999de33523c4ce431c8a10d4720458f8f621ee428581e916461e220f4c1e90b1e2ca4676458f8a8e15242c78b370a1a144c59f4b378a92151c2c78b3b0a322cda591c1e90a8e15246758b23198236042c7851b0ca634026c0c5491631330628685130a2a2cfc3298b3c964733ac2a385491646145428d8cc0964733ac6c081e90a8e2c8c2288b1a9647151c2a4854d164a14345914d819d4e12846c04ceb83d2142c3dc87b116521e346764b2983d2151c2a48ceb16522caa675c5470a92147428b8cea9b2b039c332863526e936066ca8487093a3634b1e8d8083df151c2a58abc83c307840f7816e9a5f1cc486a4beb8a3214345f541e98a1607a4a0b4abb920a4a246974aad955a146455d4f0d8036024a768c4d327253ac63f094cc9ce71ef43d7867b0cee39c672487389cd75d8c582491d9392285a1e2c91d2e4e0d343d583c49cb7190c32785989c97191c32c86f499df114c22a8cee9c931b8c36d85989be31f846f84e17af5e17fcb6c89c29be319544f6869e878304bc24683c09bb716ac24e87672c720f526b4d5e3064935969588d5b83ca07740dc4d57859242ba698c203305d34be0ff8114948703945214a478a2e291a26ec7e92562111c0ee86a309ba0fd2691c5b10cc1340e03990288363145c0d84cff8326) (q (ReplayFast.packedGroup 6 0x48e624f8484a42312142519232a41f186c906c7590b3140160089004a3e3364c3808598a3d726e4abb51e594ae2a3c557889d156947465478ab306aa2a12556caad0a1a143c55a51c98dbe5af28e2c32306fa1d7c23a51b7954a114455751af89e258ba8d5c54d26d52d065a0842aa2eb1e2409e51679ff247c424791e4a21b1c0c37f8598a213064428351058c4a0f7287ace49065d43ce3e987d5199143c673a82fca143187c2cc4f718b923dc27e3d0811f8e127c8504e839d0615f498950d58b6e5cbc7e993ab0baa28ac3f386fb0c6e4354196868d0c4e1d5c3608760a1ab5cbc4de900ea1a719e44e49495057143360528102a05740ac86692110e2a4832866c7130e32483a84cc203036d42360688f9aa087502c0b750378dea1cda817c0b5160940ae8e691c90e2247122f8c7130be140a61bd875d1c89408680787b50de1407e04f80dc9f3b16f4b244f679ece3e7280cc2411a26163c1a386190b31403e370900d8fbe1e2a804c18b03e90ab61568e45ae5e08dc7225005803a28227fec1e503ba06ea7e8c7b50f561cda7cdcfd11f362c127e8c38d07162c820dac1b5036607d22a5d72f01ea152c50f4fb39f660e341c58b308a9719d4a0994d10a9638e27ddc1dd03053ece6458391160d2c8e33a9581008a28241d1972f1c722c8c0c589bb026623ec1bc87ab0d410cc63a3858f06613ebe10192a69f531a5c2d8861f0baa16642c788fb050a4ecc3034fa781ea04749bd8a09031635e27d0c6f508b13e7e3c087469f370e4463e4f998b42572a7b8c5a12cf934d602c85cb1a693ace34a8eb29edb082c0914eab808a01a47554f678e263e7a755d6690142161475582b28cd33634c3d4081806e020433488049eaf3634b464ec99c925af275fd5d90e7616e437a4eb782d2059c0fa4eb3ae5e17d42d886970a961662755d72f005a099c0c5831d11a53a9e50381f49d435c242db96c889db1d9c3b6914e8957240c47f88dd11d212a4255879d039613b20e4c17d0e86072274fc0652d853a3e3ab8dec9d0f31dc619835519953a161cf83171ccb1ec40164e5d937220b2541ca8315420d545454a7b9cba55d2539ca7514e60d5453d4e55af62461a695d18720aa460c7bf8d2b034238d44254e51aa061342727d0551efe0b2c8a14e4183be07c40914e3f8bea396a5e5cbcb14ed38f6154862a9c771eb43de869e9c6b00e441788172cf538a64258228979738a45e54e2fa1e245ba714c45317a5388e2d6966c9c3b54dc89c4e118b524b84979822c8af30b3c2bc4e0ba5761eb437f8e059bf616626ffcc6f08aa31e22e7c6070b9e1a7a6fdc66f1c811ac635891329bef277c34f4dc99b9237dc7d382c1221937de16182cf1ed937b6312841089ff13fc4284de59b7a181c2e892ba9baf29942298b7c9b9f2a0c2298c2a84ff0d4c121827e9b975e1c545490d954632a42298ccc902b02640d080391029235e3ab85069177184c1df85a50d524ba497044e99a2608647188e0d1c4a38dc2748e18906b06fc413c58115ad1a361cf868d07b910e609781a1007210e4413814a8af302647b344e98b4a184c1df84e90d5224342bc88bb11ae20d2408c435102137267ab908d0592410a6ddc9b902dd36ce091964d027a27526d6d1ab025a3fe2268cbd7179e13445e94da38a3a143c58c4da1831e366e0c5802c9b2f19ccb894d8d883a39626c4c37f2f3935ee0ee94589af30e840ac81f49ae3578cbdf4d6f8746056c10192a702d6023c503485b841603d40fa427f84fe216c98545c38b8660726b5cb8714ca2e142e191ea8e4b0f8c39243c586220f126aed3710c3e10aa6acc2ab031e52249504d4f8b625e622b2c7e30a6615926a5c51f079d35264c483029a6f01c403681f49a5f13d47974a2780b609f45134d2d8b3e4a3a2f8c59f0be1343e25194689a1b4e64681d3cf08f133ae0238e0299c70e8c1d08eb31a25330637c84e10e7112166608485204212748024485890a121c8074cc1a01240aa630d2d32bb92f7e05481f48f4f1d141c487a6967f16b401f958f2b5e24f4426966c91eb23d43734b3b8b5208aa02ec05d1a0528ae02e8a2a8baf01742eb495d80ba2572463c05d118d2c8e02e8fba8c33017430c4a2f80ba4b2a511c05d24c126fe02e92f69223017494f463f80ba18fa46dc05d1a6d21be02e8d7a90c3017463047fd80ba5ea23e3c05d30e11f0e02e983a8f630174b9e478980ba61ca3a3c05d30d11cfe02e983e8e2f0174932466d80ba500231bc05d310517ae02e95c48b9b017439f458f80ba52922b5c05d19c5153602e95268a970174a53454980ba4e5a17cc05d05f1151e02e937688d30174954445980ba26fa1ffc05d25790ff602e92cc87cb017498343dd80ba1f1a0fac05d03e90f3e3e596ce877705ec3a281c8875707e41c083ab275107ce37a873883d310d402d989b08b9078602e8d0307e503a602e82210ef61e0432393770b3101869b686e680bb35e40f9804100ba04bc2468e2280bb01743a38e3a80bb0eec07481f30b56010425183d3113e01741e78df680bb22ac3fb854d27060174b4681e103d238a42a58549044a0c146ac8b3b1d0e10642d88b3f07ba59740308dd70c3e23ec2ea83150b3103a60f985ab0082128c1e9889f115615349c1805d2d1a152c2a483e5077603a41e783dd1caa352a1eec1e10a96) (ReplayFast.packedGroup 6 0x5c22728c1f9075d2ede1c48bb69b472f345e984d317ad2efe1c08bbe919f1f8474886530f6e1e3a136cf05119e439413690a290a3079c42881872589362e5ec838f15ad34d669a8f3104e2435a69ac27d04e63c0a1d4c7d7075115362a6847a989f132c7284bb59af202ac4ed4b23affe2f1c1a98bb4944b0e7ca67491397822d245d18bd304fe2ec2464cbc12f3a2f4a366cbc117a62f3c5168bcc8a9719bc3388ec884c3090413085479a26151a22ec6cf0d9908165ec8bc115ae26945e841258a262fa205dc2bd2e5a3a8405d411d98960e1458340bb88ba194c05d40cb9f424e8a05dc8c926665cbc22e82bd040a0474a6881250a96545c05d93e90196234a2a5c6970b624eb42ea854a81770474464845d084644f48a1904d2e5a1a0c082941321da02ec7888105271a244c85b411d840a2324999972f023a046c5918a25277a03440618af701120114804802c944b2c8ca0987bf11921174512841d0cd1289622e8f57119119a68769143216e44fc30b9140840b232422e8a25189e545c69a93ad1192117434181050cd20812627ca252e5a1a0c08294132faa313c69ac8c9144a4cccb9789ab29a20494a004c4fa09a3c4410285a3006a4e3469a90b6944b2324999908d1192117459184232826046cb97972d0d0637f489e8c4f00d25fccc2580d1018610945128d85917a4522627d04d29ae5f52591c8c9023a117415e951716464eb205dc41d227e02ec8a048c98242313c46493332c9a368a464c45d0ca611744b7861f27565cbcb9682bd0c9e232434b86951f524eb473a948d2891232615e896f08ba187c6c2964d0d06452c4d588c9227e362c89e8415083e501c8a485071179362e2e4904d1eee00ec7cc82792771232615e896f08ba187c6c2972d0d06041483b984b2296450c82688c9227a105420f8a4522923114a6948c99bce515445090b71192519cc3d4d859b165b346c254d7a8aa42da6d1d6831f3522f645e8da31642144466354d397162e1428e8acca99f368475b4439891210e2a66cb8b071a2dd2a64c47927dd53062dc86e686e70dcc09b8324a977147458a4db3ae0a36ca9f2c7cf27c952e62878d8280331f9c73c80190b721cdaa5bc4a122cd52d6188944ea9571f5c5b754a98e8e1b9a3e3c7c730f21662a53c7010bc152969b5850893ef19d4c0249df93ee00b42a689dea9333e2c83082c121f9523637a868ca91341548aa91811fc63d54a37d055217609ac897512da1d644bc85a912d0c2e44aaa32cf79209e0b048774c4f8ca6117622e869c95a75cbc36f878a958f138462743f795a62b1c1aa8aca80e74f3c1a789ff00e6028c72c83f6a8b7087c724445f88be59baa2ac0430b965152a2cd5910e6d51561378f989a6b09d469a507b8af6161c37344f9882213e42184fa7815606442084b118066071a22ecb110fce0af4b96945526321a7cc3096f321f502ee21a845d017641ea629cb7d06b2329a30bc617013610d4b11965c96232c446294f078f7a4aea588d72d28aa61dc15e96691ba65cb4a2a80a10cea4eb42ea8b112f4d314ea2a82bd2e5a4c6487d4b11808a3e9a581c62705692bde6298b0315ee0e1c58849b19e76164c13b827113623c1aa2bc62707b9515615e81212a96254aa24d8772d9a3db2a23cb752f3a2e1281fd12720960b3489c4d8996ea2e146c48b6c9ed31f9c50c95670d361cdc5cdc66f1c912dee6a28e31059e36725b4cb6916f60d545cd4f3b9e763da4164903e9ed33d4c1618f68a81f43ac89c82c7224d4d567ba913905a2449a710ce212f664d52a06d7b522bd0816826914b1e2209ec102540ba09a452c13d8f10941302a415c82b7031619d45045403b0ea0ad2581c37f071a2c0aa00d3e901960de2629c38b07220e1462953f7856a0acc2c29722a7d34fa463e838718914fa61c6837f18b94d966ef82c71c610816826914b1e2244fc2d1803526c9032e7cd8317040a032c4ea856aa7bf34fc9b84eaba3320b3482c4b2396463aaa9eed04d24aa44f29decddf057e36724b7d51b12de0b2c162903ca7570af4ad993aaa773449c7ba82cb2095254e4a9904d1eee0b3c8a653b7a096495489453b58fc2193424953ab9bbe54746a253a58b4216748af53a180823efa9cdc5a92ff14e5e30e92b0a727163c4fd521fa21a0d3290bd10d289d400e90f9217200545d62c79174a70714a4a24537788de4b929bad54b02e14d4e2158431269f14a4b175305a70a4acc982532781520ae298ec5b125954c662db93128e471f4c39153158faa1f2c68453078b5616bcb5190aea60b175438b530186aa2fc2682c6f911992ce6682851d0a1e2ce297dc7bd0f5e1ce297bc70513cd4bc63ac875d14254ba62e99878a41b0e7c1ee83e587ca483296fc7c103da131a966c31313a940264dc90088dfb1f8437e83dca597186433049b7808a028c25e89b70a9a1312962c6190ec14b0e3f0869aa5831bdc13349c58cb2191c886437d831607d4099837c8b2316442c186608dfb175c1fa86fd13894af696994daa56f1e249b552a988124ac251bc7e7146d26ae3d589aa80bb01741fa529f9a6e097a0e7c6ef039d4a76b128474a537168c960528f83ba4aca943d10d07b94a160368264a00b006c802528380ba0fc2932c67505d2007c1d187e70dea0f72930c54704c9444624f84a3222142a624f84a32151)))) (q (q (ReplayFast.packedGroup 6 0x33d29f0d5eb2ba219ec4b8528784de431a90cd60d2431496e343905e8f8f0e8437d86188d271a4c3e34f4b80863d2a740d6971d02127c92d52038fbe40da890c3a1250d3eb69018fad033e40527e6d3e12a4123567e6915d234a3fac46a9120aa3713d423d551186de5854192545b854a516aa85c627118d1e4e9f993590f2548c637d89cea167010c9184d5d8b0a15f46ae4fcd84e642cc85c8fcd11aa431a3d3cb8b16da2e143d38accaa0f16142be8604a4b3392497d4f6d84763db2811d22b2046128c92c55018a3614645904f4b807600fc7a554e79fc612848c45013a9ce57a27d5d0131f56067c90054f7a29e3f74251913ca5d74bacb2054e7928a58baa72cc6b1dd146be21591af08614e0e9c1843086eb4394b5a83749e1b3c345bf54e3a2763f6c2519128a9c354f458d54d7871e312285ec211217a09ccc0750bd9f9a42e424690bca9a309e482d4e0795f62cc41c18b068c2f377c70386171c19362e0ef81b6971f43048ce826f20b52e363789822967b15fc3304b279b162f02533d7e92f4244dc388913a94bb2c9c52e8453167929065338b8f14ce29045c654cf93c21132a46c9c9060148de7bc80391fbd48c601e8f5089f713ec2798428a2a348dc250923090a7214c2a34c899912575c8a891532172455430b90eea8cf44a47ba913721d61684b3042ffab1601a4ac480f505fd516e12d859893ff44344ff5449a252507eaeb904aa8270d2c37f86e6954f0d645534b018bd22c02a03d0591f060b2c8a354018b42590c1e953f183b606da59cc54f16711a363f3868c81d319640744cdd87163372588c48f16214fae0ee83c2843b07e410e4a1fae5e287a50ed72f1439282eb978a0a9c7f5cbc71f43df8fae0f7a6b4c6b91ad1196e3bc865a91ab128c46a4a17aafe285a0b2c70502c92746b9789d093835cbc4e050e58eb24392911d2231bf14ce616b971ca62b1f4c98a4f9d83f64ce2741c2d71d05356616c8f9c81f303e46ac485b8746216a768c15926e5396e3ea8ed08d835cbc72d43738d820dca9efc64d0c824f2eb9785988a8f09042a34f6383ee3d8a479c5ab11e508762a0821c838f123c0e353b98316616a4d7c38b135d4eb628a93ea94770b3c51d5277871249da4f4c22513d1273eb7a89ce93e75cbc4f9539fa252412cb55913aa7271944b9780cd138617829a6d2d304b65b7a755ceab228d48e6827915f059e3de290fcfbf1fda0b3c7a351cf8406482472e4ff59fea3fcc24191cea07b56ec15496de99134144829903120aa185c81e4c25a17209ac8274b29965230941ab8c889feb11fc24c8ff49abb16346ae4e05afda3812798d0ff273e3cc45a444f989f210aa786cc0318e224546164c4f80263c324ddc34d2dea26ea039c07301a6313a6c6d21f04420d22627cd8d2e0a48e46278e3b069948e6627822500e60c4c0795229891248e4914533392c24f2a97ec7e7044a1a549c949ffadea27fa5b0cb9316c22dda962ca01201d4a062d492fca4fb1b7c39c4d79826e07d2627cc4f01a601ca627cd79189e01cc47d93ad2e5e363417382e52b1a011c21597d72c9a02b4510801d13b548ce9a694ad25c139c62f987e7142a39c2911cd1304d63672908cacd17160e3c5ba4c698fce1cda5b9cb0f06ae2bb24c3cacb16d20fdc5b2898716d52dc685b827322952b560ad95030f821f1a565cad515952dae5b58b5b06aa2dc256acc69071e0e045b94acb95aa5dd456551f1862e0dd2872c31906ed435e6718b84a11b350c1985009abd210aa7d4cc7b09a631c24efc7c513bd3db69ef95e89ed707bc1c78f5787023172748cb7517f2090c6114c2f985e39966068243186d39669199211244612126c6c65700e535e6ba38072989f514c0394a3d97ae2f041aa8bb080e75cb40394a19940a0f724ecc9c307b926de8f883dc81771f9c50c4073817601cc5a449ad8fc21e3a489cbd304122f02039d72b011a0224105826900e626dc48987bf30ee521ca0980f5141235e2489c26900e6562c110808d0112244c0ac89ad147a504c07a885b0152258451289d9032a594c09b9567069928f64898073044209a4a1f85850af6485c0ac820b01120234ac58a3d1af23db409b8e64947b09a4a1f8703044203c44e749ad8416532c489c26900e627dcc25820b011226b44db93330176099459189130bba059c6279132936f09a403989f72b16023404487e7029a17cc3df94871c4e504c42d86370c4e28224d6c9ad30f5244e134958b011a0224132825f0b0a504c504885a80e702ec9d680730f7a3632039c073122655c2039c07312274ccc9d680bb1e62059c1348e911bca0d3c2d88e3a80e73a44aa586b11d220224489807326c209a4c3b8a3d0176134462787ad24fa0f8a039d33304d228f4ac693ad011a022410580bb2502507c4db845b096e174c258807314724cdc5918f6b216926de51e80f71cb24a04a0f845b27e21eb43d989b69b1b4ccc95d8f30935b507c6c6869c92274eb403c826901765c5c6de8dd1135a19bc3388f570bc6244a7abd6bd28b65c62798cbb1174624545e04f05a41a0c925d2cbb3178624545d249ad829a552c3f3869f135a1f043dd8d131b3a09acc2b49ad829a552c2f985f90fce02ec19889ac9e0734dc1314ea1a70e4f6a702d1591aa24162428c18910a126b64d68e049d2309a434e97190b7a) (q (ReplayFast.packedGroup 6 0x5c3a614cdc917cd2dae19b90b8968f083c9594b0f808200dc77145cf937a1e2a03fcb4700fe08cc0b893851af658242e78faf136751fc27246698ace13922e7c07f0bea2d1c2e78669270a16dc4d949f38fc227cc34f49b3aaf65cbc7058073147a2a0c4d4925f1f3640a43aa843f1c8a1f8430f878a93533ddc8a1810b1e2119a65f380731fe63f6c7ba9127033e294a2e7c07f0b9e08cc5a345cf968e01fcabd972f270a30a402585f500e6037495680a3205219a403980ed26c219cc76d407f80fe55ec78590fe80ff173c5a3807f0cae26a46bd92b493532d1c2e7807f2fae35ec9c2972f05ca10ac11c8f6d015a28842e989b900ed01fe7f985b7047e004c0178d7b256a44a478790b51eea01644d9807f22722024c45881321d6449c16295f28b9f2d1c2db957b2e5e02bc98c938705ae37c497997d702e24c94265957f1b9242c45878acb07ee2da45b5817b1352173c5b24b0f961e4b62abfd38506f542c6abd90b0a5e75cbc95d86ff0ba2033471d4f31a21a4aea785d2bb0dfe17443608e3a9bd72dd45c48b5f17162b340e78b7e968f2d1c32b82e705122d1c0b884cb2e5e37c4335957b0192036406d89b902d6083c6f3cb752422534c7854b47851219acabd8d7b256a379c5a385b11bca43fc9db4b47851219ac2158b4729ca51226f3c2892af635ec95a98772cd2379c34a85b10d2e10746f2924d2afd379e144957b1af64ad471d92bb1e612d1eabd8e3b08564aeca728b46985357f49b94b0f961e391c1ab8b731bd630a26e4c0d5018a355e4dc937297bf146c6c140a5814a2f7a5a1c63b25e62cea55bc0152d1d26c62188b430855164e2c98ab71b9226c401b95f7101e22a46f38d5707a157f606b80c7137157c69f48bc117720e0c5ec54cda99a2d22af7cf9b164d17be24e87670bdd233e29988ceabab11e467e45cf8fda173a9efca0525e928be2598a2ea6ef039466e536793861a7a8fbd72f0cd61a7c2db89c29ecb1bdc7b2502fa05e2a2a8f7d2b11a0e03fc1fa5197ad7247dc3b591ee83031f3c8cb8180a18f4b643b48f2304e2431a8a6d14f229a1d9c8a452d9a16e09c4788501385ca57a418c9012a16342d464991269f3307fc0c04f8f8c2a348276dc40301da627c1f945ef8bde0f5276acf4702163f8a74bd0d10d063a5c76a4ecfae5e4ddc4e14e97a25242d474b91369a6b3b3c69a82c51db53b5676a8f949b97372c63b4f61a5b20f4276dcedb04fa09c48584ea184d23a8276aced51f1e00dc7b085cb1f31163e2c7874706593e667ca8f991f1d25d67cf877b0bae4f7a2f7d2d912e9091695d90d10d062d645af91291e1e42d489b824523e600dc02c93670bdd438eb9789bd21c5572e5c18acd16ea26945c54d218b52348411855c98f1211d2ae3c74708d95716154837aab73036402855b58cea285aad6cc7706b2332a8eeca97195e114c64e51db8c2656b2037c06f0edd2d0e202853a961f2d0c5874d37803a34da388d1db0e224772591cb23168d56c62f98b9b25f556a653280b5159956865c3863517153c0e2a38f02897f12fc8d55379b0f64de2accd4db1ac1135e0ad89b70d261ef426b91de9baf375c5c24c27984e511aac7c15b2a0a61e41324d578b56355aac1c3f5306659daab5c2232ad555fe87f912c94df0164ab14a6394c629baa63c5d300b92d469fa943c96972d3c5a88b4b158a531c5a65577889a03fca1e51d5a0aa3c5c13b912e9fe74d2c8974497892e3fcc24d91d4aae717ac2cc5379a79e0fbc9bc85db069d0c0e33f83029ecb1be41fa430382020c0a767cecf04fa09c47b24de18baa3782383c3dd0bae1c1a69bc01b032a34daab8c5b71b0155ae86d8e48a0933c8477582cf1da5355e7ae8d57209101fe01b807eaaaf170498951f38b42169c8f95555833e33b27fdc5b30e4e1cb437092ca892f125c24c8ffaa80b3f6c894913b1c86444a86dc6230c4e0ffa36bc13306491b4636b856f0da135ce6b98004836318d43e681b0a10334dca1e44c3a58e208426084c30bba5a927b5c6f92bb1366e33394049a0f27842234c9b86ee0de41558d9a99273dac7484c51af4a0ebc6498d06961f2c3c62883891935381e86d908104de48aa6f6d359089513de218842b09ee37b259ec58d1679338663d85e918f1312e6708e0719160e24625555397162dd41c18b6caa8b31f463b850f18e9550e5c5838f1599291e2318a46a10f143428c8cc69f9731c465a838f16293ece3e7946099c3381c1c7838118bd2b0e7e59086845709bc1154aa995862aa455f845519c12aa6228845715512f967d98be517860e3c56c553f8fb21f346784b0f96862c3a7a5cf4b046154f63c0877b224154ee22b8c4ca7e3078c9f8553794ce2e229e8d537226d19a692f86689a1306442844ce58d0e3fb2561cac31a12114c6724d7980824f42099c1331af154de3439138a137109c226909aa45339e43608e598ce21782242ce59090a12849144d1f8fd2347aa97c7c10f661cdaa93cb4917ae17a45ea55258b7218643bd8660a93f168ca4f521985fe5a1284ad219212945463ef8736a20b1684acc803d2be13a0632f82e6965b5a5c7409150965712647ed4a57a5d6379a310c621220913c65968a5708ae2caa1a8c4f12db90c861908350a9cb0af4a7244f189e24cda91bd237008200f47a3436588920d94223551d9392) (ReplayFast.packedGroup 6 0x145c0e44e85844a3a12156c2ad20513f3e11290189b2b12649c74b3588aa36523bcc77916692556b97895496e32dc48934b79a69a4f3a569c7df15a52d965bc8b649e934ed434e4be98272471257ec31919351ee65f68be90a2e2b72233c4670f7246da57dc3b307621ebcab64aa999fa2c9c1398fce94a3294457f845715f929761bf8afa94b70edcb7d4a5594aa147c5544a5594ba296c22b8a54834b3fc40d281a31e91295652e8a5514b52966b6d851b0a1a29623dcc4570f71581682a925522a947e6c118b3d143d3d9e7b38f8ca0f347e492a90789a93093c6a456038346450a7d6c8cb22fd150e2a18fac9fe33fc48e381a11f1957ce30f97072905164e2c983dc9edf4e7430f97069eb304ec99b49799eb23dbc4bc42f785ee5b32822c24f279d3dbe16582bf1edd3d667ac9045058a41e2aeac7131a5905862c386ff02c14f064c4920f93924a82347c68f2285371e6e3889e8f831eb43e051d9a7821b42597d20f06f52c1e5788b2f06aa2c1a886c15913e344344f847118e224762ae5c1f10f8a4ac2ae4d2b1089219ec1fa55a98d8604eca2a5177a1ee256c8bb557f80d21c82a73d4e723054bce225938d25e510e621c917ea8ab2e644f092b09627294c58e845516253f0e8c4876b23053d367a68039007e3d627a6cfc300763d322a1d4550a854c8e78e810b1f0946368c68fe9091e4682951d2a31f0d275e12889d6955f61ec2259322955b2ab4557527192da267a35ec6bd24e13e9e0f2844d1f4d535e5cc844ca97b123482b54a79f7e49547ef52a9a5523f8c8bf9463891a4552954d15528c641520c8c1910a112a4e0168b99255111462288a92a92f32c42f48cb2a78f2e6425e8448a50739fc9414a9195225772953c7e9278d2a469f98a9081fb60cc07e810107e10c8e4e0832305f52a46953987b0af659fa4b4c12d12d111462288a90a8ab068c0d28f4c9ae71dec3c087c2957f35cc0414ab98946455217dc98905f52abe5578abf0a262ae255dd2a72719154e55d8552a71332cc5bf85e91961196e32d9496a64b00dc0208ede9bcf379c65a46498ef61e0436e8648a647536c96395dca62b197c0f752f38892111c07f97f2a2c34184b069160a55f12c49c452a7a7e661ec4e097f705f548be1ba8484a44b07940ee81b6864352f419051fba0aa461413d8f16a3ef26249505103917a431e82d960d22b53b8e82d919d04f63c72190c9c105f607ac190898883df07bc77194d706c20e240f74a8d98f233441c78b1c88a3114422b8a8ca17329945c38457170942c6a678a9498ff115463f4d0ba62a1f3c3ec8d0a973303ec5cc507d80da1132816c9e120250ede3d783b6a03b1ebc2f04a5588a22952809c3e9294d19262a386489f372c7c2678b169ec337747d44f5f937a1e327abcaa319a21154654485390a6098a786ccb5162a145c6564ee39eae31f274bd07d2bae47ea6f3c50f19592e460ad84c50f5a379a1bad5e32f7e0dd25bbcb9104122dda6f3c7b50f7a26da6c4c1392fdd35c623a970d2b912c96957902694b7297452d845516491f063da87bd0f8226da181d52110420c0a649cd712b75313618894b50f6a0dda5b0cf610c712c9e8168245a44a4074245900a80ff01fc122897bae5e152c0a648b1964e1b322c9c62706e222c44374245848a195c2c9424580fe17fc0b887310be6164c2fc90e3048a138c265897a958f2e145b68b8b18da2b32122c24500fe164c3f392b925f247dc809842a848b01fcb9792c5048a01fc2ff817109c6132c2c9897baaf625ea122c07f0bfe19ac99180732e5e164c614824525b201fc2fc85ff02e21cc42f987e70b9e4c9427184cb2af636f4beb92b92afe313462581ef192642ec8628dcb218e401c62e497bae5e30a46f3459380fe17fc3f38dbd2e5e05c4270872b0e62164c34a957b0d1a43c456397a32c1200544bd4ac780e601fc2ff85932af61a540b8873109c6138426585f30cd6194c5638b610c3a36249d58b489b134bf41974b61883a2b1e03784471db525ee95b93371e19164e4bd807f0bfe05c439884e10fce36f4abd869f25724be45638f0d085631ac2c99329266e0d44b1a45938cd6164c5a44af39b122d224bdc07f0bfe4c640b884e30fce01cc335869f25724be45a48dd72de625ea122caf3052201fc579817109c655ec12290d116c114263ab850896c305c45c28b7509962dfc6c185190ca62e2a122caf305220914579c07f0bfe55ec6bd817109c217cc51c8dbd15e64ad4786424580fe1f9c1224af3abaa0cb24d9c60d1a4101fe0b8807f2c12080c9c28d7b254e26ca1fbcaf307ed2ca65948b609b93329c1aa8c2a930f006cb29407f80fe261a69acb1b08a62c4a03fc07f2e010916ab393cd0489261e03f945300fe0a44abd8dc92e5e261c3f696c91bf63a5c5b9cf3121fd261e03f972f0d3a193c3218f310c5a01fc1488171099655ec6e48e9716462dccbd193851af6004c95a95151a6a261a5b9c07f052255ec6e480730d064f6c7718f5f1ef23e1ca2a8f5095e72dcc1ac835315e53db65778355163d3b8e5918a63016a0fda750d5a91691372677186531b91261eabd89ab1cf20dec95d89869b933b8c03f82912af63a846e480af135610749c285072b953c2e30a861322053b8e03f869c9db72dd45c58b8514ca2d249178b7c9c174f6c6eb4dc980fe))) (q (ReplayFast.packedGroup 6 0x51bc5ed831da66e0bfe23c832e82ef01ccb958091023603d40308dd102ce138410580f70186138c046808912da2754aea825f2c4a0c7477f86cc82375cac048807302360d9c10581232e56059c057811b2b1a350c3d880610e62266c4ed411b8416048c057806101865cac0b38091011a02244b68a2515b2350c3d889db10c20bfcaea40c3ae56024406180f5023605dc93797090afa59ba0bbc0612e56030c6e881670416046c07b80f509c602440468089099601cc0bb964f2a0e5b344b7417781ea4b3412f40c380c2138c270972b02ce024404680890996082c6e881230186087caa58ceb10be5c2451296bd2a5e15ec2be8dd31d6e1ec4ae8886513b63e9c9ea813310b6235489640c38416048c05780612e56059c061958d0e62350c3d8832f044a04cc4ed40c3ae56024406182212c51030eb95820b024602bc03080c31a863adc0bb81670f623744271808d011228944ed886105fe5c6428840c3811a0224211804d018615f42c18a2510e10186b9581670122023410580730c121fc49a080612a4e25b42c889d501ea44dcb158b228b235cac04880730c1201844b695270fe24d0426f808d0112132c512859111fa33ac42f9709164e4fec596459184161fc46af972b02ce02bc56c8d430f6258cc4ed40618fe2137cb95809102ce02340448add01e203dc08d806124de217cb84857d2705018607a81f1041601ccaa8859500c2088c2c88ee88b2b236c4b7406193aa03d407881e50416165418b8db3065e2fa4b33806095bb5cac3f8934100e60244304808d0112082c5a2821f10be2d4c56e943927122d3a5a9c3a12cd12d163f8972b268201cc0488609011a02241058b4528722d3c11185912f6d2d3e5128af722952d163f88d5f015e5cac048820b00e64e2456c8d4328722b74112881d065d2b7610587f12e5602340b394392682137c0448a2526662bdc3fe8fdd228a123489e4ad9ae562b16ac88332933704cc19748fd97c62eec5a68bc315b25f945ee43c7878e23f23f8c0732e560244304816709ca15345dc8c952a4e598499d8bcd15ba266c3f8811b158a5c64675926f10be2cb45a08b26958b2b745a98ac5169e2d145aa81fb0dde54d23f8d72b26760e740b387f09337087cb8c899a8fe34ccc29d919c8a9b0244046820b0442153407a89d50fe25624bb596248a9b0244ac58221011225845da82651042161c2ee854d09912ed6048958b0442082c9698cfb02662ed45224c95aa825cac0488ded2e1215f49378c9501ea046cb37d6cd1c413256b9580911bda5c242bf885f19d6087c5dc84e500e6059c265820b0246525c99b96dd0962153420d975f1bf2325c64a54978c122ca45bf9497226d37b6aa0972b01222ee46f69669a1fe37e26f6c0732e5602443049719099637b407b8c94accf15f4b664ded80e65cac04886092e32059c10581231d6e02bc0bb8510860737b4181454d841625842a6566180e6549c5dc8b23226d33ee67d92d2ac9f5c6464a563bac762d92570d1a320ba0b348a54add95ba146c28c8ae0ac8713d4213563f98e230b41aa8cb2ac7b334c63e835518714c1e5e68bb117822f5c56b81cf17b14876983921c95bb2fb428f8adcac77146c1fb5639adb25a4c4f0485b80e6041442d4b2fae5e2cba8e9c6812e2521168e988451ff158d663c979d199137ce1208d1325664e1438b4c918e6218225dcd3cf1b7a1392366d25f0d9900965dc8bcd17622f3c0128bd096173244585451181222d244cf8acd170a2dd44b085111be558ce0998328977b16945de5631a4be4db4af740cf8186033c4dc55a1ab422d22a44c073020a5224b8c8d6aa7c357449f0858b0979325664a8c26ac5b22f4771562b86265892af9d5f32c9158a6b8c899ea59b4b34b12c349069a17749ea52cd844a4b32b11c1ed02dd1d963b28b84ac430ad42c29698abab5c645a44d899b1210baa92c5ab2c71340609c8d00a64f1ed43d595249a0302ac27e8d00a15f14445c24adba9b60a3a4b6c96d133516762ce90ab0b4a42b22cec5a30b3e1674857485b9ad6309a17fc0912b124dec17f885b0b0a4c9a3dccadb0f711d96bef8cc88a232e0c2888acc8d0b1a143b2413d83d604f45cc53bda2aa57548c0483b9076413c2d1915c94db29b482e4e698fce39a2640d3bd1bf931fe12794fe88a31144640845718fd4c16b97802d260a0372b0ad46920b1576e8ad946920b50bf69fa928505f939a673486a0a7cb0e449f246179a26185c70a55d589323f8a21ccf7f22e63f8c21c9182a76b4ed479855c5a30a415413c912eaadb151c1334fc5a27a3f7424f914888ff11fc7e2501d8f5a407212ec25d139d142683d95bf0a1154461ee85e10ead52369919182a76b3f3c90b538f9896450a0c8c1910a754d3617990cc98d31bd46344eaf9d5e0cca52aca5508cd33ce406800b0105336666c8ab308aa33ca982ca07027940a63df9028a033088c80c51b38a1e46ca59ac7cd166947ae13995d48c930884324422b8b4608aa8e2c0a92a2146deb97948c97d311e45f450138cf6404a685c54f1a1543563ae95c4a1a71f44c314b7ba7562dea05dc58b01750bde31182f6a143088c8504d2b9caa34aa519d5db21a905463ec815081975f6c06545958b2a47aa2a0c541146528861118a208033006434e4bb584162ed2814d6092609406686997368393) (q (ReplayFast.packedGroup 6 0x1a547cf9572938316cc1ee8a05295117660128047050e605a2cec68716c1119e0be93fc8247048c87886750b7a2d3cb9789c90dba1edc3d7878d083e19f42ce94ff076e1d8c36e832d0d864cdc2338323a2aa46247d68f7e8247048c02385bd1af64e1469f91b6824716f4b97812313922d3c36e82ad86320cb2091c5bd06465e8c50b81230b7a0c8c30f8a1703164db46ac830103d6077400e972f19360ab475987b50bc2410c07e43b78b7a5cbc9c3804b13820edc71c861f01421d5457e85d90806109480c8b5495fb09441298afd0b31270602593870b7a2d3cac089c100e6100c2128b550502094c36094951c7235ec9504b55942e3eec18049c18b7a4e1c8fc8b3d2c9227041408d7a969f19d4b7d43b7a9d210942de972f169e272436e83b696a737fc5454b4f8096560495091f71f76100a5a6c24129fd2d2e6648d8318f10a7e30a829e922324442144887910e52425a2d627134d2cbe3ef8e4b0c8e49f2596d05528d24552593c3371ca523d62d988f495b7565456d4b0ba516044a584c01b0026024e012809295bb16c47d0985895b34dac09a816e957f17fc55e84cb11f12896141828700fd288601d822c93b7088c4dc82b9056e26244df49d5954202d458f499b9a06324a4bfc539037d25b64328cb084cf577483e826692c32f5453b845717a523f654a960490e349548ae4865993a115454b4861802a0074049482792de209a081c0650205216e0198abe8fe3079409e472387320e5461146cd8aea5002340cf511da609ec7c3459d8fc614cc32c8f5e8b072e0c5bf8515159915a65c58b7f0a262e0a2a6c5390f2113eeaf78f6f24bd13b631382b686cf31dc1c58b1a86af31c41c58b148557608cb248b2e84ff2c245854213963e31ec66289a519a5082e36791608247008c18b965281f303e401640f7896a46aa068c2332bdd033e3b584ed234d03068cf8769234102365db8bc88113172c1264025804a0344b958089041600940468a0a81231ebc3db878a804b082c0129623018203dc039809106ce0094105816f019e009487040f582aa05ba079ccaf180630b413f8c70818303cc10580f70112023401282e9003e36ec01180c10122532c07a921902462e5c1558dd281830ba400f80c1267903ce07b8025041605bc07983d90b06033cb8240f381ee02441058025299656240b7815b02aa07ac079808d011201cc27d8213299656240b7815b02aa0d5c340961f0b3a15342b487e5157a3694c0895a114051a06a64832e89f75624675823f0e7615fc8d593ef06af2dfc6598c2d06ae13ea109c2131d8e048c9f0948881e703dc048808d004a082c9388dbb012249c401180f28b3b05bca65815b2b1243fcb0f84fb0a9b3fd465044fb96fe300c9c490cf1859117e85186872149048665c8f7882372e945a641058eaa1f8c3c540f7804a05c2078cb81099e2e22069c5a90b3901869ca8722804b009410580d3267a390401280d300c2082c03981212e0a59340918089011a39fc07880f7020a13842718dd102361fc4430854d08be1a0439897e323a618fc27d933688bf082c09180f102420234044845e8d03034c105812301e21fc443097052e32087c0798b7103de165618b93b88a9b1534398872b0e664204a37903b0c7e4c0c27d9337271d15360cd845fa46256220cdd12f230a09cc85d411bab1a1652082c0f7004a034c10597052c9a39fc0908061099601cc304811b0a9a153c9528595020a5894189822501e50416039860902420414ac49497192e44a489b8fdb1eea42d42d0845f01863384251819b03a639922cac20b2b6e0f64b8c857b27a9153603980610c120094069820b024603c4090808d2e0a13942a693cf2e32087cadb80f30fe211c46d9832715525504a4b411b80e60184304802501a6082cb82897f01e6046c952962b21fe44ba08dc07300c21824ae295b712fe165207bc02501a6082c09180f12e0a593473f812100c2132c039810510b613842718dd12506046c6b594e12f3e1a041ec87f110c22e2c1c780f68237009406997050416593473f885b1ba2138c09180f10242023403084cb0d9a1fc408d88618a5a502242dc061133e218442d802501a6082c09180f12e0a018426580f310ca21c4952946d2c5637aa438c0d32e0a01cc08284e51ad61fc43de8d7e90cb218401280d30416048c090808d00c257acb9c84b11b662dfc99b907b064e3a02430c02501a6048404686cc90b701844cf802500c2034c090808d0d9a5c1426580f30b2a4a94a368deb041658aa2cac02501e601cc03080d30242082c091859501e20234044964d09ca4bbc3f884712fa21ed43808d091436288417247f19fee197c215962f05c91b36adb964b05cd165630495eb2e7212c47f191850af645fc9c483d928c51646adb832e8a2309f48944177866e2d6a08fcc2d06a631c208dd211288d03dea70979f16fe4ebc5c240c3959a2c7c2f48b1c80c301840f591fe80c3047c012c0732e560224046809100c2138c061802501be03c407a92311ba22d245e08bd517a62e8c9868bb0804b0184270972b0122023407b823f0af657442be954b19d654bcb5e885f24de087c06181670112132c1058a2512c23adc7d3842b0f62426c918850b004903de061806109c61384b958091041601cc08d81e503e203d407b81770bc6563439890811696) (ReplayFast.packedGroup 6 0x19ecae58971088e176c95880fb1d92244432f85df0ba60fb475284290a761b1c265872f26060a2cb8c87a69223543c48886609cd339fc33d844707d20fb42e98e689d9319ec22383ed2562174c2ef8ea524493ace33d844707da174c2ef8ea51d653ad63ed98249d6715ec1ec842a9cff39fc33d92b103d6077422383e909ca05ba752c0450516024a745d337292d3a0614588609cff19ec95881dd287241ec1994dc18b6e370272fc0490125390631f81709c7f40140494e1580d20a040494db585ce0ada413c10b2d351eee14585472eed1ac60df882683e30fd4226412583e2109409243e39cbe35d2198d277038507c609281f1083e39fc71f812508321a5434b972f06624ac4ae581e503d645d45cc43318ca6195c09281f10242132c2ff83e328fe0cc41ce83a127564c1a1f1c657024a07c4039833127562f2c70a43318d2e1a5409281f10d61049619880132c965cbc09086970d2a17fc72083310036004c0118a931c7e09a451281250f124d841f187b52fa10f8e1348e410662289409286430bfe16c434a869702425cbc4db84e4824b5cbc011801b00261a5454986530cae1eec70095b3081a32040398bcb230636d409294688663190c32b972f0bea16c42cc86950d2e0cc40578423144a4232198c3e32e5e17d42d885990d2a1a5c73782030372079c1984e7f811e01421f1d72f0bea16c472081210bfe1a5434b84e507c6483415c88271cdf56dc5124e418d2e159a109c9d50425364e9698fcf279d31862dc80750bbe0fd425b83f32bbe088439786190b321ad435c8d930cfe318270fc6b701ed37860f5834d25092ce659c96fc99df17fc39985f71ebe2852067c71319dd03068a680cf018135ce8a4911f06c643da623c35906a6311a691c7e70e71338e689839f07420e746fa8dfd066e44045ae4cdf95be37f25f6d197239a471c3b391ca909f57b415d4749a0b63e14167919e824b2fac0928bec861309d44278ea482ff1d24184817e985f095c7984b7b834639ba502c5b9140a35ca50ac5b1304628543004ad5aeaa16cc35b89c2930b1fb49eb4625840618940b744918922127c24c919489233f9c2488fe888ff11fc7d24957811e1812312d72f2bfa411a2e1c2032e5e4f2490480d5137104f6101813d02de4f242cad72f2bf9156e07e952089db111c17b8448827b080cb9789851af613b42ad859501f60404ac284e1030e0e7c101972f0b86255c09e87ab0c4a111c02e8585056e337a4abc187073e5454a58982300ba111c20e8419037104f62ca972f09da170c09e8737210a1894223413d8b2a5cbc27685c309c20e7c39487472b224c0c23a813d0c4b061c101941708364f2209ec1870856035c5cc83170279170e33b867b1d9113b62ad859501f60404ac284e1030e0e7c101972f0e66531c8148d7b278636f427687b705ee337a276d54b2b1a1cac3998731073e18fc98184470c4a1d5427692f127c6348c2e1933701ae3ba408d455b8b2a5cbc33989570ab52856399872b263916560f584e1030e080c0db80d7142a16544c44a158406061c0db80c7004a040c6bd49858ad657f49e449578e561a32496c50b09c6132c0128a97195e3e64485889b130a37446384771a0e61a1c83746d39b424d6a345d273000618d43e98667070e1d14345870d12ad1a2e3a287d32b0e24b44a7868b0e261dc218ac31502c112ae26684630a1a12ac86c46a98d521b4a4c3c7d706b25a72428d72f258902f62e7902080774b544258817108622ac01d861301321004a1680bd09ce595a090c657024107c620f8a2482434dd409086950d2e07c4358c3311c7d048632b81f10c860ff434b86952e5e04844fd8747249d0486039817111f221849ba81f10c860ff432982c10d2e1a542d8972f1fa6364492694a915aa4dac35187b5130e1d043168851142a04843588ea0942b2f3454b8cb5195e2c540ff851d27c921463da88512131261e62780452a1e024c42882030a911a8e47c8abc87fb1a5c2d8972f07fa17ac50a86068c2f195c42f4551a90e261c6f042c1ab1a05c20f8c6570582385434b81df0d46387c34a807316f617cc0f886172b96435c2a884191c49185eb40817083e33854ad981f1089a375c67186170aa2389230bc4190c2d2dee160869703be1a8c70f8d1303da0e841d193a325d25f346178ce285831a5c0ef86a31c3e17fc32b95b31bbe368c5bd8a251b3a0b046a14b7b83da387c6d181df08462dec6ffd54b02d537b62df804c9b830a0c6c04dbb84ee051a6d9c5d31b6316ccb094d8d833e2b5a6c5c495034600126bfc6091fa601fa6b5c5ad006a09dc117434ba4820d2a6afc025302d3566135966c9a070a1465cc06919430114049497d80d2024a151c21f047608e4151897d28b52d862d38b60993b5744ae98e569937025c948881312463ad405e83891b8132560558eb6985b1d141c4909c97d316cc3988b9708d92f8e6d8898c97bb0264b2c94ad29392f6ea0a933e96675cbc59993f097930bcc17045cfae5e1f7c2fb85fd0b9d2f0e1708d4321b52ede3d6956e976b079c6c54bb18f061df437085eb0c052e9606d897e972f1e0c3be87472ae52d6e6c6826500fd1c763eb871c96ab03dc0fa41ad8076570c5104107839a041c0d64b4f9d161c6438a90ac88ff2d3c24c847e969f41fc2418fc0940b1f842d9877b0c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c43241d580ce2c54aa88cb503aa524463841d5873e003c1d18cb103aa08721d1c89312722264447883711225eec012800302fa1d0c28b94312622619c1fc844b19b21f2c10e8a31190e335c1ca838f12ca10dca84890f0dd622ea10ec02510c9003e007839e82570e541cd8bfa801f5eecaa88067004a32d46018b15196627e465880e50cce07dc3e5886508aa39347868cad02fa4d04638821d1f96508c4d294791ec6226444880b30256223c98f943112a2017c007439f804a2a5a1cecf7f1fc6460c2d68227073e22a4b2d9155073a461c20a91731c9e20521cec76707390e86adb90551fc61b1c211964b083e3dfc20a80152306539c8b9843901320e7c46083a10aee1a9420084e708f50e8649e85ad0d8e1b547e19142873f06844188004873b16b436392d5285a21242bb861312561b548b9841329cd0dfe247961a86132ca45c98c3f1212304a175c5cb06110b7e045808f1b41094612882fa83db01cc77f41e7a30a17248b241df8b52168c8d141bb84d227dcb8c41ad931e2124495871309421d9c36840b181621fd20bbc5ad19e5003e1df8099001d00f66fc81771c5600f40f681df2b1a05aa0bbc03d03da077c45c81771bea35d4ade8e191a26172c01e8e370b3e1c4c354848f127620bc6fe8d4d1a8a108420b842309d105de182803d2c121644ac8803d9a260e7c0ef81e707420e7470081ad1bf200f42b88d451a8637d416f83371aea377c0bb91c51c6e37f41b18c1d04662eb49b2838b071a2bac6108787037505deb048079007a351416f8ddf1a2637e42b88df5066e06b41398d430bc61f143d983a107460e74012938702ee2d745ab8a5f0d360d8c1758eb516cd00f66898df910e600f471b832706fe02bc0d6827303be079c0db8a490466338a01ece01007a37e40d685a11a2617c48f58df5123656f445383e307a50dfe15e8ab110e602bc6fc8d13073e077c0f383a1073a0c9c6fa81b71bfa2bfc19b8aed06fe2baa558c0af1bf206b42f1839f03be079c1ce8e372a5e1c4c0db8cde949302bc0ef81e7177921ce70081ad1a2637e413985e304820e846ce828b1aea051c70c95bd1bea0cdc5af42df815e2ac20d6c2df1c02344c1cf83a1074638ac6fe8ddf2bd238340d694832b460ad41598e311a8a163401183251bea21cc19b8df890e70b441cf83a1073a2eb45d7838107062f720d6d609057a07b40ef8873035a05ba439c0db176906b60128dfd035a2bfc6a293391a8506b66fc8d7507460e7caf48e0d1c0221cc6a18d9d244616bc0d64873804a0e8c1cf95e91c1a0e841ce960b26720a1c7188d4507ee29243988e3685bf0e7c0ef81e7073a21cc16f8e2b1bfa38c45bd82dd036e4c525bdc1ed03be37fa16fc29503be079c6a18c81015e06dc16f8b7a90e718b414a81df03ce21cc1708d4321f602bc5dec1b716f72b5c57fcaff1ae921ce6ba8dfd1bf221cc6fa95bd0ae20c9c70c8dcd1c6d21ce14a862d1bfa4d9470085a71a260e7c1d08363066e04b45d6830b16f60b944398e252522106c5de8e0ca38f022c047802ca38b128c42c41779a260e7c1d0827302ed46de096814296c318545b051a18efa1e0c2a351978bd61cf28bac4b12c3d39463ed8e50a2c31f9c9e6514d97321122886cf890216461a7a0c1a11e812c0602084a31601292616886130132491ca568a48a20346240858f8a977b0b1c1b1809b053d249e71a8926966f067c7bf455388ae1f642a945a58ed2169459b429d853a15dc5de4b01aa4a58da57fc19f1bf92b265648b0115fd0a762d286d5278a0a72178c66705e143c67879129225644dcacf964686034fac18050e18b0e5a1c13250d7a5e62a52867c04912f9426e1ec857b2ba5420601281d68f1f16644de86190f1d41fe00e8015012533ce01f8e232b3633cc42545318a625efa75fc1211d7d367e37080bc8a8b15146cf46d3ae5e1b4a83ec3412219119e28a846686fb0e7c1be46ff8dfe5dba25fc1db097d41be3f692b8876f0b741db415582aa59ca821c18b23e140ee036934ca05704dc8e249d9ae5e090468987e113b140a61328587044215ec907825e94670a0c519415183fe05427fcc9e123dd31469858c50819716c40654a2f808a4f1a3e7ca2f256d1a4e96f86928a831f3c2a04ff7ae5e4f027fac2252b513b3e3398ece92eb1f844ba406f8ba601ba25fc1eb097d3fc6111945a9f9f16e4a9e4b25964a59026cfc6fb13cd31b63f4873d1a3e4b02616c51d28e630b463689010c5a0a544198d9f05c53eee03c8c289f5b08cc9104fa78d423e96092869e822302bc0884f9f8bfe152a7ccd6f918913e4e05282b69f1b38e49ac9653002660d2597c6590f8617ac5974f6fa05627547c64ec9896e03f2759d80b052506960d28ff11f26067c7fc4ea58baa55a273fd4e508552ce689b913522721a1c59c4e69a4d64a4a646cf1f021646124b8d127229609e48264911840632323d3c3ed0cf64f9c95847218e421f543eb8c768e43332c3ee8c7a8abb31dc22b8c7887db19ec22383ed0ba6177c4b8855d05161c822aece7f1d663b2433d92b101f6079422383e90bb60fb42e985df12e2572c2c585870b0a15ec73489110cbe3a9421487a70e7640dc2ae8fd1085214ec74094a48f4f39fcbdd87a6843b32b465a8c71043a2c523d3c67b256207ac0ee816f1cfe3acc734857b0b0a) (q (ReplayFast.packedGroup 6 0xc9c37186e10df63b14c278269062652d403181590526023cac88545106a217404692d12996236cb0f872f0d6218840c8408d804a09a437d8ec52766008419382932b22023c2a28159106a21743708313296a018c0b48ec710e6393c046914290e75cbc5498a9490bb00f49d9831300c60564012972f097a1ec404e81691d8e4ac447e4835807a080c3d8857080434ecc37d8269296a5a1c0ac83350e12008441a873b09c211e442e88651da25d94199486595ee023242ed127229e452c8a2835d0b3e220c49e86a91fb920d66de8283066520561408122811b2b5c5df808c8feb1d5480746798cf2496212ec5dd04b91f1e19489e7062e213a3b4cce116e91bae01e8e4087cb1ed41f246df8026008c21c45a38fde3e9a2b5c6dd0dca166229ec03d04063a9a253c2d902450eae0fc83950e8a222428f83ab27520cecb31443993ae285a1bbc3db2f1d0c260ac882c85f71954ab3803d0caa1f8450c869a853b254c41a42738826620211fc36f0a923a120ded061250e46920c3c0491abd0256b8c809529fe09cc0238269004a061c43095b50871061e04a826904e6083ca7f8047004a5cbc6278861012638fc4dc898905f61ebc47585a30ace4d3cadb842a8237011cb25409584e6597c139804704d202540c397a3047e15f4ab286df061205a40b3812b0ed20a747e881bd201a046c1bb892d01810a7601e8095030e1b7c1348273061205a4023823f0afa059c09587692aca5e8c012829d06c20c4437587b11d0a100c032856a853b00f404a81870dbe09a4139830902d2011c11f857d02ce04ac3b4857f2f4614f401284a7279e0a743d8840300ce139214ecb711c420a723b4c99b266d0a76134952722ba46948d18f87053a3faa253c26904e600944308324861309a413981870dbe0254ab28b71008e08fc2bf873b14ce0c2456f820301ea129a184c269012a1b7cbf68a670e76559418883088dd73884591885c8dbf025436f46d5807a00940b4866c830f00f41398047012a09a401286d50dbe3a0c9c3819b2aca14f4b978c4f302e218404989b900ca1da43758a671d6e1f1c3fa818703261124a6b87af19ea5df420d8c970ace2ce23fac27304d2011c01298172e5e218436f819b2aca2dc43e394d701b65df40f747c7804a266c99b896c8ed309a413980250fe91b561348273012a14f402380250daa1b7c3b482e50b7a1f1c3fad6bd2f76607421c47c784d25594b97864b1e6256ec745476991d64022375c19b04d209cc0128ac1303a33d437546d5833609a41399565012a14f436a873b14ce1da402380252e5e08ec18c981701262b0403294ce8dab09cc02380950dbe14f411d8317063200f4134827302d2066c012972f302e024c33680650daa533c00184388ed34e64375ce65192e42d21bbcc1519162454620409584d209cc023853d0b82380cab2876906ee025437547c5880a113a375cb7104d209cc375819a8f67138c37346eb9abe1b9c012972f2f761bacac290b08dd72c34a9d8de2812b1da413983272732011cab285c10a7a1b8404a411982322b2204ac26904e60094b97981710c2024ca4b8065217a587c240843913c2404c04a844e8873009454a819a86ef1da41348273064e4e6402395650a7a1ecc21f8377087223ac81096b50dd51ece1398269008e1da42e080252e5e1ed43db875d0b32605c2f0443984d209cc012972f008e0c9c7018e6d137225143b485c10a7a10fc1bb81d91b42061c74182a902de01ac2cc86e7010e20e4271981513c24b9429d8a9508711da613483272732559429e86b70db61bae85e94968be35cbc8e7453d84d214f49c3869c8a7b09a4139957b008e5cbc2f893990a7a1b7c7018b710dd6357c64b8f690a9620e436d80cc8dd744dc8948f751fb6444c2d0819f025a35e236fc8d5280914f636f853d0d6e42f236fc8d529c514f601e8273008e09a4012972f302e218404980650a7a5fb436a8eb68a7b1704701853d1422195406693930dee1b9a36acaa92a365b722f8c03d04e6011c1348025064e17c455497ed2dba1b0c09d847b02d213d433645f1864e17c4533873b196517c601e827304d2011c0498065064e55ec75b85f1146e559c95d902b16e20b947108b23227644a47ba8fdb053a44e22f8c27304d23a6a2e7d3eb2569168e741933905ae15aca3545718406282a14ec769053909ce13990d104fa09c486142739e023c7c13990d089db00f42d8872d0e4e17dc30c86df259513a6a908c6b09d90f8e33995212aed0e8e1618ea283ab0a0c9284021ae5e1f7c01085cf0f8e284a095c03d1f2503be045816a8007554465a83a303aa083c00794850a52142c0128003265a2a5c63880ef1959000e107800f290a14a465683a303aa083c00794850a1623e426f87ed2f765544033802509d22f94001812b01df1f44077412b83aa31c2077c17d135e2f32001c7430256000c5598a7f155629e454787cb0dda07e4a4889a528fa226444882c90c5a223c98f890f286603bc33183f9154a0f8c34c44e983aa04ac1d1820f001e521428588f909be1a0cbdd802500060af46bb86630ae22acc54781f909d115c600181f718e232cc274c7cb0e860e3ca48947d11322244449888f121e24e4a1993110dda1bac4b28a29117510de33983e380de50721d1c06716290756abd800f804a07548f1800f1962) (ReplayFast.packedGroup 6 0x27c3c44a179972025250ac5b90f02191c2eb85989423226ca484a058f865bec39b8da4922f421439e43d38b420f4a1b8c61b06e10ade27a82b6914316acb1b9363114215d448b491b824a0ff2053c0a7123517762ee8b8c8c0716cc398860293f308cc170498783fa261a4fbcdf300fd27a60fe9826836701140d9853e8787080c1e1453dae5e023c045853c839307dc0e449e7808a05c24edc15b10591de6b438c4d0ef252d232ac65513e5275e2f1809493ab0e945dd838b14b9274637286dd13a11d1e8e48746938318d49fc493dae5e24f24dbc5a91bd11786a5785e10f1d25d68c689751fca121c7f749a19a563f8a4cfc0112b9126767738f411db9262656b81f903ee29d24c0d5e7006a349a4bad18d091212848c944438ce6110a4b8cf1723123f8c82a917f0b5a2c424b6c4190a4500f601e8b2e8f1f00f43c746d7807a1b5a4aec03d1c3d255e01e8a14927b00f4502492d807a33ba48dc03d1929029601e80a4922b00f45cb4909807a2fa247ec03d17610ff601e83fc91b700f44e048d5807a2b7207bc03d01ed231e01e8d70918300f4a8848bb807a2e423e7c03d0f9d22e601e8974911300f4ae341b5807a06d22c7c03d0b1d220e01e8ffa897f00f425f4873807a3c0a26bc03d09ad1c1e01e870690df00f495b485d807a34da429c03d2ad51ff601e90da8f8f00f496547c3807a4c9a3d8c03d2355188601e86208f4300f497e4793807a26da065c03d0195017601e805c8f1300f475b46fd807a1bf23b9c03d24c11d9601e929e8eb700f47d74747807a3e820f0c03d03c1175e01e85d68e7f00f44ae4737807a231a30cc03d0c311c5e01e8a228c7f00f431f470b807a236a378c03d10dd1a1601e87fc8cdb00f43e14623807a1ec22f5c03d0f11164e01e87468a9300f439f4545807a1c5a29fc03d0cd9143e01e85ea88b300f44c043ff807a15221eec03d08b10dc601e83fe86df00f41ee41f5807a07d21a3c4572f390bd63f685290acd0b6e54b8bcd016a2c5215bc03d16a9098601e87e10ea617aa121c2b72e5e1a742fc87e70d3e270cc3085ff2fae5a1c1308c2317f22dd412190ba856f01cc3f392b92f76372a154c06b194108fe01e82f51455088e6c8846c83230d545774133af7614ea074c0e9026605c427182b705ae1cc414995471bda138416d82bd004a088c0c884791ed242e49544191856e0b5c1944133856e0b5c194803d0446028402289b901d20adc16b8025032205bc39787290e6208fc09981e500ca143c336802d02021f1c145423f807a0094150836f06e2152433689e90f75064607482b703ba05a409982a906e20c5c01e80450142088c0168ec100d21b8c72486f5232e1cb480e41338d72011407480a1044604cc016832500d236f2099d59101d20adc0128861003a1ae416b82db014202bc371831313a257d44278bc3051503a629f82b72aca0b5c05082231b523abc19485bf0b6603a410780d9026608fc045802d062e04ec0f78190847f03a415b853f20f636a416b8eaf0b7e16cc10780a101b204cc0b483292aca08fc04a937b00d20d1c4e7423f804a0b6c34e97c9242242e4900413385ae3abcab2802502e25a9caa381332bea48842658dea8267534c16b82db057a0a845658e970a76509c34e8a4120f103a615b82d71d5e16cc6d480d9007a15fc19480250142088c4dc96b7047e03a42a2802d026604042874545803a40140348f07064908fe01e823e8a7f036c15b450f807a079481d828b0cd90ade15b80250a1e4ce4757850f056e36a46e9907b0b660094050950f26720a4c0b884cb01da0ca4188826527b637ac10693412dfd143e15b8da91ba6028406b89db292a0c5c37385c106510ade01e80a104461b8c15b82032bfa04f480c816f2a160ae215bc021004a028499c950f02e21cbc394803d056e188ca2b42b7807a1b8c36d80a104460adc4e4859306510e5e1cb93570a1d0e5e01290b914ca143c5c48b8717161d94685853f0186534ca0c947311fe240449c854516da0e5c3a283892af21dcc38586848a8b2d244d0899d291605445ac450f804a2dd45c38b8b0eca2994c4380c30a8a02bc3788b6d07065144285850f28522e0a378c203279115165c38b8b16ea1d945329887018642e44cf854528224a347dd94cc8a8b2e2c28c8b7e89ef011c71f43c780b601ea14ec9d517ad03a601e80a50575023601e80e88043374401e86fb2d0e36f49d980252e5e00843f3808d03ae0c9c6bd87370f4217e44fd9329138618640088a3316a1023601e86fb00421f9cb43806302b236f4012972f06661b8437189c30c6e0234aec81710242318c738882d00d255fc65086210eb65b8a046c3330dc600843f396872e5e1cc42494021a7660c4cb438dbd011a00842ea87bf2a960ccc01e972f0dc639244ab90db1fed008637d94b502b24ecc19a87090de2008439d8327105a2194893914b1fba25c4826835d007e0f1a010c03d0df61bc46de808d00d2008401294b52d0e4eccb9784e12afe328462781d729b611e419986e30e5e4b2c14e819110ca14bc4298793139213dc31b4191a28a3f7489e8971028e4132046c021004a1beca5a80631da205c4265808d0de22194893914b1e2209f485c8af2811b05c46de87311b820cca010cdbd00420234142873102e1023601e972f1b7a095c0108e492766))) (q (ReplayFast.packedGroup 6 0x412424184ff1d963b647668489025e16a41168b431a42250442185770a2e11aa27fcee103423c64244812f29863baa241c50b133a3cdc7738edd1df6122471a8e2884cf099c2fd85ff308a4a4c00884830f5a1fb40d293612fa1120e28582670bf64a4c0088fa5081717fc3de87af0ce647f42b397d084cf142c2fd85ff024a17d4b978443308a4a4c9ef8013002a099c2058483085a3b3c334440b8a1617ec2ff81250bea5cbc3f6842d09ca22f4205846f0b31120e3e7886f0e2e235c25984fe888717ec94980150bfe17d4b97961f2b7e1adc25987e10f1d099e285807328fe50a455641a5824a41bc33983ab0bfe069427284b1038735ec22641a5824a0eac2fd85ff0bea01f424193f325721f843f7906f0ce65f5c039972f038610b422184070b321bfc13395691c4206fc56b87b9034a523453941c38826130203ec12525721f8483786732fae38ec1e583ab0bfe39bc27297d11af6056c55881c3277622f403e905a8907049495c87e10fde41bcbeb8e3b075617ec2ff85f500e6120c63f942708964dc420986c5063253e46c788bd291a15cc4ba91d08ae7132c45e916723c9120e09283ab2b6e120c260cd7b0a45120e1738c6a875706041438332874744a4825913b1a1e3f6a19dc13b065d051e82a81471fc50cc63f68fa68207040c3c4430f94c62a2c1a98359150d0606af080730e6216cc0c08a391b22313c43082230ce217442e982611bca05a42e68f2f064a5f441948067008e065429f41818e6206043f6830f02c62222187c1251c7617d4b9787310b661b7439f41c3924a14ea0c0c30f0302070a187c2870e6216cc75741c38bea5cbc39885b30fc21cfc46d86b720ee5f420c0c1251c7501f62ff846d0d6639bc03e887305325cbc0b188db0fda1a942d995bf1bb20494134915f222e3f7c2d497bd0262210c093830d061e0cd41b081c303020a145b5912883033f7c134818122b2120cacd4181afa20cec03f407d853217fc2d995bf08da1acc039972f02c6236c3f684c10fde049436385e32b1a611403e8fed1e423e240858aa315422a2c54b8a9d0402120c24481810f3a4b2203ece6f2b1a61147a282990bfe16ccadf846d0d4a1acc039972f02c6236c26087ef0f92376409282690d065ef4421884b024e01f440b8fd91dc23d1c90f8131061a0c3c0858a3b168650ac5458a970c1e0eaa14cc5ff0b6656fc23686a500e613046ec812504d21b1c8c8911b1fca16a4096803f045e210c4258127102e0c3c14c958d308a3c647c0810b059e24fc5518aa124c60cc214cc26905310cee0748a90838700fc2ff8269024a457cbde8847124616a46d48e6f0d0648e41d192e121de454c05682e7057101f62d9929300266114093812f08da1a946d48dd900fa0af477482cf057215cc7b9407d8b52211c491884b102e049c097846d0d4a16cc6ec82690c7618e4970860f14f616a4c22958d025e09a424481c308263c547be92ed0216002403e41c38b5209a42d986c72646447c7c281c314420c34187833b154913060928e6f04d21a0c8bf8fe3230e00fc2d497bd108e248c0a39155308a395497091730826460c2448d2a853349548ab416382c6130473782892b1a27da0b1c4c10ce617fc23686b30b6656fc6ec85f504d2058c80d8abf22d2462c85f911d053244ca260c6730bfe11b435985b32b7e04947378269050a61ec57f84c1157e46648b490591e3616a402d8035045e5f0c4258e9d114e6114998915895ff17fc2d986751b5241f44fb9733002258724fbce6f04d24edc398867308da1acc2d995bf1bb2049473785f500e655eca27963f298a27dc142907701165f440478aff12a628f49a982e295ff059c074841b1432322415e930493ef19d4339807f13ee61ec10797d09443412c2d491351c3a10c47ba8a2107b2212c7ed8ff3102e498a57bc7311346323c6f7890895e70284a874adf824227ca56ec1a11fc52b2669a8a5284c7151c1314ab3ac1a417a558c53d26e5273eb9789c293930ba400f89c89317549c4b0918492ff57f40b7418592fe061436e898b06522ac429c8203295e4dfc7fe94fb2702188c36b8045139e01a41a74ab193160ca410181850dca1b742a6972f0f0e4dfc7fe94fb27021b5ca8e86471f9d2aae097929a931715345d281852aae25fa1d5c98b07552aa64c5937c954b262cb784a7f9316561a53cc98b296520f64c5883c8ff7262c3fd47a993161ea24acc98b12b1243e4c5890e916b3f8c0f38f1722ca567445a8e8c943f1b7437289e090e721cc9d0904e90e7010c01f8fde8a9b14e44f14531a25244ec5808fda837316f450f41858a72278c0c2416da65e080c0b681b903ca14f217cc2f910e506165d2854d2e5e019c53c8203208e42640df832d17ce0ccca9481850a62011c937802d176e408403597d094f315345f38a75aa960cca52fc6531529153619993870a99205640a926e82c319d40b0942100fd07b60f68bca94bb01e44ee4a4999ba07344d743dd87ba333458d851f195d0f76a8094bb196900661ee801914671cc40904019ae5e006436d83dc94630e346e543dd87ba1d5eb5e814c87bb048434a863f0fce1cac30c972f0be616c43ab83dd0d1a1d842ff9387084602bc8464a2b8b66164c2cc4a29825e1224acd4a23a57a2a424eec4cb02e10dc64ee85b330b20dc42cc4a19813a) (q (ReplayFast.packedGroup 6 0x3d3ca838709043e46242d581c722fe17fc01381748d4716dc30285d32f7600947a7821f1af605c4a678731152a4a4c8aa912f1e2e42ec8c48fe304e2128c5bf46178c2e01fa303c60700ee180231dd5b70665189e2d68a288c1f00947ab45cf8b6a3264a1b86008817009454a430984ee44ea180cd97088d0bf694a81271afa54320f1c045008e0b9a03ec30105fa1fb43d6807700fa19d42e785d51c4e183c184817108160114ac681210d46078c262440b8cea01dc71f430185fa1f843f787ad02e2173c47d83010612451ca5a886486034fac33a8171200a01dc18093f5054a5cbc2ea82bd2b1a43842cc85b31c090c069ba830127d6102c47d460f82e223ec2e742fd82424be203ec60f0be601f437d8d2310a64fac9fa407d8c1e17e42f980770cea5cbc17e8853249e4994152807d11f60c02307c7e7279a190cb978ebe8bff13849b545fb8b4236522fad0cf012917be2e985768b9b1e041b745a5ae5e15ec2c28c2e8aef36c403b8a3887cb346c21a8797115d01f63f385f90be61bac17e83e50c4e01f22b9c8bd20b50ac6134807f10be19aa0c7c865031e34fc2cc82b12935157e9e782571b25137632b84dc8a43128c8ae45178946228227fc77d0f060dba26ec0770d39136e978934888d74ac407f84dc879b280431f41759bca1c2497d86f51ce20c04aac80252b1a607454a8e6122aa46048c490bb230e05d474883cd114a228c49588e712461b4426d85a50ece5042013c5b7004a011c10f81212fb223ac2c285870baa1824627886113fe493c22180270659110e0ec8ffe88171efc03482a3254109be864826f23590fce32c86470e8d0eae3f185608457167c13d8cf28433184c1df859f0b960864420884304550b3e30983bf045a26dc3658842857332347c34299a30a09f478b420ba082466a102d12f1e2e3f8c8aa8dbb22fd02ee5858e328033006451b972f003202ec3f38b9b0d3507a62488fdf092a456204fd72f13863c1203ed403057101de2fd8077013e01f2092c129238d01f6737807d0bf601dc09285ff2e5e1a0c1348873233241647f391592c2a5fb4246849123160a6456a89151d5626ca0f1c4310d3e1f845a0409f87b205c203ec09f2b1a01f204fc07711f228942fd85f500ee04942ff8269013e056c03e808b02de077410181e307e638eca8141e3a5724eec3d687e1268656fc29d88bd2fda576a0f0d72f1525027e2ff8abc80fb05c403bc12500fa38ec0f1807703c2289413494c5013e51a40f48fbe83c7078c2ff972f15aa110a0f4c1e1024a01f4512905f0b4e5fea0f1c07700fa289413481e32dba576a0f1c1e3315207820f1c12503c201f451283ab0d063bac82f9061006e17bc2bb8dda83c301f4092915f00ee01f451283ab04d21a0c8ad904f1e2616a401a81e1045a211c491863b0eda44f20f0c07d144a413c166913c838321242bb92d6834b00d47724163a9b601fa04fd15728d2415a03bc07d144a17ec2ff81250bea09a4039972f034a1fb4837855f25f23e9c71d97d7138614a4a3f853302c607a403b936107de12c40f080ed0d8a6024170407784d204942ff807d144a069483787ed25f23e9c294853302c607a4057947f00ee2c5465a8cad134a07046384077834a17fc3f683ab00fa09a42fa8125144a41bc2af92f91f4e14a4299816303d202bca3f85fb2e5e270c10581e303ca027c16781c1040a03644ef80772ee62172167c2bd2de6503492a94a704cf128c830420b8fda09a4837855f25f23e9c294853303d2106c90e820b057a5bcc784940d078e38ba105c0af28fe5cbc3f68fa7138619bc0e0907d040a15140648c8913320c64bab41e99cfe4d4c1718bcd17ae082c5ec41a5824a069495c87e10bfe13940ad83ab26e635ec9dd853a834b06942ff807d144a0eac2fd812500fe61ec71d97d12b7e0cca0d2c5ff00fa28941d581250a5a01fcc3d8e3b2fa25efc194407d8bf601340d285fb009a07a403e83ab2b6e3c741d5807d03d2049413385fb059e4d840089292859f1d24a46826920b645ac2d4975a83d3099c1d585fb024a09a43418421082656dc949801126c207a41678ed5081639540858f511ef616a402d95fb1fe5102e205810b22e6476c82a440b9efa476c7a842cf9e2a184c7698a3b1dd507a61d58f45024a09a434181e92092102c30982cf1dde28ec76b440b87563c52167ce111d9a204477841e987563d14134868303d241447bd9163059e16a491941e980b607a48298f7d059e4a020f4c61303d23dfc51d905484cf01f41d585fb024a09a4341826708d6108420995b725263d1400893611e4245bc205918688d7049403e919e84cf467c2108266888717ec2ff972f11b61f84adf440b83d245ea133d10d1e4101f62fd804d00fa102c25081252e5e142c36393df08d6099c88687671969102e2358267308a3b5203ec50b09fe3fbcb0e84430022102c03e44ff88d6099c2858125308a440422184ff1f1239bc1348f811ea216a4514407d8bf64a4c00885ff024a38ec03e869f26c21fb4be844ff8a1661142218e6f08d6099c0928269021660844d044838fda159a235c46b0bf60132235c3ab024a3c84adb8683075611ac769812504d2412479189b5090624a42908ede89071a0c1d58ed30342049482484a1124e26d2235c50b0756049413486831bda58742218e6f005e) (ReplayFast.packedGroup 6 0x16d400090bb0baa01dc82a8f170066088488c812d04d24604075833501e659b4acd884b093620348c495f722ca08fcc1c40f3a232000485d82211e2e022414985d5230216d403b9055006604b413485a90b5a461c8c480f3109608a415e84ed0c0103ce82a882f1a82125420f918281d701dc82a8033025a09a4729918901d608bc11497bd0ade0af48c3830d079a21dc8c1882f092a3502075c5b500ee09a4424887f2c220d72044c269000242ec14195b7010b461478b9119025a45542fd85a113fa390c2469181301a46248bf86b700ae0cd404283c722c9021695784b12bba57fc2254057a23204b48aa89fd2286127c0198e1300aa050c95f88a52c8d0156019812d033a06640cf8055100a202c093887f06160d74a55835a80ab020c042805500ae29e2000d119025a09a419b80011e2e00cc02c82fd2941000688c824104d2022414590552b1a0cdc09691550b2e210c4259295024e20bc8138cf9061a45948bf85751b3209349de800081130a1c8c2832d0bc60904148828b00be450c2e59119066e04b4134959122aa1684020880322ca0d2c1198bb30112092417480eb10ee0c2c1b0868f1b0e4fda075c0412b990226096885710aa20bc43a814b070a0c2a02fc5c101e60a0485d912f22320cdc1438269055656448aa848d22fe1adc02f87092b7e14b423a84a5096222cc8b2405fa286455402091850b4244647098337025a172c1ae887b110221fc94a8127105e246404482490616050c2f6805f01d6199c0bd8363033a20f443482ee85570f649de40f3a2320a0485d8287230a44bc27d80f32b226032079d12f050e461414090bb223213ec8c183370466450c0d182ab030a1f9456b8af11ac203ca155d14304660a0485d912f22320cdc1558d6106920bdc9bf886485570aac4f18af48557450c11985c123061db48c389e315ae0e341c38aed15d60ec4abd81d9055513ee8c494e710b10f363c384ed1b490ed60c287810ef6196432384332e5e13a41da86dd0b320234a678d070a1e079420a841d26b6497c89e913f1eee452c85b92eb213d0ed63c0972f076a077450f844c8657164c04643238ef6173218cce0929aa0f4a17bc3b307620ad63d6954e83e73d6419640cb87ba2a5c6578c7128a232c2054c09521ae47ea040c5b10c0d00f632c86470efe5cbc3c2803d2242109420c85330a5a194c32f80250f0e0204bed9203131602a42728abd02e2501c4448f30815333ec52293ce81031964323803d02ca1d8c3c380250cbe194c29685330832109420f803d2e5e1964323877f0f0a448404089c51d8a02a4ae481eb13e102a654a88c70645020663f904529ba24c454a82f70d0a0c8a01ec7e5083e1094299852d0ca61964323865f004a5cbc3c2877f0f0e1d8c01e81f30a1e235433684e106320f344b0808112de0bdcac184e88103106432f8533079a112c21986472e5e1e143bf850f019609a432988d50cb2166429c841f084a0a0c14380a9056a497c8769141227a26a485b8f1100b2020218ccf7f23124554465917f2f7e0cb20f9c65f2e5e1e1432386590efe00f42998787240613943c987e50a72107c212852d0ec607cc6b68f7f23124554465917f01525efc52541f38cbe5cbc3c286470cb21dfc01e85330f0e480c27287930fca14e420f8653004a0d9c54a89e1015258fc92f94f6807b1f9420f85330ca61964323802506ce5cbc3c2877f0f0e00f40f9831914ce546454143199cc258fa054c6470cbe00943c390e51a7e0c64054970706565f1409143678cbe00943c387850a62191cb978659206e14e421284190a66194c3bf850b0c5a1f9427d84cb09ca2d2c3c98663224e1a4c1b38bd28d27360ca758a8a89f75cbc81b91331b462af40ad879311761a4c8ef86c31ede368c27d836708962a547b045318ec61e1c3c2877f0a1e16c420f972f0c8e16643528530879b194c20542a382421a541e6425984b20a8a444c0471d311f3e03487cf1b012176bdd8a9485770aecc2c42758b9609d468e892125c5214e3048ea50c0d204689381a322691f3e03e943c8f93175430347b984d20e8a3cbd04b22520844a34478f80864c923a3c041007e3bb239fc8ad31111cae56e8f7e8dff16142be86068d9711e49e795ba8d8b4cbc9b946b38c7e163e2878606857760dc30442ad80b657ea058c039027e02c211fd5dd047e2a42121c49b1b161dac8ec413982725b4a0e3c673303905d63f6935c823b0b0c7c740f393aa0472066c5b11ac5027e2db821f02ea1f9c04f8a330db64d9a04fc1750fce027c97d81210d3d027e2db81c71bca05d403988612a961f9c2f9821f0e56027c2c78d9701e5027e3f3809f019a17fc6fb40f3838e011c04980650f121764043817500e62184ac687e70b1e5f6c07984771a02590a079c17500e6071c627858d008e2184ada954b055a0aec26585d92f7616dc6f2821f1be25594ac680790bc65f6c12182e501e61a8e99b912d16fe0d4c61d8c3d150a3ecc62040f38836121407941c782ea56dc03f41758e1216dc10f8f4f0c0a174c01297bb02ea1a8c00a804f1af605c4a6787310bfe2a548c4917f22aa3c5c7f185ab162105d6bdd80250b6e5c4c023981d152a38fcac680791ba237942f18fe302ea1cc49de80f381e62dfa0bacdd12b1a5eec01285b72e26011cc0e8a9522aa0104aa582bd10c2)))) (q (q (ReplayFast.packedGroup 6 0x45540ce91850e6a00ee75e9186806f00048c08fe3225e1c5401a8f1710524afc3fc88a5259e34b48aa958d230900d67f18001230244bc38a849b00b209c48a18035110224ec1af86d1071e216a01acfe30066585a000c03501d63f8c014803b225e000423c84b122ca129478b803304d2017c40288b50fee0a0c97f90ba806b00ec78b80eb1fc600a4897800108f212c48b2805b20aa00d451f9154806b00ec01482930512175482a80eb006a3f8c897800108f212c48b28f17083e15dc9cd82ac806b00dcadb8034806f00d4014826900763c5c8aa980d006e04bc8c24035805200ec01a918900af0a4c03b80b0806b015c82a8135006a460c7f184a101e504d602b91831fc6128482a802901d600ec477828d01e761141ce40b18e6202262d9983880af45548c1849d029500a601d8f1701d6051c02a805722ca016c1de8029010a462404498452b6e3f8ca7383a11efe3d342099055230e3954ab09173042e15e4421884b013202c4ae0408981d6051c02a8029010a46248aa84a31fc50216398857704463cbc1308608805303ac04484b5028e015402b8015025200a400e813b02be3f8c04286ff2b4a4554c0684a323122b544844089807603ac02a847901120054094801d026a03cc23a808509ca0bd4304408580763c5c7f18033223201543988c4323120214897948720aa475459390ba81e7161c2c6857f1e9e4a4c5ad408981d611e402a803b2c3e4dac35f8d911e9e18fc2c8816080af174c258959707de00749b5857f0d7e36446cb863e80ab051c07591851fc6015425884792232015c82a80892312539c25186ab22aa23bc20f8421082642ec8c38e55043245ca044c03b1e2e461482a80eb2bce212c8ba80152902022202bc0eb00aa12c423c91191fc6461401d8f172b6e44bc477829900ad01568c2803b1e2e00d4042805504fa44ba042cfe3028e4624adb8ab880ab00ec78b918522ca3f8c01980eb1c2644bc45a8a27094a202cb0f8479257e04a488c81432286067c0d18f7f230601542108337010a42ea01ac03b1e2e461482a95e71096203401a91fb01e5051e7f1803b1e2e066c82a81e72312051c1159184828f06b4075803b1e2e00cc0a392bf0336052409691190d86089409484cb040a11e425a91d5010e594426f8b771fa64f3c59442058ba612c4bcc859908fa1dbc2078436835b066c0f3918920aa00ec78b822b230a16d40d6915483cf066c82a8147257e00ec00291d528d245548a18ded166d066e0a392bf00763c5c019819b03af0c9c0a4812d2231066e075803b2b6e00dc8c285b7033600ec78b8033231256dc0eb889f0fee00dc8c285b722aa03ac8b28e43223211e4252808725fe3f4c85d414780763c5c01988a503ce051c446882f029200140969119064e46248a181d70346067c8c184211efd079e452884901d600ec78b905503ce462435b82050b7e579c8c287312c3a182437380150aee098479742059cce45520f3d055109200ec8ea8e22828f229401d8f170066051c8c495b703af58dc8aa419b91de01fcbcc414781d61adc2e081472b6e066c39886e72c0227cc47e41478b8200ec8c181470e56075c0cd87311afd075e897803b009e587442f91b105322b3a0a3c5c1270e4c4c9909143230e0af4193876d03461a3c1c9412f8506051a075d17f00763c5c0759189025e415401a8fe303ae212c417837e83af04bc82a80eb231200ec78b8d6b225d06b68ea9468829700ec8ea8b2c828f557485d412f9fc603acadb814681d745fc075812f02963f8a097cfe3007641548ea80eb22fe04bc2448205230600fc21091851efe4a6c0cf914281d703ac01d912f007e0a62075c0eb1fc5066e01d8037230903ae8bf812f00763c5c019814910524afc403884901d646144fe95e722aa56dc82a40eb807617bc02fc0f31e2d00fe39885770ba6174483d95512fa100ee02f958d00be56448c480eb20aa16b47f1803f042e44bc8c295c5131e1c4c424892b0d5245fc1ec909b0b76079c8c381ad230610842098f7f1caa45cc01d82cf0a522cfcbdf911881d756dc02fd12f1fc64554075822f230a011c11f911900be46248e28e152175017e7f1823f01d645541178047230a017c012816903361234c06917f10c234bc29f419ba2aa4614020819d03ae066a02fd155008209a402f819c847f3f8c0759155045e08fc1939188847f45547f180eb230a08bc023804109460674134897d033508beae2925520a908a6ae29604806f455478b85e3006e44bc14c819c80af015c19b90ba833b45547f185a128d24154897819923120c9c7ea911883331c4c450414b891a56dc8aa4147a31245546aa917e824f174c30340eb81d645fc09391891aaa4552093d1550e6206043048269050e051a075d12f2e5e03ac2d985770e6206042c295bf15ee18240c287e52306603483e9603160d03ae897802522aa462425180eb050e16dc0eb9565013e379459440eba2aa462425185ab225e0094020905501d609a4ad7946f10c2446465c85d50d8617fc0408e552d5503ae82a91551a1e4622044d185114e4554b238f168003000485d9119025a09a4044829320aa01dc2ea80eb22aa16bcacd93bd094636c48c440f3abee4592075c0012176022414985d500ee415478b85b501d660e42bb8709231225c42d688ef055a4592075c0890526) (q (ReplayFast.packedGroup 6 0x333a284c57d0b1a187468344fbae5e059c0b4808f01161c2c6d090cd0f1113e665c95e4897f33dc6b39575201512d6189884e892f16cc47e8496893b44ac52b912880af564402b42ffac3e0bfa0e3d0b9038e375a24dd72f1ebd125e398907b0c0512562e9808086cf1e2c1b3878c89131f7c3708cc0890f5244ad3943288ef3d1c7c584a31ef1113e8d285211fd51126afe8ab0886f080cb97897e881f4c6409a833287fb019c63b411181be044491243ef94ce544a1f2c1fd15390f8e37f8fd316e50f4e04a9536879b3a1446943bd8d721b5a0d9d4fb03664f221dbcc7d154633341a38cd086f70b446c6410f8aae4a2c087418f973e2eac1c18ba0826304c41de804b00e61a74a3d89ab0d420edc3f687e12a2e063c06e901f084a0dec20683c790ca36120c7c3bd031d04c61de9711077a04c40c7c69d270e10944f141318ce21ebc1de804b00e65cbc06e83c70b820c9c4e789f507661adc0c79145222a3f748a5913d026212344fe43c780e65c6c3db86752de6012c80f837b0f5e0ef434183b310ca3f748a5914f227a53dc893871300821b3447943bd80ee4c621d0c75d1c790cae3c0832a873b19cc0f0415780ee0f8a077c15701dd094600882508303162c0c041a59466220a021c043034907562db81d481ef07ac07b43938d7612fa1c3c0b503ee4c5a1c2c5b1125908861108afc86ff0d644b343738b4216721afc2c719350d2e40e850886470e94628410783ee041a186d72f123906062bd902c823707ac4ae40f783b603da007c31106910006000926f001d005e20292f280035594000800f802e0cca000c11b004a05a4023853f2e5e313c430802d002e0cb484082d90b7a4e1c0c08001001e19144ff8373123631a487f400f802e003c4cd9337061a138c033860927122c547f58f87033e452a186c40b08323a7a007c0252dba06fc2c0800f09e1060600b8fdb03024e1cadb913b22523dd489381bb8b56128caaa4181b0323f6c15e8017273d00a623b8cfc802f00a40c08135002e16e4265816709c6019c3d996a1268202546f541818f0e1e042b34029826a060400b8025012a42e401441818cae33ac0c08073061a19cc0dd8dd700510c360c0814d0b72194cadf83230832005c0c0959106190c8eb9786430b72005c798865719d60604ac88323194210a41a586c12c020fb4075434b8d6e1ad42c987370fde025487f8796864701cc32b86530302005c265806b1d3e48a42c987ef012a3b6a186c095298a2dfa075c83909c20fc200bc0eb00d216e41c280170e5e0d2a00bc0eb070a01a404985b906961ca401080170f8d03ae32b85b900d20dfc18683870e5e1ca419195e10e6e088430c85990b8e009443085ff09c63184384959106be106401292f3152a03aa1afc0251972420415e8069037e10a41c98a952b8a534c1af4393880a54843b094b504bd0e1e32f85b900d20d2a1bfc2210b0e0dfc132438580d232e4840877b0f021dcc2a3972f0f0e16e41bf90a10d610dfe2c686b9242d0d7e90d9097248a010ca4f434ba1c21b9a19fc77120e9058eae88162866f5ca4381877886334c440d5848f12c907ee1c881fb0a3a18d44e0879f2139072e2508487034e072c25642d3871602d4169430d93925fca185cf7d1f0e0f947bd42fda5463e0a17bc543037e25e456b42efa5e6025216ac38d05a90b3e050973a855b2cac89942ab818e3972151c5a10631091e68c98470bc6091c47f429981ca07f43ed9829168a22442f18247a63e091c147428d8cce206c411931f12660bc43488241067d0a2654a802685074af42b64261ad8e5662126c0770525005e00b801112f6385ca434249892e44ca11fc0470da9040e0818001047d040e03b8025047e138439887e7020619cc95c981d086e18743d08047065d040e03b8dd10be6009411f84e12ba2138c39884cb189e56342fc87e72e5e01e46e58dfb13f6040c1fe97db276a195c15187591d1e1afc47d986f29061a8a081c7e71bf6618427c81028487420404f423f82421f9cb9795b10d3d08be37b85f31cb108aeb97914c8433101c22742178fbe392c1b740ab973200b405592b0840b16fc35c89ce83cf07f40ce40ab815607d20ebc73108d906b63eb87d3178906763e888f71955066e9c694210899057e0af914682c34fac958415fa24e1c648a5414b9a0e112435b86b90fe1051eadb8ac4826b0604648412f8e5e1e0cadf40f38b66181a058c04702e1017e33380e524fe5174177403982e25cbc82380451cb900d68408094804f009c8c480390b7e0f6401a403b850a1f3a01cc03b20aa009c8c4805f0b6600e47f19155008200049de918101624afc0a48dd5000a04a4096917f2232450c6c5819f23063dfc6e1804508f23fd4b46950528d223eca3740b19092165c13487cf28dd00ee013803b2311017e7f19155008200049de8027231246141e988a91062075c1144039804e462401c803b80760c9c88c403ba2aa00047f18e7d230100e60008f17277a455482a8a35225d009e01380378d8e0cca013c027006b00040b84027804e420485d40279fc600048c0912f0e2a009c020803922aa3dfc8a182430842460a013c0351e2e09040009181225e1c543638fe3228600dc13480952b1a009c01d9154806f00048c08fe3225e1c548a18243230600d478b849b006e00140cf8f7f0842) (ReplayFast.packedGroup 6 0x203c4268831000a12340208143001604a410f80b7001a04e41e581b484cf551c10541a5801a20c4002848d109a069482b41b5836a08969ed820b8b2e17ba0dac07f092d06962cb8f1904ee44c209cc171001b02dc10f80411062050c094800b001a001424c8371109a20641e5832702723cbc0d281b51f8e359c105920b059a0afc92b910f1c7210743cc420b9f6e0b2c90541b5864e06d4a038d67293a3d6a0daccb92c3e06d46e18f2f09ce0c9c35c820b212240e485185cb044a540c76093cf1ad1089625286f90976580484490a50e7e0f9a0dac025008a16cc6af95052a06324c380839327d6028481e81b52a1d082e01280452c3e359c15e8d5f2a0a324ca8193eb15e60e4c0da41a5906202dc0208143025204e4797821f064e1ae41b8884d026a082c2cb8d67057a089427a81a5004a32e44cd925d15e506960008327034908960008b8f19721d22105c0b7043e04d41e5832700023b0c0208831028604a409c91752c3e129400583710416422c2bb90a6841720c40208143025202dc09c821f00023cbc19384f502d20ffc65081a592a60b9c84c8ad6827302dc10f8831000a123424c8371109a04e41939056827304e40d28001026a47a46929252834b359c15e86b9079649245019601034a492c69291328273359c16692051ace0b3409a91c31a4a481a05bc21f008220c40a1800d000a128c1b8884d10320f2c05b820b044a00048d381391586359c16690008273128c1058001234e0a0413392d5094600048d382c3057a5efc3618025053613d409c8fbd15e6444214dc001234e1b54022926c85035efc10584a31ace52748548f5d09ea011436a42259062001405b84a320c2213441880050946165c1848f22816f20c4002820b106200141e59337044a087c0208831028600340028819101e11e4bdf84b1016e4e1c14082d71cee169c27384a300820f2c1a890fd22fa22dcae7428188f2129425183cb26323c8c8b8844f144e43c205bc3cb08ee128c02080b722023c8a112c21f1062001411283cb2f7e011c01296dd02d213d429f422587964cda10fc0411062050c094800b000a128c8db884d079609a42cb829b0b8e16b410f9125266e128c23c84a5096208944c990ad0aee423a112c6c301ee089414086cb0b9a0dd210fc5ad0b8e0a6c0208831028604a4002848d06e246dc2c5832722363cbc1938945043e445487482b3030a08cc56b82c7223e1e1c89142b38d6e17042ff95be843f587c25985c1008e0a0435b830d22ea3cbc10f82332bd25c7c1598b031182006c09791088b17213413485970b1620c4a5e80048b1716b414d884d04d2165c0208831028604a400591b72c3e45d425285ed20d2162c83145ed8b5a20c402081430252171c14d884d04d2165c1b88f2f0bda14b482d45ed851601a411286b701ee45d4b0f808702d2471c04794c1106a3a24311895315ad17360b480a5238d16b642682690b2e20c40028499008246dc1e585ad20b1171e42682690b2e010441881430016001424c84a3236e203c2e385cd01063cfa2e6c2690106173477a45c7853621341348597008220c40a181290016001424691b7101e171c2f685ef8082020c77c8ef30b42587c8ba84a50aee3bba2f6c80f1062001402091b70286002c134829b0b8e04a424683270bda587c8ba84a501063cb42c58f248bdb020c79345c7891a128c02091250b8e020c79c45c7808211e425284b101063d0c799858b8b4215de2e483e70fee227c754429b90620dc40028499109a09a42cb829b050e4164b9780770946418457b905a853701044078831236e0dc400284a30286002c42682690b2e01dc2c5857701060a6c7918af7064e3caa2c5c04109461264134858b0b8e3cfc2e6c3271e51171e1348041010516b6ac997ec8b17020c77a45778aee020c77e45778bde15dc4d185850b0e162c484908b2bee3bda1b8c49f0009020603b972f010217dc2d6907a8103020436d83708b5b01dc49e865f09db5cbc27645abaf76182224ed04b093a42d22ced3eb299d164e3d686fb0cd116361508c4c89d75fc478f443b88761abc27588008af3000c01342fb80ee27b417d41118a1604422abc0772e9d0a3614694928a635cbc1019209138d148622b87db0716085452e834688cf226414c882329e10dfe63d838f163d079e1019209007100ae9a0856f2f7600940f38aa318fa32fc62e8cd316421f5c37684cf02fa14544d78bd906fe1484668802b1ca20d641aa8b8b1f5a30e2015c463112a226444888dd111e4c7c01584ad08ce30e40e8814f0e820c44007894d04820bc46074521af76334c3768c7d072a009455181fd09ba195c9969211181e0d644c385211b5d0dfe63e97bb19a61f5c5908515004a2a8c0be89af17b2133c376839503fa0dfc66884dd0cae4cb45c58c0f3052261c290c0e51122178c3fd9567296a054c61c437f8fae14540be89af17b2133c37681fd06fe49d45c5889511ba3eb40158c3883cf15bcbdd80250a261484ba58f9b071e14c454c8cbd0d9e079a298d3ff142223c2290c521160a2c7c58b8af90d9e14c4577802b11b20f7a290c0250a424ffc2ab88f118f62a8444d87d1071e60a22b7c4df2d2a1eb41fd4557a7fe23b446e802b11d2253c36793ad12ca07bc6118531862236fa290cc73197a07e41c786cf0339143e65d8cc3275a))) (q (ReplayFast.packedGroup 6 0x11cabd972f1e920e7407a904303ba2194291927908323612110d63f0b2d082e1f7802683d71edc3d58fa683d30884b3a406f80de554452f841f082a07acb9785bb041607a42fb80810fbe126a0f5c06f2aa210542dd95b707b202a614980a9217101be0f584150b76107cadb929307b20ca40088591152a01bc32585ed0f6e19ecb6f85010576395c6bd95c885770aec75982048bdb17ec54a406f8b2256dc03789608b2316ecadb83d902e2138c75741eb883e108c0df406f882a16ec15e841f00de108cb7d8d65152901be15e972f0652164454a841f167a16ecbf396fb082a341c95894ed00de12540f597bf12ae3aea2c8c2bd083e16ecbf396fb082a164445e94ed14a91646b25841f00923b8c14990b88a8761ec1454525812a0a4403f90b8857f027c335426394a62a2c551848715350816b1690b8809f0814131804f0651098e10294810b21081631d85ed09c211e4adb802d28e20094b97803f290216fc35c8ded2b2205ac9598011002a4cbc6bd83250dc2556c45e8ee3040a217485c8adb299d081680a9245212e48fc2a18aaa805b17b401284e109c656dc01695a52b1a1ccc0088d7b0826572410287b7027219d403b82630cd60afa102c4e1005a56346bd95a50022104cae4841f040a138c09c4205afae18fa016c4e1005a08146bd85fd2d7a5204209899e840b5644b5e85ee805b56dc20f802709c60094b97885d0fce458429297dd2ace1d5c102866f28b252042df92170022004c00a9733005a382a2fec4130bf735ec95845ef87b2104cc0f45ed82e25634ac8873a8b8f08cc4e88649179109462fb8a13063643d207cc2331f620364150904304a203e22d6cc4918b60d5460f4597957a1394899458b98fe3022259c7ad096621ba2bed02320823ae22bbd299000d15b69e784790ad9158eb9f8d39242115863898b888a6f3c448a5827d224d0ade15b847a835b1f6c0d68bc6892f16d43e4449185262e22118c5a9046112361998471807e05c2228c451154e2902208c1c700a90ad62b082b50ac51036b10870a87a70c5c3aa82a7238d0e4e0128ccb163e2a8463d8ccf0a422f5a146c7df072504ee39d83d2805b55b40168049051d02e63ed80e505190216377871d129236ba004c009017100fe042803e826b31e422a8a8a81ef452489389732c7d02162d98731026a1adc042823301ee01dc040972f13f2214c194813b0b990bde3a38fc0826b1adc07b87310b6656fc04280252e5e04d417b984508223cbc2968753081a1fac4f88c9313c6100c1944411830a2ada17bc1350b661cc4adf8085010201dcb9782f71e5e0054b0e8af708610bde042808100ee0094296842d08621014adb9551152a0bda09ac7310b6656fc04280771b665cbc27481350c5202b420893590a5a1d4c27e8ce9087e11c48e39838826b16cc39895bf010a020401281351e5e14b4a1a8753081a109cb9d842c826b021403b8db309d216cc39895bf0102009400a961d235e109c29c8ab6810b021409a87310b6635fa23bc7f1299d10e66658c7b18b6401c58f43e79bb2504a130c6670fa61a42042d481007e005404242259b0219aa082c5b70b6251143df82e70baa1e443aa857d15a6024408285370c120984ba3841b088e0892130d5dd1b8202f417382e10dfe0984afa43e59a06040a1cad4d905110e4e97d8739249e085c9c843718bfa49aa1a8c1ff0de50d2e01e878c8673524444881f9072a221c0bd83390ff50c363ca879f0d210c26432922f17c90c0630f8c6b2d9a148a17cc5b907b1095e8a58f11227a44fc6e396468303161c12b8180859b502c9ee412b8c3e04aa165cbc117b251e45e842c7960a2c84a3c8b188587373c61942bf9bae009a093c5b5024d0ace3a8874f14263f4214dc20301de2f9c0478a0a80a31b7c21c91c713ce0142140c45526a109be515872d01e5099e5be8a6508aa2e1a11fcfd326be1f9c18a89cf0c6d08967588288843f3f34036419ba8f246cc1f2406d84be01b40cd420b9a9e0c020f4cdef092a341a0ebd0f71f0a0b148a441b5a7d611320d2d38d1042536c5bc92c682730094144412f804a1cec0138a672a3d02de0ec834a801b12440f4915a800b01044188005236e1264006911d016e20c400284a3008246dc0069125043e050c094848d06e22134097911b026a0004b0f8f2f22ea129488f84f5047e01041e58ec30272165c1378d591a4a432a09cc3cb1d8640cc83188bf25fd04be09a812902721adcb0f8f2f01ee12cc840812f20ce46ec6928dac825f13cc27a81690f120be46f0857b025d04e609a91b50272420483241399a4a46a205bc831000a01048db800d091a446c407884d008220c48db8371000a12642468143001604a410f800d0946449488f8139223a02dc0428224816f20c40028041028604a425191b7001a4494b0f884d0932087c35b880f06e21234005911f1e5e13cc09c911d0966099c05b81d68273447479786b70bfe170429695be816f1cc42d989d924a100360208831028604a405b8139109a00141b8848d001a069410f8327036a002c4078281010a082a140c0851dc506d61e58f351f92211413b8596834b02dc1938139016e1ae410f80411062050c09481a52c3e3cbc25984f3036a0a0424b81d70b662762140c80f109a20c4002848d0082050c0058129016e00341338138836b) (q (ReplayFast.packedGroup 6 0x80c297942929f646c405785ad28be28f2082c66718f61f4c3418c230dde27ac4f7802515061c8c0c58b05026e31240a68bc1020a58f40898c7503023a1c2ae815128e5044e3a1817d02250606af181930ebe14a472682950a0e31bc1fc813510d5053658280251506062c63d8121029a58f459a81b1283231bc63a8e4d18ed05360128a832aa23a1c7d48d14826f2c140128a830316199c63d87d30d06308c377872302f6044c3a28c7d026e28f468895510ab904de39180251506308c63d86ef0fa6199c0c58b0502f6044c3a28c7d21fe08cc32f963f004a2a0c072866718f61f4c61186ef0e4643fc0c58b0502f6044c3a68c7512d63a1c28d84d3148601e4123411381ca2564554886d067a2542082d0ff02c65cbc17d82332e9e55a475985b3020902e60128a8321fe5cbc1aa8113026e28f4119814d15de0e3c1c0963d183e0bec61a81630172196c5f84163ae5e0b7c1e9936c829b0d540898137147a0094541972f00ce30a40f38e8700f2132c05d413787160e3457781852c79044e1aa89cb139a1f5c0128a8303fa325c93a944d1132073407080e3120e20dc411811300f20424a5181371d0e27744cb413780ce2bbcb1f813f034d04ae14d90fe824340bc05a8190821b02ac32f8025076a03f6aa88288815702ac07e941d083a10640958121004e03f40558673089a61341e1941d0cae1a843f083f928f601cc3168405117a098c0868f8481fb04ac47c812b0242009c73c95d90cae01cc52f95132aca03f40af412b8cae193c095813702c6000403f818d00e6194c055814d083a5074abd812b0996058c76d80010262551a0b1d57b029a04dc0b18a1900e6543ca3f802701561074a0e865301fa09a409893dc82c704c4126414d825604dc265814d0002058cabd807f0156194c32795ef031a06042198256831b5cbc3f6898509260c5469d4181804e01cc3168ac9179624346eb8dcb07921f44a488899120e3e7454e80b50d02089c16a41638996060410381628303053400086c4829b0a6c0a64163a8fe194c01380ab00e618b428584190a5e5074aa68bcb121a372c07e819a829b04ac327972f029a1fb40b1948503b206044d583310926141435b846f2d7a19a20c0c14d02c604dc21483f9015661f432993412bde01cc6738263014e26a20b1c653004e05349a095ef00e618b42858529030204340b1418b83ee07f4582418194a62a2c5518a9b03f251e20b1d3412bde3dda0a6c12b004e02ac32984cb00e618b40a6850b083250745648bcb121a0e44abd8dcb0792434c9c588991126328c54e882310c6039c05a896306160b4a0a6d57b029a5cbc7cf8162829b04ac2d1814d02c704dc09584cb02c61694b4386c082c7194c055842904d21a0c0b188bd03010436af7810d058e02d41654181a2b63e148ce8f7122d5058e32980272bde01cc2028ac905862f2c4868dcb2a260f2437783551b6e22743638a9d016a3d9a0aaccc718ea2c640e78c30826f009c0558415283a107c0a3812b00e6058c3d781550ace04da0b1c12b004e02ac20a941d028e01ccc25813702ab56dc149413790be551c6eb412b8c9e01dc34a8697007e1acc000863b0f6a01dc34a864f2e5e01fc6bf868d0042154207bc73b14ce0a72075c77b0a8d02ae32b80ab30f603ac03f841f00e60ac407b80270906375a07bc077052103ae055937930f6194c09580732e5e5a34035800124865a04af5857b09620f6409b8131102a08d4c2584fb01d655ec83d829b01ee106429d81eb1a1103de18480f6826f02ac09580012d1a150a07ec181121902ae33980fd025600040558077029a420432981370ca23aba09bc12b01fa000405585df2d32536cb97864f0c860594aee8a91020253e409b85cc815704ac07e800100ee02ac145413783161e22055c673025603f40008077309a053405584b109c902ae09b80fd29fe011c095800100ee01ac0b386732e5e05a40558023311626acc2685a30ca61fc40c6815506fa25b432b83c6826f03f4023812b000201ac0b386732e5e05a405595b70ca604dc33983270252168c1198317026206dc4328fdd227a34f48a740fd81fa01dc148865701fa058c2de94db00ea177c03b86732e5e26ac11a86430d822a4c0b2831b2bba07a4a7c4163849a03f633980fd025616c434b86b3092a186c3d082831042185c19440fd81fa4e3403f8415098103f60958ec901fa53fc25c83e910420d34a2994f9063e1b02095c657024204ac0b8926f02c63dac18083330b723aba180c163025605c4039886120ee01acb97864d0fc2190437e87530e2e22ea0b1c657025605c483b926f02c6574418088b906650c06b9785851d7e3aba0b1c57b0b76058a15dc08f053657bc369925e830328c45e5412b8256536c180412b82564de4090972f03024b1c96986c30416166430e93eb0a45082e2de85b9066504ae32b812b0bbe536cc3d95dd1522040430f852329f202b40908e7913564d0cb97864f0d825b7c2398379238e49ea095c657024201cc1458291008e048c83b83011ed6056c15d861f1cea28240958e45041e0fa403989ab087e082a15dc64302420a2c2de830100e65cbc45d8f6b0cae0a4483b806b008e26ac47c86fd07de0aec239839c87df56fc105430182420a4483b806b00e6195c145812307e20fd42c3830105770484c268131208e) (ReplayFast.packedGroup 6 0x2db45c5888716e90386c098b48804710e4659401781760384012972f01c603bc0838ccb2a2619cc00b8011003a0fac07f94d7197a4eec1ed8cc5095632ca00bc0252a2619cc00b8015004621840ae831304ba35ec96981f0802f0094a8986731996005c082844d09ca4faa082d4db07ea176c95d4017820a316cb438159279e1c1400b92f3198a0fe4659847b0a1a1314a2084cb11d223fc86c410781c2009407180ef01765a1c06b81590e420d645c28dd7020a041c96993cf07d60c4c00b839d19f64bcc20383f9002e2e0c5b680ab2e5e0fa49c6859907ae08f408480450862142ca2088f11136617c3ba8b49291e2e2a084c02526e656e40b88acd2e7e3a84356410781562e04083888b29b601fc95d81272acd041e0828b6d283a10145c181c516fd04160558159296a5b1c007956729b6055a077d51f06b242e2071c0bb02b2009407085a502262a5407194b52d8e0c4400787b50f7a536c127981b089a3eb4635972481c7038401281132a3e02ec39080e301de2a240828aa307722a5a082c025153e15345298dab1132241c72d8a9681df115c62c80ef0eea60a466883810a9a2c72077c899120e115c1008cb10ffe396c28589e31639038eb438025152a1694b978721153a315c66480e3046631fc6048667020a224498f895104824aec07786e90f5a1ed43de86ff04de29fc4aa8ccc820b009454e8dab0eea2c6c2a68ccc81df5cbc95d815d051e4904afc91c681c7332462b8a9d152a2584c2f8891263e53f42c540e1804a554407180e11541038e05d955100ce038c07780f983de3eb4af740ef800603bc0fe87d700ce49d444c888f01f22c840828cc702fa14544d78bd91f5a120462e895f197d041601282f51c9a3d5a07cc00300ce083c01280f90a16147c28994851632393458940f980061b3c3eb81fd24ea224c49c8891263e22544a1806713060f3c0ce87770f3a1e7c31680f90f5a1c142b383fb0a52132c38d85e30d0e2c64ab3850e81f3056405f834f04822544a5a8bf481df019c0128aa314a60e3ca48851f0d9e07e4449819d12722a6c4c185291512159c3d694b481c7019c01295510176035c0708359171648440338acd2922224c49c80030a3e352c4c1874316da2e0ca5a96c7062214a42c982b481c307f40338cd306fe2c7c3e892751132224c41b888f1272000c28f80e106323312070c02505ea393456040d794ca0d6455040bba1fe009454180bb0172009c06b95511d0d035e22b8453186a372405580770fc24d7205cc0bb2c7a02747b680b90a3e58fa05cd63d01c6009454180bb0172038407280d71d0e02747b690ff000603bc07c8c35015601dc17a88f92fba1fb426e81750996137c51e8549042600ac0aa40f9817602747b68025150602e407080e501ae3a1c071800301de16b4a4888931272224498f889910460e3c3e881fd08aa4cfc17880f9147a02d431a953112c629bc16a40f9852a0af44ad95e3090e30c41aa8cc481df524444989390672260c61b40e3804a2a0c05d80b901c2039404e8f6d29222264411838f0fa207f487f8a49022e28f403c82330aae0a6461a40e1a602303206bc0bb013a3db4a488899104620dc1c78025150643fc28e98872716504461a84cb09ba041c51e8963018f01e40b8409d825643fcb97844900ce3a1c10180bb0fa25cbc87f80df013a35ec06391c70a16060a05cc0bb0fa2009454190ff01ae30d407080671d0e115c09580af0172038c41693731562132c03c810128c2329a071c0e10b2a04aa070c0bb01ae30d40128a8303fa009c22b84551d0e000c07083550d9e2bbc615838f0a3e39340ce8c3081c32b0458f844b1c9a0fe42438cc4816702cc318936881af044c87f40bba1fe04dc05d963d020a2fe463d802515065cbc87f868301ae062c58280e118ee009c09a8c6f1c9a000c2258c750d9e147c1fc817d0e8606c42778bc111d203e44a781ef2a450386341854f08ae07ec5e08233185a0e5462440d7817604145fc8c7b18461bbc0128a832e5e43fc1fe820301ae07fc22b80ef01be07440738d6f18de31ccba184af07b6548205dc10517f2009454190ff01c231e405d83fd00ce080c4f1829b0a1602bc94680792dfd02ee0828bf921fe02ec63c80e1815601dc71640bb829a28f487f8025020a2fe409f8c7b18461bbc5418c970e461a0c3e9812102a653fc12081791d0e15747d48b0503161bbc4f589ef1c6602ec4818901120a21e44199289022a07340e880e101c604241a294a3060e04b462481a9284a601a0bcc7e30acd054e3418b05031627ac4f78025051231bc10785650cca04d407384cb09be0454a7a8c73103e206c411862f0c66054c46e88c3121e24cc3fd84ad061a05e421d414d820a2fe4012972f21fe0bec0a680fc827f02bc81789d31781048634180250a663a1c144802518f62a0c87f810517f2053451e81210a162c1422b9335120224144199289070e0094541928d13d627bc64b963f1f52154c0a0813f01c2038ca51414d820208cc4e8833281af153c63d963d0f9643fc06b852f13c5041687f8105026f31e4089c077021f02ac34e40d7aa8a0a6c063c203004a2a0c0ff972f015e035c06389e5055601e4265810e820b199c08283fd00ce044c0c28c75004a2a0c0ff8c7b18461bbc391963d2a8a150438c960682270094541845703fe))))) (q (q (q (ReplayFast.packedGroup 6 0xaf402280dd081e00e209ac2bd015640fc0989354805304d4090802700e6043c03b886111f200fc0144135a6825eec093412180924a4c2da96c8821301ccabd80271b96375c0558683057a04243f3875707ca040c6de8cc12d1a17cc2fc80db21c624340908353058504865f6841b0a7613540f791cb237e47048de84352d11042608780732af6009c6e58dd72a260d6437f8d910b2e5a34b9781090f8216dc199410980e6056c430972f2a061324084832c80530bd4001848100510426bdf8169000204242138431097a13f41ff410980020adc70d8065194210aa083d0170916128c8084105808e605a071c0ab0d3d0386b9783a501c22c7407180f187160e045468bd518b2197c3fa40e399920e94b1a94110996142c28e8cd10dc20a32070ccc9027a06141018c5919a24b441c18cbb145a32c206bca8d066e316202fc0670fae0e9456680d70f6a1d0407087530eaa2e0c5b6973f00be22444429309289d038656683a517164844a4894771a95035e0338acd03fa1f5c38483a501ae0384093801700262e1c5ac866701c603c45c592112922147c0ce8b4511222e0c3868a7f19fe041a078c3a501ae1c24070800f00ce07f429583370cbe2e044b58b6d2e7e2e0c2c1874a81c70e94384801316b2049c5c3800f002e1c4c3678b4517160cdcb9f40e1a266137c5c0952b0d8e1b3c5c587e306cd035e10787090996610c078405f83f20e0493a40378e8a352a00fc00f024e02ec667835904064dcc5c3920906520c4c8e3400f8026049c05d802502b20d04007801f01c22e8c5ea8a77178206b42d2801700460ccc19480f306220c4c14582932f5a471c12a808f1069008e0fe80e508ce49d200fc0bb02b200940078023003e4884624401f803e008c05d8159004a003c0098127002e5d349108bf526ee2a2200fc02301760564012800f003e004c01b805f002e035c9108af881af017c03381852df2315c9f480d680bf3e64582402381760564012800f0026049c1b080bf004600dc02f8c7b18f22c14345818518f9017e0098127004a02ec0ac800f06c202fc0118037052e005c06b80e3168e019c03c8b1d14a607f402f40e3802e049c09a8a9d19920a640fe807900bd035e01282012f3a506c265889902e2532c4118079040649fc529403797f23034572835900ce2d6407c8c088047009409380bb0046302c5fc8a7d002e5d3410a852100f22d1c6044023804a049c0118c79153e005cba6937680470094093802318f62a2c3458d110aba554463e40238cce0a5c00b81f92afa2d1468888910bc6035c98f828b04820bb200fc7410f6a004c09380bb004a056495d94b50482007c5d18bd514ee2f5c5e081ad0736199c4a8801707c221a403c87a90e1e008a00fc0130f6a02eca5a8b0302b200940078127003e1f0c87d401f817600940ac8333001f02ec00f8037017e52d4188800f0f6a42049c28378806f02ec093972f01c6452c01b908102e22d1c9b983930e26453c70784e4806f0cd49cc90b7064e453c01b859f0e260bac78840e38dfe07542db8f30806f0cd4aa5908110fa00da05fd25f030a4fa201bc095028e452c89f90b7227a3f74a7b8802803f004c093972f017603845d18bd514ee2f5c5e081ad0b4a08dc07281fd002e181c00f831106260c9c53384cb004601e48e3808b0b9a045c50c82bb2875008e5e08b4726e65eb4464401f869242040b89385168e4dcc26596311191004e05d8023168e004c05d802302b24dcc01281270c1200dc05f80e30cfe4a3c0ac9373004a0ba400f93f329fe512c7568295054a096c85c8ac70ad60cca071c1711d5a132c85c8c26817f00dc0098135017605640119373004a049c30480bf01c205c41c993f309964ce40718f87205e0d6475040e3824e030c3b4838b002e5e7205fc03701764fcc12c94fe806f009409382888047004c012812700f202fc8408023006e019c1444037804a049c01b8c7b16ea2a2c63c8c6f0316209201bc025024e02ec00b80d72e9a07f40829221020e0e0493a889910464d4462940238176008c240888b2a41008e0808013004a02ec05f9081024e038cb6381350212008c3b48c7b151631e47d480373091008e09a8017020e04844ed810500460e04be4941106b2146c6594121802e132c3c48189004504260098135017602fc012957f2102038cb6387050cfe040465c812719f604dc4ed84cb096204fc00b81212f3a0d64084413f8c121da463d8a8b18f231c41229848826f02ecb63802510c2313cb4381950f1211ec9634135ab5a2e12071c67f020202ec445844c817f00940938111002602ec95d87bd09ee004c10780bb299600040ac806727320c1495d87bd0f5a21f40079687024e1824174801f017e39ec29985e0817f07bc62280e2802702ec127802505d2049c08880bb003e093c0ae8159017e083c3de8135002602946a44135849e05748e38b4681f303e405d824f0a9e049c095c025022353fc14440f98a9e1c8405d8bf9181a005c07c979d09a6300a07cc02514fa056407c93730a7a278c03c811081f32fe407c8ae507160e045d1833717e9049e08980fe824302ec10194cb0996019c0838ccb2f3a0e0c0df833309fe334a011c107020a0e040118359288d04260c29552820f2db41ac8c5a820b2b341ac8b1e81ff5cbc08783e30b6e16cc19940e3959a) (q (ReplayFast.packedGroup 6 0xd40a28581008e022c065972f1222127c58a40a5804a0294253988a8197011c01a808b2b6e0514b9789110196456c7ef8123025a0c9c88b4123806a3f7c7bc81a101c248dc0b381692102009489e81431056204cb3290ef014a08cc1bd915f0246622a0a2c03501c2011c4f1823300bd04ee0208145257e2294b3583d52345032e07080250196286401a80470466278c06e40cbab6e00d4b6e908101c203fcab28047004a5cbc0458911086215e45dc80cb2c7e3f6c89a8da71ee9032eb9796bd1fa2085c06880ca820b08cc007405f804a286406e4035806a015607f810e806b559401a8055020a009409d8b8916fe2dd4532805f017504ee08280351712038402a95b70902009407f84cb1fb644dc8948769271229945c084a32a5500d607f803480ab03fc8408095008e00940e380e101fe0152082c0e109c6011c01280ff2102025420840ff81c2011c14385b72b1a552c082803f0c12181c3388029004a607408440e181c20a1c082860915be03fa082c287048503fe2218025008e0384143853f041e313c2db90811bca56342ec95652e5e1bfc6c8872508da5fb411040e1808e420407f80e11c0604ea070c0ff008e0554221956501164204070810482ab022cb9782ab0ae104160a38fdd216e452c8939147227a126402082a281c3011c01295ef2c62497c69483270da6003c99c80e081ff55942218047004a08cc2f8853f041e08cc840809501fe34a45c4815f14ce0c9c9b6973e81ff420404a8233008e00940e3813481b35cbc37a9085043101ae8408025020a0a1c0878111004e01ac023887d2aca09a4adb972f00fa03442b882032bfa281c06d80bf879a02fc4b0407d9fba44f4020914b216e449c89e85cb2ce21c2405d403b80d6132cb9785d92d1a174c22d807d0b6603cc01d8f650e5a4f3c06c86b70b3227843fe86210c3218ac3ae95bb0651036622d85d31cae03ca03ec5d9066501de309889f114622ac49184012cb2139cb2a40738226007a038c687003d01360878b86803b195408780ab030a01cc00e80270a5a106c29980ed0a1602bcb9780771942013433a899108962f2c6e58ac92a9a0e2c0be8dc50e422804375404d80e60614076807719420074210943d00fd007600e80ab25ea02acbeb401d8fca1b94026972f13ea1b8403e81130fc202ac0aa80d9019226b4a578753137a06346a388cf032201fcc3d825d04be0074038818330f203fa0c8c2a9197239620c6c03f15bd055605581551afe4b0a03ec7e1015601f49e641839e5e5f420aac073023a313ca87407d807e01f207bc0f7154503fe07f859681ef02ac03980f70fce009cbdd92b9121903de0fe83a5022603fc1d78899120e03dc0c181551641060e01380ab00e651fc297890d29de4ae20aaccd305ea333472d8cb481ef07f408983a501fe0ebc44c890719a6331c07b8ccd02aa1ffc65a4155998e03dc0aa8ccc81ef1fb407b850b0acd03dea3f802703fa044c1d280ff075e2264447889511ba334c00188f90996137c65f895f08c60ddc01540f18d9e1bb42678e6281c308cc07b8f7481af0ea41d381fd154102760ff83fd0315007e04e97bb003d0276664801f1962027409e818518b2334428c80d718f20e0c9c584cb099a0f0c221875b1975027600f8dd10139035e6e8801e813b33246588b1d0a36009454f81ff003e31e43ee80e1152a02749c592750996133444c8cbb111e5cbc00f8e5727d611842448e7319a249e49888cc2813b31e458e80f1003f32c4667801f163a559463c809d1992134c9d88bdf275e401c5ea80d70175027600f8b1d2aca31e40fc8ccf1962027405d955119a22a34367851f292206744498cc3127233fc0c1409d803e2c74ab28c79199e32c42408cbb0dda133c4a5955119a1007e6678cb1004a019c1018a9f19925bfc87984d300f25184652801f2aca33246588b4b0a32143466894751985007e04e8cd127b2007c05d409d803e559404e401f8406019cb7f972f02b205bc5dc90812aca007c63c4183806e31620c0c27f190505e63438e9482eb5644215415da66e58fa0aad0871bcd054e5298457163904fe00288a880df02ac0374135970a2dd4a69921128210476013813500e600e40148bcb0ce604fc0a9844d10fa04720a9c02902a604d401c8da302aa009c0398bcb040e02ac0ae80770a9a5f749a28bd117a62f04a5c8bd882bb01940f28ca1213104760148153040604d401c8da302aa44cc0b3802700e62f2c33980ab0d0614f422689bf303a0c0c082840d005e412c89c811d21d505560a98207024d054e3f3972f0156054c03b8f9f0d31054e09a972f02a60114155840f0031054eb9780ab02063da209fc029026a080c09f93c9007201cc013810f179653e43df414da7d6532c814413f9a06043a09ac0ab026a4204199818505ce03a41704135829a01cc430820303ce06cc0a9823b026a379409f80db020504d60a6820300e6079c0d9813500525cbc0558f6909c9054e0f38073029a080c0d9802906660ca401f8bb902a5053603b976c826b13849e780ab00e6053401f8153065208cc0829567030a04d20a9c0730d720c9c7408324829b5dec199832d10c2011c19295bb0d7a024a09acb33099256ec09a8328827f00fc6c88325065904d611d95bf065900e608781350072040c09bd57b024d00e60398077189e) (ReplayFast.packedGroup 6 0x18b45ec80ff17a604e40ff851d2a424fe43338ba280eb03bc0368075010229d4055813901d601d4ba0849503850236037802680eb02ac09c80752a4203bc145808d007a191c32c80eb030a01b452d87e5089a0794b66942f26b6497c8a59127229e033c8a440758c8e1964077806d030a02ac09c807502ca054a0dac0350665054e013803d030a02ac2c0815316350596180989f036e0a4a03ac28b00ea536c0b28206811b196403680ab011a0cac35c81390cfe0ed4af98a2281d703bc3ef81b505161964323829701d609620dac0ef00da02ac276803d04b60a320d4c1a9220e2c6a0d3cbc117f2049468a8c768337157409240ef830a01b405581390cb200f407787df04ae066c8a8828d2fb600046c086b31ba21d543a9925f224e452496c90ae83371b643bd8287076903be0558609033602540368139030a007c013828f25e60b5420e85e9226e3e1c07787e50469066e05582ba80db01b40cd865d0cbe3aba0b0c0012a8e0aea036c2d90b7a08cc11c806d02c20c8418a92bb0e06069a0b0c06d015616f411c823305b22aec09c864b27e6071418a8313048a07aa036c23305b20584055813927e601b20b0c65f015608cc2de819b006a214c04a8b8702c2132c0958b59170a0e5c68c8110834b0a2c19c95dc833702ac0cd865d02720584000802700de08f40d282d904724fcc04f82db25e601b4204825d062a069a04fcdc1013d069605582252a8d066e05581390c961974119819b05160a8c1498ac5034a10742028419037e06d20d2c44b07da606c22381652bb9066e040977a82c306943258171006a058418f8081011e022c97d80ab027209440f0416182e2069439d82f9034a3b1c0558139033610640b0419b834a02ac32e864b03361cf40b88035027253bc0da80db1a6106d632f82bd07ba440c8ce94d1226906960d280ab036a18240558243064b025415dc23d004d090e05588210272548403641b58cba06d41458495015637bc15d8324836b0694055865f2aca1fcc12183252a4206d43db96eb04661eea0dac0ab0cbe55943f981a5036a090e325987b29b601d42ef8243040e17ac0d342078cfe5cca0d2c64b0cba41f4055865d0c96081c09c81710cba192c0d29521300a06d219cc28b0abe536a198c46508150c960558138863f16c40558d4f1e9e0aec09c42eb8cfa0baa18dc0db274d0a2e145803505210bde17b8fea832b065427a8d88863334fc86a93ca861f078c4be4107820e400a185c03504d213e2184d1ed23ea3f6c8f3862720e50c1e33b92b086070e3c0784301b13e063217bcce5004d074e63381d318c9010e3c7804305ed0bee559915e85db5cbc23b4025804a2d4a07ec02501f90baeb97867881ef009407b40d7804a035a0a9c02502a501be012806e840b00941024251ae5e094216fc02510b903be01280ee85b7009429240a9804a02a216ac0252a3d0b4e0128a5885a3009422842cfae5e1732165d72f0a110b1eb9791c685870094161426fae5e09ba162c02507290146b97805085775cbc2ce4267804a099a146d72f05190aceb9782b2836700940d942b5804a0eda0e3c025038d0ac601282da85575cbc2b542a5804a544a10bd72f042d052eb97814a85475cbcb1c429d804a0b3a14dd72f09b50a660128af2852f5cbc1f9428f804a262a144c02513110a1eb978a1485075cbc50f427f804a2582131d72f1aad097e0128dca84b75cbc1c24259ae5e480a12bd72f1c9509560128a50849f5cbc97b424dae5e28ba123d72f28a90916b978b9884875cbc45d423d804a42e211bc025156d08d6012902e844300941874219804a4772109d72f1851081eb978f30840300946eb41fbae5e3fe20fcd72f09ad07c6b978d0681db009407641ebae5e533a0f4c02509e1075eb97912083ab5cbc4ff41cfae5e1e4a0e6d72f0a950716b979216836f009420141b1ae5e39220d6d72f1ce506a601283c8834f5cbc50d419bae5e1bd20c9c025303905ceb97817283235cbc4f0418d804a543a0c1c025255905e6b9789b881bb009406e415f804a29320aac025151105160128a6082870094527413b804a29c2092c0251515048e0128aa28223009453240ff804a29da070c025153503460128a7c8197009454c40bf804a29a205cc0251569029e0128a8e814b0094535407d804a2a82035c025150101560128a52808f51e45c14035814a56dcab29081014e00d40138003008e1704adf83e701720842023d4e3266e343405c4035806a015401282890866029402395b72aca09a407f9081053601ac03e80d1066a42dc592913e814f00d48408dbd014a011cadb956501fe01f6134829b01a201f2052c0a5007a4204adb8055008e029c013802501fa53fcaa88961085631ac710404781c2009450c8055014a559401a808b01fe059c0b480472102029c06e84252e5e281c0338073004e044405f9268814f08cc01a40a581fe043c01a808b01c2059c0b4804721025cbc0a28911014e032c8cf80a50b02075c0a140cb806a029c84090c101fe467406595b7028a48dc1348179004d029e06580e1006a56dc0a280ff2e5e048c0aa849f0b0210bc09d80a70249055601a814502463fb47a3804701165cbc48885811fba0b440a14123808e03840b48167006a022c0a2972f122242042c080a502463f747a38fd7058a050e1198ad68247))) (q (ReplayFast.packedGroup 6 0x468c9d283d080330064adb8019006a0154089807f27da043a00cc039003201fc014863a8033035c0708019005202aca968e1d0072015408995470ac254e2070c0390919035eabd8055024e043c02a8497289100e6abd8055024e00e403c8120805301540148019022602ac08780f3007e174c2ea85d101ae038401c957b2576540c17384d1164644ca070c471021d035e087803f0469032e1738b4880ab1f9c02a81c1039a015602a80cb022600a401382010cea1edc00c81030bf208fc15f40cb8fce038a02ac7e7038500a63f681c30fda159c28582f502265eec0878d9111f2137c23a876f005255441118027000655eca3f8019026e035c02a80cb01c21b3c63d80d51989038679c810b1f69035e6698c7d0fae03da06ac02b06c25b540f788f11136035a065c0cb18ea118c63940cb80aa062c0658cc5196e2c641818cc6819700ac23183610e9a32f465f81ef08b9015609280550246038452380ca810b0ab4069401d8ba61bfc1374019803a00a400c812f004e00740898079030e55ec06a80d30796042400e81130032009c097957b01aa04740d4825f054a01140e38cb90d8e06fc4eb92bb010a0b0a00cc113003a0aa465c87e7045e37ec0d8801d025e044cbdd80270032061cac68108825f0074089804501260194097401d803a1f9c071801d026217e408987b70cea08fcc22807e8263006400e40d5854a04c410040c5a6e6031406a817881bb098c06e413186b2097a00ec1132af600740b8813100fe4e34087803f26be2d1c0138157024e538c10c4131b08a5c4200ec01d1af64fd4074815302620cca0a9c2d7066503ee04682bd01f616c40dc810d0c0d03ee0a980cf057a0174a79873b001e092407d415380ba1094c404121a83e034e8948f0f006a3c3c0bf80d3004e06f40a98120830f00e40f64121830e10840909881082e01240c9c0931d3e102a0c3c12103ca061c899804904e6081c0ad84c70f7a064c20542078e122af20f2c1e5011a05d20f2d1332b1a2d3c17e8c9f0e2106f60bf81bd1e1d054e0a9817e837b06f40e5c2692b1a17d20dec0492902563439d8b8902a756340e5913681a7034c01381bd2b1a0794839841708263e548f68fdb0ece054a0f2d58d011a1a1c34e801e83971a1c03941bdab2256348fa91e10d0e5644024958d00e6007c8678029037a071a069d5912276079401383d90afe426cac880492b1a034c0e5810f08160cec11541cb8ace15bc3d5929c81a7108484d82171fb608e41348e23108e248cac8833b07b215fc2bd909b2b1a56440698049011a081c11581cb26d63e5c79d96e70c721a0c205423987b215fc83f8e5f02d2019415b4217ab1a023419f8f5320da41ac7498073219e40d20f2cfdb2b1a012404681e50842059c0168027042e0cfc838848f000632c42cb8e790992044c6af4217842e475c64f8f90842f387443341e5ab220794024958d011a10b410b82690616061c83f80030456086210bd5910092563401383090d0e32c40148113038d0796a5b8fda82ff023489c41538942054a026c2932a8e013205ec6770c55025e2fb86f70e7900c602c8615012e00c404194a3100a2024955884106be05fc14f40619a2e557c3d18060813f027c37087df017a0acc1a5409f813e1b847e896bd042e408204fc6e103ca027c1994235806a05c20a8c1510ab108962ea85dc841702ac52d405f808a017a01bc389006d005e1d28016840f059c1674205815618220fcc0ab12ad0796055885083c3033c173409d83fa02720e5c7bd0965034e31680d2838b02acb2441c381564ae20e0c0ab0d35046e0ed811a837f02ac71d41b98156608a0d7c1af039506de02e89b0834f182414741a587120eea0b2c5b311f9058613d898082a716a496a81c1285904be154936e821b5eec02e40ef8ef603ba07dccb305620bf2077c6dd050e0432075c06700b9033e9a0805c819b115c91d9846815307e455e40a79ea24174827910520a101d605585b9140901b605384571909017603680ab00ea01744ab85b10199017602e806d015601d405485b92df61f0c39b80cd82724fac07740a9804e033402e873b011a02ac05482db11de4cdc00f839f08ae32ba066c05d0e7601b403a80ab0152608c64e405d80da02ac05480eb00ea608cb9c8101088207740f2805d019e0a2c2a28705019a1f1c57d87f2819b04bc075806d015601d4c1180a92e72040406780cd0b7a16ec2dc828b11de07740f2854504d203eca8a805d004e0e8c99b887304fe093c0228152825f03ac03680ab00ea608c05497390202033c22295650fe606942dc812e81d702a4075828b30f601b403a820b01dd054e536946503325262077c0ab0cc25bec9cb40ed81563692075c06d00ea02ac59e9823019e06e450e8161015604ba067c0ab01524e3419240a9819e01b403a80ab0272009c27482cb04fe19842dc85bd0152107420c949914da4c3c38982d52d7a356c22640a980da01d404680ab02720b2c33085b9025e132c2de801f2a42009c223836501525af40d38001002e1ee2067c06d00ea02ac09c808d019e10740768237084a009cafc88e5049a06dc1498204819f02ac067813900da01d401384e9059619842cd85b90b7a5264a328a6d261e42cc38983d105aa22a4b5e884d088e591420284190ae5033e0368ad700da02ac13f8bd500ea) (q (ReplayFast.packedGroup 6 0x3e1c41390c2816337b402c40a9807e0cca04cc119004d00560818026800f14cc370800709ca0a0c0588447096e13fa003c6e10f061df404c80b108661e1c3b180150842001c05490832156424c57080fc8153001c054802681fb184cb2c857725b502a600f878724b5001e370801508421e0c3be809901621e1c003802700da007a003c76315c23b0c21980fd242a48d449b891f125222ac4268007015208b207ed60d015309a417740998b66163a00ac02701621df43c187870dc214b429c842b02ea16fc94980151e5e026405493e7060d026621585bf25260054a99816108561e9c0ba8f450dc204842df87630dba0a0c15581f103f618341d08aaf258e1bc407e8fb9247a46e479e9025214a439c1df809912d103f613689b72072428c77a8275212102c63be87830f0e1b84299841308361b940b580b101fa101c14182ab039e46842eb84e5157a54cc00f816508be575c7d19213245648b4703883e816303f419386dd0dca14cc3be87830dc2101c14182ab039e175caff84e501620bb20b5c6e50dc2163a0b2d0df21290586a998ad702323eaa00cc0190325055e00c819a82a7006419840fd803203f2012c0190049022600c808882970064ad0401f8032007a027c019009d050600c82de825700640954139803216aa09bc019058904c600c8266825f00645c3412d80320ad2093c01917a9048600c85ce823b00640d3411b8032089208cc01904fd045600c88f4822700646f740c38032030a087c0190ed1042600c95268207006411e40f780320c8a079c0191e9d038e00c950681c3006428140d780325d52060c019081502f600c8604817300643f940b780322ff2055c0191831026e00c8bf681230064573408380322fca03bc0190c1d016602c8071844e0cca036c6870051016600c802700b201b2037d547092101b6adb905c80b301bc038802880a70064304404d801a0b82020c0190271003602580530b8201dc020800d009a3f743f28233064e027c02c82d705ba0af4064806d0842020c013406da24e027c0c294af229226ecb1d404d882e106c7e2400d80a601043f28233064e0b5c036809f030a01dc02c82dd00521b1c02582bd009a009c04880a3082e106ca57800d137600fc04d83f704422d940d1814108ae456c5b090f68137006489b88110231024615e82dd05ae014c02c8077008208cc01386c70b82061404f806d064e1f94026804b2b6e020e00c86dd0fca061401484270efa1e0c0b2808329c20b440a090eb22524f445b040838322052c05e81cf03ae1c1a026cfd71fb23f6c1b18027003206a416882550866256c7f08417080a106c0068fe90996060416981d31729010602c805305ae026c026804101b614ecaf181ef0b82374405b83b08083014c0268421013601dc16e802905ae0af47ee913d1e1612640209147007e02448a5404d8136014c03b805905ba0b5cadb8019064e00a42e082bd001a53147e2811b06ea56fc6e88c430466020c02684330271026e029832700ee0b7401485c105ae0af420b841b001a531401f811b06ea56fc6e88c4304663f14041915b21ee46747f480410c2a02461b9802681071db4041849f21de445cad5912881073f5c7ec95ab1fb501de02c82dd0052014cadb80770106036c20d8019064e32c401397e30d0e101445e915b233a3fa488f85a7007e04b46ca91948107024402982d70fca020a03bc0192b6e32c402c82dd0052014c2e082d700960af401397e30d0e052c06d842701560bdc87c917922ba026c020807707a902ae01f85d902e10246adb801905ba00a416b90ed0c2a3f7402c82bd227a169c02083d501b6227c45188ab124618f43b18091229222f427395cf22821014bf18026812314ec20d84e72b9e4502041cc710106315403683272d7e3f2a041c383070232d40c28b1480db0c9c9ce405380a60166107804b019205e401a816a80a70b7402980590f22024400c841b004e5f8c95880351af5016602980db05ba0b5c15e80af00da030420d805880db00640298cb12a7e036c16b80af166202e467881f708ae01b408a8351251222f444b95e318be36acab28c8a80db02e407280e718064fcc66d4059803232c401480270d12142c29d97e32bc62bec00c97e3086607a4658806d18962dbc8a0895b21d9014eadb96dd266e0cb40f997bf0d86386c29480190476012c1238138809b35cc8bb4039804e089c026868710e100a600c80391e4244e4029802904d209f413891a32ae2431202ac197046e45d2014c05300aa46647f680391e4200ccadb915f005222a440795f7010645bc00580591a7a43148d3803f23464e9447797fb2321014e02a91991fda00e4790913920be09dc055805323460a4c4c78161109245bc43f938d10420cd41ae835b0e120e94009405380723c8413b8fed007e469cab18177091e014c02d91912b2e45ba055d05f1e42431473581df08e24e6a02ac9dd0073051c02a80392331015600c805504d200d482f814722be3fb424c91392a9209ac30490c511f6354415e802080ab00d482f814722be3fb402a8f55233101560a3915f006a417c2d78fed2cda0154425407f866a02ea02ac8a7005100e601488a9109a3fb48af803520be16bc01c803f234e44e4b558d59218a340c4a94039806a417c7f691a3131e44e2014d15f1fda010496791a7007e) (ReplayFast.packedGroup 6 0x1c6c4a388df111e0184042408d821e014c78f40859c9a31d203ec125013a31ec4128c6e80f701ec10797b900f901ee03d84e300fb014c087814722b901ee03d84e3021d01ee09c8f1e80eb2f6cc234063ab6e06da030c6ed099e1b2202fd73f0599013602682e480ab042489b4051af7e3cbc197404b81a647cc7ed808527a500f60038126801737b40284007800e05c4025803d000e254c87d80a1057a18940c6400780aa012c01e90fb12a60af40c2829d05320ccc15e9551009600fc005800700810156031803d857a012c02e805f00ea138c0308481004e000c01e805480c303b41994055809625bc04682bd1f1a33a402a405f80ba019c21298812aa2017c0fc80328097018403d82bd26aa503c0258183014200d4131407b80c20174046803500f6538c2bc407b80ba1204033820f268202340308d7b08b2449c108835680c3018401a807b02e200fc019407b806a0184046805d065a4d040b884df09c62d1c23c815c80ef3b8413e8fea80c300a403b82bd00c21f940074077813e018a03ac075046a254c02e80fb007a0eaa03ac235057a254c4b7805d0b7223840e240638052018600d8635003d0146c22805880630dac182832e8047013c028401b803e048c0188ccd00ce083c590806118fa1f6c03a807700f6018c2719471009e30e4285835314922e2c5ec823301ea006c163807d03de008c607805185d6014203ec29b054d006e0188ccd0b1201ea008c0110036022c0b9407b806233340308c7d00ea01dc00f87db00ce048c66980bb06b22e2c00780130466303c0118fad03dd01debdd801680eb018463e8031199a019c5908123003e263444a88dd00ea01dcbdd8cd3000639346638515090232fc26784630dda12a41ed80d480eb018463e8123003e263444b892f1132223c0188ccd00ce2c8403a960f134e0c346548c0f1c9a112c66383f9196a05f428a84ee80eb00c466680752f76334a03ac5e300c231f4091801f131a226441b889511ba1f6c0188ccd00ce2c840fb85e9171601d403c8cb52e9e4c6c5ec95ef197e02d452486ed099e06bc6db407580c231f4091801f0fb600c466680671642034c7878215079600d4885406180624d04666405ba7e60102018c01f0fb2048c22b854f00622c841ee956518fa292402d403180626154018806109c232fc65a8123003e115c0ff813d18ba155466381890996153c09695f1282e4264062850b015e01e494640618062048c00f845700c201d409e8dd118fa50440f395f080eb048c0b88079003e01849468031164202d46e8805a80c3153c1ee850b086e34c202dcbd9003e1f64091845703fe153c5078a0d18fa50440f7813702a2303a018ccd3006201d402d40318062559405d40319872334c091801f08ae07fc01885e900c201d62698cb48063334c00f812308ae07fc2a78031181e01d463e80410202083403e8e3300f624140e8814f2512045c0fa8079270901f6265984319a901d60188c0f19a61bbc09181ff0a9e03dc44a887900ea07440738343169a32a203ac123003e115c10484cb0fb2031ca5f403199a6007c3ec812308ae07fc2a78a0f141a199c072807518fa03dca5f836913d224d430588910bca179c164931f110a00c4178407599a601d42658cd502b64b7203ac01f0cce1bbc1cc87d90246115c0ff8a0f141a38cc0308d151b36240c47f85e50bce250c487871f0c221a9c973405b8246007c22b8cd31c66242c44d88ff263e07fc03a930b00c231f42f185e91716537c60780e500b60bc203ac123003e115c6698e331216226c03a8d332aca31f203ac123003e115c6698e33120a24bc47f931f171601f407282f100ea098203ecc0f29be03e203dc6ef0246007c22b8e33120621e42a78343048204aa03ac5e300b709041454055a98a6054b6e4039824e04ec22b8ba68017002c01984270072028caa3804b01b9011e01c800b84d2002c1494039806600a4013800b025e1a1c01c905c8067011c02e9341004e023402d938700aa0af416c803328ce01d4092403380ba138c02d8027008e4e1c9a5803300b9016e023802700ba4d04134800b00b64d2c08284e300b9016e134808d00ba4d04092805b00eb138c00b405b9e1e44dc89485a1265501560238055011a01749a0938700f601f402d811b052e0e7c03a94e280fb138c007407b808e4e1c0b04047aa8e011c046805d268204849db40478526551c15e865f00ba4d04316807b16ea04445c5850b0a6a14a40fe9543008d01ee02e8027011a431c0988e4d0ad1016e00f8027226e4d2c08885e900f900ce9a0802700664e1c00b810f0572049202ac095019d00ce9a081048017033c006800b084616f420e8033084a007c02e93410a9e009cb6e820b00aa016c0078f0f226e44a47ed9135102244ecb23876b0a4d016e3f493bf08d6087202ad14b224e44f45878199229d00ce00680ef00e9002e058801f0052003401384eb05ee1a1c019915d2662169c454807b0016016c69e916d234a5fec0028055231d033e0138291025e033c42f80fd270e555c01484eb0d0e4574861844f2ab903f614880cf10be04bc013816500521a1c8ae85a701f9059614880cf0222058602e9341004e4d2c090c10d001d033e148812f004e0034090868700520174067811113522dd49a580170cbe4a9caa141219f0e323408840fd9e3e)))) (q (q (ReplayFast.packedGroup 6 0x1247348169009d000e05880010032000c08685f700e21c9c01f872d0dc206c49f586210042009c2158141086e04cc0d692788043043405884268007089c089802f2aa2000c236802080071204aa880b10006045418e402f800202c4013802f044e55940ab8017074500be01f85b327d6054a010c481044e0cbc0588479020e15e200cc0532f760052000c09100320194113826900e6010458480830396021410181690002014c2ad8d05036d0006042816903b601cc0348269012600bcab28007044e01940008019005208c442588a701224384584808320fe5c540e580790096130c86e958f00a212ec03e852d09e60dbc05c80210b8a3fc2025c22705fe012a042c07300d209a4049802f2aca001c11380650002006401482311096229c048804121c22c2404182f320fe072c03c8097010e059c0ad8ad90097021413c804a812f014c968855a810f05bc0fa8269000e089c76195491e96212c453808709c2025c13c802b010a5ad40ca4097a662034a043c7b1010d0246134907f044e001c0e5813909020bfc043c227010a09e4a244085b01e5f4a041c269000250fc2c28db4800301a402e95510002083c07a844329961d9413281b90542499a032c07300d209a4032805d0002083c0a6406580e601a413480070396006411382e30106019401095892052016c27193ea80cb0194aeb915c810709a417188fb0042014a039c269000e072c00c8227012a51bc03a807305c6014cbdd811880eb043410240739aba51bc218842b015a36d4a7f934f018101961348108803300641348227055232e404a81cb00a601cc013401984d2285c13480b1044e32e461280451abe014c0438ca100ca03cc83f800701625eec0138141003210140f5841b08fa16cc2428d5080e70504219849c80d72e14097811108ae04d201ec185009a0a5401b4039aaa22e2401280a502be02fc6dc84d3200e088419b8144806f554409780250fb601d4305933f16ca4c7c19b889115a260a2018c037268200c201bcc09006e02ac6e8803180622fe201bcc090062559401e8bfe806300dc0188c0d0106302201bc0372aa200c460d806715d20e3c01c4037980601ac03980850d9e0e94068809d00ce36dc01b977080e7021407783a5099e034404e8c0500ce263498d8ae5113201e40628823050202bc603406b80620e9405d8c03010a019c01bc06b028600dca48406b800e03545ac806b0eea52445fa8fad15ad01ae5728037912624e400380d516b200dc5fa8fad174500e6aa8803101de03540358ae9183607f401c8c111c9a026c60b40398fb660a444b892f1132231441181fd08aa25dc6a9843d26a202cc067403180721c2407780d1006202d457240318072001c5d18ba5027a00c201ccc0909c6037406a8b5900721fa404b837106320764bdc403981de00e400d9551181100f6aa8805d01aa2d646cf8083012100e65fa838301ba001c06a8b59004e03443ba8455112230044428e4d180e00e4a218ae5052a0c6a01cc74506da086c2434031803600e406a8b59007a01ccab28bf50e8a03545ac80d108ae02dc57183890a3a51cc47f89010466221449c80310d8e4d1a05bd88715c900f606680398a9e559406a8b59007a063c5d5813b007203ec1a3941101ce132c2858ad7086e05b2057ce4d1801026e0628c028123027c6064083aaca024404180fb015e00f2048d565013602bc04880fa815f02bc06880ed0f4902be068845701aa2d6407581852aca132c0b880f915ca2fe47ed80791bba06845f1409b807a024606a977b16b1020e07580d516b208cc0c295650faa153c02e86c71806134c07b8091016e396c481894307be020c19b809b01be02bc17340f79806134c068956501aa2d6407c98471216226c4c68bf881db03545ac956501f103ae055801a81bf0e040bd9227180502ae05580d0819b03545ac854f00ba363a055c0df015603ac06a8b5901da14c4066821302ce2ac2076c0071751037e07680eb03fe03545ac801f01be0334c23890b113603dc5fc8daf0eea0eb41aa8b9d17de170c55840fb800e2e8207bc20302b214f495940ef81aa01cc5ac40df8996276cba440cd81be4fac6bd84cb00f20332076d35701d72b9406a8b5900e65594c438bf881cf001c0939887174103961e2805d04660ecc4fc81e10f561ebc1d881d903ba0de418b8041089a5774760956881ab09a4ab280d481bb001c5d140d581aa3024bdd802516b2007c0298c0d0bd20d6489b40d581aa007a05ad887016a303206ac0d108ae009a067c665252d031e17495e8818b524444c888f106e0e3c28f8743033a06ac247879a816b027c00d40b1858256dc05440a3800e0262050c333006a084a046c5e3006601b2042d55100350186003802b00a60152015c0070056019c08e402b83ce019c075806100560c3c5dc407d80ba10c2012c02502ae009a03dc1dd01ea0912030c0071da2084c591402b8406084c01a907f03662d8c0da4025af76009c092809d18e2554400d801f0f9a019c582851f00a6043c03d8c7518f61b3c0038bc100c22dd40858025039206940f7802b012a4e342c6821e80f714a4726802524890186bdd8c7b021e014c00f8b75000e023401a907f00f60f2c03e80611c9a31c42be8f2f2bae11fa030c067160a554400d801f0fa6043c26584df18e231cc367851f0dda) (q (ReplayFast.packedGroup 5 0xc370801b02e2006402d883b093233b41c7804a800b000400184e300821384370801b003e1b8c36d8037005218c40c88737000a0064005802d2a8e084c0388acc800b014402d88732ff63aa401088a92c3e265441880050252013c28f81488007027c0508333006a00340b884e300c60102000c09f00360004058823300b6374400f870900a221cc0018055093231c41cf8531162a621c4714003846602a4000c2330002015c1b883d90525000602d805704d21c241458ec7052601f400080450006010403d844c80fb015c149809f1ba2015403e805d00a2363c02584991f95015e119807f00ae016203fc06100a209a4384805b107621ccb388ea92d2215d42e4889f007200cc46894db11de12941e0802080d3138c034407d8fd2245a001c20f09c6004400140318ac600c203ac2e901c9000600080a680e704ac0184013802600c2038c00117c101a61748c6c80cb0abc01840618002417202fc2530061016e000904e80ab000482c405180023efa027c00120b5012e000904c808f000482540438002418201cc001206100ce0009050805f00048294023a54200c2010c00120ad005e012801724420fdc1c78c4716d1005e0128e4715950026003802e8003008c0048075001200040198016802b17540104009844e000400a832f002e00fcaa38039008e00040118227002a0cbc00b803f2a8e04bc01480071676212c40688170086002201cc023002a089c0148001065e005c01f9547000e2cec4258817101a04bc0058f450013001c013808d09d63e1c08580092c31005600a800b0072001c00a80b10002089c02586b92a8e005c01b80ca809718ec00a4039844e00540588001052500de02e84e30091005600a8001044e008c9ab803700c20ccc09e82031da235ec1de40378002084a00ad5650046001c000822706661ae40b8803f2a8e00dc01c8049002a2c8c02a404980ba5544a604015844e00041998171007e551c173804d002a5544074403989c6005201bc023044e00041998171007e551c188805e80470004038822708e20a4a010c5b30179005e0b880018002089c5624003841e138c07a802318d900060109341006e000c0038001044e12fc424887f002e08a201bd7bb0041005e00082272892005c03f835a805f04644644021800e0264001802100e200bc01c828b0b8e00da01cccb9025500de0178071004203a402d402f80060084ab280c901b601740008227006201240178329009a0a5402581032f9200dc01c404b8516022c1638163096900be010807100ba00ba024c07100ba008404f802f81d20132010c22700ba0b9a00bc00100f2495400b80d28033) (ReplayFast.packedGroup 4 0xc0298013006a003400b8005005a00547ba819f0426030a00ac003000209f400580151da5001600b8013000a000c01a9565270a084cb9f92110eaa10fa00bc0130006003401a800100a614dc4d481108027004c02580050002000c02980472a8e01bc10983292aca4e1408880310e32005c35c80490079004e02880032aca009403c804b003e0004023800b002602ec061801724420e040d1955102aa290c62b4015833e030a005c00300024d5c01540058002000c0298333001a0164002915d1fd6452c8d281bb1f0d0016199803502e20ccc01a801f011a009a001c23304d2000415e800301621bfc199808901ae02042d980e1004e007488582fb00a2016c01c80330b4e3aa40268e8903c6227c0ea87f7252a02ecb2e824b268201d4063802e800709a400180470002559405d9687003e0184024806d004d000e023806100a2010c02c871300b621cc28b40018006001401f8235000a000407980030b66038c9e585d3007e0054058870900a2016c023803900aa00cc24c84d90042000400180151ba22dfc2b6811e800b001401a817109c601740008dd1004a000c00295b7006a1b8400d821300d60064016800b071e14da016c0771fb500668ae85111e25002e00186e10036007c0148631027e3aa2002c0011ba20094002805500a2))) (q (ReplayFast.packedGroup 3 0x8c03281b0801700140b88035008e000c002803500aa001c694800d001e0054266801f13b6002a007c0070042003c009800d310e006a000c001029500860008126803f000456b401d8002042200cc00117d5005e0008bd6802b00045e64013800203fa007c001178100360008bd2801700045e740098002028a002c007000a554427184df00ce002a002c009013e0012005c0010512003c5e08bd700362f345e795ef01e1002600080070232132c0078912800b000400384e3023213842658009116204f4af84003801e0006000800300a60014030914b001a3e1c7f59137033e002c58f8acd2aca0d6401240058002) (q (ReplayFast.packedGroup 2 0x11a404a8000800700140b8800d006a011cbdd8002801b001411a800502e2011c00180070042003c14280730cce0014047804100f601542f18371035a0364466803b001a005400987c50032581a007c00502e2001c0058005041e03d401a82c7008e018402a8719002e083c008828b0e7601a476393eb00be) (ReplayFast.packedGroup 1 0x249a080010006014cbdd80088003002c0028003000e05c401a8061003a000c0b89551021a347c3f493490052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37658 : (runProg 6 (evenMask 217) (s37658,get4 s37658 0) p37658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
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
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R (R Z7127 u74 74) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R Z4572 u36 36) u100 100),(R (R Z7713 u94 94) u104 104),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R (R Z5465 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2694 u100 100),(R (R Z6362 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3586,Z7252,(R Z164 u36 36)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z2139,Z5729,Z2139,Z2139⟩,⟨Z2855,Z6568,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R Z7432 u92 92),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5136,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨(R u127 Z3061 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4034,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5271 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6132 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R (R Z6953 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,(R Z7162 u74 74),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4636,Z7754,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1968 102),Z5597,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7283,(R u65 Z226 65)⟩,⟨Z1051,(R (R Z4866 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2155,(R (R Z5763 u36 36) u100 100),Z2155,Z2155⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6636 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3811,(R (R Z7498 u24 24) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1277,(R (R Z5156 u36 36) u100 100),Z1277,Z1277⟩,⟨(R Z2369 u38 38),Z5990,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3095,(R (R Z6804 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z689,(R (R Z4215 u36 36) u100 100),(R (R Z7563 u24 24) u88 88),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5316,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3239 63),(R Z6994 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7192,(R u1 Z44 1)⟩,⟨Z917,Z4696,(R Z7822 u104 104),Z917⟩,⟨Z2016,(R Z5637 u106 106),Z2016,Z2016⟩,⟨Z2781,Z6416,Z2781,Z2781⟩⟩,⟨⟨Z276,Z3670,(R (R Z7316 u24 24) u88 88),Z276⟩,⟨Z1082,Z4901,Z1082,Z1082⟩,⟨Z2236,(R (R Z5779 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u113 Z2956 113),Z6691,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z477,Z3858,(R (R (R Z7514 u24 24) u88 88) u94 94),Z477⟩,⟨Z1356,Z5191,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6040,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,Z6879,Z3124,Z3124⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4332 u36 36) u100 100),(R (R Z7635 u92 92) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5363 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6222,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3259 127),(R Z7043 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R (R Z7214 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z965,Z4772,Z965,Z965⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2801,Z6539,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z302 15),Z3725,(R Z7380 u104 104),(R u15 Z302 15)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5087,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u76 Z2278 76),Z5834,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u90 Z3004 90),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R (R Z7530 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1447,(R Z5240 u106 106),Z1447,Z1447⟩,⟨(R Z2501 u104 104),Z6083,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3175,(R Z6920 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4490,(R (R Z7672 u92 92) u104 104),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R Z5400 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,(R (R Z6295 u24 24) u88 88),Z2645,Z2645⟩,⟨(R u127 Z3292 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7133 u74 74),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R Z4580 u36 36) u100 100),(R Z7722 u94 94),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2698 u100 100),(R (R Z6367 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u76 Z172 76),Z3595,Z7260,(R u76 Z172 76)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4839 u36 36) u100 100),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2143,(R Z5736 u106 106),Z2143,Z2143⟩,⟨Z2873,Z6591,Z2873,Z2873⟩⟩,⟨⟨Z360,Z3763,Z7451,Z360⟩,⟨Z1254,Z5143,Z1254,Z1254⟩,⟨Z2347,Z5870,Z2347,Z2347⟩,⟨Z3071,(R (R Z6779 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5275 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6144 u74 74) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3224,(R (R Z6957 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R Z7167 u74 74),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R Z4649 u106 106),Z7758,(R Z885 u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5607,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2745 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,Z7289,(R u65 Z237 65)⟩,⟨Z1058,Z4882,Z1058,Z1058⟩,⟨Z2210,(R (R Z5767 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u49 Z2920 49),Z6655,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3817,(R (R (R Z7502 u24 24) u88 88) u92 92),Z406⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R Z5173 u106 106),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u102 Z2376 102),Z5999,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3100,Z6813,Z3100,Z3100⟩⟩,⟨⟨Z693,Z4266,(R Z7572 u92 92),Z693⟩,⟨(R Z1628 u24 24),Z5325,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6198,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),(R Z7016 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z7201,(R u65 Z65 65)⟩,⟨Z939,Z4718,Z7833,Z939⟩,⟨(R Z2025 u104 104),(R (R Z5653 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2788,Z6448,Z2788,Z2788⟩⟩,⟨⟨(R u102 Z283 102),Z3690,(R Z7320 u92 92),(R u102 Z283 102)⟩,⟨Z1086,Z5061,Z1086,Z1086⟩,⟨Z2241,(R (R Z5783 u36 36) u100 100),Z2241,Z2241⟩,⟨Z2966,Z6712,Z2966,Z2966⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3864,(R (R (R Z7518 u24 24) u88 88) u94 94),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1388 u92 92),(R (R Z5198 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),(R (R Z6889 u74 74) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4422,(R (R Z7640 u92 92) u94 94),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5372,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6228,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,(R Z7049 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7224,(R u65 Z117 65)⟩,⟨Z970,(R Z4777 u106 106),Z970,Z970⟩,⟨Z2107,Z5704,Z2107,Z2107⟩,⟨(R u63 Z2820 63),Z6547,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3733,(R (R Z7398 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨Z2300,(R Z5839 u106 106),Z2300,Z2300⟩,⟨Z3018,Z6749,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z609 76),Z3978,(R (R Z7534 u24 24) u88 88),(R u76 Z609 76)⟩,⟨Z1469,Z5246,Z1469,Z1469⟩,⟨(R Z2505 u104 104),Z6095,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3195,(R Z6934 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z750 79),Z4510,(R Z7676 u92 92),(R u79 Z750 79)⟩,⟨Z1808,Z5408,Z1808,Z1808⟩,⟨Z2665,Z6314,Z2665,Z2665⟩,⟨(R u127 Z3296 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R (R Z7152 u74 74) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R (R Z4588 u36 36) u100 100),(R Z7731 u94 94),(R u79 Z792 79)⟩,⟨Z1923,Z5486,Z1923,Z1923⟩,⟨(R u49 Z2705 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3614,Z7267,(R u76 Z184 76)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4855,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2147,Z5743,Z2147,Z2147⟩,⟨(R Z2884 u24 24),Z6607,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z375,Z3771,Z7485,Z375⟩,⟨(R u90 Z1262 90),Z5147,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,Z5939,Z2352,Z2352⟩,⟨Z3085,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z659 79),(R Z4162 u106 106),(R (R Z7555 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1520,(R Z5294 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R Z6159 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3228 u94 94),(R Z6976 u92 92),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R (R Z7174 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z889 u26 26),(R Z4661 u106 106),Z7763,(R Z889 u26 26)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5612 u36 36) u100 100),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2764,(R (R Z6394 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z249,Z3647,Z7304,Z249⟩,⟨Z1069,(R Z4886 u106 106),Z1069,Z1069⟩,⟨Z2217,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2217,Z2217⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),(R Z5177 u106 106),(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨Z2384,Z6015,Z2384,Z2384⟩,⟨Z3111,(R Z6836 u94 94),Z3111,Z3111⟩⟩,⟨⟨Z697,(R Z4286 u106 106),(R Z7583 u94 94),Z697⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5342 u36 36) u100 100),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2568 113),Z6203,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3251 127),Z7022,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3500,(R (R Z7206 u24 24) u88 88),(R Z87 u74 74)⟩,⟨Z949,Z4756,Z7839,Z949⟩,⟨Z2038,Z5661,Z2038,Z2038⟩,⟨Z2792,(R Z6488 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u102 Z288 102),Z3697,(R Z7341 u92 92),(R u102 Z288 102)⟩,⟨Z1096,Z5069,Z1096,Z1096⟩,⟨Z2248,(R (R Z5787 u36 36) u100 100),Z2248,Z2248⟩,⟨(R Z2988 u26 26),Z6716,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R (R Z7522 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1393,Z5205,Z1393,Z1393⟩,⟨Z2465,Z6062,Z2465,Z2465⟩,⟨(R u127 Z3152 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4438,(R Z7647 u92 92),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5377 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6244,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),(R Z7062 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3555,(R Z7232 u92 92),(R u65 Z128 65)⟩,⟨Z978,Z4784,Z978,Z978⟩,⟨Z2122,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2122,Z2122⟩,⟨(R u127 Z2837 127),Z6552,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R (R Z7402 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),(R Z5120 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,(R Z5849 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3031 63),(R Z6757 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4006,(R (R Z7538 u24 24) u88 88),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1491,Z5256,Z1491,Z1491⟩,⟨(R u49 Z2512 49),(R Z6104 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3199,Z6941,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4516 u36 36) u100 100),(R Z7684 u92 92),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R (R Z5433 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2671 u36 36),Z6339,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3300 127),(R (R (R Z7107 u74 74) u92 92) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7158 u74 74),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4628,(R Z7749 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),Z5506,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2727 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3618,(R Z7275 u104 104),(R u1 Z201 1)⟩,⟨Z1027,(R (R Z4862 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2151,Z5751,Z2151,Z2151⟩,⟨(R Z2906 u104 104),Z6619,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z379 u24 24),Z3797,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z379 u24 24)⟩,⟨(R u90 Z1268 90),(R (R Z5152 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,Z5963,Z2360,Z2360⟩,⟨Z3091,(R (R Z6800 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z677,Z4186,(R (R Z7559 u24 24) u88 88),Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6174,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7183,(R u1 Z40 1)⟩,⟨(R u90 Z907 90),Z4678,Z7768,(R u90 Z907 90)⟩,⟨Z1983,(R (R Z5616 u36 36) u100 100),Z1983,Z1983⟩,⟨(R Z2776 u38 38),(R (R Z6399 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3663,(R (R Z7310 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1074,Z4894,Z1074,Z1074⟩,⟨Z2224,(R (R Z5775 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u113 Z2947 113),Z6675,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u65 Z450 65)⟩,⟨Z1344,Z5184,Z1344,Z1344⟩,⟨(R u102 Z2394 102),Z6028,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3120 u92 92),Z6873,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z719 u74 74),Z4296,Z7625,(R Z719 u74 74)⟩,⟨Z1659,(R (R Z5353 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6211,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3255 127),Z7029,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R (R Z7210 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z960,Z4763,Z7847,Z960⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5669 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R Z6527 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3716,Z7356,(R u102 Z292 102)⟩,⟨Z1109,(R Z5081 u106 106),Z1109,Z1109⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5821 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2992,Z6725,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3880,(R (R Z7526 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,(R (R Z5212 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2478,Z6068,Z2478,Z2478⟩,⟨(R u127 Z3163 127),(R Z6910 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4454,(R Z7662 u92 92),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5381 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),Z6276,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R (R Z7241 u94 94) u104 104),Z141⟩,⟨Z985,(R Z4792 u106 106),Z985,Z985⟩,⟨(R Z2133 u106 106),(R (R Z5714 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2847 127),Z6559,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,(R (R Z7408 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1174,(R (R Z5128 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨(R u127 Z3050 127),Z6761,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4024 u106 106),(R (R Z7543 u24 24) u88 88),(R u15 Z620 15)⟩,⟨(R Z1496 u94 94),Z5264,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3203,(R (R Z6949 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4561 u36 36) u100 100) u106 106),(R (R Z7690 u94 94) u104 104),(R u15 Z761 15)⟩,⟨Z1871,(R (R Z5454 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2684,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2684,Z2684⟩,⟨Z3320,(R (R Z7114 u74 74) u92 92),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R (R Z7130 u74 74) u104 104),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4574 u36 36) u100 100),(R (R Z7714 u94 94) u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1897,Z1897⟩,⟨Z2695,(R (R Z6363 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3587,Z7254,(R (R Z165 u12 12) u36 36)⟩,⟨Z1000,(R (R Z4828 u36 36) u100 100),Z1000,Z1000⟩,⟨Z2140,(R Z5733 u106 106),Z2140,Z2140⟩,⟨Z2859,Z6571,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3760,(R Z7436 u94 94),Z349⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2343,Z5865,Z2343,Z2343⟩,⟨(R u127 Z3062 127),(R Z6768 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4038,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5272 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R Z6136 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,(R (R Z6954 u24 24) u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R Z7164 u74 74),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4637,Z7755,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1969 102),(R (R Z5598 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2739 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7284,(R u65 Z227 65)⟩,⟨Z1052,(R (R Z4867 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2156,(R (R Z5764 u36 36) u100 100),Z2156,Z2156⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6638 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3813,(R (R Z7499 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨(R Z2370 u38 38),Z5994,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3096,(R (R Z6805 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z690,(R (R Z4216 u36 36) u100 100),(R (R Z7564 u24 24) u88 88),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5317 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6184,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3241 63),Z6996,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z7193,(R u1 Z45 1)⟩,⟨Z922,Z4710,(R Z7824 u104 104),Z922⟩,⟨Z2019,Z5638,Z2019,Z2019⟩,⟨(R u102 Z2782 102),Z6420,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3680,(R (R Z7317 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1083,Z4902,Z1083,Z1083⟩,⟨Z2237,(R (R Z5780 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u113 Z2958 113),Z6695,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3860,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨Z1366,Z5192,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6042,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),Z6882,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4344 u106 106),(R (R Z7637 u92 92) u94 94),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5366 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6223,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3260 127),(R (R Z7046 u74 74) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7218,(R u1 Z104 1)⟩,⟨Z966,Z4773,Z966,Z966⟩,⟨Z2084,Z5694,Z2084,Z2084⟩,⟨Z2806,(R Z6542 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3726,Z7387,(R u15 Z305 15)⟩,⟨(R Z1125 u88 88),Z5091,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u76 Z2287 76),Z5835,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u90 Z3006 90),(R (R Z6737 u74 74) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R (R Z7531 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1452,Z5241,Z1452,Z1452⟩,⟨(R Z2502 u104 104),Z6087,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3177,Z6927,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4494,(R Z7673 u92 92),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5401 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6300,Z2647,Z2647⟩,⟨(R u127 Z3293 127),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R Z7134 u74 74),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4584 u36 36) u100 100),(R Z7723 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1905 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2699 u100 100),(R (R Z6368 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u76 Z175 76),Z3596,Z7261,(R u76 Z175 76)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4849 u36 36) u100 100),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2144,(R Z5737 u106 106),Z2144,Z2144⟩,⟨(R Z2881 u24 24),Z6595,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z366,Z3764,Z7456,Z366⟩,⟨(R Z1256 u26 26),Z5144,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨Z3073,Z6790,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4152 u36 36) u100 100),(R (R Z7552 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5276 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2533 113),(R Z6147 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3225 u94 94),(R (R Z6958 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R Z7169 u74 74),(R u65 Z32 65)⟩,⟨(R Z886 u26 26),(R Z4652 u106 106),Z7760,(R Z886 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5609 u36 36) u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2750,(R (R Z6390 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3642,Z7290,(R u65 Z238 65)⟩,⟨Z1063,(R Z4883 u106 106),Z1063,Z1063⟩,⟨Z2211,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2211,Z2211⟩,⟨(R u49 Z2921 49),Z6656,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u1 Z408 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R Z5174 u106 106),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2377,(R Z6002 u104 104),Z2377,Z2377⟩,⟨Z3105,Z6814,Z3105,Z3105⟩⟩,⟨⟨Z694,Z4268,(R Z7574 u92 92),Z694⟩,⟨Z1629,Z5326,Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6199,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3248 127),(R Z7017 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u65 Z67 65)⟩,⟨Z940,Z4724,Z7834,Z940⟩,⟨(R Z2027 u104 104),(R Z5656 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2789 102),(R Z6454 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z284,Z3691,Z7329,Z284⟩,⟨Z1093,Z5062,Z1093,Z1093⟩,⟨Z2242,(R (R Z5784 u36 36) u100 100),Z2242,Z2242⟩,⟨Z2971,(R Z6713 u74 74),Z2971,Z2971⟩⟩,⟨⟨(R Z484 u26 26),Z3866,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),Z5200,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6052,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3139 63),(R Z6891 u74 74),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4429 u36 36) u100 100),(R (R Z7641 u92 92) u94 94),(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5374 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6232,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),(R Z7052 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7229 u92 92),(R u65 Z118 65)⟩,⟨Z972,Z4780,Z972,Z972⟩,⟨Z2108,Z5706,Z2108,Z2108⟩,⟨(R u63 Z2823 63),Z6548,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3735,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u15 Z317 15)⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨Z2312,(R Z5843 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3023 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z3986,(R (R Z7535 u24 24) u88 88),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1470,Z5247,Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6100,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3196,Z6936,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4513 u36 36) u100 100),(R Z7677 u92 92),(R u79 Z751 79)⟩,⟨Z1809,Z5411,Z1809,Z1809⟩,⟨(R Z2668 u36 36),(R Z6322 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3297 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z7153 u74 74) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4622 u106 106),Z7736,(R u79 Z793 79)⟩,⟨(R u102 Z1955 102),(R Z5492 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3615,Z7269,(R Z190 u100 100)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4856,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2148,Z5747,Z2148,Z2148⟩,⟨(R Z2885 u24 24),Z6608,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3773,(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z376 u24 24)⟩,⟨(R u90 Z1264 90),(R (R Z5149 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,Z5954,Z2354,Z2354⟩,⟨Z3086,(R (R Z6796 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),Z4166,(R (R Z7556 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),(R Z5296 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2537 113),(R Z6163 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3229 u94 94),(R Z6978 u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z7175,(R u1 Z37 1)⟩,⟨(R u90 Z901 90),(R Z4664 u106 106),Z7765,(R u90 Z901 90)⟩,⟨Z1977,(R (R Z5613 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2766,(R (R Z6395 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z258,Z3649,(R (R Z7307 u24 24) u88 88),Z258⟩,⟨Z1070,(R Z4887 u106 106),Z1070,Z1070⟩,⟨Z2218,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2218,Z2218⟩,⟨(R u113 Z2940 113),Z6668,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u65 Z446 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),Z5178,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨(R u102 Z2388 102),Z6019,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3114,Z6855,Z3114,Z3114⟩⟩,⟨⟨Z706,(R Z4288 u106 106),Z7592,Z706⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5345 u106 106),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2569 113),Z6204,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),Z7023,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z7207 u24 24) u88 88),Z88⟩,⟨Z950,(R (R Z4758 u36 36) u100 100),Z7840,Z950⟩,⟨Z2039,Z5662,Z2039,Z2039⟩,⟨(R u102 Z2793 102),(R Z6494 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3699,(R (R Z7346 u94 94) u104 104),(R u102 Z289 102)⟩,⟨(R Z1100 u24 24),Z5071,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2254,(R (R Z5788 u36 36) u100 100),Z2254,Z2254⟩,⟨(R Z2989 u26 26),(R (R Z6717 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z3875,(R (R Z7523 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1399,Z5206,Z1399,Z1399⟩,⟨Z2475,Z6063,Z2475,Z2475⟩,⟨(R u127 Z3153 127),(R Z6905 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4440,(R Z7648 u92 92),(R u15 Z737 15)⟩,⟨(R Z1736 u36 36),(R (R Z5378 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),(R Z7063 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R Z7235 u92 92),(R u65 Z129 65)⟩,⟨Z979,Z4786,Z979,Z979⟩,⟨Z2125,(R (R Z5711 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u127 Z2840 127),Z6554,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u79 Z331 79)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨Z2327,(R Z5850 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3037 63),Z6758,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4012 u36 36) u100 100),(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R u76 Z616 76) u92 92)⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨(R u49 Z2513 49),(R Z6108 u74 74),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3200,(R (R Z6946 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),Z4530,(R Z7685 u92 92),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z5440,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6348,Z2678,Z2678⟩,⟨Z3316,(R (R Z7108 u74 74) u92 92),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R Z7159 u74 74),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4630,(R Z7750 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),Z5508,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2731 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,Z7278,(R u1 Z213 1)⟩,⟨Z1038,(R (R Z4863 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2152,Z5752,Z2152,Z2152⟩,⟨(R Z2907 u88 88),Z6623,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z380,Z3799,(R (R Z7495 u24 24) u88 88),Z380⟩,⟨(R u90 Z1271 90),(R (R Z5153 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2361,Z5970,Z2361,Z2361⟩,⟨Z3092,(R (R Z6801 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z682,Z4190,(R (R Z7560 u24 24) u88 88),Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5312,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6176,Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R Z6987 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7186,(R u1 Z41 1)⟩,⟨(R u90 Z908 90),Z4680,Z7788,(R u90 Z908 90)⟩,⟨Z2001,(R Z5625 u106 106),Z2001,Z2001⟩,⟨(R Z2777 u38 38),(R (R Z6400 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3665,(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z271 u38 38)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨Z2229,(R (R Z5776 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u113 Z2952 113),Z6679,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u65 Z452 65)⟩,⟨Z1345,Z5186,Z1345,Z1345⟩,⟨(R Z2397 u106 106),(R Z6031 u74 74),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3121 u92 92),Z6875,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4310,Z7627,(R (R Z720 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6212,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3256 127),Z7030,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3510,(R (R Z7211 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z961,Z4764,Z7850,Z961⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5670 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2797,Z6534,Z2797,Z2797⟩⟩,⟨⟨(R u102 Z293 102),Z3718,Z7357,(R u102 Z293 102)⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5822 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u90 Z2995 90),Z6728,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3881,(R (R Z7527 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5235,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2479,Z6070,Z2479,Z2479⟩,⟨(R u127 Z3164 127),Z6912,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4476 u36 36) u100 100),(R Z7664 u92 92),(R u79 Z743 79)⟩,⟨Z1765,(R Z5390 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6284,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z147,Z3581,(R Z7243 u94 94),Z147⟩,⟨Z986,Z4797,Z986,Z986⟩,⟨(R Z2134 u106 106),(R (R Z5715 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z2849 127),Z6562,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3749,(R (R Z7409 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5131 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2338,Z5857,Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z6762,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4026,(R (R Z7544 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z5267,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z6123 u74 74) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,(R (R Z6950 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z7693 u94 94),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R Z5457 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2686,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2686,Z2686⟩,⟨Z3321,(R (R Z7117 u74 74) u92 92),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7131 u74 74),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z4576 u36 36) u100 100),(R Z7718 u94 94),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),(R (R Z6364 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3589,Z7255,(R (R Z166 u12 12) u36 36)⟩,⟨Z1006,(R Z4831 u106 106),Z1006,Z1006⟩,⟨Z2141,(R Z5734 u106 106),Z2141,Z2141⟩,⟨Z2860,(R Z6576 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z353,Z3761,(R (R Z7437 u94 94) u104 104),Z353⟩,⟨Z1235,(R (R Z5138 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2344,Z5867,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6774,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4046,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u79 Z646 79)⟩,⟨Z1508,(R (R Z5273 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R Z6139 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,(R (R Z6955 u24 24) u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,(R Z7165 u74 74),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4638,Z7756,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1970 102),(R Z5601 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2743 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z7285,(R u65 Z232 65)⟩,⟨Z1053,(R Z4876 u106 106),Z1053,Z1053⟩,⟨Z2189,(R (R Z5765 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2912,(R Z6650 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3814,(R (R Z7500 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨(R Z2372 u38 38),Z5996,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3097,Z6809,Z3097,Z3097⟩⟩,⟨⟨Z691,(R Z4228 u106 106),(R (R Z7565 u24 24) u88 88),Z691⟩,⟨Z1606,(R Z5320 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6194,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3242 63),Z6999,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z7195 u104 104),(R u65 Z62 65)⟩,⟨Z935,Z4712,(R Z7827 u104 104),Z935⟩,⟨Z2022,Z5648,Z2022,Z2022⟩,⟨Z2783,(R Z6424 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z281,Z3686,(R (R Z7318 u24 24) u88 88),Z281⟩,⟨Z1084,Z5057,Z1084,Z1084⟩,⟨Z2238,(R (R Z5781 u36 36) u100 100),Z2238,Z2238⟩,⟨Z2961,Z6700,Z2961,Z2961⟩⟩,⟨⟨(R Z481 u12 12),Z3861,(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z481 u12 12)⟩,⟨Z1367,Z5195,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),(R Z6884 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4348,(R (R Z7638 u92 92) u94 94),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5370,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2593,Z6226,Z2593,Z2593⟩,⟨(R u127 Z3261 127),(R Z7047 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7221,(R u65 Z115 65)⟩,⟨Z967,(R (R Z4774 u36 36) u100 100),Z967,Z967⟩,⟨Z2104,Z5702,Z2104,Z2104⟩,⟨(R u63 Z2814 63),(R Z6544 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3727,Z7389,(R u15 Z308 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5092 u36 36) u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5836,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u90 Z3009 90),(R Z6738 u74 74),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3946 u106 106),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z557 79)⟩,⟨Z1464,Z5243,Z1464,Z1464⟩,⟨Z2503,Z6091,Z2503,Z2503⟩,⟨Z3182,Z6929,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),Z4498,(R Z7674 u92 92),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5402 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z6304 u92 92),Z2652,Z2652⟩,⟨(R u127 Z3294 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7135 u74 74),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4585 u36 36) u100 100),(R Z7724 u94 94),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1906 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,(R (R Z6370 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u76 Z178 76),Z3603,Z7263,(R u76 Z178 76)⟩,⟨(R Z1019 u88 88),Z4851,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2145,Z5738,Z2145,Z2145⟩,⟨(R Z2882 u24 24),Z6600,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z368,Z3765,Z7459,Z368⟩,⟨(R Z1259 u26 26),Z5145,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z5886,Z2349,Z2349⟩,⟨Z3080,Z6791,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z657 79),Z4158,(R (R Z7553 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1515,Z5288,Z1515,Z1515⟩,⟨(R u113 Z2534 113),(R Z6148 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3226 u94 94),(R (R Z6971 u92 92) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7171 u74 74),(R u65 Z34 65)⟩,⟨Z887,(R Z4656 u106 106),Z7761,Z887⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2753,(R (R Z6391 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z7291,(R u65 Z239 65)⟩,⟨Z1064,(R Z4884 u106 106),Z1064,Z1064⟩,⟨Z2212,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2212,Z2212⟩,⟨(R u49 Z2926 49),Z6660,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u1 Z414 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R Z5175 u106 106),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u102 Z2382 102),Z6008,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3108,Z6815,Z3108,Z3108⟩⟩,⟨⟨Z695,(R (R Z4274 u36 36) u100 100),(R Z7575 u92 92),Z695⟩,⟨(R Z1630 u24 24),Z5340,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z6200,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),(R Z7018 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u65 Z68 65)⟩,⟨Z941,Z4751,Z7835,Z941⟩,⟨(R Z2028 u104 104),Z5659,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2790,(R Z6456 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z285,Z3692,(R (R Z7336 u92 92) u104 104),Z285⟩,⟨Z1094,(R (R Z5063 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2243,(R (R Z5785 u36 36) u100 100),Z2243,Z2243⟩,⟨Z2976,Z6714,Z2976,Z2976⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3868,(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1390 u92 92),(R Z5201 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4431 u36 36) u100 100),(R (R Z7642 u92 92) u94 94),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5375 u36 36) u100 100) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R Z7230 u92 92),(R u65 Z126 65)⟩,⟨Z973,Z4781,Z973,Z973⟩,⟨Z2109,Z5707,Z2109,Z2109⟩,⟨(R u63 Z2826 63),Z6550,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3737,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u15 Z318 15)⟩,⟨(R Z1151 u24 24),Z5116,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2318,(R Z5846 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3024 63),Z6754,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z3998,(R (R Z7536 u24 24) u88 88),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1471,(R (R Z5248 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R Z6102 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3197,Z6937,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4514 u36 36) u100 100),(R Z7682 u92 92),(R u79 Z752 79)⟩,⟨Z1810,Z5414,Z1810,Z1810⟩,⟨Z2669,Z6328,Z2669,Z2669⟩,⟨(R u127 Z3298 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R (R Z7154 u74 74) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z4624 u106 106),Z7745,(R u79 Z794 79)⟩,⟨(R u102 Z1956 102),(R Z5493 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2707 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3616,(R Z7273 u104 104),Z194⟩,⟨Z1023,(R (R Z4860 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2149,Z5748,Z2149,Z2149⟩,⟨Z2886,Z6611,Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),Z3793,(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z377 u24 24)⟩,⟨(R u90 Z1265 90),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,Z5955,Z2355,Z2355⟩,⟨Z3087,(R (R Z6798 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z669,Z4170,(R (R Z7557 u24 24) u88 88),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5303,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6168 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),(R Z6979 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7176 u92 92),(R u1 Z38 1)⟩,⟨(R u90 Z904 90),(R Z4668 u106 106),Z7766,(R u90 Z904 90)⟩,⟨Z1978,(R (R Z5614 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2768,(R (R Z6396 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z261,Z3651,(R (R (R Z7308 u24 24) u88 88) u92 92),Z261⟩,⟨Z1071,(R Z4888 u106 106),Z1071,Z1071⟩,⟨Z2219,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2219,Z2219⟩,⟨(R u113 Z2943 113),Z6670,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u65 Z447 65)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨(R u102 Z2389 102),Z6022,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3118,Z6870,Z3118,Z3118⟩⟩,⟨⟨Z712,Z4290,Z7620,Z712⟩,⟨(R (R Z1656 u88 88) u94 94),Z5350,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2570 113),(R Z6206 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3253 127),Z7026,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z89 1)⟩,⟨Z951,Z4760,Z7841,Z951⟩,⟨Z2040,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2040,Z2040⟩,⟨Z2794,(R Z6512 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z290,Z3701,(R Z7348 u94 94),Z290⟩,⟨(R Z1102 u24 24),Z5072,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2263 u36 36),(R Z5819 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z2990 u26 26),(R Z6719 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3876,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨Z2476,Z6066,Z2476,Z2476⟩,⟨(R u127 Z3154 127),Z6907,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4444 u106 106),(R Z7651 u92 92),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),(R (R Z5379 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),Z6260,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3270 63),(R Z7067 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7236 u92 92),(R u65 Z130 65)⟩,⟨Z980,Z4788,Z980,Z980⟩,⟨(R Z2130 u106 106),(R (R Z5712 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2841 127),Z6555,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,(R (R Z7406 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1168,Z5126,Z1168,Z1168⟩,⟨Z2328,Z5853,Z2328,Z2328⟩,⟨(R u127 Z3045 127),Z6759,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4018,(R (R Z7541 u24 24) u88 88),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R Z1494 u94 94),(R (R Z5258 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3201,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),Z4538,(R Z7686 u92 92),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),(R (R Z5444 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,(R (R Z6350 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3317,(R (R Z7112 u74 74) u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R Z7160 u74 74),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4632,(R Z7752 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),Z5587,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2732 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z7279,(R u65 Z221 65)⟩,⟨Z1046,(R (R Z4864 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2153,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2153,Z2153⟩,⟨(R (R Z2908 u88 88) u104 104),Z6628,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z390,Z3800,(R (R Z7496 u24 24) u88 88),Z390⟩,⟨Z1273,(R (R Z5154 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2364,(R (R Z5974 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3093,(R (R Z6802 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z683,(R (R Z4213 u36 36) u100 100),(R (R Z7561 u24 24) u88 88),Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5314,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R Z6989 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R (R Z7188 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u90 Z910 90),Z4682,Z7810,(R u90 Z910 90)⟩,⟨Z2002,(R Z5634 u106 106),Z2002,Z2002⟩,⟨(R Z2778 u38 38),(R Z6404 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,(R (R Z7314 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1076,Z4899,Z1076,Z1076⟩,⟨Z2230,(R (R Z5777 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u113 Z2953 113),Z6683,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3849,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z455 u74 74)⟩,⟨Z1349,Z5187,Z1349,Z1349⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R Z3122 u92 92),Z6876,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z721 u94 94),Z4320,(R (R Z7633 u92 92) u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5361,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z6215,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3257 127),Z7033,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R (R Z7212 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z963,Z4765,Z963,Z963⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z6536,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z294,Z3719,Z7361,Z294⟩,⟨Z1121,Z5084,Z1121,Z1121⟩,⟨Z2274,Z5824,Z2274,Z2274⟩,⟨(R u90 Z2998 90),Z6729,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z550 79),Z3882,(R (R Z7528 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5236,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2492,(R Z6074 u104 104),Z2492,Z2492⟩,⟨(R u127 Z3165 127),Z6916,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4482,(R Z7666 u92 92),(R u79 Z744 79)⟩,⟨Z1782,(R Z5397 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3582,(R Z7244 u94 94),(R Z162 u12 12)⟩,⟨Z990,(R (R Z4803 u36 36) u100 100),Z990,Z990⟩,⟨Z2135,(R (R Z5716 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u127 Z2850 127),Z6563,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R (R Z7410 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5134,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6763,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4030,(R (R Z7545 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5269 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6130 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3209,(R (R Z6951 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4565 u36 36) u100 100),(R Z7696 u94 94),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z5461,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2688,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2688,Z2688⟩,⟨Z3324,(R (R (R Z7121 u74 74) u94 94) u104 104),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,(R Z7132 u74 74),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),(R (R Z4578 u36 36) u100 100),(R Z7720 u94 94),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),(R (R Z6366 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3591,Z7256,(R (R Z167 u12 12) u36 36)⟩,⟨Z1012,Z4836,Z1012,Z1012⟩,⟨Z2142,(R Z5735 u106 106),Z2142,Z2142⟩,⟨Z2871,Z6580,Z2871,Z2871⟩⟩,⟨⟨Z357,Z3762,(R Z7439 u94 94),Z357⟩,⟨Z1247,(R Z5141 u106 106),Z1247,Z1247⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨Z3068,Z6777,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1509,(R (R Z5274 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R (R Z6142 u74 74) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,(R (R Z6956 u24 24) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R Z7166 u74 74),(R u65 Z30 65)⟩,⟨Z864,Z4646,Z7757,Z864⟩,⟨(R (R u102 Z1971 102) u104 104),Z5604,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2744 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7287,(R u65 Z233 65)⟩,⟨Z1057,Z4881,Z1057,Z1057⟩,⟨Z2191,(R (R Z5766 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u49 Z2917 49),(R Z6652 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3816,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5169,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2374 u38 38),Z5998,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3099,Z6812,Z3099,Z3099⟩⟩,⟨⟨Z692,Z4262,(R (R Z7566 u24 24) u88 88),Z692⟩,⟨(R Z1627 u24 24),Z5323,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6196,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),Z7007,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z7197,(R u65 Z64 65)⟩,⟨Z937,Z4716,(R Z7832 u104 104),Z937⟩,⟨(R Z2024 u104 104),Z5652,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2787 102),Z6444,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3689,(R (R Z7319 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1085,Z5060,Z1085,Z1085⟩,⟨Z2240,(R (R Z5782 u36 36) u100 100),Z2240,Z2240⟩,⟨Z2965,Z6703,Z2965,Z2965⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3863,(R (R (R Z7517 u24 24) u88 88) u94 94),(R (R Z482 u12 12) u26 26)⟩,⟨Z1382,Z5197,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3136 63),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4352,(R (R Z7639 u92 92) u94 94),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5371,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6227,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z7048 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7223,(R u65 Z116 65)⟩,⟨Z969,Z4776,Z969,Z969⟩,⟨Z2105,Z5703,Z2105,Z2105⟩,⟨(R u63 Z2815 63),Z6546,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,Z7390,(R u15 Z309 15)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5099,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2295,(R Z5838 u106 106),Z2295,Z2295⟩,⟨(R Z3012 u106 106),(R Z6746 u74 74),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z600 76),Z3954,(R (R Z7533 u24 24) u88 88),(R u76 Z600 76)⟩,⟨Z1465,Z5244,Z1465,Z1465⟩,⟨(R Z2504 u104 104),Z6094,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3194,(R (R Z6932 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),Z4502,(R Z7675 u92 92),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z5404,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,Z6310,Z2658,Z2658⟩,⟨(R u127 Z3295 127),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R Z7136 u74 74),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4587 u36 36) u100 100),(R Z7726 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1911,(R (R Z5472 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2701 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3613,Z7264,(R u76 Z181 76)⟩,⟨(R Z1020 u92 92),(R Z4852 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2146,Z5739,Z2146,Z2146⟩,⟨(R Z2883 u24 24),(R Z6602 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3769,Z7479,(R Z374 u24 24)⟩,⟨(R Z1260 u26 26),Z5146,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨Z3081,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3081,Z3081⟩⟩,⟨⟨(R u79 Z658 79),Z4160,(R (R Z7554 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1516,Z5289,Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R Z6155 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3227 u94 94),(R Z6972 u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7173,Z35⟩,⟨(R Z888 u26 26),(R Z4660 u106 106),Z7762,(R Z888 u26 26)⟩,⟨(R u102 Z1975 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2757,(R (R Z6392 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z247,Z3645,Z7292,Z247⟩,⟨Z1065,(R Z4885 u106 106),Z1065,Z1065⟩,⟨Z2214,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2214,Z2214⟩,⟨(R u49 Z2929 49),Z6663,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z5176 u106 106),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u102 Z2383 102),Z6011,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3109,(R Z6827 u92 92),Z3109,Z3109⟩⟩,⟨⟨Z696,(R (R Z4276 u36 36) u100 100),(R (R Z7581 u94 94) u104 104),Z696⟩,⟨(R Z1631 u24 24),Z5341,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6202,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3250 127),(R Z7021 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R (R Z7205 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z948,Z4753,Z7836,Z948⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨(R u102 Z2791 102),(R Z6472 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3696,(R Z7340 u92 92),(R u102 Z286 102)⟩,⟨Z1095,(R Z5066 u106 106),Z1095,Z1095⟩,⟨Z2245,(R (R Z5786 u36 36) u100 100),Z2245,Z2245⟩,⟨Z2977,Z6715,Z2977,Z2977⟩⟩,⟨⟨Z512,Z3873,(R (R (R Z7521 u24 24) u88 88) u94 94),Z512⟩,⟨(R Z1392 u92 92),Z5204,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,(R Z6056 u92 92),Z2454,Z2454⟩,⟨(R u127 Z3151 127),Z6901,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4432 u36 36) u100 100),(R Z7646 u92 92),(R u15 Z734 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5376 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),(R Z7058 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R (R Z7231 u92 92) u104 104),(R u65 Z127 65)⟩,⟨Z974,Z4782,Z974,Z974⟩,⟨Z2121,(R (R Z5709 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u127 Z2834 127),Z6551,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R (R Z7401 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),(R (R Z5117 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R Z5847 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3025 63),Z6755,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4002,(R (R Z7537 u24 24) u88 88),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1490,Z5254,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z6103 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3198,(R Z6939 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4515 u36 36) u100 100),(R Z7683 u92 92),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5431,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2670 u36 36),Z6335,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3299 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R (R Z7157 u74 74) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4626,(R Z7748 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),Z5501,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R Z7274 u104 104),(R u1 Z200 1)⟩,⟨Z1025,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1025,Z1025⟩,⟨Z2150,Z5749,Z2150,Z2150⟩,⟨Z2896,Z6615,Z2896,Z2896⟩⟩,⟨⟨(R Z378 u24 24),Z3794,(R (R Z7491 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1267 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z5959 u74 74),Z2358,Z2358⟩,⟨Z3088,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z671,Z4172,(R (R Z7558 u24 24) u88 88),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5307,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6172,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3233 63),(R Z6980 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7181 u104 104),(R u1 Z39 1)⟩,⟨(R u90 Z905 90),Z4676,Z7767,(R u90 Z905 90)⟩,⟨Z1980,(R (R Z5615 u36 36) u100 100),Z1980,Z1980⟩,⟨(R Z2774 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3661,(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z269 u38 38)⟩,⟨Z1072,Z4890,Z1072,Z1072⟩,⟨Z2223,(R (R Z5774 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u65 Z449 65)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨Z2390,Z6023,Z2390,Z2390⟩,⟨(R Z3119 u92 92),Z6872,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4294,Z7624,(R (R Z718 u74 74) u94 94)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5352,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2571 113),Z6210,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3254 127),Z7027,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z7209 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z952,(R Z4761 u106 106),Z7844,Z952⟩,⟨Z2050,(R (R Z5668 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2795 102),(R Z6523 u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3703,(R Z7350 u94 94),(R u102 Z291 102)⟩,⟨Z1108,(R (R Z5078 u36 36) u100 100),Z1108,Z1108⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5820 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z2991 u26 26),Z6722,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3879,(R (R Z7525 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5209,Z1403,Z1403⟩,⟨Z2477,Z6067,Z2477,Z2477⟩,⟨(R u127 Z3162 127),Z6908,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4452,(R Z7661 u92 92),(R u15 Z741 15)⟩,⟨(R u102 Z1757 102),(R (R Z5380 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R Z7237 u92 92),Z139⟩,⟨Z984,(R (R Z4789 u36 36) u100 100),Z984,Z984⟩,⟨(R Z2131 u106 106),(R (R Z5713 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,(R (R Z7407 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨(R u127 Z3049 127),Z6760,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,(R Z4022 u106 106),(R (R Z7542 u24 24) u88 88),Z618⟩,⟨(R Z1495 u94 94),(R Z5261 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3202,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4560 u36 36) u100 100),(R Z7687 u92 92),(R u15 Z760 15)⟩,⟨Z1817,Z5451,Z1817,Z1817⟩,⟨Z2682,(R (R Z6352 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3318,(R (R Z7113 u74 74) u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R Z7161 u74 74),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4634,(R Z7753 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1967 102),(R (R Z5588 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2733 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z7282,(R u65 Z225 65)⟩,⟨Z1048,(R (R Z4865 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2154,(R (R Z5762 u36 36) u100 100),Z2154,Z2154⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6632 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z400 u88 88),Z3810,(R (R Z7497 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1274,(R (R Z5155 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2367,(R (R Z5975 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3094,(R (R Z6803 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z688,(R (R Z4214 u36 36) u100 100),(R (R Z7562 u24 24) u88 88),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5315,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6179 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z6991 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7190 u92 92),(R u1 Z43 1)⟩,⟨Z913,Z4690,(R Z7819 u104 104),Z913⟩,⟨Z2015,(R Z5636 u106 106),Z2015,Z2015⟩,⟨(R Z2779 u38 38),(R Z6408 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3668,(R (R Z7315 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1081,Z4900,Z1081,Z1081⟩,⟨Z2231,(R (R Z5778 u36 36) u100 100),Z2231,Z2231⟩,⟨(R u113 Z2955 113),Z6688,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z466,Z3854,(R (R (R Z7513 u24 24) u88 88) u94 94),Z466⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3123 u92 92),Z6877,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4330 u36 36) u100 100),(R (R Z7634 u92 92) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6219,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3521,(R (R Z7213 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z964,Z4771,Z964,Z964⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5692 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),Z6538,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z300,Z3722,(R Z7378 u104 104),Z300⟩,⟨(R (R Z1123 u88 88) u94 94),Z5086,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u76 Z2275 76),Z5833,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3002,(R Z6731 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R (R Z7529 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5237 u36 36) u100 100),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2493,Z6080,Z2493,Z2493⟩,⟨(R u127 Z3166 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4486 u106 106),(R (R Z7670 u92 92) u104 104),(R u79 Z745 79)⟩,⟨Z1783,(R Z5399 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3585,Z7251,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z995 u24 24),(R Z4806 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2138,Z5728,Z2138,Z2138⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7426 u92 92),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z5135,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2340,Z5859,Z2340,Z2340⟩,⟨(R u127 Z3057 127),Z6764,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4032,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u15 Z630 15)⟩,⟨Z1502,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2527 113),(R Z6131 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3211,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4568 u36 36) u100 100),(R Z7700 u94 94),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5463,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2691,Z2691⟩,⟨Z3325,(R (R Z7123 u74 74) u94 94),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37658 ok37658)
