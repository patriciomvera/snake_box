import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8117477196528920117260) (lf 57349)) (node (lf 103914386137229) (lf 1116991674574110772) (lf 103361072988220) (lf 103914386137229)) (node (lf 680003) (lf 927851479636181036) (lf 680003) (lf 680003)) (node (lf 139103053652125) (lf 1004403883382341674) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 4899151881) (lf 3277139) (lf 882786896194338836) (lf 4899151881)) (node (lf 127005875298439) (lf 83565836697616) (lf 127005875298439) (lf 127005875298439)) (node (lf 50032947060747) (lf 9298167918430513791028) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 122608834707526) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389081661512728584) (lf 107212584452112) (lf 909834881834975268) (lf 10035389081661512728584)) (node (lf 31339638579221) (lf 1135030259721961488) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 9298276029010826690656) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549861) (lf 747672307484622856) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 927848736091652124) (lf 828755795293700138) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 837755296490569756) (lf 8120639513) (lf 8120639513)) (node (lf 1646745) (lf 1098955282677751820) (lf 1646745) (lf 1646745)) (node (lf 139105067245757) (lf 945830694042075144) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597575) (lf 3440943) (lf 891794094777729044) (lf 1597575)) (node (lf 221199) (lf 900827140340645946) (lf 107759119499332) (lf 221199)) (node (lf 13758931077) (lf 1135026961187029036) (lf 13758931077) (lf 13758931077)) (node (lf 12987084341976450695200) (lf 1004410480989077554) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9597722763) (lf 3318163) (lf 801731996492808228) (lf 9597722763)) (node (lf 1333122668064718856) (lf 3087368208) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8043708269824413548682) (lf 8265105217603160948794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925291) (lf 1098989367538212938) (lf 1925291) (lf 1925291))) (node (node (lf 14161240211) (lf 112163272884240) (lf 6979977252) (lf 14161240211)) (node (lf 64325524299797) (lf 1008889885857513496) (lf 64325524299797) (lf 64325524299797)) (node (lf 14698602707) (lf 74773166325768) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 6936723444023752441864) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 107214597963820) (lf 945849387216158762) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 7527109337371195686940) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 122605479264276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 765688905285795852) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 6936741465019331723284) (lf 4630683653)) (node (lf 1826967) (lf 981894683016511560) (lf 120953259130960) (lf 1826967)) (node (lf 127008023060679) (lf 9150404814656219037748) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 990893079467360312) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3277173) (lf 909820588183601188) (lf 42334217707533)) (node (lf 33538124898317) (lf 918833285130780688) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249052440094493458444) (lf 8265123239698251857992) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7852679251) (lf 120953259155548) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339658901) (lf 878300893584719896) (lf 6936777503711955402790) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 7527109335172172431384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810581) (lf 1004418174752014344) (lf 1810581) (lf 1810581)) (node (lf 16712130745) (lf 8117333079141820743688) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111123) (lf 138549404860460) (lf 1098976173398556722) (lf 14698111123)) (node (lf 68723570860085) (lf 8043744272225569259548) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 122608700391460) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244301) (lf 747674510937079820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 7305739396888977145876) (lf 9597689991)) (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 7896125296833490157620) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349))) (node (node (lf 5301739535) (lf 3539325) (lf 891813885987192868) (lf 5301739535)) (node (lf 32439284424723) (lf 1135017065582231568) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197556295) (lf 9150593979034708475980) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 7748263089678137262088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 89620667007004) (lf 7453367402570055188518) (lf 10268893331)) (node (lf 135801968320663) (lf 9298140881439586730008) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 1004403881369075724) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 846751502105542664) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 123158389325870) (lf 909828286778523704) (lf 51131384569869)) (node (lf 16980091061) (lf 900818886352863276) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218715) (lf 1004396186532397094) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473689) (lf 8117396131735627300876) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 1098955282677628940) (lf 155655)) (node (lf 6936696433977169445004) (lf 837769597188259894) (lf 9003002003250161090620) (lf 6936696433977169445004)) (node (lf 1728707) (lf 1135017065582231596) (lf 1728707) (lf 1728707)) (node (lf 778331) (lf 1004411579963850794) (lf 778331) (lf 778331))) (node (node (lf 900803497552822404) (lf 3408215) (lf 9002893894868871446548) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 1134990677302771728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918146) (lf 8265042165009354391606) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121032807) (lf 108858631249990) (lf 8121032807) (lf 8121032807))) (node (node (lf 3422724115) (lf 13086588944) (lf 107759119400996) (lf 3422724115)) (node (lf 64325524299827) (lf 6715317487938654404632) (lf 64325524299827) (lf 64325524299827)) (node (lf 12396644407632502292552) (lf 122608700391487) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147507) (lf 846751500763168776) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893333) (lf 1008895937198424092) (lf 9002839863767970807850) (lf 10268893333)) (node (lf 12416639129) (lf 7527082315773431414812) (lf 12416639129) (lf 12416639129)) (node (lf 16711753881) (lf 1004393986301149204) (lf 16711753881) (lf 16711753881)) (node (lf 16980549821) (lf 8117513223126915891208) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3309875) (lf 990873288056274964) (lf 1335443)) (node (lf 516119) (lf 963877535123947578) (lf 1098986069003403332) (lf 516119)) (node (lf 47834058006599) (lf 918833285130780718) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095008) (lf 122607492530226) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 11476787339) (lf 3473761) (lf 891803990382395428) (lf 11476787339)) (node (lf 25841543503883) (lf 109955994976272) (lf 25841543503883) (lf 25841543503883)) (node (lf 1679437) (lf 7896125307828606435400) (lf 1679437) (lf 1679437)) (node (lf 2072811) (lf 120952655151184) (lf 2072811) (lf 2072811))) (node (node (lf 15944596496389) (lf 123156241842192) (lf 1098993765584617508) (lf 15944596496389)) (node (lf 103916265447603) (lf 1008889885857529880) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810643) (lf 1004396184519131144) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 7748380183268449107976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 109964249595948) (lf 7231952437086679138354) (lf 6107144219)) (node (lf 138001394393259) (lf 8043681221830785957916) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 81370840555540) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 882782497342259212) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 8117333085738890510356) (lf 13221568645)) (node (lf 6509830173) (lf 1135017068199903304) (lf 1098999263142936668) (lf 6509830173)) (node (lf 118211393151111) (lf 7896044232040197341236) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 1099000916973879352) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 93465468026916) (lf 81000834017453136196747268)) (node (lf 1351104630041640972) (lf 1008905279020367888) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832738507) (lf 9298167929425630068808) (lf 14832738507) (lf 14832738507)) (node (lf 8255332403) (lf 134148204068959) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312389) (lf 900827138058944536) (lf 7305739406784581795878) (lf 10537312389)) (node (lf 1499191) (lf 9150485864056349065240) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 122604674154504) (lf 16443482309) (lf 16443482309)) (node (lf 8389615731) (lf 7231925392399170682888) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 100066497314862) (lf 8117414170323392626744) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 9298140883638609985564) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 122609103093796) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375377) (lf 7231889365801174908940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 828743702276407316) (lf 11208351879)) (node (lf 3557138469) (lf 1008923977362178134) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 9298077846437966217268) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 107758515519556) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301985295) (lf 3441023) (lf 990893079265738788) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1117004865827602448) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 8265105228598277226574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306044981) (lf 666607514057605128) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14429642899) (lf 810737553593761820) (lf 9002893904764476096550) (lf 14429642899)) (node (lf 1107986675685179542) (lf 85764994334748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116066455) (lf 1004410478438940684) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 7305793433487435923464) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 138551552344110) (lf 1098979471933636664) (lf 85837127663781805736280076)) (node (lf 516155) (lf 981883680853491756) (lf 516155) (lf 516155)) (node (lf 14832853149) (lf 882796792805621798) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 846753701128798220) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 9003001976861882023948) (lf 1106053)) (node (lf 8117414155484147122316) (lf 963877534855512118) (lf 7748524331441874059332) (lf 8117414155484147122316)) (node (lf 11953832472922519257092) (lf 1008918473160097836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1827035) (lf 945849386612178986) (lf 1827035) (lf 1827035))) (node (node (lf 1006739467) (lf 3539287) (lf 990873288056635412) (lf 1006739467)) (node (lf 7046750245) (lf 819740897712504848) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385788735498) (lf 8265123229802647207990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032777) (lf 111057050402890) (lf 8121032777) (lf 8121032777))) (node (node (lf 5570453523) (lf 107214463729680) (lf 990900775847247908) (lf 5570453523)) (node (lf 33538930286629) (lf 8264843990133075312664) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644407632368042000) (lf 122609640030271) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986896983) (lf 74772159692808) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715631349909) (lf 1134992876326117404) (lf 846770195413827626) (lf 101715631349909)) (node (lf 16711622809) (lf 8264952078723155656732) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978131) (lf 846758098034458644) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056879) (lf 1098953083654569992) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3424567) (lf 6567788569145960087572) (lf 872488965)) (node (lf 1319067) (lf 1116994973108994106) (lf 1098987168514834502) (lf 1319067)) (node (lf 56630687883271) (lf 1008906378532012078) (lf 56630687883271) (lf 56630687883271)) (node (lf 827459) (lf 1004406083345154104) (lf 827459) (lf 827459))) (node (node (lf 13624500363) (lf 3162467) (lf 990883183660941348) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 119852807585808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 9298077857433082495048) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876173) (lf 134148203995216) (lf 1876173) (lf 1876173))) (node (node (lf 10182836931263069331474) (lf 138551552344080) (lf 6567806593440074252326) (lf 10182836931263069331474)) (node (lf 134702859460787) (lf 7600869289869380583448) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832787653) (lf 882780300131205128) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259515496) (lf 6567806576947399835656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107127819) (lf 117658683621420) (lf 7748479285549995622450) (lf 6107127819)) (node (lf 846779546229620890) (lf 7896125283639350624284) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 122606686879780) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 945832893064970252) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 882786900221427845) (lf 3342661) (lf 6936777493816350752788) (lf 882786900221427845)) (node (lf 10805813401) (lf 981896882039767116) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 7527172400960118521908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 1004413780195098684) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 3539321) (lf 882803388063301668) (lf 918820095354028164)) (node (lf 61026049810447) (lf 918836583665713168) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758931085) (lf 9150512914241415659596) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 6124949611188743929864) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 963859940656201752) (lf 828753597881057318) (lf 1237015)) (node (lf 101717107957927) (lf 9150503878454858579992) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1004384090159480844) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 6936804508817045258248) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237069845) (lf 109964249595950) (lf 7453367412465659838520) (lf 51129237069845)) (node (lf 11658617006051033448476) (lf 98959536537644) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 68725987057693) (lf 122609640030244) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490065) (lf 6789203536828359393292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 7453331363877431509012) (lf 13356032135)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9298086853637220974644) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 990899676537126980) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 107212852977692) (lf 891816085010481188) (lf 9346855575561)) (node (lf 6863008549520194945170) (lf 1008919572671741968) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122059683872910) (lf 9298167932724164952142) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104933028083) (lf 6789068426640514777096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026202252887867526) (lf 837759151358033948) (lf 1098969576328986662) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 900805692213264412) (lf 31339772813337) (lf 31339772813337)) (node (lf 2040023) (lf 76972189941772) (lf 2040023) (lf 2040023)) (node (lf 70926889558077) (lf 9002893888271801679880) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186389) (lf 900827139937992756) (lf 8117450201319434911804) (lf 103914386186389)) (node (lf 12685090977) (lf 900819985864507436) (lf 12685090977) (lf 12685090977)) (node (lf 16980386013) (lf 122606687223846) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 801722100888141844) (lf 1597573)) (node (lf 270351) (lf 1116992774085738550) (lf 8117477227315245695044) (lf 270351)) (node (lf 13758963909) (lf 1008919572671741996) (lf 13758963909) (lf 13758963909)) (node (lf 70925010313297) (lf 122606955855914) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5033287691) (lf 3539291) (lf 945837292588253204) (lf 5033287691)) (node (lf 3825508361) (lf 981870486713761808) (lf 3825508361) (lf 3825508361)) (node (lf 120410282221707) (lf 9298059835337991585850) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 990902975072010314) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161191059) (lf 107214866432016) (lf 990902974870536228) (lf 14161191059)) (node (lf 64325255864357) (lf 837753097467297816) (lf 64325255864357) (lf 64325255864357)) (node (lf 12470512453668972421186) (lf 1004379691844468744) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 1098953083654012936) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 13086605356) (lf 9002893906963499352106) (lf 12416393365)) (node (lf 67624059232299) (lf 7379517370382741323804) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007711) (lf 7231790286609372577804) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 747678907372978196) (lf 1409392645)) (node (lf 1269911) (lf 918844286085726280) (lf 1098989367538090058) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 1008919572671741998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843811) (lf 1004413779926663224) (lf 843811) (lf 843811))) (node (node (lf 24740957888523) (lf 3211625) (lf 828755793682972708) (lf 24740957888523)) (node (lf 128654337392778) (lf 112155286683664) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535388872717) (lf 9150512912042392404040) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 115455701016658) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876947) (lf 107212584615960) (lf 8117333095634495160358) (lf 10268876947)) (node (lf 134702591025301) (lf 9297969744653746339864) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 1004413776705437704) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259417144) (lf 7305676339897124077576) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361547) (lf 123156241842220) (lf 7748515314347014651954) (lf 10537361547)) (node (lf 1126002723126591642) (lf 9298077833243826683932) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 122607894986788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 6272640659568023879692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 801722104512135188) (lf 2617368583)) (node (lf 1843361) (lf 1135019269370642508) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1004423675799896124) (lf 1990851) (lf 1990851))) (node (node (lf 112160656171140) (lf 3391869) (lf 97863514603556) (lf 112160656171140)) (node (lf 1466419) (lf 963880277192015888) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 9298122895628379537484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 7231754255613330292744) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 1116982327987077144) (lf 846767994779959334) (lf 5838675991)) (node (lf 135802102669479) (lf 9298086838244058185752) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 765688908842614796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 828737105206640648) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477261) (lf 117660831105070) (lf 882806689014251576) (lf 33537319477261)) (node (lf 103916399665309) (lf 123151745138732) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492372788972978204) (lf 14966128676) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326229) (lf 7231952416195958210572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677795333) (lf 3342673) (lf 846758100785922068) (lf 1677795333)) (node (lf 3691307015) (lf 1135030262339436640) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1098986069003329604) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035172900632860393480) (lf 113262784528419) (lf 990895278289027108) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 1008923970718318608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523155985) (lf 9298167937122211463254) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980582645) (lf 666607517010395144) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 918820090991108124) (lf 9002812842170206535722) (lf 31337759285257)) (node (lf 66524279136281) (lf 981870486713892892) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843401) (lf 990868890211549196) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658288700) (lf 891787499989942280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 981883685752750132) (lf 909830484191166524) (lf 88521223348365)) (node (lf 1597507) (lf 1116992771199516716) (lf 1597507) (lf 1597507)) (node (lf 139103322218653) (lf 122606687420454) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440927) (lf 882782499758440460) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 909804097522712588) (lf 155653)) (node (lf 121506572181645) (lf 1116999922052169780) (lf 1098981670956695612) (lf 121506572181645)) (node (lf 1614019) (lf 981894675969933356) (lf 1614019) (lf 1614019)) (node (lf 9298167940976811278492) (lf 1004406082405629994) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 83572078723204) (lf 3293523) (lf 7748515297854340235284) (lf 83572078723204)) (node (lf 100066766635142) (lf 810731499300257808) (lf 100066766635142) (lf 100066766635142)) (node (lf 58829979639883) (lf 9298276004821570879540) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389081661512712200) (lf 89620666875920) (lf 107757508788260) (lf 10035389081661512712200)) (node (lf 64325255864371) (lf 702645107706527768) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535388905489) (lf 122605479125012) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549813) (lf 765686706262540296) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 963877533110681628) (lf 7748461266753439596586) (lf 10330428900450345598984)) (node (lf 12416639157) (lf 918820090991198236) (lf 12416639157) (lf 12416639157)) (node (lf 2039961) (lf 1099000914021089292) (lf 2039961) (lf 2039961)) (node (lf 16980599005) (lf 990866690986868744) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1204363) (lf 3506479) (lf 909808493555646484) (lf 1204363)) (node (lf 516123) (lf 918836589504331834) (lf 1098986069003206724) (lf 516123)) (node (lf 15369543813) (lf 1117015860944044076) (lf 15369543813) (lf 15369543813)) (node (lf 106390194929471084095471648) (lf 1004411580500721714) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 10403029131) (lf 3375457) (lf 828753594659684388) (lf 10403029131)) (node (lf 1333122668064702472) (lf 98959536521232) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8634004080183119200394) (lf 9298140900131284402234) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 113262784528400) (lf 134148203872292) (lf 14161436819)) (node (lf 64324987297813) (lf 1116976278525018136) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309248211) (lf 122604673597448) (lf 16309248211) (lf 16309248211)) (node (lf 16577650871) (lf 7231871349203642138632) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 102265520603180) (lf 990885383489945642) (lf 1269787)) (node (lf 103916399648923) (lf 9297996768450533867548) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 801717702841630732) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 7231889370199221420052) (lf 4630814725)) (node (lf 999887088542466190) (lf 1008916278633300040) (lf 134148204068944) (lf 999887088542466190)) (node (lf 118210990497927) (lf 7379535397975390371892) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 1004423675531460664) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3309941) (lf 93463857414180) (lf 42334217805837)) (node (lf 33538124849165) (lf 927840484519739408) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 9150566955237920948296) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679219) (lf 122610311299164) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537345173) (lf 819744752580083736) (lf 9002812839971183280166) (lf 10537345173)) (node (lf 1098979476296319124) (lf 7527172385566955733016) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2007237) (lf 990866691188293640) (lf 2007237) (lf 2007237)) (node (lf 16712114361) (lf 765686710423339016) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627467) (lf 138551552344108) (lf 990889781536456754) (lf 12550627467)) (node (lf 33539064438813) (lf 8265105201110486532124) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 108858027065380) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260685) (lf 9002758782482003574796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 7453313349478921994260) (lf 10134560903)) (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 8043699249423435006004) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 909834881834975295) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301723147) (lf 3359103) (lf 909828284765110308) (lf 5301723147)) (node (lf 63225878470707) (lf 927853678659469328) (lf 63225878470707) (lf 63225878470707)) (node (lf 43435743043599) (lf 9298167931624653324364) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159669) (lf 8117197971152999383048) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268893319) (lf 107212853051420) (lf 882796791798988838) (lf 10268893319)) (node (lf 828762948696850582) (lf 9150593950447406153752) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14430036119) (lf 846753702135431180) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 8117414143935113560072) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 136350381572142) (lf 990893079265935416) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 918833285130780716) (lf 16980091037) (lf 16980091037)) (node (lf 123709890977949) (lf 1004400584578973734) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490073) (lf 828739304229896204) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8117513225325939146764) (lf 155659)) (node (lf 8117288054694580748428) (lf 878304194132918326) (lf 1098981670956892220) (lf 8117288054694580748428)) (node (lf 1613893) (lf 927853678659469356) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 1004413778987139114) (lf 778327) (lf 778327))) (node (node (lf 109961364447366) (lf 3424599) (lf 7748524305053594992660) (lf 109961364447366)) (node (lf 1035927981061849222) (lf 85764859985936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9298059833138968330294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274569) (lf 122608834904134) (lf 7047274569) (lf 7047274569))) (node (node (lf 5570207763) (lf 10939121680) (lf 1098986069003108388) (lf 5570207763)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553310987325458780586000) (lf 122608834625599) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 882780298319003656) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 1008913529384468508) (lf 7231970447087142141994) (lf 101715094462601)) (node (lf 16711622839) (lf 7600869292068403839004) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867253129368) (lf 1004396185324437524) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980353213) (lf 945830695518486536) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597587) (lf 3326259) (lf 81370840072212) (lf 1597587)) (node (lf 778263) (lf 981891933633462330) (lf 909835981749305414) (lf 778263)) (node (lf 56630687899719) (lf 1008905279020367918) (lf 56630687899719) (lf 56630687899719)) (node (lf 843877) (lf 1004423675128807474) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3490145) (lf 909818389160312868) (lf 13624270987)) (node (lf 58827026571307) (lf 112155286667280) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 8043699260418551283784) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925325) (lf 122610311200848) (lf 1925325) (lf 1925325))) (node (node (lf 29139004497941) (lf 123158389325840) (lf 120953259130916) (lf 29139004497941)) (node (lf 101716973740181) (lf 6715425574329711493144) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728709) (lf 1004400582565707784) (lf 1728709) (lf 1728709)) (node (lf 70926621122665) (lf 8117315064743311228936) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644179) (lf 112161125400620) (lf 828760194950823986) (lf 3959644179)) (node (lf 138001394393243) (lf 8265042150715703230492) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 122605479460884) (lf 121510733373595) (lf 121510733373595)) (node (lf 16779231454) (lf 891789696731217932) (lf 16779231454) (lf 16779231454)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 765693307493105684) (lf 10000375941)) (node (lf 2214797329) (lf 1135017070347386952) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 8043618184630142189620) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925351) (lf 882808887433527356) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3424633) (lf 1098971775351734308) (lf 112710479093899)) (node (lf 1351112876580225036) (lf 1116991671687872528) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121509793849485) (lf 7896134317226884448332) (lf 121509793849485) (lf 121509793849485)) (node (lf 7718199347) (lf 134155384815720) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147990677) (lf 918823944382414872) (lf 7453313359374526644262) (lf 12147990677)) (node (lf 31339772796967) (lf 7600977376260437671960) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832672917) (lf 1098953083654234120) (lf 14832672917) (lf 14832672917)) (node (lf 8389615723) (lf 8117369107938839773192) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 107214597963822) (lf 846777891995222072) (lf 1286173)) (node (lf 68723570810925) (lf 9150593952646429409308) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 6375997476) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408145) (lf 765688907835981836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9002839851673342902292) (lf 13355835527)) (node (lf 3020201989) (lf 1117010368419266646) (lf 3020201989) (lf 3020201989)) (node (lf 57729259970569) (lf 7896134304032744914996) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 122608700489796) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706443) (lf 3506559) (lf 101162049536036) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 1135019264605519888) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 6124985639985762959368) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 878300893853155356) (lf 891803992664358950) (lf 12282159239)) (node (lf 1107986125593821334) (lf 810733698323677212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 882780299124572168) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 7305793462074738245692) (lf 85837127663780156267462668)) (node (lf 516151) (lf 1008905279020367916) (lf 516151) (lf 516151)) (node (lf 121510733389981) (lf 1004410480183771174) (lf 121510733389981) (lf 121510733389981)) (node (lf 3391773) (lf 8117414146134136815628) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1098955282677825548) (lf 1138821)) (node (lf 8117414157133615890572) (lf 981891933365026870) (lf 891820485338775620) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 1117004865827602476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1004418177033715754) (lf 1827031) (lf 1827031))) (node (node (lf 2885787659) (lf 3359067) (lf 81370840432660) (lf 2885787659)) (node (lf 3825524745) (lf 900805692213133328) (lf 3825524745) (lf 3825524745)) (node (lf 120410416455883) (lf 7527172404258653405242) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757368004680) (lf 122609103142986) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10134659219) (lf 100066497314832) (lf 108858631045156) (lf 10134659219)) (node (lf 33538930286613) (lf 9297861658262689251352) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 122610311200831) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 945830694041714696) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1134996726765027356) (lf 7305793452179133595690) (lf 10805780629)) (node (lf 1116994424628740248) (lf 9150395794262824747036) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51133398278171) (lf 1004406080929234964) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056863) (lf 666609713080860684) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 6789149498030877360148) (lf 1409359877)) (node (lf 1319063) (lf 1116999922454822970) (lf 1098987168515031110) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 918844280247222318) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 91266444738596) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 123151745122320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 7896134315027861192776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072781) (lf 134155384815696) (lf 2072781) (lf 2072781))) (node (node (lf 10182836929063844724740) (lf 734172511369134104) (lf 6789167522324991524902) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 8043591147639215128600) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482323) (lf 1004410478170505224) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445950943288) (lf 6789167505832317108232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 117660831105068) (lf 846774593460338738) (lf 6107389979)) (node (lf 1126003273486450858) (lf 8043699236229295472668) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003407790235) (lf 93464864047140) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 990868890009763852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7231925398996240449556) (lf 1105927)) (node (lf 1319069) (lf 1008918477656555596) (lf 1319069) (lf 1319069)) (node (lf 8486430125394151096454) (lf 7600959377255090946100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 103360469008444) (lf 1990891) (lf 1990891))) (node (node (lf 112159649513604) (lf 3187075) (lf 97861903990820) (lf 112159649513604)) (node (lf 11142112669538808283150) (lf 1135009369000722448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832738445) (lf 9298086866831360507980) (lf 14832738445) (lf 14832738445)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 963877532842246168) (lf 9002839861568947552294) (lf 1677910035)) (node (lf 101717107957911) (lf 9298077831044803428376) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 76972189581324) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266907) (lf 7231952413996934955016) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537051025421) (lf 112161125400622) (lf 882806687403638840) (lf 33537051025421)) (node (lf 12685107381) (lf 100059182383148) (lf 12685107381) (lf 12685107381)) (node (lf 68725718491165) (lf 120952655151140) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178773) (lf 6936777489418304241676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 846758099175309332) (lf 7305658333200028598407)) (node (lf 3691372583) (lf 1117012567442522202) (lf 3691372583) (lf 3691372583)) (node (lf 13490512009) (lf 8265105214304626065460) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 1004423676336767044) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 10939293742) (lf 909830483788398628) (lf 44531361898509)) (node (lf 8929061901273753084066) (lf 1117005965339246608) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 122059683840142) (lf 8265123247394833252438) (lf 122059683840142) (lf 122059683840142)) (node (lf 16712114419) (lf 6936642379230459625480) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 878304192388087836) (lf 6789203553321033809962) (lf 1253401)) (node (lf 66524279136309) (lf 918820090991181852) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761433) (lf 122604942393356) (lf 1761433) (lf 1761433)) (node (lf 68727329235005) (lf 7453376393276635529224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 918841538447507508) (lf 882808888037507132) (lf 103914386186381)) (node (lf 1548449) (lf 918834384642424876) (lf 1548449) (lf 1548449)) (node (lf 15101304989) (lf 1004418176765280294) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 828743699055018004) (lf 1138823)) (node (lf 516129) (lf 1116999922186387510) (lf 909834883848290372) (lf 516129)) (node (lf 125907840344261) (lf 1135020364117164076) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555735073) (lf 1099000916034355242) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 2885902347) (lf 3178845) (lf 990873288862040084) (lf 2885902347)) (node (lf 7046897701) (lf 1008892084880637968) (lf 7046897701) (lf 7046897701)) (node (lf 129207314800843) (lf 8265060181606887161914) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 109962102112272) (lf 111057654333476) (lf 12013723795)) (node (lf 64325255864341) (lf 900803493190008856) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470404365078690807826) (lf 666607515869544456) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 6272640657369000624136) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 98966985670700) (lf 891806191687614506) (lf 101715631349897)) (node (lf 94905178124558541550665770) (lf 7527091322972686172188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694811) (lf 909808494965243924) (lf 67626072694811) (lf 67626072694811)) (node (lf 974959) (lf 666609716033650700) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 747678908983590932) (lf 2483134469)) (node (lf 1269903) (lf 918844288233209928) (lf 1098989367538286666) (lf 1269903)) (node (lf 118211393167559) (lf 1008923970718318638) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 101161445752888) (lf 942187) (lf 942187))) (node (node (lf 42333143932939) (lf 3285391) (lf 846770192460890148) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 819754091852234768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140365) (lf 9298086864632337252424) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960495) (lf 122609640210514) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 89620398587928) (lf 765703203097755686) (lf 99516339626131)) (node (lf 134702859460757) (lf 7527091320773662916632) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443400341) (lf 74773166686216) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710125199416) (lf 7453250292487068925960) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550643867) (lf 123158389325868) (lf 882803390479368242) (lf 12550643867)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 103358321360932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 6789149493632830849036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 9002812830075578630164) (lf 4764852231)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 9150485879449511854132) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 122608163815484) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3416479) (lf 1098976173398310948) (lf 1171471)) (node (lf 32439284441139) (lf 981894675969933328) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806795) (lf 8265123241897275113548) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315699) (lf 7305541231908302716936) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 1116999920173121560) (lf 8117414160427787976742) (lf 5838659603)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 1004396184787566604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 9002839845076273135624) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 119857706909742) (lf 891813886658396216) (lf 33537050976269)) (node (lf 139100906021045) (lf 138546786975788) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492374438441746460) (lf 134148203995172) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3375385) (lf 7453313345080875483148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3162451) (lf 9002857866071852417044) (lf 1677860873)) (node (lf 6912663591) (lf 1135030264486920288) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 9150566944242804670516) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 1099000917779185732) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907356971112272592904) (lf 117660831105059) (lf 103361072824356) (lf 82209907356971112272592904)) (node (lf 1482805) (lf 1008926169741606928) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 9150593986731289870426) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028021) (lf 8117233999950018412552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84626873552489231146975240) (lf 918823944650850332) (lf 6936804527508742930474) (lf 84626873552489231146975240)) (node (lf 3825639449) (lf 1008892084880769052) (lf 3825639449) (lf 3825639449)) (node (lf 2040033) (lf 1004423672578670604) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227422780) (lf 909801896888844296) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914654638229) (lf 981891933230809140) (lf 9002920938456868274236) (lf 103914654638229)) (node (lf 565315) (lf 900822184887795756) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 1098969576328912934) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 8117459182130410602508) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 990868890010124300) (lf 286725)) (node (lf 121508719730837) (lf 1135006073083625524) (lf 9002956967253887303740) (lf 121508719730837)) (node (lf 1630403) (lf 1008916274136809516) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 882798991828877354) (lf 1826911) (lf 1826911))) (node (node (lf 900803497552822404) (lf 3342675) (lf 8117450179329202356244) (lf 900803497552822404)) (node (lf 126456052375714) (lf 918817891967762448) (lf 126456052375714) (lf 126456052375714)) (node (lf 50033081278475) (lf 7527172402059630149686) (lf 50033081278475) (lf 50033081278475)) (node (lf 135255433986214) (lf 990900776048754758) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1204243) (lf 107212852920336) (lf 945863679390810148) (lf 1204243)) (node (lf 33538661834789) (lf 702645107840745496) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 14965792804) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298276040563618513076) (lf 801715503818375176) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428900450345582600) (lf 981870486713819164) (lf 8117396148228301717546) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 6862999529118679597084) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101141145) (lf 81370236092436) (lf 15101141145) (lf 15101141145)) (node (lf 16980598973) (lf 74773770665992) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335435) (lf 3162419) (lf 81369229459476) (lf 1335435)) (node (lf 778267) (lf 918841538850160698) (lf 945863680867319876) (lf 778267)) (node (lf 8412634141899923931268) (lf 1135030259721961516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12987084341976450596896) (lf 1004413779524010034) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 11476770955) (lf 3408225) (lf 846767993437601828) (lf 11476770955)) (node (lf 1400875) (lf 100059182366736) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 9298167921729048674362) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 115455096930384) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 117660831105040) (lf 990907372917112868) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1134990677302935576) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 747672311309844488) (lf 14698569875) (lf 14698569875)) (node (lf 9150697582724241866934) (lf 7453232278088559411208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 107214866432044) (lf 1098971775352242218) (lf 1946378259)) (node (lf 138001394393267) (lf 7527172387765978988572) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 828739301008506892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7305676346494193844244) (lf 9463472261)) (node (lf 2214830105) (lf 1008916280780783688) (lf 990907373722501202) (lf 2214830105)) (node (lf 127007083520135) (lf 7527109350565335220276) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990885) (lf 101162049855544) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 3342709) (lf 945849385739436068) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 963869282075574288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980293) (lf 9298140907827865796680) (lf 13758980293) (lf 13758980293)) (node (lf 7986896979) (lf 1098999263142862940) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876933) (lf 837759151089598488) (lf 6936804525309719674918) (lf 10268876933)) (node (lf 1098981675319574676) (lf 8043681219631762702360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1613973) (lf 1004423672310235144) (lf 1613973) (lf 1613973)) (node (lf 136905708437688) (lf 9002776794681489833992) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698111115) (lf 98966985670702) (lf 1098976173398753330) (lf 14698111115)) (node (lf 68723570860077) (lf 8265123215508996046876) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 122608834625572) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293453) (lf 6789167508031340363788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 828743700665794580) (lf 11208302727)) (node (lf 1400995) (lf 981902379597906006) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 909834883244310596) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154239495) (lf 3383707) (lf 101160438923300) (lf 3154239495)) (node (lf 92484965266054652776169490) (lf 981896874993221648) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028197556239) (lf 9298276018015710412876) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867109) (lf 630578721601978376) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282175639) (lf 89620667023388) (lf 8117450189224807006246) (lf 12282175639)) (node (lf 1107986675685277862) (lf 9298167903037351002136) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577650839) (lf 1004406080392364044) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 846751503716155400) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 136352529055790) (lf 101162049732664) (lf 85837127537679366701088780)) (node (lf 139100905971869) (lf 927840484519739436) (lf 139100905971869) (lf 139100905971869)) (node (lf 14832853197) (lf 1004403883113906214) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 9002839847275296391180) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 945832894541742092) (lf 286739)) (node (lf 8117414157133615939732) (lf 900827140072210486) (lf 7453376426261984362564) (lf 8117414157133615939732)) (node (lf 55530505183301) (lf 963882476215304236) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 93464864358442) (lf 778319) (lf 778319))) (node (node (lf 109961364447364) (lf 3473751) (lf 909808493958610964) (lf 109961364447364)) (node (lf 3825524773) (lf 85764994203664) (lf 3825524773) (lf 3825524773)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 1098987168514957382) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5570224147) (lf 13086605328) (lf 108857020432420) (lf 5570224147)) (node (lf 64324987412517) (lf 7526974227183351070744) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396576851988690042896) (lf 122609103093823) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 891787497707962376) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893321) (lf 1116982328255512604) (lf 846770193803214890) (lf 10268893321)) (node (lf 12416622745) (lf 7896017197248293535772) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 990866691792273416) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1098959680723779604) (lf 7158066364012550996100)) (node (lf 778255) (lf 1008908582051905594) (lf 8117477228414757322822) (lf 778255)) (node (lf 47833655336967) (lf 1116991671687872558) (lf 47833655336967) (lf 47833655336967)) (node (lf 876645) (lf 122607492726834) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3514795) (lf 91264834125860) (lf 11476885643)) (node (lf 32438613270539) (lf 113254932512784) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140427) (lf 8265060189303468556360) (lf 51132727140427) (lf 51132727140427)) (node (lf 16980467917) (lf 6980100176) (lf 16980467917) (lf 16980467917))) (node (node (lf 29138736029701) (lf 136352529055760) (lf 1098999263142838308) (lf 29138736029701)) (node (lf 134702591025331) (lf 7379508360984463310872) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007251) (lf 1004403881100640264) (lf 2007251) (lf 2007251)) (node (lf 70926621122617) (lf 747672311913824264) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107127827) (lf 112163272884268) (lf 9002839868166017318962) (lf 6107127827)) (node (lf 138001260109995) (lf 9298059818845317169180) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139035) (lf 1098959680724262932) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067577) (lf 909804095509135372) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 9002776801278559600660) (lf 13221601413)) (node (lf 6509830169) (lf 927853686511222860) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044231) (lf 8264979113515059462196) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 1004410481660166204) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3449251) (lf 828760191729549348) (lf 112710479093893)) (node (lf 1351112876580175884) (lf 1135006070465789968) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13758980237) (lf 8043708269816829296716) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925125) (lf 918841536568459288) (lf 828753596270444582) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 8043699234030272217112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482261) (lf 1098953083654496264) (lf 16443482261) (lf 16443482261)) (node (lf 8389615707) (lf 801715507442368520) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 102265520603182) (lf 9002857885863061717048) (lf 15944730714125)) (node (lf 68723570810909) (lf 9298167905236374257692) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 14965932068) (lf 68725987057741) (lf 68725987057741)) (node (lf 3440913) (lf 8117333081340843999244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 7231970434992514236436) (lf 11208417415)) (node (lf 6778363941) (lf 1135024766928781398) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 8265069185507607035956) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007269) (lf 945863680263340100) (lf 2007269) (lf 2007269))) (node (node (lf 13892706439) (lf 3539327) (lf 1098979471933243428) (lf 13892706439)) (node (lf 102816619602099) (lf 963883575726948368) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059683872966) (lf 9150566958536455831630) (lf 122059683872966) (lf 122059683872966)) (node (lf 13724918087124272316468) (lf 6272559592575707807752) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 819744752848519196) (lf 91266445082662) (lf 14429642887)) (node (lf 1515577) (lf 819740897712635932) (lf 1515577) (lf 1515577)) (node (lf 1843415) (lf 909804096918732812) (lf 1843415) (lf 1843415)) (node (lf 68727732084829) (lf 8117450172732132589576) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736230924) (lf 837768497676632116) (lf 7453367414664683094076) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1116991671687872556) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440925) (lf 846753702739410956) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 747678904554389524) (lf 1204357)) (node (lf 270363) (lf 1008906383028650038) (lf 9002902928456405270596) (lf 270363)) (node (lf 11953940559313576148996) (lf 1135019264605519916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1827023) (lf 1004423674591936554) (lf 1827023) (lf 1827023))) (node (node (lf 5033271307) (lf 3440987) (lf 1098959680724140052) (lf 5033271307)) (node (lf 7046897703) (lf 918820090991050768) (lf 7046897703) (lf 7046897703)) (node (lf 129206509478091) (lf 7600959380553625829434) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 107214597963792) (lf 1098987168514752548) (lf 10403094675)) (node (lf 64325524332597) (lf 810731499300421656) (lf 64325524332597) (lf 64325524332597)) (node (lf 63228026216531) (lf 14966128703) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 990866690986508296) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 882798990822244394) (lf 101715094446217)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 6789068428839538032652) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 6936723450620822208532) (lf 2483101701)) (node (lf 1319055) (lf 1135009371618508858) (lf 990902974870585418) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 927853678659469358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942183) (lf 1004410481391730744) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3309923) (lf 1098969576328445988) (lf 1155085)) (node (lf 102266058326154) (lf 136347495268368) (lf 102266058326154) (lf 102266058326154)) (node (lf 51132458688525) (lf 8043708267617806041160) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980418765) (lf 990907373118521426) (lf 16980418765) (lf 16980418765))) (node (node (lf 10182836931262867980292) (lf 878287699444989976) (lf 6936741474914936373286) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 8264952076524132401176) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832787605) (lf 891787499385962504) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710259515448) (lf 6936741458422261956616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 119857706909740) (lf 9002857882564526833714) (lf 85232590957988797898440714)) (node (lf 1126003273486450842) (lf 8265060165114212745244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675210) (lf 122606955348004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 76972793561100) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 801722102901522452) (lf 2617319431)) (node (lf 15100813469) (lf 1008918479804039244) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 7896107282434980642868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 1004418178241675324) (lf 1925315) (lf 1925315))) (node (node (lf 112160656171146) (lf 3219847) (lf 945853783786012708) (lf 112160656171146)) (node (lf 11142328850567594852366) (lf 918844280247222288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 8043744298613848326220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 6789032397843495747592) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 981891931351760920) (lf 7231970444888118886438) (lf 1677910023)) (node (lf 135802102669491) (lf 7896134288639582126104) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 122604942032908) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 828737103596027912) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 112163272884270) (lf 7748515317645549535288) (lf 18143888187405)) (node (lf 12685107357) (lf 102258474074156) (lf 12685107357) (lf 12685107357)) (node (lf 12839492374438441861196) (lf 122610311200804) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3277077) (lf 801717706465624076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3260753) (lf 7748479269057321205780) (lf 1122313)) (node (lf 3154436103) (lf 1135026965952036954) (lf 3154436103) (lf 3154436103)) (node (lf 13490495625) (lf 9150548929844295155764) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 107759119622212) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 107214597963811) (lf 103359462211620) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 1135020364117164048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 9298140915524447191126) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980549875) (lf 7305577260705321746440) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 900809546141335580) (lf 801734197529428010) (lf 13745439023113)) (node (lf 3825655833) (lf 927827290380140572) (lf 3825655833) (lf 3825655833)) (node (lf 15101255881) (lf 945832893937762316) (lf 15101255881) (lf 15101255881)) (node (lf 14020102025499227619420) (lf 891787498379329544) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572230797) (lf 927848737702264884) (lf 891816085681651772) (lf 121506572230797)) (node (lf 1515681) (lf 963870381587218476) (lf 1515681) (lf 1515681)) (node (lf 139103322218701) (lf 990883183862710310) (lf 139103322218701) (lf 139103322218701)) (node (lf 3359007) (lf 882782498147827724) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 846758097832935444) (lf 1204359)) (node (lf 778273) (lf 1135007172595253302) (lf 9002920942854914785348) (lf 778273)) (node (lf 15369576645) (lf 1008923970718318636) (lf 15369576645) (lf 15369576645)) (node (lf 12987084341976450695248) (lf 1004403883919212594) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5033385995) (lf 3244381) (lf 1098959680724336660) (lf 5033385995)) (node (lf 7046733833) (lf 1116978477548142608) (lf 7046733833) (lf 7046733833)) (node (lf 120410416439435) (lf 9298077849736501100602) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 111057654505546) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 109964249595920) (lf 115454224498724) (lf 14161207443)) (node (lf 33538661720085) (lf 918817891967926296) (lf 33538661720085) (lf 33538661720085)) (node (lf 12470512451469747699730) (lf 666607518017028104) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 6567788562548890320904) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 107214463729708) (lf 990885382684540970) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 8264961085922410414108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 1004413777510744084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974943) (lf 666609717644263436) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 6567806583544469602324) (lf 4630618117)) (node (lf 1826971) (lf 927851487487967304) (lf 990907372917112912) (lf 1826971)) (node (lf 127007486189767) (lf 7379517383576880857140) (lf 127007486189767) (lf 127007486189767)) (node (lf 876579) (lf 122607895183416) (lf 876579) (lf 876579))) (node (node (lf 24740957921293) (lf 3482023) (lf 882798990016725028) (lf 24740957921293)) (node (lf 33538124898341) (lf 837768490630152208) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 8043744296414825070664) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 1098993765584724050) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 107212584632344) (lf 9002776811174164250662) (lf 10537312403)) (node (lf 846777897163571348) (lf 8264961083723387158552) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1810629) (lf 122604673957896) (lf 1810629) (lf 1810629)) (node (lf 16712130805) (lf 765686708812726280) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 136350381572140) (lf 9002893911361545863218) (lf 14698127515)) (node (lf 33539064504365) (lf 8043708243428550230044) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 122608163455012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 6936723446222775697420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 6936804515414115024916) (lf 4764917767)) (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 9298059832039456702516) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1099000917242314812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973575) (lf 3441021) (lf 846777889042399268) (lf 1140973575)) (node (lf 30240126951443) (lf 1008916274136809488) (lf 30240126951443) (lf 30240126951443)) (node (lf 61028331806791) (lf 9150566957436944203852) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 1134996726496591896) (lf 846767996390572070) (lf 5838659591)) (node (lf 135801968418983) (lf 8265123213309972791320) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134471) (lf 801717705861644300) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 7231970428395444469768) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 119859854393390) (lf 891813888269008952) (lf 51129237020685)) (node (lf 139100906021021) (lf 819754091852234796) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101305051) (lf 134155384815652) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 828739302619283468) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 7305793440084505690132) (lf 40133852274697)) (node (lf 6912532487) (lf 1135043458626453624) (lf 6912532487) (lf 6912532487)) (node (lf 58829174317131) (lf 9298140896832749518900) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 119859854393379) (lf 1098981670956531748) (lf 10035389073414974177288)) (node (lf 33538930286643) (lf 1135026961187029008) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523123217) (lf 9298167939321234718810) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114405) (lf 666607518621007880) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330320810210796666888) (lf 918820090991370268) (lf 7231952432688632627242) (lf 10330320810210796666888)) (node (lf 8120639541) (lf 1116978477548273692) (lf 8120639541) (lf 8120639541)) (node (lf 1843353) (lf 76972794044428) (lf 1843353) (lf 1843353)) (node (lf 14020102025498824769596) (lf 8117477194329896861704) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914654638221) (lf 1008905283517022260) (lf 945859281344397372) (lf 103914654638221)) (node (lf 581699) (lf 918836583665713196) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 1099000915765919782) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 891789699013197836) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 76972793921548) (lf 90119)) (node (lf 121508719730829) (lf 1135014320561684532) (lf 990895279094595644) (lf 121508719730829)) (node (lf 1663171) (lf 1117002666804314156) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719))) (node (node (lf 109960357789828) (lf 3359063) (lf 882786897804951572) (lf 109960357789828)) (node (lf 126455045701766) (lf 963853888912556048) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829174300683) (lf 7600959378354602573878) (lf 58829174300683) (lf 58829174300683)) (node (lf 66527500755017) (lf 1004423676470984774) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 10939105296) (lf 990899676335603748) (lf 1812111379)) (node (lf 33538661834773) (lf 6641530511643681980440) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750363153) (lf 122606687084582) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 828737101985251336) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 981891931620196380) (lf 828755796904312874) (lf 101715094462613)) (node (lf 136901614297269) (lf 7379508363183486566428) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950489) (lf 122605478903828) (lf 16711950489) (lf 16711950489)) (node (lf 16980549853) (lf 1098953083654373384) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3227955) (lf 945837291111481364) (lf 1597579)) (node (lf 188431) (lf 963872585778118714) (lf 990899677141106756) (lf 188431)) (node (lf 1630279) (lf 900818886352863278) (lf 1630279) (lf 1630279)) (node (lf 15101304993) (lf 97862910869554) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624254603) (lf 3440993) (lf 882796790993436708) (lf 13624254603)) (node (lf 32438747504683) (lf 102258474057744) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 7600977402648716738632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 122609640030288) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 119859854393360) (lf 115455700910116) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 918817891967942680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 747672310303211528) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 109962102112300) (lf 6936804531906789441586) (lf 3959660571)) (node (lf 103916399583387) (lf 7600959364060951412764) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 846753699786424332) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 7453250299084138692628) (lf 10000343173)) (node (lf 2214830097) (lf 1117002671837872200) (lf 1098993765584797778) (lf 2214830097)) (node (lf 127008023109831) (lf 7600896326860307644468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 122607895380024) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 990885382684229668) (lf 81000834017446539126980612)) (node (lf 1351112876580225060) (lf 981883680853491728) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255332435) (lf 1099000919389798492) (lf 8255332435) (lf 8255332435))) (node (node (lf 12147957909) (lf 878304192119652376) (lf 7231952430489609371686) (lf 12147957909)) (node (lf 1098981675520925844) (lf 8265042148516679974936) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 2007189) (lf 74773770788872) (lf 2007189) (lf 2007189)) (node (lf 2056315) (lf 6936777487219280986120) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 107214463729710) (lf 846777890384609336) (lf 14698373275)) (node (lf 68723570860061) (lf 9150566931048665137180) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 111057050353700) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326221) (lf 6936741460621285212172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 8117396136133673811988) (lf 13355786375)) (node (lf 1466531) (lf 1008923975214694486) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 9150503893848021368884) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1004413780731969604) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723143) (lf 3408255) (lf 945857082320945188) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 1008918473160097808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 8043744299713359953998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 9002641686692668473352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 107212853067804) (lf 882796793409601574) (lf 12282159251)) (node (lf 1107986675685277846) (lf 9298275989428408090648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 118211661586583) (lf 882782499154460684) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 9002857859474782650376) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 138549404860462) (lf 990893080071340088) (lf 85837127663781805736280084)) (node (lf 1135011022429913244) (lf 963869282075574316) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16980353243) (lf 1004406082137194534) (lf 16980353243) (lf 16980353243)) (node (lf 3326235) (lf 7231970430594467725324) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 990868890815528972) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 918841538581725238) (lf 891820483728162884) (lf 8117414157133615939724)) (node (lf 11953940561512800755778) (lf 981896874993221676) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1843423) (lf 122606955659306) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3490135) (lf 8117477200926966628372) (lf 1138699)) (node (lf 2617548809) (lf 810733698323546128) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233316286277107722) (lf 8265069186607118663734) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121032805) (lf 1099000917913403462) (lf 8121032805) (lf 8121032805))) (node (node (lf 5570256915) (lf 98966985670672) (lf 945864778902454308) (lf 5570256915)) (node (lf 64324987412501) (lf 8043483061248158040088) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396644407632502259728) (lf 14965932095) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 909801896485879816) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 1116999920441557020) (lf 8117414162626811232298) (lf 12416393367)) (node (lf 16711622837) (lf 8043591149838238384156) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 9003001974662858768392) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3359031) (lf 6272640663966070390804) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 108858631127110) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 963870381587218478) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181))) (node (node (lf 13624369291) (lf 3539297) (lf 945847186716147748) (lf 13624369291)) (node (lf 58827831877675) (lf 117653515894800) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 9150503904843137646664) (lf 44535388921869) (lf 44535388921869)) (node (lf 2072805) (lf 14966128720) (lf 2072805) (lf 2072805))) (node (node (lf 10182728842672787832836) (lf 138549404860432) (lf 134148204068900) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 7527082313574408159256) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728661) (lf 1004406080123928584) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 9002758780282980319240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644171) (lf 113262784528428) (lf 846774591849726002) (lf 3959644171)) (node (lf 138001260109979) (lf 7600977378459460927516) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 76971182948364) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 6789203541226405904404) (lf 13221666949)) (node (lf 6509830161) (lf 963882483530252364) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 9150422829054728552500) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 1004411581171810364) (lf 1892547) (lf 1892547))) (node (node (lf 85771370446980) (lf 3506553) (lf 846774590507466788) (lf 85771370446980)) (node (lf 25841409253391) (lf 900819985864507408) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 8265069198701746569292) (lf 14832738501) (lf 14832738501)) (node (lf 16846332147) (lf 630578717038575624) (lf 16846332147) (lf 16846332147))) (node (node (lf 6641530511650192507012) (lf 927848735823216664) (lf 8117396146029278461990) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 8265060162915189489688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269451923604) (lf 1099000913752653832) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 107214866432046) (lf 7305793459875714990136) (lf 33537051025429)) (node (lf 68723570745373) (lf 9298275991627431346204) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555702301) (lf 115455096930340) (lf 53332555702301) (lf 53332555702301)) (node (lf 3457297) (lf 765688909446594572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 7305757411287486660628) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 1008926174237950042) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512069) (lf 9150512901047276126260) (lf 13490512069) (lf 13490512069)) (node (lf 1876165) (lf 1004418178778546244) (lf 1876165) (lf 1876165))) (node (node (lf 113259295359110) (lf 13086515216) (lf 882808885621522468) (lf 113259295359110)) (node (lf 102816619585683) (lf 981897974504865808) (lf 102816619585683) (lf 102816619585683)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798452) (lf 6567707497755597504520) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 990883184466690086) (lf 14429905047)) (node (lf 3825655861) (lf 837755296490553372) (lf 3825655861) (lf 3825655861)) (node (lf 1761481) (lf 1004413776973873164) (lf 1761481) (lf 1761481)) (node (lf 70926889558109) (lf 882780300735184904) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86322065875085) (lf 878304193998700596) (lf 882808886426894396) (lf 86322065875085)) (node (lf 1548473) (lf 1135006070465789996) (lf 1548473) (lf 1548473)) (node (lf 15101305037) (lf 1004413778718703654) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 9002857861673805905932) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 765693303332306964) (lf 1335429)) (node (lf 270359) (lf 1008913531129298998) (lf 909834882237677636) (lf 270359)) (node (lf 11953940561512599404548) (lf 981897974504865836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 93465468461098) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3490139) (lf 8117513229723985657876) (lf 2885804043)) (node (lf 7046750217) (lf 927827290380009488) (lf 7046750217) (lf 7046750217)) (node (lf 113813212455051) (lf 8043681238323460374586) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960523) (lf 1004418179181199434) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013707411) (lf 102265520603152) (lf 111056043720740) (lf 12013707411)) (node (lf 31339638464533) (lf 819738698689380376) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033618214931) (lf 630578720997998600) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 74773770305544) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 10939121708) (lf 882798992432857130) (lf 10268876937)) (node (lf 33539064487979) (lf 6863008536317934354460) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 1004410478975811604) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007727) (lf 6936642381429482881036) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 1826977) (lf 1135014320964337722) (lf 111057654382666) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 1008918473160097838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843843) (lf 1004411580903374904) (lf 843843) (lf 843843))) (node (node (lf 24740152582155) (lf 3342691) (lf 801734195516096548) (lf 24740152582155)) (node (lf 128655344099490) (lf 138546786959376) (lf 128655344099490) (lf 128655344099490)) (node (lf 51132727140421) (lf 8265069196502723313736) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554170441932) (lf 1004423677276291154) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10182836931263069331460) (lf 89620398571544) (lf 7231889380094826070054) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 9150395792063801491480) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400389) (lf 1004411577682149384) (lf 16443400389) (lf 16443400389)) (node (lf 13872496543863466164280) (lf 7231889363602151653384) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 119859854393388) (lf 7453367409167124955186) (lf 10537361555)) (node (lf 1126003273486385306) (lf 9150503880653881835548) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8191345281055680184474) (lf 122607492284452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 1098955282677268492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 8117369114535909539860) (lf 4764803079)) (node (lf 1319065) (lf 1117004870861127756) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 8043681235024925491252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 990895278490615868) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3375485) (lf 990889780730806308) (lf 918820095354028164)) (node (lf 11142328850567594819598) (lf 927851479636181008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 6936606350433440595976) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 1008913529116033048) (lf 7305757421183091310630) (lf 3691192343)) (node (lf 101717107859607) (lf 8265069170114444247064) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 1004393985764278284) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521685) (lf 117658683621422) (lf 8117450199120411656248) (lf 51129505521685)) (node (lf 16980091067) (lf 109955994992684) (lf 16980091067) (lf 16980091067)) (node (lf 12839366271999406604316) (lf 6980100132) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3293461) (lf 6936804511016068513804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852209159) (lf 3293521) (lf 8117414150532183326740) (lf 40133852209159)) (node (lf 6912598055) (lf 1117015865977405536) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 9298122882434240004148) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986815079) (lf 122608700686404) (lf 7986815079) (lf 7986815079))) (node (node (lf 44532435656717) (lf 112163272884259) (lf 945859281344233508) (lf 44532435656717)) (node (lf 8929061900174174208146) (lf 981902372551442448) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412365) (lf 9150593984532266614870) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662517) (lf 7453151213295266594824) (lf 16443662517) (lf 16443662517))) (node (node (lf 18143619751945) (lf 900827138327379996) (lf 7748434245155675324458) (lf 18143619751945)) (node (lf 8120639543) (lf 963856087935975452) (lf 8120639543) (lf 8120639543)) (node (lf 16711868617) (lf 1004418175020449804) (lf 16711868617) (lf 16711868617)) (node (lf 14020102025499227619388) (lf 8117459179931387346952) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121508719730843) (lf 963869287243235380) (lf 891816087292264508) (lf 121508719730843)) (node (lf 12617973920) (lf 1008906378532012076) (lf 12617973920) (lf 12617973920)) (node (lf 123709890863261) (lf 1004423674323501094) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408159) (lf 8117450174931155845132) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 882786895388770324) (lf 1335431)) (node (lf 221207) (lf 1135014320695902262) (lf 990899676335702084) (lf 221207)) (node (lf 13490495621) (lf 1008926169741606956) (lf 13490495621) (lf 13490495621)) (node (lf 12986944728738600452128) (lf 1004406082942500914) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5033517067) (lf 3277149) (lf 765703198936973348) (lf 5033517067)) (node (lf 7046897673) (lf 1134992876326060048) (lf 7046897673) (lf 7046897673)) (node (lf 8634058124478226456770) (lf 8265069188806141919290) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 122609103339594) (lf 1925323) (lf 1925323))) (node (node (lf 12013756563) (lf 112161125400592) (lf 120952453726244) (lf 12013756563)) (node (lf 64325524299813) (lf 981868287690637336) (lf 64325524299813) (lf 64325524299813)) (node (lf 12470512453668770955282) (lf 1004384089891045384) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393353) (lf 100066497314860) (lf 93465468338218) (lf 12416393353)) (node (lf 94905178124558541550600218) (lf 7379535384781250838556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 81370236452884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974911) (lf 747674506507878412) (lf 974911) (lf 974911)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 6789167512429386874900) (lf 2483200005)) (node (lf 1237135) (lf 963880284506996808) (lf 115455700910160) (lf 1237135)) (node (lf 113812943986823) (lf 8264961099116549947444) (lf 113812943986823) (lf 113812943986823)) (node (lf 106994141370981130044981282) (lf 1004418177973239864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3178869) (lf 891806189405683748) (lf 42333143965709)) (node (lf 24741897609229) (lf 900818886352863248) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493458500) (lf 8265105225299742343240) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 12147925139) (lf 810737553325326360) (lf 6789203551122010554406) (lf 12147925139)) (node (lf 1098981675520925874) (lf 9150404799263056248856) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 2007261) (lf 945830694914506760) (lf 2007261) (lf 2007261)) (node (lf 136905775554745) (lf 7748398197666958622728) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 136352529055788) (lf 990889780731052082) (lf 12550627475)) (node (lf 33539064504349) (lf 9298086840443081441308) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 107758515421220) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7231871351402665394188) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 7600977391653600460852) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 891820484734795844) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3506557) (lf 882806686598234148) (lf 3154255887)) (node (lf 63225610018867) (lf 1117002666804314128) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523106831) (lf 9298140910026889052236) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 630578719991365640) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 9002857875967457067046) (lf 5838921751)) (node (lf 135801968418967) (lf 9150566928849641881624) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577650899) (lf 1004400582834143244) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 7305757404690416893960) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 123156241842222) (lf 909828285167910968) (lf 51131384569877)) (node (lf 12685058205) (lf 837768490630152236) (lf 12685058205) (lf 12685058205)) (node (lf 123709890977997) (lf 765703202493775910) (lf 123709890977997) (lf 123709890977997)) (node (lf 3424537) (lf 7748461250260765179916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899086345) (lf 3227987) (lf 7453367392674450538516) (lf 4899086345)) (node (lf 88859811120685952352403462) (lf 702645106632753168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 9150593965840568942644) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 108858027147334) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389081661512728588) (lf 138551552344099) (lf 891820483057057828) (lf 10035389081661512728588)) (node (lf 31339638579237) (lf 1117015860944044048) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412305) (lf 9298276025712291807322) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114357) (lf 9002677715489687502856) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345598996) (lf 918841536836894748) (lf 7453313361573549899818) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 1134992876326191132) (lf 66524279119897) (lf 66524279119897)) (node (lf 2040009) (lf 122604942589964) (lf 2040009) (lf 2040009)) (node (lf 16980599029) (lf 9002920909869565952008) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506840682637) (lf 1008913530995081268) (lf 990895278289190972) (lf 121506840682637)) (node (lf 614467) (lf 918844280247222316) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 828755796300333098) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 909804095912099852) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec41f489d918e2272439c8c710e5218646388608f83231c3e0487191aa21c23fec8d30ff91ece46987b290f7234c43d47a391da1e8a45bc8e70f4522d647587a2916723a43d148b191c61e8a31fc8b30c7d1ff6458863e8ff722dc31f47f9916a18fa117c7fb045d1fd63fe822e8fcf1fe411747bf8fea08ba0dac7e70369003e3df800e8f771eec00747b38f66003a1cec3e907390e7e1f4839e8b3f18242cf45578c16155a2acc60b0ab1156e305855a89d31834274448b87fe122a247c3ff091d12261ff84888a3f100428f46218c0e188230ec6070c39187e303861ea667099499953298c224ca2938c61124e10a261318288a60b099498252ef871a4bba961c68325854b7e34d92dea57f101c95f52c1880e4b02963c6dd258d4ac620392b0a51b0fec946528b84ce4a2a956c3e925594ade20392b6a54b0ff4952527d880649f2957c611255d498e2f69262856b099415a42b984ca0ae29a9c265056d109620184248b6b18442da44a7880e129a250c4070941127e203849ea4b3099c92c44ef8c2a13ba276c61509d913ce30a84f2850b098c142428b84c60a2a178c26705e10bd613382f48a4f1024293428384c60a0a22ac40508a915ae309856a85f3099c17c42f384ce0bca17bc26705ed0aee13282ba88af101422b4453880a114a227c405089d114620284508947101c25144a5880e12922dec6110b7916e630885b88b6f18442db45bb8c2216ea929c40724a518a63078628a64f101499353518d821de29a7c04725f6053a965c10905ce4b2c09a534d899e1ada9a5c17f2693229c3efc8cd0fbd4d1e12380bd24ae08840f147f78fee08ba9a2c04108294d0e9698414a683042c984533f8c9a1c12447c8ad111d20c64668830a67b174463f533b8376082299cc6ed082a4cde42788c2a66b0424984533381520ae2998c0c124c94cbe3eb88c2a65b1a043a2532b8d521abc32e5329838a49c2993c0710d06115a992c2670eba1d5c17c441587f61052991c64f00420a1a990c16506cd4c7e3ad85ed0f194c760d381e6a637092445781e70fe721143f953198eba0eca312c6070c494c5e0b28362a62b06dc0165313914e232e46688caa6233d9477281db1df94c3e987931103be078476653119df6076c771530f9de63b5c0ee8f62a61b01940238082a6172094423530987f6010409992d308294c1e4ad807b12594c1620386a70cb94c0e0328082902b210c40a5301846e09040d052ff8032008404152fda5f20a2297dc01d01050a260328288a5f31a043d542e784c20b9a97bc25103414bd63ae83b4a5e7011c0cb8088a5e3485490e84d924454bbe12b83e107ed4bb606f82d6a5d71d741db52e98376083a973c7ad0dce1de2159c25f01260aca972cad5174a02f45ff52e395fe02f45e552e188d6198c20a5219897612e4257921890cb0ffc34d886525bf097c04f82b2909f228442752dd821600fc191928724ff49fc09947d791421f5a96dc66910f6234c45f92d987021bb296bc66d0f121c1296ac3fb097a077494692a725a721443ecc8430fb14b46325864d0ed14b3e32186450ed1497e341925ea59b09641fb52cb904a1f4a964c4050c2a184c22b482591a62092963c1230a4d0d361f5834ca58b00dc20952c386a2497a960c0a709414afe0de81b90941207e472881ea57b181c31181e5257722943f5c8db0fd54ae63ac87570cb903662e28c0e81ab035400980d8850f098c14352b7814e128a92fc26324bd4ad611080fea56706a42d052b1814e1292957c75f0a4616e2455c8ad11554ab63aa81b307394aae3b287aaa55318443b387aa84271be43c64211842208c410952a7861e042409a52a58cfa017c21c52a3908e1052950c75d0f554a7e44388e50fb54a763da8846881f0fec207529b808a034a94cc1cb02694a5e12d831f057a09ba20bc3fb082d4a5606781ef03f2090a949c1fd019d1ee63dc88c10ddd4a46391816f06cd217642e88d3108d4a3e42e88d30ffd4a363338041082d4a2e36d876705ed4a260858134a50f19a4191826ea50b092411786210fea2394451528388021b04085851ea50304d493fc8050fab22ec3ea527d809a109293dc1590e1a49e60c1873924ef1f8c45688cea4eb0fac0ab870f069e49ce39c882f11ca2322938c75b0b71023605280ce81170234008808aa4df1d941d94115814a0ae2089c1150226090a936c165070a0682278c61509e1216e450885a90a7234c42e47b58f6a214a407c8d3101d49ae42a885e91031ee444048b98cf210da3dbc7b7117121563db8854a4d32184463887e90cb123440987bd8f7a2192933c81b117a1fba413c199029d202e469880a9023209c4638810a4cb0934303850500f6188c08187cf915205b645e87ce82d305a40b6802c82c705ac0b3802c82c3058c0b0802ca4c71d6c0de85b8a4c3037c08044c18182130292fc07105114976308849309e1496e41a88e511ad4966195811705e9495e05e80f8a4ab08cc11c820ea4a706e40de84a4a4a3198439786eaa49f08d411d820e85fb0bf4927925321fa0bfc8da42fda4a20c5417e831121b5494e1818319219d493e9279251a4a20c2418f90cca4a343b418291aca49f43748d3830d23994936280850309ea2bc2208c3fb0821492e925924d006200d47c9524da4963ba401d8ecca49700cc01c803f1d9d) (ReplayFast.packedGroup 6 0x93c1dd936b25bb238c3e587eb25ba07a29b5c07b26d54bf63d785cd25f94ad62608c7f049e1ebc1dd85d10c46229445487eb02da4e0495a81e8a52f096494b422184422cda260c2590c5217cc12c86290b7e4eb41dd8b930982319c2ef857918f6316c0d48acb048e01fc5f680bd26e54ed60cf808a89832e4c12c86290b7e4eb41dd8acb048e02fc2bc8c5b00fe130408153b382b2060a260c7cb0fd621a40f481a30352069c63d8c4f0ece2fb426084790bba16ea9d6d3ad18ce0eec12c86290b7e17dc2ef8b9318f615e40d48c5b1596091c03f8bed185a02f406f81e90fde03e29d8c7df03094ebe2f98628a75b15e49d5cc5b0a062b2a9d4c1bd0b754e9e3418454a74b06a42e593a38e9a16829d0c4930b754e7e9c280fea73b09440a1820aa73709542fb8628a73317bc314539789264e560e387670b754d563a69354a727237c4558620a4cf22ac31241ab83560f8c93353838bf24dfa933c1ab17264e0c63f939117264e0c63f82490356499c56552bba57607a2933c3bb07ae2fb46278c2d017a069c15381e924ce0b129c8c5cf271f1acc633538d82da04029c5c0a701ad4e0e2be9382a7131d6c2dd5383a70616fc9af53878f66211a9c1cb37035615e462d8081011617c478a5381817a2fb294bc5f10c511d263f587dc8357320c0d58749252e16fc9c08c7f0f5e170c63d81bd27062cdc1288143041602d4565807f049e141c081938582da22a431253838f5e02041268acb0a0e189445388a90fbe05b40818101016a089c0be8253024a082a9c0d2970b7e1d249bfc2550c514df623d842924554a5e3a481ab19060eec1ea8c4f0e9e4a5c63f87af1596141c12792fda5fa188a9bdd35d010d4a5e2be8c83252e31fc3d78b37049a188445288c10e920eec1ea8c4f26f31d3c3bd529783562cdc040874908b22fb4565808b252d1d266418b930e924de45c981ab19064dec63f87af04922b2c283807f0c462fb445480bd02da040a9bdc57d0e932e4c64187490b7e174463f935f84b218a23a4c1ab166e2e4c641874918fe1ebc1228621115205b45f6935f0a0e2b2a9afc24526be2b2a3a4cc83035611640458b3701020eec5c98b37048a3c542ee85ef0e9214f47888c7b18ce226478581a909721fcc0f453798ba215f463f53778fb21fea9bac7ef03d14dce0f481030fdf05b43f7536d910221329a8c74d0b3d31d625991028e933c5429e85dd0bde3c447858c7b18ce1d3425588c68443056463a41ab98b616041f781ab04422cdc2c08c5a8e23134c06a422199062e4c9b68c7f049217443d782210e92316c1dd856f0c4231d445388a502b21c4444588c126a215629b8c8c111494dbe3e78100a6db15e462d536b8b022cda9b4c74d0ef54ace92e92b309e14d9e42787f8a6cb20543fd5363837a31ea9b0c7bf11454d7e03d80bd0205088662d858104414d6605480b109e108861f782210357094c1ea8c5b19062cdc9ac85bf0af231fc303824d0b9a170c63d8611037a2b2c0d5935d01060114023820aa6bb01840318242835701ec62d856f18ea05640de861118ce106462783e90396280c5008f0b1e0e0dd4620935d04163ba405a80cb019a01040b184110486214406d87d901f204d43e481ab0f7d4d760de92af029204f429782f70b7216dc3d2849902c60d9a9adc13d00594d661ea8c4f0e9e0eec565824b0af231fc9abc7af26ab188497ec8a525db23043bd52e18f761fe294bcf15040e17dc94b8ece8443316c2c08220a5bb06a42f28c7aa58b08bc45a422198b64b141f98b93190608842df85d10c5231fa110c075166e320c5c98245077615e463f87af0c42229445487eb02da2b2c5f680bd11c608840f452db808a033c96ac01b01054b1659b8c831726316c2bc933d048a316c2bc856f18fe31d43d781590c42229c3ef8acb00f63c540be853d0a7e04a47858f19257b199c99c52b398f611e4953c74d118d4a8e0708100a52f030463352958f5e4a4e2e88620a50f048c36e82f6a50b23743ef8182a4eb199c951525780964a52476c607250923ae13192fc91d30c6496d48e784924af2472c37924e9238e123925691b700dc97047598eb21eaa432c09f10c90ade13182b691b30fb497648d584b64b72469c3fb2589233602092d4918f182495948b987fa22e245ec03f250d22b6334929691430114949489780824a9a08ac26502290b9613082e485ab0fb416a42b184be0ac2248c3ff0921188e303862288670ff4219443987fa10e21a7c3eb069d09fe12e827e85af0fb416b42d387da0b4a246c3ff09190e6e1f4839a84df096c13742eb84c20baa174c26105d1104e1fd8412908b0104208451d8802147221ac3fd086910de1fe84368a33100428c451b8802146a2d0c6090b41139e30684e68b3b18242ce47f5908a1fd241ec84510792036422880c8fcb21143f2422f915a08ba3f8c8ad0fe1210e45688968fa322b43e847e3915a1f8a0dac8430369003e421800e9013210c40447c790861f1a415c84310551eee45087ba90ef228443b47c591421f12441c8a1110521b645e886c903722f440d488b919a222a460c8db11b121a646d8868906f236c41b482d91b620b240cc8db103122c647288b08f7f23943df489391ca224a443c8e5110d21ae472886a906b239441a482f91ca20ba45dc8bb1181227e45d889e907f)) (q (ReplayFast.packedGroup 6 0x13f46634adf99722bcc27d8ade9973141c27f8cb895af13dc282850115ad4b760dd92f4a56b4b740e392b5076d4fee11d9333076d2fb60d387550b8a0e7c5f681e8a7f3057c389822f10660d3209cc139028a00b29c2c24f270a04029f8c045019d4fb63f387df02f54f7e3368704a7b708fc1b553d180fa060a9e6c12b048a079a9d8c7a525160d9a436c86d11514ebe0db813d04154eae16d92aca73f045c17853718c424dc43bc538f8a4e153a9bac5210f4a16e29b5c409080e16da9b1c1bb04194d6e1138100a62b1c4c1a652dd893207142dd4c83803a053a63fca03030531be3a481e298cf16ec62dc23b09e1313e26081e897db1fc441d4acb84e22362501c7df0fcd280602a867b25c11d9602580ce8c03031c2fbc7c710a108863db884883572b2c11085f71906094c0d545f784424dac9bf92dd18fd06ae2fb822126d64dfc63f84ff18de18542828c670356280c5008bed189e06ec974820d019a032c1fb8601048603b40168117076a0ec43b282b897db316c1e28bec98b708849b5937f18fe2b2c62d92dd1905316e11082530bee08849b5937f18fe2b2c2828c6726c6032c06684ff18de141c62d81ab140628041fb8601262a08ec076935b04194c5630a84f3048610fc98a53638bee08849b5937f18fe13fc637850718b606ac5018a010422493c10793631fd613cc0db81b901ea10fc01680471ec54dae56585f726d6319c2828c7f0be608829b5c5fd04414cf6023935d00594ace0b680f898f706540238c2da6ba020a5c9c67f08a92cde2d582428f970f0c153918e84432e4c2fb8acb048e08846418b3717262b2c1108c830f9602d41238bed01aa30b41e780df256631fc31485df27e216fc63d88e303524dd2959cacb172606ac61680df0442320c5f683cf0f9603542fb84ff0ba231bc38890f9267a238c7b187c9008a224c06780eb25654cf60d585f5853a481a110d2dd18fe09642fb92dd18fe091c5f68c2d07da037c31485e10bea4fc463d8c6711c618240d493ab0f921efc2ba858504414b762fb8505271d1f2e12385f70f962cde11a825918fe13fc28287af0ba231bc63392b31126228c31047cb83562fb405e83cf0f9618a499e8fea8f9706ac61680df17da0f3c05e83f706da091c2df92dd18fe4fc476b88e3033e1f343e58b370fbe1fac0c1821f03d14b762df8c2d01be2fb41e780bd048e17dc283850518b6319c96e81ab17da0f3c05e936b1dad4ad615c82b50d4e4ad29c8c0db0f7d3c9e21f84f28c0305840b183928bef17dc9c882530c023c9c05a938318fe2fb456581ab185a4f7c9cf8c670b8231ec30893daa73f1acc2fb4f27a7222fb40d582530c024ba41078c4f037230b479382a7056a3f2a793cc4f17da06ac61682b5054e430c161918c8c032b2c9c885f7270631fc5f685bf0c02319c06093df185917de9c882530bee4ebc63f4c419f0a3c441488f268bef17dc05a8c831596093c3d78c2d01be4e7a2fbd39104a6320c5f68acb0356310463f92cd0c520db42fb8c6701823fa41e28c4f037630b410480df27e204940cc80fd166e1f3412593b098834e441298bed159606ac12787af26c6188c45188a51152207c460816d07ee30b406f93df020201ec59b8389188209cc46c82d30f2e0b043bd5391a79a320c9f693cd19062fb45658b93017a4e449e853f78bea18a29e6cbed15962e4c05e824703560f3c7f480d5185a037c07f816d11524f3463f939984b24e629fac7cf279d4fce12a93aea7e301ec03f8b370b0a316a9f7c0e101fd4fb694b8c7ea7d74e0420a53e9910e228c31253e78dae1c929e4c1a727914f960db81b900594f261e393c8a7c7055c0c153e1837a083a9efc24f0356037c07f87c902da207c45486230f221ebc16a8c83054a0a9c62781bb25d54f760db813d04194f6e0de9263263e14ec10653d98afa022a9ebc71b0f55139e23d86bd09cd4f5636b87aaa7a71af416a5363835616fc2e19363041d4f4612381ab185a2fb406f80ff0f9205b440f88a9279a188c641879105aa236415282a704e6313c620875d25d60ecc118823d07ee0d543d553cf81be03fa9e6c5d10f5e188a9e5c1a727931d3c1cf53c78d424d4a9e2c2a7073d4f0e92e849301da03ac2db852500594f0603e8100a77f093c03e93bd8c4a4eee9a48182a77303340a4820aa76f060c3ef87cca70320244285373903e1f2297ec7670b794ad60e385ba8fdf1fac3fb44c18fe623820d5c1ab0d6606ac1f18c670356130463f83bb172609242e792b507ae2fb46278acb185a030c0d380df03d21fbc07f52b5898231fc63385051595468e0b283688357320c2608c7f077606ac8d192b507aa2fb4627874f07de2b2c616824f054e4bf4633938123020a6c8cf52b5a346320c5c992b51595468e0d58c83098231fc5018a011596141428384ff18ce316c63783ef26e60f548d185bf0b8631ec0de84930b764abc27687630d624eb621e865ca3472fb46168c4f054e141463385fd2702461414d91a2a743019414353818d564d4a9b9cacb185a037c5f683ef098231fc27f8c6f0a0a319c1278c8303560eec5c983e70ba202f49b9938100ea238c3e587eb03d2068c0d48c7b0ece4e829c0d3811eae0a6c7c6538185320a748f352dd80ea4b729b9cbed15962e4c05e8c83098231fc2e88c2d01be141c62d850518ce) (ReplayFast.packedGroup 6 0x1ff43d9851d0aa210c4a67442f84de0afc3508eec8177039434f864b0d2a1b0420f8049002202ec78780951e8a21fc4308f11095e534c24640bb81ca19a405d830f04c21a54360802f080210bc45e88d50ffe201c402882510f61ff43eb88bb05ce147494486ef0dda0de447481d50f5a19e493d442f81ca02ec18782bf0d3e012401786a11e76538c0aac53d1e8102ee024802f1a963e3c3349281017620240aa88bd057e1a8479a40bb9f1e19a419180491a961a7c32586950d82108420f802f0022100444287fb0a3a154422a88e90cf210c4217842b017622f415f86a11e8502ee05d84ed194d23a620f80110c96154422a83230d3e01240178f7329c652320aac02f1f1e19a494083230092352c34a86c108021f644049289026622f40ea81dd057e02e4007815511d218fc45d88810dde1bb428f874d0f5a0e04942877a91d3192c21084230092004413e88e929561a8479894ad1e3552ae7ab94bf1e6523a6360841f00920044474851d0aa210c422a948d8a7a3dda7c7c0490d3e1a543608f0f1e8a21fc43083f11eff025425a948c9e8b012428f858f07e1352e12d825f0d423c0a1f8c53d1e290ac6158830d061e3ba2158ceef06463c12072c04907e23dfc78c825b009e3bfc0858d4b1a9a1084211802f002a004c00884010a261a7c252858d1f1e203c43d851f293a146c31d862f0d7e3d3c9408f672986536c7a2809305660ac43d9839501ca057417b8f9105f652ac40387d7026a07540e6822f1076537a7c7c01300923c640278eff021600bc00a80110ffe3e3c185831d1e9e3d9ca6d94dc9f1f1f4c09a81dd1f1d0fc6024804f1dfe00bc1f894e31f1f14f47c754e3812a042c0ee84b50b1e04d43e9885310f6123ca70c63b0a3d537e36386cb07390fc602483f1095e3e1a1f8c011002a00bc0248423009e3bfc78c801306163d3c18e8f6729b6108417d83171eb6537404a8d4f0ffe201c40788530f8a03240e581dd1f1e52fc7a2869b05661234247839509ae163417881c901de0d4c1f88242a9bb52ac7c854db857e3d14a6cc6a129814a061619280a9af4a2428f887b0fa553560858f111e1e3c5404a81dd0b1e147c442887f0f8e218444e80c5091613fc2eb54d389ae13642298f0ca9a30c3c17454cf88aa3bd2a66c6c10d2a1a6c77682bb072a0e84777830d02220ba4a65d49d2993220c41454c78a3a002421c54c5863e0b0c13754c38d4252fca1a82baa9830e8415d54bf8f1652e2a31c669063e0b0ca31826ea97b0c840ed9288a9771d6c2da54b98d421adaa5bc71f0cb952ae332826f06160c5c1488f4f1eb63cbc1a894ab0c9a0a2a940c31d03b64a0413754b58d3e128aa59c64b050d52c635384a4a95f19e42328057086d522e33c8465291552b61a8828aa9570bec18b82f506a23d6aa54c7d90265529e391940ea94b010c13754a382220c14174826f104a1ffa13dc25d04f209ec97054a188e60212a4fc7892935527608886cb0a3d51a6a3488b4a93719b42668ca38d3e1ada5d1cca3194a17145d1545f8996517aa4cc2e910561fea02cc25d012e01640075497802a008c06954958036034aa49c78b0d6d524632286530d6d523e39786eca8cb1334a32548d8b1e123aa45c057290d522604f869b09b21232a43c4d9086d49ae935848ca90b1c9c37654838a5216eaa40c7b910b14d9634d936525bd51fe32586b6a8fb20c43f3547b8216077c09a5479a4ee05faa3bc69f256d51d639781aaa8e7194c38254718126031aa37c69b0919499e9338832a8db220442c546b873a4b7aa34c60d01d208ba05dc7ff100e1ecc3eb80bb0269519e441880695af2b5c9268cb709f22b72a32c69f2561518e40387c50191518633c8432a8bf168c958545d8aba516e0338454a8b3027c34d848ea4ff49fc137545783b604d2091c1230dba0be2a2ac0490849514e2688424a5b31b0c084945305ce20a441287d7117e4b64099545386ea0ddc099932f0dd9200e04980c88f831f04401545188ca19e4a27c0570871507e021941ea89b2cd459985c31671512e13786ed11762012a24c7cf2855511e0328282a88b0fa43a788b098872e1c62e83c71885510ea21850709f62bb2a21caf909fa33a29eac6db27a9510605f824703d11cc63868730a87f220431f543d8e1a05642ad543b8e1a0564126817f0fb6221ca1cc55b286f109c23b5435838e1d9c2dc53718f5e4dc2a19c1a70e9e0e72a18c72106d550be2e0847b09ee48d29f7c24f09fe4fbaa16c4190a9d50ae12785070c4950a6389815f069d509e1e782a7279550962e881e8a84705643868558916f1ff493a4837906e22daa10c2d90dbe0d12a0fc66b082950762e18cdca83714b42b55419849206a42e292bba57618825f6c24917d950261bc9408a82f0de40ab870f069d5056386940b119e22ac4478625042e1562a09d411184217145bf54118b8617445bc540f82de15aa589c5c3162550361268182a8171c3439a4bf582ae05645fa540982ae5012090c1b704110476090811d04852f262e685cf0b822f22a03d4070b9a1744586540796a6173c58954058f624ef612693bc95ff06ec1ec820895e7501457f84f715e5501628284f919dd500e0dd82429e4f03b4793540183760eda5b3c07d27c52d7e5b385c316bd4c560af9314a7ff02949fec6a1057132e656f8aff19de))) (q (q (ReplayFast.packedGroup 6 0x38b436987430e093cc659983ef1e612c7e3078b1f0b862c8258fc611163d3cc67618b631e623bd47658e5b063e3762798cf311b563b0c307861116c6052c05d4f319d86183c3088b63017608dc11e8125041a0f7c7618b631d963bd477bc3231bb13bd6307861128993bbe30986110b413bae30986110c2a113c228864b0036129a5b1cb3307de2d8a6b5c5451ced357e25e841696c72d8c3d385470f19352e1b5839296c72d8c3d3878d160e396c6d5831d1bb1347600984a696c72ccc3d38b6319b31c0c3c64b6385f61dac1948789066a38b47658dab1bb204243618669007e2d7e0998b55a65e1bba599c7a716aa2d7c3c683e116aa2d7c7658e471d86183c46a8b350c222ccc2e086b3165d2d7e3d48b550e8a3b2c761860f0c2233645b18b5f1a3a170c3738b329a3b391c1be8b3896c72d9459a86e716c53366761860f0c22336405d4d1b87be08325aacec30c1e18445aa8b071a361c0c05dc0bb1a3a2d742e88b609a3b17142e58b649a372d545838cd9846e08f41ef814b04192c1e761860f046e08f43088b351666170c2e28b39160e151c3c4820c96ab391c6ec83171627151c6d54b1187c60fda587c2b31d3d2b6607493d2950f184c3088cd50b863362474c5a10a9d235618c8dd8906f11cc0ec481580863762409d2d3025d10be75788130b0210ba409c60f0c2a184ca218ad9197e13fc659447989563aba218c755106e4eaa217c6130c1e2d6c30a8b551d5e13fc54344238232149a13ecd7f0846359413e8663085e358421882fb1aaa010c148829d1aae346403284791aa20ce41958d831abe1b0c20a884d11761bbc2a087731af511e623c86c986a20a0a23cc1251aca355402182fb068a357c084853f082a35ec42881df0fb204d2218c4311a320a746aa44319aaa010c6aa82911aae10bc6b0819f0846359413e86630c2618442188d51063a11e439387431b064ce436086c31aee357c2d0c409258d11e66b287a7047a0e4c20a88511012529415e83511ab60ed435082b6886310bc6b0819f1aaa0a449868d568847108c217c29b1aa9108e1f78d6087e335ac9938d568567184430a82b18d3e127a13ec6130c2a1164235845d1a3235ac0ecc06708a107563d7877c82bb1d9c0e383b682ab1b243a782e881cb01c49d340dd87b64bd205dcb0f16262c42027c049009e00540098513083e108407286c101760374774810b02aa0bec15883211e1214f478a81dd02ba0bdc36d81d51e1e12942c685b90a3e494c43f889d1e2212ec54a8ba50a0e175a0eac049009e3ba429e8f150d8200bc23c84b529a9057678a8513074250d478184a51e1e163c34d851f24d23dfa0aac049009e3ba408586c10842108c017801302aa3c3c252858d0a3e22143ec928903ba3c542f386b682ab01240278ee9005e538c1f840dd81ca1b04017825b0cd20acc06e83232502057416c8155057e22f43ff8807100a203c43d87d71176147c94486ef0dda07340ee87ad0e9a1dec46f88d7108620d4a3585a082ab057401782b301ca037419180bb0d821084211804d0092013c009827d03aa1f5c944815505760e8429e930e83ab19a40ec415d805e0acc072866901ba0c8c05d86c10842108c024801303aa0afc0ae827d864619a436081dd026a1adc3eb876b11861bba0ecc8c3085d05760ae815505760e541748825117e10ba0eac02f0cd20c8c12d86c1009222f446a87ff100e2014412887b0fae22ec28e92890dde1bb40ac81d503ba1eb40ae82e706f249ec0c187db105e0a44a14415d8a7a3d2a06ec2b301ca19a405d86c108420124027802f00260374158815d057e0ae477640dd8566039433480bb0d821084024804f005e004c47480dd1de20c640aec15d04dd0376009804f009202ec15980e50842108c0178015002203720aec7ff10f6147c2c684a51dee163c40940dd81ba52b413e40dd91d2346c68e866904b61b042008673102a129477b809508620bec194826f1de61ffc403880510f61ecc3fe87c51176147c28e86970d321bbc376847f0b3205743b8870d28c6031c45a81d901ba08ba218c64d08620bd240ac6690d82144c2c6851f110a202413782fb063e2054a498ef28567039433480bb0842107c2118049009e00bc00a80130022144c088810b1dde23a46a587ff04de0bec18f83191de63bc415984a529262056a1a843105e10ace474866904de0c7c779825b0d8210042898ef729263bec79884b50b1e219c43187bd299a205444087f90566146433986db0aa216d422a8cab08563bd26a5c10b009e012407280bb1a960c7c77982fb10a6004c0888eef1a3e108400a85131dd61e2c77d8f311dee1294a1a8f41a7aa0bda798c58f299a3dfa775c42108461ada6a5c6c10cd200bc009804f0092042c0888eef11d209bc40288bb0842108c334842e91d30b0c15f8ef329823bb2217c6ef0ed61ada05dc0e50092013c01780150d2a1a7c05d811102163bbc7748ef7085e1ffc4298f7f102714f477d42b385f60c7c17b8ef3072a0e8477682bf056510be3348653085e0bec18c82f51de210c61a8827d9dd60a4477e40bb81ca1a7c32986950d82107c024804f005e0054008840101763ba477b825b0cd2025421887ff085e0bec158831f06320bdc17a8ef31de20e541d083511dda3bac15f82b326ca204c13e87ba8863192c34a840110f6) (ReplayFast.packedGroup 6 0x225c08486ef0dda09140d4815505d20b9c2e5859f078e055c44a8899106220f43fa941700b24f2a079cecb0cce105c42688bb10a21f64423882507f6031c68a86130c2203cc75d8409258e38b413086c30a523b0c2978dab061e225c08486ed048a074417393650ba21bba9b2c60f0c261814308861519e633ac0af942301ce4cbe44587e681e73b2c3338417108e21ec360851f021636ac0798ced8a823b0a46acec30a8236aa3b6c159049a1ebc9a5862081e7031c7658667082e213445d86c1108e21ec28c851f021636ac087810500160564a4e8e2d113e21443e381731a2a18143b68075008e33b417d88d5029e06040e587db0bb2175c3b78773049a4ef472d87bf040235fc07980c499db031c30786110dde1bb43b787731cb60cbc63c824d192f0e0493d476d8cce105c423887b0d82147c0858dab293a38b428c884d1176102c06381730c1e184c308876d0dde1bb43b987271cb6162c1978c79070250ea3b6cd490cce105c423887b0d82147c0858dab021e041400580c70a320564a4e884d113e21443e38d150c1e1814308861511aa4cbc3b6876f0ee61b9c72d8c970afe33ec676824d0ba205fc5e387db04021efc6bf80e10189325e72d82fb1b56031c0b9860f0c26184430a8c970bae33040e5845f029e3a2c0088450992f09342e8817f0fb61f7c41a88a7073a18942348c9707aa2ea2997c89f1176199c20581730c1e184c2ea86eb28764a16393858a9ad701d4a1d4b0780ce4b224c2c0550f6514d627d8eae885f184c30a8d6a818f10bc06385431ced031e21780c71d3e151c29f8dab1d8601042588535082e19ac6ec4535885e14b475d80c71d3e14fc761858f0a8e36ac020810b160e160c423885110f61f6428f8133025e1afc17d81df25ae396a217c5351d86150421747b98f722132217c5351d8614a46d585351d8614f473b80c71d3e3aec0858479085d204e320947e885f14d4761853d1cee01042178d7f09a63b2c307861110264a340e588510c061f643c581330642396a29ac42f1afe2c1c4c285351cee19bc2c0927c8a6b26142df80c71d3e2c1c3078611081612c429a814702864a1496ccc65171217146315285a50a3b2a4c2c5bf1d9610bc6bf8b070952134473b86670a6a37640218417109a22ec4c2928591aa4b624c2c42f1afe2c1c0a38143018e3a7c3078611130a38b47778ebb0d82163c3778b8f0ba231e24c2c7a7047a0b6436186ef0ed61dcc72d83e727fe0ee229ace771d96184c3088dab0a9e01049468409258e214471687d902120c3c099442f8a6a10bc2968eba885f14fc2a185471d86031c74f858f160e02d411e939d1cee00f404a83ff085e184c30886151b5607740858581130a2ef40978ba90fa610a43d98e8b00a611426b5c06708e2114245ec0f509b22bba29ac8bd0a6a3b0a5afc4b3082d14d62a08ecb0c2618446d580391ad62d7c20492c70a6214d47168e7702123d149464b5f9d9636ac6b580391d76042c29e8b5f1ced3d2e085831b026535ae0638e9f095e3aba45ececb018e3a7c04a84b51ad63d2c9428dab03ba03243e187c50faa201c097800d11794a166b59284a5b306647234d6b807200f46b58daa9e973b2c7a592858a8a4a142978ebaa50b3b2c73b86671abe211c43d8853018e3a7c25a8095160e10bc30886c10b1e122c28f949d020a38b40a381990b02160c72392851d1610a4661837d18ad4a1612086130f521854993844f06d2193417a4f4b818e3a7c30986111b563d2c73b84031bb219a416183231cb6538c75d92c71c5a4b641f78e469e9707740638e9f096a23349468e2d10a23bbc3ec8ebb021604ba45ec8bd1bb11b4620b93812949031e0638ebb1e961b447c7c52f1b553d2e30986110c2a128424f80230ca6149a368cb631afe184c3088407018e3aec9638e2d0c2a1a7c26284c9094e39dc7618023119a149c3688eca9e8b52a44284b638c225192063c611018e51946bf40c7960e2d8c0638daa9e630e541f34ef58c22185405886a7094d031e308861505661a7c26284a91d5e129c73b808f016200f470c8b1f082221443e38b65018e03d40cb8d4896cb0afc6ec4b1f8566131473b8b1f1d5d2d8e08580390566131425484c91d5e39dc76181dd025e1f544268411163f116422d8eeb1d1513862aa855309c613849624b07960e15046d5853f1d9614a475d810b0a7a39dc0208b1f09522d7e94688510fb23bdc0994b338036033a29ac6130c224b1c29a8e2d061e36aa58fcb1f0ed62c1c30786110c06072c59988138a8214f4294853f1b5639dc75d8ecb00824a34085881296671844583860f163e1dac30181cb0c26150429e85290a7e36ac73b8ebb1d960104159866702161b040978e9f0faa1f5c259884d118635fc20a820708b2396c2c583212909039e07180e70f652c7e58f8541160d2c7e3088615163e0acc74f8b3316c22d6423d8b52966736ac58387870f163b2c72d83211d962c1c29e85291cee3aec020866702161b045af4b1f960e17ec757860f0c2a2d645b28a8989fe2a22583c60f0c2a2d8c5838b5916ca2a2427f8eae960f3b0c58f8f311d86183c3088b6301762ccc11b823d1dea396c10683cb06722c1a77acec30c1e18445b180bb046e08f477a820b0a8e3cc277acec30c1e18445b180bb16663cc419b8dd90cda3bd41008dab0616)) (q (ReplayFast.packedGroup 6 0x18b433e872f1c8606642c5881508e613547558e8709b22d2c6658ccd199e10dc0ac824d02fe166402d8a02902b205402c467d80b219f440acd45053a375233ece9b0c1e184c30a81970b1611cc26a8eab1d0e1364668462d8c1e184c22c846b0b16065c6a24619807a1514739453b8c26185433d86791bee4c9c74345378f12396204dc0b500b208dc11e85471b4e367410584b5012a14ec30c862d0a6e365c331803d1abe211c42887c70192078404d8d928c5b369c05a8237047a082c6d2858f0c1e18445bc8c1f03c250446c987891841186604a84b505f6186443d8d870cca00ec2a688070f8a213c064841703c2365c6c98537066236940638d8c8c330bec3ff8d870a9b199401d826e8a77151c6ce80590a76153419b8d870bb70a6c6c7454d9b4e02d411b823d041614ec3c483e7072a14b46d2854d1b1a0e846c582bf1b0d15362c781110d965274442882b05d2361c17f83ef1b1d14ee6c982c31b0d031e2c7949c81371e2443d885307ce14b46d2858f1efe527434d8d8d0742362a04bc7b70d25016604b867d00b235fc29d809b1b5615346ec82c3057e396c70c87891dea19b426a94b88137031c33e8e7700b235fc01e809711323b0c40a852d1d76042c04d8417108e2144429887b0f8e147c30c863b1c323dfc2ed409b812e031c02c88990a5a3aec0858ec3102a19f473b8d7f007a18b4317851f10fe2204430884d1efe026c20848998a7e025a29dc0970a7e14ec44c80c700b208dc11e861104162de244cc547012d14ee04b8b1300b235fc04b81dd0a75224633594a4818f025c063853b8a7e3b0a29ac01525f5031e33e8e7700b235fc01e8535018e12cc20888510fb2025c30986110b1e3aec20492c70a7638b46d5810903ba235409a483d8d3e129a063ce9f018e09fc76140c780b235fc77a8e190a6a19f473b803d102a104442887c70c3236ac40a80591afe3bd470c80930cfa39dc01e8097018e05cc30886150d3e2d9425380c90026008c0e581e1029e0cec72d4619902a01646bf867d1cee00f40ee8b65100514d604b852d0a7e3aec761858f01372c7c74f40598cfa39dc04b80c702e6183c30985471b56016422c858b0e86391c0bc8d490a6a019c04d45358c26016422c867d1cee1854228809b9d16116c75740599d5e19f473b80970a8e36ac020853f1d862054208884710f6214c2968ebb021601645b18e9f0b1e136428f863b0911016641e86150c263a2c9938df904ba213444f884710f6214c42880c70a6a056433e8e77012e151c6d580410a7e3b0c40a852d1d76042c1fd8d150c0a147c31d86c70d8a156c448888f00b23a7c244848f01ce136c04e88b50fea186412285d680b3185430993271bf20974063853502b219f473b80970a8e36ac020852d1d76042c1fd8d150c0a3bd47758e1908e601646a4817700aa1fd404d800e907b025c29f8ec30a5a3aec30888988a6b184429a883c9323232c45945358cfa39dc04b85471b56010429f8ec3102a14b475d810b0c1e184c30886150b1e146c6798ce71102213429a841091ab0c2c6ec48998b1e20f6a328e9e902b19f473b84a909622c3a33ec543012d176e77a8e9e88f3017c33e843681e71b045aa9288812f03cc73b809709520acc23c8e9e81e73abc04b84a901e635fc2578b0e81e7025c25486110c2a4b0474f84ad0a7a3b0a04bc0971cee03cc29e8ec30a563aec2688eaf0c2218549608e9f0b1e184430a8ccd0c1e336c26c84fb1d1611bc65540f3812e39dc079842f1d1635fc3098237047a184430a84750a7a14ac2a28ec31d7636ac10581dd0bb63a7c2c78bbd178210a45d445db88ea184430a84c5093e190ca2a44e58c22185426c858f177903ce04b8e771a9214f47618d7f0c1e08dc11e86150a8a36ac10581dd1d5e03d454b8a9b152a13ec20c8a92812f20547658667082e213445d883d0d82025c0798ef70dd9043623b858a81e7031c765883d0d82199c20b884710f6025c085851d02b2049428980f308160fec68a860f0e1a153c2df810d06361b9c095827f1d3e166427285db112b09343d8862110174c4c39c45db99c617fc5da44e58b7e183c30286150bf617f45e68bbf132209343d8862101ce4d8213fc4c9056504362df80c70d82199c20b884710f6042c28e870d02b2213445d88510fb2214c68a860525121bbc122874d0f5a04341c08738821b06a446788c9108608bc45888c70132139434b848c812f3b2c41e86c101e6199c20b884d117621443e38dab012e1bbc44a8cec812f22646d58ecb107a1b040798667082e213444f884710f6202c3da840b07f6031c0b98d150c1e184c30286110c2a0bec1bf86e70a823b0c2c785931d3e3bd41598e19021a176c0e58245012e147467c81050d5a34740a7409784be0564386851702fe1f6c44387bf0ab6025c02d87b2821b1c9c06381730c1e184c12687b10b1604346b5927a821b183c30980c702e61c9c2c584590f62093468a86050c2a1474004810d02fe1f6c3f187bf119e1ce4385870f08723a2c9938df9059e09fa44ccecb107a1b040798667082e213445d88510f8e1bac46a88958c2218542c785cb1d3e3bd415984cd0d3e129c70c8d7f011e2d94064483d81e63b2c3338417109a22ec423882510a2031c68a86130c0a184475d8409258e38b47c7859f8d861f6433383fb061e) (q (ReplayFast.packedGroup 6 0x340c0e580c501ea34a430d8cec9a07016477a8e03177e33b614d8e00977f184430a869f094e008c0098335104d2eee04d82b3095200ec02c8665177e214430c8bba977f184404d86150d3e129c011801b011e004c15984a904fe00ec02c87c7101203242a6829d03960a6c17d8bbf07de072c676814f032a35140f08d2e99db369c0f08d92977f363c696814f177b16040434bbb8c22026c30a869f094e008c04780130566131413f8059016a08dc11e8d971ce62eec3e288070a9a0a7414d82fb1a6638d40ca814f07de083a5ddc4a9007603240f08e4d07de0a6c71a4b5585860c7c2a64b45822e053a45ec4d908f1226620b85f78bee03223f2c42f1b891e8e23588d28edf198c30c463380760baa30dc19501050bae01e8dc08137026c2a082ea8c33104c2edc46b08ba119c740882b1a79165633d8679087336c49938dc485d7026c02c8d9d0c32025421c853d1b2e198c01e84b308ba104c42387b5104a214c6d084d9086e11e4246800900a6362431d86950d36362c15b8283072a0d241758d871b1a0d442ed4553833e162a21cc0591b321854309859482b71fac45286208137016430986150136056c6d38d9d0872154c6cc8595a64e20ac6c482971a3d154e6d78da71b2e198401e8d5f108e214c25a8095016a08dc11e820b0aa6122c26c8da08aa71864330803d1abe213445d88470f6a0ffc68186130c0a18442c785951b4a10249638d8d04c21b0c2a987290e561ff434b8483116a223c30d85570ab2117402e84368c37183c309861519d217145dd46198c26185433d86791b124c9c6cc45538d861bb41868d86887301642958da50b1e18446d085530b2e36642178d1f08da10e22cbc6110c2a118426c8cb48aa73684308861508de11d46cc88bd1a3d056e2a2815a887303d456d415b8c32026c02c852f11320fec331803d097a056c21c8e971d461b0420b88470aa61ff412d8dc88aa7184c30a867b0cf237bc9938e7c887312f401e80590cc614bc04a85530d3210e22a9c4bd007a3dfc42e841688730164331852f1a8220ac20b8e83108e214c24684d91d4d056e30c809b113212f401e80590cc60fec29780b50c1e181430886150c76154c6888e971d7e105c4238851109a1f1c45d889f0ede35040cb882b1d0611740ad805b00ba135475384d9199a333c5a585970b86186c3df92510fb6060a0adc52f10563a0c3da8e97012a3afc31e863b0c661ecc21c88b9020a056c2418b448edf14bc34cc29d1ba1154e02c86990aa634e414e8dc88aa7026c34c8ea31a1a186444c84bd007a01643318417109a22ec423887b0f6a18f431d863307f602d43028075032e1dbc3a98593105639f422e8b550d722ef428b85530aaa039c26a87a30b861bac39588b5045e186c74947a38c1e18146568b4f0afe3384397872b03021f943d14bbd8c7618cca634b55905639f40cb80751a1a183c3028615086610dc2aa805b09aa3a4c6678b4b0c3620de501817c9057184c30a88368edf12f401e8663082e213444f88bb10a21f1c423887b016a184430a949d0a3e389400581050ede1354666476f832e011c03a80b50c1e18443b7872f1c720cac26a8e93029e336c0e584ff01891a6630c809b113212f401e80590cc6105c42388530c1e184c3d480950b1e122c34c8ddd053a353c0cb8b550b161d144158b65852237f25aac4731d1e136475946998c76026c30c8899097a00f402c8663082e211c43d858f0a3e14640ad810510a6025424580c70d36213444f88bb10a21f1c34a80b50d322d145aa86eb0dda1dcc18c8b65053a34ac6978d290ede0e8400982ba96cb01643d48611033216043a28d2d08d6330a5aac72f16aa066414e8d2c96ab1cbc393860f0c26162c26a860f0c22336ca1d8b4c968b025405a860f0c2201d402381970ede1ca439784d519b62d34a02818109b21f6c443855a8edf1bac376876f05f6053c0e580c50bae2c7e27f80e127091a6631d809b0c32226425e803d00b2198c20b884710f6163c28f810f0a32056c0828853012a122c426889f117621443e386050d32011c0cb8b1f0dd61bb43b782fb029e072c06285d709fe03841278625114634143df4b1f832e183c30987270b1611cc6e28b0f89b2373234cc09b0c32226425e803d00b2198c20b858f012a213445d88510f8e183c30986110d32348c2358cc1163e1c9c3978b0f0b152c7e31d86eb1986160c2e88b1f16891a6604d8619113212f401e80590cc6105c423887b10921edc31984590d321a4a58fc07b01892c3e0cc8db88d33016439587290c76341434c48998a5e02d402c860f0c26399c73d8e6f096a163c44c87270e5e38d40cc858b161e2a5e54b8dc09627184c30a867b0cf237ac9938e60961f399c308861508e6398426a8e6b09b2333254bc059053a34ca34cc6970c0a1a6445a888f0b1e146428f815b2871226673d852f1cde016433088991c423704148829d053637ac6998e3500ca1b2246ac3ef1c69226636080c710f622fc376830d1b8120ae0238195102b0194044467d8c2618546fe93271d1d108e3098611084518b608b82f68c3318642978eb68c333a6c04d80591d8e18642a28e730966198420b88490f6e18b43938e730a763aac23386928c5b026c74d80591d8e18642a28e730966198420b88470f6a14ec68980b50c1e184c30286110c2a) (ReplayFast.packedGroup 6 0x37c423086351bde131415946358c22185426c858f095a32d4a168ccc83a307442958dea83a318d422c809707fa198c2ca8415109a22ec42887d9108e2094309861108124b1c6f182610a26186468386050a5214b46fb8dfd061e1b0c0e84635812e14ac6f586630b2a11742958deb0c26184420492c71bc61864307852d1bfa0c3c3619309267205cc94246198c26184408581091be616846f1459f804600540674595808636c2241c19f072510e626c8df0851310640694097812e0fc20ebc3210511074644b933926121bbc17381d103ae167c2e8936487e3184c30a8438812f025c14e87f8812f20ac740882b0c6a18647278dc50c6e025c1f88045105637b40328083010e186472786350b2a19342c492d6812f19f404d882b0c6a37b430c8e4f1b8a01942ca864d0c9609043d492d70e4e120c04b82bf1c120adc14183a107160d9a241c31707de120a04bc66501c6183c30a8be50a9a2fac40084fb012d19f641586350c32393c6e28637866e18da30cc82b0cfa0fc46e285950c9a199430c467d905637b403286350b2a193432580451b8a020c33281731afe045401f867d063a382415e927e8c33186433e868a8ddb067c1fb468b807e4a0233ec6130c220414085852719d919ee0928d7e8c7308043b246358b2a193c33e8635105618e231ac6130c221b043618ced258e18d231ccdc504b619f433085950c9a192c07186390cf6026c68f83f10846152c6768e7d08021ff434d81151c1119ee6e286371bda019433e8dc50c7220941918d99050518e66f68661108e22fc31c803f06460a6c241862b1cc2105433bc6910dd918e668f8ded0536354424146378536120a2cacb07274237b229dc045010d038e339867b0cf2038c29d87f9160e18dc68f85950c7218d418686768c7319cc33d86790a761fe431c88268cef151c33e4639960e356a31bc67b0cf214ec3fc80e30ce637b42ca830b062e18d469b84828c6b184c30a8cf481c719e433d867316ca038c589844f1bda18ac29d87f88c57067c23a8049102914ee14e8594889f184c30a846f089d0a260ef877301e5038e6cb80410cf219ec5b2836d1a1619dc31586350c6e18e433986130c0a1854345867d0bb61054423885110f61f641449327259220ac02987f91b3a378c777832d19da042c28f851d261204d43d981a902b2156c0bb853b01c64cba144cd97008218ac5b286790cf61a2c33e85db082a211c412836d0cee18d43398ded1b320a243fc8d9d1c461b4c19682f5003a0a2a6cec041082a211c43d882502124c241738175069e20cc296888f19da156c28e4d9986920d44711810905cd1a2e6cb80410d15342e30986151a164c9c683468b8c5618d43454d978cf219ec31586351a3e16542a380430cfa1a2e34586892671356e6f68d3780ca52b2693c03f026533d671193271bc533b630986151be64c9c741453b8c1e1854636853f0b8a14ea610c04501112d9633d8679104f120c14d85948ff3184c30a8d37264e349a241c6130c2a38dc9938de487e3184c30a83f0818b026c02c86130c2a031433d867907e20164062867b0cf219cc3fc8d1f0656045c0258483104e0cac3d3823d076e4e7c1a88b648907016433d86790ce6120c5b2cded2592019c13e40c580b21fe468f8d7f018a2d9402c835124b21934144829d1a9d22de269878b0c05120e1a892590ca60452062cd1f0332031213ec291053a349a062c7f91a3e0cac1b68eef1a3e045c13e80590cca35fc04d80c5116e120a13ecd1f013609f245bc1171dde1e9c11e8611009651940a7820304020edc3c682f70d7e194c32286b709a2308472a8401116d30863078613063e0af46108b1517ce2fac3b9876c916f199412d8e511c9a1a6c02188b698430c7c15e8bee8907096c3d386111ab6384c02586c1029e080c1008e150f1a380c18f877328ca120c70540c59a3e045c04d8237047a1a849ff9353057203141d0801319d9216e148805884fb09f42a28d6889070ffc30886150dde31f463888bf09061ff23fccd1f0656045c777836d1afe026c02c87a70c1e184c3088d551bba374402594651b9216543fc82a50d42029415d83a11b7a06640a782031baa1e342c78773184233d467e8b6105920564126817f0fc620722cac6130c2a16523fcc61128ca37246da869b04be19847778dd10d821004025832b022e1fe442d8d97104f08044134d978c2251946e4804b06561e9c11e83b7273e0d446d882971a46065404180671b8a22f46e64d8b8c2618540ec4d8984fa35a26bfc5471a3d35ae0cb930c9aa306549864d1f813601646a88d8705360a4414e8d8f1b12347c6a4c065008a34760cf80829a2b0d441794d138cde0134a29454b8c22185405384a685d7184430a84c72581031613e854b1ad1026e04d8ef50c320acc2628d8705d636d406286110c2a1a7c253801b0026348c0cb8082977712a430786150192072c5dd86b3184a13fc60d40c5856613142548059018a1f1c428876f1b81031606280f51b992efe16081e10191031615986110c2a1a7c253808f09520164a3880c50582072c6de8bbf053e36e2688c2210825343636086ec9a07008c0a74ced841e053a5ddc60f0c22172ca088c1e8c3300ec02c866501363bd4308861505661a7c25484c5094e004c047801b17760afc1618d8b1c0e383c30c88510f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbe0e381bd07cd3dae037856308a93da61d182f69def1eb437387349dd71c3c0ab92c49d971ec41268624966700445994ec383e6033a72dc04b1cb53afe3a688b09c7f004c71f40e781ce22fa75dc3a705753abe124880a9d3f4d2c3124e8f8852156a745c11705e93a0e10380d49cef044c0a74e5b8402053c01180ce823b0474293480b9016189272ac70f0e71393e98986249c8f02940694e3f803602125fec3c117f938b60ac93bc9c471b0c08482e89c4304d400580c891ab042446a4e1980360ae2553ca8b154e0f1c55b4e1387f649d2704c6cb2945380e30593f89c031984a474bbf81262efa6fec24928492d9e1258b669bf31d9c95a4df38a0e4efa67ac11f19e9254e124895296bf00f45af48018cc620026f8c0392979357e01e8d5e89cf03a42734def8bfa4ee26f2c66b1bc92f063918bc09bdb0f1ca1948db87f6236a6f5c61124c5379e04e8df89bcb010c2094de388c2119c87f47a38cc61e8a368c66b0da137862d184a49bb3019c23992f2996b17a465a4dab8e1e0d326d2c5e326fd32d62908d9c95df2bbc6608adb09fe32d26cec1bd0b712bbe577850709fa33aa577cafb09f62bba6ccc31706363c626cbc08106ea50326bbc2390466082a693c06b0485342e9268d0b15ce13f46674d0b8a0e13ec5714d079aee341c69384651a15341e6bb8d071ed611847b74d779b2e349c6bb8d0a9b2f341c7b44d779a4e11b49074d65a242118c8894d0b9a164882693c4691a4d356e22e84672219355e6ab845d08b6490a6abd23308ce48c269bcd3706160c8c8e04d37a12a0c3482a4d2f9a5e471419190589a5f0c34185909c9a4f11ac22f922e9a1711b423192129a0f341c7c2845d1ee9341e233845b1ef133d611e8f4099db098c202868325712f06296940e92a71714310495192a2254c32e45d98962163c06385d9113a21fa2d5c0af0b561292368c0430da12eee05282ba96cb094c1fb4b138492079a587c7b128152c1e01f832301e511f61fe87b50ffa11f4a5748d58d860b9a413c60f0c2233045d485d1198920563d8824d27d2508a401c323061e36da400c45d268919f630986110b9e171466a463b8c1e184c3088bb1178217045e144e58b862d4a247c32d05e90bae3698704825f04bc6bf82eb0a8619f446a42eb825e19f42968097046e08f4092848f0c7637046e882eb0a9237246e68dd5041a1654272463b824a04bc296809d012e08dc11e829d0c7620046998d2f05d6152469c8d3d1a8a08340ef84e49003150c6a48e34891f123c332803f0a5a150c7378e4d1ad2042c940467d8536123e2a18dc083a34b4c09a412f891e0a6c33e81d1012e11743318d55013600e4085841510a21f64400812f06f604d2400c53f10011a6608586cb06024c241ba82e6891f1a641f7848e900335540ee8dd4891f1a642a38d1f0082025c22e8663082a21443ec867d02160744205809d091e20042a581350a7e200c6b281dd1cb1200e9408d889003042c0208d551b7a152ca2b46999b7207446b0809b0072025c22e8663082a21443e3867d0216027414e92811a5a38c403286988d8f0e849d0864b26a51a6604d803904821ea4336878929661adc71e86991c020adc14183a106cd1a6625482bf012651c45dd853f1c8519f60e8809708ba198c2968d77013600e420a885110121a6471f809b0cc614b46e883ef1caa0c7416194a483a314b40e8867d0d330a6c6e8467d83a2027429686990c7738fc6a48d4083a335fc020809708ba198c20a884710f6214c08581d10c7614fc6ea463b8c2251946e4858f0962147c31d8b0f0911074633e8041012e1174331841510a21f64085840b013a0744363930902e618d20e8c29b053a027404b842703a234b2363c30b063a0a6c336809d008a01943638e311c3a18d43c486d3010e162438246c7853a027404b842703a119f66bf82fb012e1174331840b013a109c085930902e619f431a84768cfb183c30986ff0b1518d602293028c331ec4a0c448f865a123a2cacdd503be36f22a5c54b1b6e0c7470f454b86160c1c6de448f8da60d4417a801d050507466a485471a3e042c69181d102e6349c18e82b387de34ba0e8cd490e86183c309810c813b027468f809b1aae36c42978df30cca096c04b83fd01c60acc6fe86c103a215146f5845d0b2a1054423854110f61ff46fb86950a9637bc06280c71bc507460e88db0856702746bf41d18536379204ec0970c6a37ac22e85950cc6105442688bb10a21f640e88df3013a37dc29f8dfd0566123c1918db0891f1b04307861125121bbc21cc1cb0ed6180a159c0970c6a37ac22e85950cc61054423809d1bee07446f9853f1bfa1b0413f8def10a21f6442988250952134c6ab8df1297a025426c8de7091a1a5434d8de126a618641ca83a129a2378a04ec0970c6a37ac22e85950cc61054423887b10a607446f986191a0e10e404e82b31bdd027630786050c2218542c784b10a36336c28f8ccd195618ec36385810afe123c5a68cdd013a09343d884e08873025c31a8deb08ba16543318415108e21ec42981d11be61864254867d1bde163c28f863b0872122233ec1d11be618d46f58595012e11743318415108e214c43d88510f8e133425486191aae077431b8def1dea378440182bf1b6118de2c794e11efd18d60e88df30a8614f46fb8125012e) (ReplayFast.packedGroup 6 0x4ce2931c72324c53de63418f7887bb0f7496e44e18c1a138223ec67908f952661309498a7874dac9e1514da3ca453414890e4aa5f1ec4310552d9fba460415f90e4aa570a5414d90b0a2a7454c14890ecaa5312f425b8fdca29f453c8f3829121d1549e02284cb89964e2aa92c18b0485548e87d95219fda0afc8c85159a2b243d414892008bab175444e884a9fff12c47ff551f89723e9a8c6c2bf2319547691381db210d546e7d784ab1f5954667cf82c1213d544616182bd1f720a447e74fc9aa220af41618fc8aa2f482c8af829121f947ce8aa90ef052247caa8ad229052245a2843d01f206e0a448435505a206458c1489220a44f3efc7d482911ff145968b291070522489a988c0a7099a035a81dd30f2076078414e9506a07753dc988950f03b640ac147903a9e573caca82829d051e45baa89c08103053b6e76d845d1dc951be04f946eaa2342f41608fa89f730b0c15e8fb89c130e5c7044ed3857a3b4a994d32929693cae7958f1505223e32a87cfb5051e3f02a86c299051e454aa84d5091d9e542e1608f02aa133b4415f94fa9da33b441488ee4aa0f3ed414b8f9eaa0b44ac14b90b0a7d72244335804327d5540e333912ea157446c14b90aaa70322449c08de4a9ff0d1c1a883449eb3540c7ac8f171e020a547834f599eb20a6c1468f2c9eb353fc7ac5503aa060a7c14982992165540ea8190a3052e43aaa81c29d051e4542a80c3e119b153fe1488f1ea9fb442485382971e1553ee7a182911e3553e636086eea9ef53dc7b28f0905223c82a7bd4f721f60a5c85254f7851e0a748ae54f590ba12328cad4a70b1531068ca8c40a8f351e414b829d213d51e6864828f227546568ca8297053a42b28cad121051e45b279ed1951e6e3d0c2338f3ca32b46542369478a9e753cc7b28f5d08ce3d82a79d4f308da11ac8f754f3a3e611a490054f180824af2a77c3db076d485690a858aa39f476c2338461239d2c4e0d485c516253ff622f8ffca8f311a48cb46fb8df61d1297ad31928f24bd22abc70d0aad53b633682eaa3bf12cc8ef4e4f8f62393c58754eb9b56087c1ce54e98ba62b9a561cac309f62afaa73d287294d53960a58210a5271eb494952c58c161c3496253c9824a05fa92dd25b2791538e2f8878ca9c30f342605095863a4252a6fc8c10ee9188e9198622a9bb1ec4386880aa9b72b5c6858ad4a9ab093c3d8850710153abe3d884fb1d5d49363d8807d0a0e37cc113924c95eb13ec57a54d387822e7aa61c20f0a82082227ac4f5298628f42808a4ca72717449c954d185b63232a67c24d24e947068e083052245533687a91af061a480aa41d4830b79531e62e8c590b86315aa61c4fb09ee28ea27aca5514be13d452254c18ba6172c66d54bd8146028412154ad8022004c07754ab80d6114a98ac2db262952a60568242a94b057ca4954a3a0e212b483b53798f5a1734310525ba4b64de2260c74d0b9606a42604c638b9a170c63154938b8a06a4476415b8ba2056c6fe4d9d8bd23672a47c91506f224024d3c9a9134e1972a46c27328514d2e28394369aaf355c9a552e7849e13fc31244c183ce1304973548597ca13dc5f1547f86ce0d940b58286a8f3070c15c52318f5e04ac2e89230a8e32fd4476544d8f5a5132a35c12503c95136124944ca8c74d2431054578096053aa29c5fd04214c4e9898736a89b0f34a265231848a188445388a50fbe1fac918817ea89b174437394330c4130e61258c38a887006401380d69b3b148c6ce49a1881210144d994a713411b7613384090dba19724dfc937127219724ddc9bd137e19723c7c9b91376197239dd11308be442239bc73b0f1e1cdaa1cc0ef048550de55684fb155150ce45388a51196230439a879525cd50960619418a823504428084fb19a5504665884f71975503e11c856a9b2f055c6cb529fa53e5032a02c74d03521de426081e6a7f31d3c1cd53f780ea50da9c9d39326f106160618184a7534ea42c553e982ae1ebc9de51dba3ca476c22e91d2a42b14ac2b54d579aae48a42309214a7a709145bd53a98a42529a99cc5ed275130e603e93388e931d240bd4c37a8f21cd2218c609086130d661a8c3709f230e261ac4ff0a0a30d29e5c7b10c49467e05f8b70a32b467c235919482df05bc1b553bf84b24fda0eac2450f5a17449c981d4a77302fc802443187d610c298dd31b0c454c0e1c587449a5f34bc98193b9225d34de69b9123204a0c3c8695009a00e1cbc80453b9861e0c8c86c53ab88b644229d3c3d707c20bda9cfc78f1d1d4e166ad9120a673056499c9365a53e060a9b0c1250a9d4d2e6ab92229ab7356c881533982b2156a997c2ed01b94c260ab8daa98df04ac637455b88521c342ad5267849a499a981cd2f205531be1228c6f02fd4bee9938476a4cf499ca0b52f388d6119487f52d79e22440c2359120830b04ac0c252c78086105a089c11302e14ad638783790e71280e501817ea50b047c12152818e1e055c93c527f8a42162a93bc10b0a3949d63d89273830649dc39a526382de0da2926c24f0c4a48ce3e780fa9ed349cca144215905e0d3a0f6c11f1ed107ae0d48c4f26d106160f5821503d906060c28217030148c610f81e6a45f0c8c36842218442103a909c7450b15483e2c585290ad53e3e18790169d87028c7614f7f838e0ee27bcc071050d)) (q (ReplayFast.packedGroup 6 0x143e30686090c0e1ffc40387b510ee51842878e5f01ea03046988473233e30146d28c02966f12a459b8e831c952cde6df84a9166e34c4306860901aa4a6c101808f014e02946ca8e651c0a00fc34d88ad251e124259bcdbf053a39d2313c5191a4204146d6938b1c96189c6068d668c4f4e2c7258dbf1cea36b4320860d0c1218143038b550ffe201c3da885310ee518475e850b1cbe399407a84c91a6211cc6538cad19563dac2758627166d30366df864309a615d415e81151c0915d63058607181a2ffc2ba8c10a71736fc73a8d858536361228ccd211cea348473881050a3212a425d84ad1ace39940538dbf25364db614e8d308997012c2654d8587de38ca28ccdad0c1a182430586071b0a39b436085192ad221f26c2cdad1ce24db49db8dad2716518472f855d1b0a373a9c5cdad2716359c304860710b2227c2eb94db83ba14bc6ca53b78c1a181c654855d1cbe21cea30885710e614229c5c4cd28ca1484654536d9b5a39949b68d6709aa3af4654885f0aba2154a308e5ea6db39946df86430a5e365408a8e051e9700fc3068609013e122c4338809053622b471983ef1c953a860538e418096034a6fac4cd1baf029c0694d21820a375c6908df49b0b124c6c24df59d4212e425b8dd31af20a6c14e8e410522350c6a48df49d8b010c74294610f6a384a750cdad0cbe3a7630686071095373e304860b0c0e32f42bc8cf29b0b18343058607196615e46744ca98c16181c654857919ad34860828dad0cbe3a74690803d1cf2373a690ce9d020a36b432f8d531d4239e444d803700822204426840f095212ac6908d851b8e080c6a64ea19d3a373e2948dce9097212c2844e9d9bae04146d68ec52aa612ac254865f008639e43218f4b01aa072c1018ea10086183410e822b045a181c20a885110921f644388e9d05360a7428793b701f13d2e32f80431cf23b262948d749d8b36b425c95529d7b183430495669d43366ca2f8da29d3b0c8c0014e458c1a181c2d18e9d095655444694dd7820a36b432f8dd7008639e4aa984b7097212ac7224e79882a4db444d4e458c8635f47608e9d28be3ae2425c84b081d36b632f86410c12182c22c8dad08d2119c22d8d471d12019ca2d855d1d721b0428c8881109a39e430586c10c12146444287d902e6065c0cf8da91c8a01047a54e79984202146be802f0972105a6d6c4591cea118472f846d1a621904a2d855d1cda197c6df86c10c12182c28c887b117e19dc6c0cdd91b2919de19186769a9b01149c5489b8d821824305851882331b04304860b0231146e053802c823321ec28c4105820a116408c8ec91cf104666a68105913604146d686090c16046473c8041097212dc2558d811d8a3a8434f945f1d7a042c28d8881109a536c20a411982323b26337889b095249f429e8d8109763b1208ccec9020a36b42958ebd2a4e0462ab6c66f08ea5152a93d46d1bf54c4605080a709e1226ea938e79020a36b4764889b10de21d43da956d26223602ab6c1191a25226e44d860d0c0e1422ab5c19f01115186306860b28c1549e44d860d0c0e5544a93556990e21422ab3c0950915549e0828dad1136010420994db8cc63b22a28d36d1bf5226e44d8e791a9b119c764489b913635342368ec8913711640828dad0092226a988c6090c0e220444f8dfb1d7a14c47628e8d83ba175a6fdc6090c16042c28d489b8c1a1824303866f1a2610946c084cf098a3b1475081dd012a175c24588531135376e26880d48233182c23a846f1a9a51447464105a9b618343058ddb0cd6549c6a69567020a3a3402b84350f6a211c08c88d2899708049884105820a046625584cb1d4104166ed95271a9a0a3c6fd8071080a098cab3860d0c12181c6f288471092214c43d88710a1603d46c0804b020a00b404780a709163a82082c6090c16041408c851b1d79132e25c84b71b023b1402584caaa4f55a4ab584b92a4e3602ab5c0471bb6379442387b5032e020c306860b00a6019c21a8e8caa4f12dc2558ec51d42080ca9355538c1a181caa9556988b6376474644cb8406132aab3c46929b7151473c42e78d960b9a9acd35927f92b5ea6d8ad7195a13fc65355658bc24d7aab0c7190f55325e125807b192d52c605894b0aabf01c4ab055598c5208d427952f3802e00940695053aab20c8c1869052a327464c8cb84651e6d467e060919e8e77557c979873aaac72cb403d8abeaac31a0c229555f9e2e3c2c22e8f0caabb020403f8a82aab730245f086e7180d556680f830f21a1555e9ea82f2a89719a4a254b0b80f62c2aa9ec6d92a79555638d87ab0db215aaaa9cde52aa3212c284554f968601ec56a484b90e6212aaa6c6cf2a971b343d55549848e0f3c05e81e891b31af413988d8aa8f1c5c38a865caa8b0e3caa046f1a6561c543788744aa871c3439c554187be2d929e8c24b27a13e3e7c790b6aa7f1d643d5875b256154f636a87aaaa7709a4166553987b25002a9bc67f0f552b2e40f8acaa47748ec924858f248d54d60b281a0a9df53bc276553382860832a98c08700c2019c27954ef88aa01ac27851db80ce021a0f5c247079e02f40f548e58d22239209bc3df071a2d92098c12f00b1000e09b8003026146e608581092371473e8ed91cf23b2116c8ee4b078cd22c1a99cc75d29dd4c261bc93089b3b1d7c6ce52dd8eb6) (ReplayFast.packedGroup 6 0x3b0443c8e75096e21da43cc84b0986122408c88791afa15bc93e48798c1a181c261843509123b0425d8ccf0c12336c24d8a531096101c08c86051a4121de2b985710ade2d3c67085a3195921d63348773063e53e2425c8750986212c303860b10ea12242f0c5810afe2d6c67b83810c16181c2f0807b15f121d621a935e8aeb182c306850315d9130e26184930aea10d4305860d0c0e4d7c67445758ada15d426184930c1a181c2b88cee8aeb15bc261856d0912181c249860d196e15cc2d18b56898710d4261856d0ae921ce744845b1ce9217e3338d5e8aeb18243038575086a130c24485730ade2d74303860919f633042d1c08110e515d621a857109871824305860726be33ca21ac6090c16181c26184350aea17bc67945758c1a182c30385df092633a221ac489020a15d442f85a3086921ce1c085e0886b21bc22c860d0c163a2475c887308ea39d43338e791136000421a48739d7221bc74484590c1a182c6a38057113610d6a36843490df116423784731a8e39d475c80370cce39e242fc57508b2130c6e7484b8c16181c4258cd68aeb130c304860b0c0e15d466b85dd19a915d6261860b0c0e15d42ee884b997e140c57c46778c0a54da2bac4c30c12182c65e850f8a062bda261c48902321a7c287857509861294009856f084a39d2261c5750912130c73a45758a1e14a434f85410ae917863ce821d04561e4c93c450b8c1a1824303850a8aeb12240828eb91b52226c440884d251a12a425c92b11af914962348d468a1f0414292889b110221342f485410912143c2f286671b5201049468e79097211a46be8d4d1a8d14962d184891d71143e244853d1ce9142e2b68cea891315d428781050c12182c303850b099a1784244845908c211b472f8d31080a011403386771cda157443c81d90ca213c40508085005a15f42928cf28cef11b469884610cee397a244c50f095215d428585e1099a04142448e650c1a181c08a8e05092255a442f4489899a3994254860d0c121a5435084891c0a218c440889b1cda14bc6ca8f4b1b7d178625481050cc21834303884a8a17143c2ba850b09aa12a408285e11ace399475e88631102226c2948e6c8bc3143c2ba850b09aa12a4082866108ce103c423887b11363b2423385e11105142e28784a9020a198430686070a16212e233884a8a1704142878575099212a430486071ace39c44398e5f10ee34c4285886f10ea21ec44f889b0bae536c73648738c1a181c230887290ef132473884a90c12181c43b8e6d113621fc44e85d703ba360243bc06708e6182430586070aba21e40ec864d092633cc293857d002a02122bac50f0952134426784c50aea0412285c60d0c0e142a2bac6090c0e1514295857510fe226c6ba8eb51d2a368c75e81dd10c6227c2eb45758c1a182443085751ada122c248808f27fa35622bac89d10c218243038ebd1d323a346cd450b88da142a287cc030aea143a42ec69d0d3e16d236ac69f0cb915d608c81050aea1b54024853d1a860a746e946d5884a11bc29e852b1d0a303475a4575820a0464304860b0c0e16fc2ba842508de11d42bc852b0ade335c67984bb286a328442e889b10fa2154a3086d5053a370a42ec60b0c0e30ec6ba93ff1c221b5e1538c1c8aeb0414026857511361b5c25d852b1ae91b5e3038ca9083e15b465645758092013408c887d10aa51842ba86d590ee11bc69a457590fa21c43068607053a354c25d850b81ea142a287cc030aea143a2f0c03d1d7a21742094575820a198408c8575097212dc25585e10daa3a6433086d7110714a474a46d79cf2010c6e346d58cc21814203869f28ca1adc6eb8017005e39e4a9f86d528be54f46e9865d0cfe3b1236ac5e71d6917863028d6d1af21a7c35b876b0f161e0c6b185e116aa1eac35f86d50dae35d46ae830911361bbc44188c28bc318143d5867f0e3e178427980ab0bce12922f0c60d0c16181c24f85e119d12d5620393050cba356401282671bc2354c6ae8d7500860af4704487988e651722bac1050cc23a72287cc031a2e327c6b38dbf0a1e21e44048b548a1f36fc5aa928f02322d5469f8e4b0586143c2ba4d3f9a7e381424882bf1cca15d434f84bb0d6e1e2c7384d3f8c1a181c69f4b5596aa041269fd4bf1ce212ec2844b5596aa36147254c9f823218142bc8c9f0d6e03546d692f31a7e101ca3280a71bd64a6ca9e93ad08ed34fe96e8d3f09d936b630686090c0e4adc96e8cea89231834304809f0d36124264fc60d0c121a5434e869f0d423994702809f0922217c42a887128c2397c06a8d3f1cca4b7464f4d3f8c1a1824305860719e610ec6754c9f8c1a181c28484ad1ce23a0c72594011a7e10ec60c8cf1078a327a69fc60b0c0e328460e83c519f1348635b875b0f561c6ca5b4d179b7e4db46df829b276a38ca606d46110b2220444d4c0388ce118408c845908da21dc72f8d31020a19dc736945d0d0637a41488dbe8cef019c22c86c1113621ec45f86771bb2365459b956b1c652cde18d8e008cef226c43d88bf0d8219840238d950cee36fa43bc42524fa515468b804f10ed0466337811890ef14ac69f4627809211c48ed451989d652aa08cc1051a4214643138dad1cea36fc59b8d67095e39949c58e4b16aa1ffc3da94611cbe21dc7368dbf1cea392c5aa81190ffd21de2d1855d1b9d))) (q (q (ReplayFast.packedGroup 6 0x1d7c739804307420164098805f0f76385415f85371af6526c3cc47bb874204c402f80590f261d7c73980431dea1e6674d8eab095613643b7929d11711e4e3af8e730eef176c02c475f8a860e861d086779c2a0af415f8e591af6385430894651d361a6c04f8eab0c26185433b8df7264e3a1c26c884b008a019404384590dfa11d473946fd895653d46f24677851a0fbc72143a19d8e19dc3348ef51d361d7c3bb867106461e4c6bd80950d420e847398b5f108e20943cc82b70df90e863508323007e19c477a8e9b07fe19dc12d82410c261ea430a885b1bee4c9c15b93fd1d0e0e843cc801b10520a0c3dd836700ae18ac6a24799872a0e841748e2a8f273b1c3bb83230ce21d7c33b80a50f2638ac3cc882505d20e5415a4799822a0c8c3e980a50c961e646fb93a1109735143cec29d00b11e6601f8671051e351494c93f08f270294a6c47778ebe01646d3809b1af60804052829d27e235123afce5905864ffc6bd46fd90b637da29bc2bd0a6d19c608581090ce11b5e02c829b053a0a447218d450262027476386770daa0c8ca25869127d618ac73946d59aa2369a33bc6c30d8219c67158eef1d6d177e3c387891fd515d6360851e8abb0fbc867452586e60b6c3a787ad0dce149446b87768a4b20bc41a94ea8a371744124937084ab06f412a85e30419142e37e86f30cb9089612492ba820b182c304860d044a04142858ce6820b041428d85df26bd146e082856d0af20894306860b196615d46654105844a1834303860b19d215bc08241c1838a0702115c0450a350416338860b0c0e18341128ce9020a1b7c3ce821d04561e4c65b955f0aba15cc2b88b5719de149403a927306da0de49318c8e8ce3181c112860d0c1633a42b98607044a18343388cb70c1633a408286df0f3a0874115879316ae19dc677854317821d7c36b8c8e8cef181c112860d0c1615c467445e18c16181c30685e08ce3181c112860d0c1617862b78ce88abb150c082450f8f121ada244cc4f0ef110d624484f2844b290c112850f020a18243028607086a29bc2ae85e1088e55342d145e18c12181c2878435044a041436f879d043a08ac3c98bc11922178437b86f30ade15cc63c8cfb19822d741b985430ebe49ca2f0c50f044a10d430486070bc215745378a71020a13cc11f8afb0ce233042818cdb092a197438f941a8ce315bc11245e1820a182430386710bc215bc660455d89da19dc08286052a96181c21a850f0c12089421d8cc1088e29bc538810515f6140c66d866d0ab919de28786070c1210d45378a71044a041436784ed088e19b44254435844a19dc29084348cef089428784930cee08ec9ba886e8cef124c24d8225020a1b5433b86cf0eb61e64533c6490d6d1e662d181048cef089430287ab0ac213ca112c50f020a1824305860719e629a453382250f3233e437a875b0e02319c24d865d16b619dc2794b5b8c0e182c28781050f3233e43048cf3044a2bb63ad823b0a5a16e23ccc76b044a143c303860b14ce29a43048cf3020a19b43cc8bc31b3a06f457b8b5b15da192c082866d0d6d2d6e30486070c1633cc11a84f324ba2be421e8cd70a0632fa5aac38b16c92bde261865d093616ea576cdef27851e66082876b044a143c303860b03961e645768b5515ee0f9a5aac60b0c0e182467981051cae174c66b84930a5a10d257bc1cb0c16181c19b8c1d15ee335c2e980c301aa35e257bc60b0c0e3074650860919e649742498c3b01d613b415382b51ef2377c6d9828d1bfd2bb6303860b020a143c3048cf30ed62bb4336822514ce29a49ca93970936204c32e42258a1e181c305860919e6179c2f48cf9178608943ccc3cf18390896082850f0c0e182c3048cf30bce17a45e185e519ae33e42df86df0f3208943c9877911be1fc4a208af895db1814aa64a438a7e0412441c383259921e60e38767076921de1c8887384ae0fda3afc46908c6397a292c75f0a4a39d2437c23f0c0a1eac4398405088e10ec082860710de19b426148738ad616bc276486f94a6290c28189288ec70db41fb475f88ce11b469846d786f249ca36ac44709e51786439846708c2397a2d1c4070cda1b520e0c1c100591576355865c8a471a7c2524489847e15aa21acc5b0b6d04660e392fc820b143c21a860d0c16181c0828523023233a467885210bce52ea08cc50f0912182c30381190bc21b5a08cc5730ae2046421a850f0ade148c082860724fe13c4276823b080a16dc3af85e714f1148e28784890c12182c3038cf30ade1572082c50f0912182430381050ade148c2aeccc10ae615c45ae85a319f5148e28781050ade122430686070a4632dc2b9857116ae168c6774523823210d428781050ade181c27884ed047610142ae875f0b6e290c49485e50a06294a082c50f020a182c30386d70afe33dc372860b0c0e143c36b8a670c1a33a43048cf314d210d42448119020a13c4276823b08de10f443787630a4616ec425c69d0cb91b5e30586070a1e10d43068ce9187618246798489197e13c427680eb01da2be422a85030c96335c2f2939519420aec36b8e168a1f15e4287476388b21224082847310de39d47228d468a1f15b49af85dd0c12182c65e850f0bde3352287c60b0c12143a3afc4ed09e21574223823b0b7a130e3af87630cb910d6425856d1096130c21a84890c0e) (ReplayFast.packedGroup 6 0x8c40d187470dbe3b041dd87af07ee0e0c70886590c8e19543278963137e3854a384d918dbe3a746c84eb79b8e0ec274ec7af0c2e181c2028407081217446ca8935131e04649b585b5049a25cc0d1823904761e943a383e909de15ac4c0898302b21c344b38dc38d7a51a26c8c7af080e10240ea83cf1d6e24d408c8ec683ab101c2048ec10e8e1d342da8a73130e07544aa4d6d82aa1b7c32386551ce204946c88f4b1ada170c4ee83df1a36084411d81bb016a28ac6e182a71ace35d452e4d91824a1ebc6c88621049e09344804d919ada1ebc45288c11a3606ec74e41558dbe14fc0aa8d6d029636447648eb89e9735b42e189b69d9335b401386551d92170c4ee83df1a3606ec51582a705724102769ca65294e284a764c3df20ed36466b687af0dbe3b241e28d1b037628ac6c889469d9335b436f8eb98f5e196432386550c9e26fc4db8d91849a1d342e18ec482ab1b7c30b82fb0812151c6c883bb06620cdc75c8db3212e415c0888ec10e9a532c0aa4ec18a364dc412689349d731ebc202840708124dac2da82390f4a1d1c2b583670a36260c4b78935131e05643868379049a30da6c8c7af0c2e101420384091d7241c48378d9120ea41dc2e88d95126a4dac2da824d034608e411d87a50e8e15ac277898309c2260275cc7af0dbe185c75c8db31d8224d4763c987049a1d34762c62129be2292760c7af0dbe09241e78621114a23043ba874d136d3ae63d78405080e102408c936b0b6a08c411c87a50ad63b041e38935131e3ae44c14ec18f5e28cc4a38a291d731c340ac824d0ec630da75bc3cf078a25ca0b2c25713ca196401593231d6a286c0b2838906c64e9c1fb4eb586de5232755c5c504921ebca0248118d962042750c6550952191c35b4e9d8eea1d3c3a68a2a9d370fb44f04e9981be275274ac5f313013a262fd894c9d0f17cc4bb4e85828e0e3419e4e799cf217f42ff8a589cf325fc2fd89949ceb43b48c482bf1fc939ce1f689c69ce317f435b4e6d847a1eaa732c71906c92046088839705d2204496f4b5f90a6211c5af4e5f83760ec272cc66b16bd395e282824f2466187a722ce45138d395632386550d6d392e3d794929c8b037c4884e438f5e056a719c5bf0b9a170453e8da314e538ae2c794589c33287ca538a6c9b8716fc2e885c31b85385e05e93ce9c2b26bc07489989c230fac1f689ca9c13179c6d14e05849e03fa700c5fd09a937fe202840709d937de1249293114a23042e887af26d136ce6ca8db3132937ae2f48d6c9bd3323c63a4de186b20a2a6efc407081206a40d389b702322692510c4070812288408c8a409bb3541c14e950e9baf1014204815702b2375650b8dd3a94e29a26e3c23107ed370e4828d6d124d2c461298b109b6736cc53d4dbf92de529c4c14db38b8a29d26d6c7d1020136a61c792cc9b4f3b5c7698ece9b47101c20494ba9b37141427c8a5e9b2b36542e585d114e136564c585c3130d07a605f81e89b0b08042a74d818296153a6bed39b004e100c00c84071af7033c26a45e38bc635b26bcc239046608326bac405080e13ba6b6c1bd26d5359e9f7937315b10cce06e875d06661e326b1c71906ca4cb4a3f4d5d834e09243d88953114e228c45288cb106a1fac95681e706020c3ca05413b836e04ec1064d1b84a6346a6acc2512805354e25486d09aa3354418f8c749aa33544816830920313546183832121b535363c187aa9a8f3dbc1d592d09a8b0e2498b42158e1e0852112c1a70b9e0f0c06182249a8702bc2534d3f8b5e153a3ddd0530f7534d634e87aa9a63055c1bc940c9a4352f4a1c4d178c8651ca67cc4b9007a104a67bc20128ad33ce266947699df40ac18390d899d71b0c1744ce79f6a077481541d1808212f40e8841299af01040ef841119ab04240e84cbf82b24d94a1e4cbd8702056494f943c996f093c9e54cb3a686000a654cca900fe02045404ca9955201ec58d416f8e4605ba3ddc7bb2215328612b9534993f467c55446a78d4616a425240b181621a9c15c4c918fae000a647c30d063e0c8c8284c7598ea0c2c18e91b498eb41ec182905a98b7055ca3e930883d3069c1e381e8889311242794c4fa9ce4a4261dc61327ad30761c1828a981b4f5417c4c0389661042317c66929890866085868b063a18bca6b4103a966045207ec0fd0432040a5fec3eb02ae1fd21cec79507392f0e3d894a485270a4c14b873897830a14141864b1c3114961e085248bdb06f496e85ed041a083c5aec4cd1d412d6e15a80a929512d5e1de82a7217529be13988e494cf0dec1c081aa94870f2c5fe494d929a252c01642e782220b9a469c8d318ea445a469c4af09724402089c113048521be32b8a669097212c7ec8fdd09563f6a425c84b23a612bc8e8484b8972477a405c83d09a91eee82991bd061642223ccc66b0cca47623c9c6632a051d7e26c86fc8daf059c94286d58e320d9a10bc03903b6032210ac7b10d220ddc1398e551016232410b82148cef103c99b8e0087430e846ea467187de0832300c25f01261eca1d0c3a100b21b5c14e8291053600fc6a28df70daa390a29bc60111a50e8612d83a10ebe39cc1fd80430cd61e4c3cc8d450a6e3a6c33b8d7b01360254259867111a64e1c02a81308cef4ffc33b453787423bd470a82bf0a6e526c6bd47998f3220ac74347998f26)) (q (ReplayFast.packedGroup 6 0x5d20adc5d10f5e092431088a70fbe1014204838102fe1db40ab8ed282a70f1c98e410d8ba21ebc1248621114a1fac2018405080e102408c85e50a9e4dac2da8125034608c411c87a503ce15ac1dd83c714520fdc1b6876c820f17443d7824926a901de3a685d10f5e092431088a5118201dc1e7877a80ef17443d781a91212092431088af0c0e26641f680df11da2ff40ac89a0801b03cc00285d10f5e092431088a50fd605540158021004e0064006894d020e25543a681a900ee0434589407780ee04361e7893880ef1ebc124807702b5041e2018407081204642f289470a9e0f1c0d3812503cd01de2e887af0492188445288c103b61dea006c5d10f5e092431088a50fd6072c30b8403080e1024254890103d202fc4a3811912aa180c0d4946b0a9d001607987af02aa00ac0108027080600642048005126a052c2a785bf0bfa17a44a689551bfe253c27b861d114621ac273893c800b03cc3d781550c0e100c204824d000a263c0a5854f0b7e17f42f4862114ae29cc45388a30fbe21ac0068a6b0ade291c03b8a611aea101420494a71436055c1f580db046a1efc49681b316ce28cc1ec876280ef140427389e4801b09343d786211146229c3ef8159001a1e7c3898a1b049a181c4f2892d01be1efc0d98a3307b20bb41a0836d260e5032006c6170aa2162c3d78621114e222c20284070ab2145400684ed14c1003622c82fb09ee11ec201840724724234a789216800b093407987af02aa185c3038403080a101c20480050fb61f7c44388a71d9618842df854f029636fc6ca811926d616d4276897304721e944c094450ad61374a1e8982800b093407987af02aa185c17d83f908061014203840900ee529c1c0810d0296153c2c585bf0bfa17a422c8621114e228c4658893000a1c24385870d11f6293c532800d0e6e1b940a9940d02fe00cc08387d30faa1ed43fe884d08fe1054a27920c820f04d494481ad26a100363ca824d0f5e188445288c10e521dd2002c24d0f5e188445388cb1116101420494a70806101c39c8107000a003412e826111fa23ec47b81590eda50f4a0681350fa61f543da884d295e236c23d91b722c20d448e841078f5e093431088a711961cd437286e10e72228c449888b07f206bc3cb867502a650340bf80330362508c5278a6526a21674083847f26ee04d20d8c0330cea042c94487d30f6a21ec3fe851d0d7252bca1e415387f2087c0ac8153149e29949a893a30a3a11fca1f41af8f5e093431088a711961ce439a88a31126222c45586070362088c0d78183045205640e74223849a1ebc31088a30c0e05fc3b68229039f3afc53241b1a84629943a69351044622d20d7c0330dc2229c44588ab07f2100c203810b25121f4c3ea87b510f621342ba851d11b61d34a1e88b500ae52bc73184850f65043630b8403080a260c0ac940d00ea043203bc381049a1ebc30383f90806101420481af0a9e16fc31088a71146232c03b88931a62060c4b788f502a2087c114815902a617f42f48a11141e284c2b5874d27464d4438388b108fe06c439a87390cea1474372943e835f04940a5817f02ae25ba03bc7af106201dc34392b480ef1ebc03b81b11116093417d8403081225bc47a814b0a9e16fc2fe8621141e229443481af021600cc09a87d30faa1ed443d884d0a3a50f4587954310021b94a57847d09ee12fa0d8c6c50dc21cd20d7c76d142215bc506807d122901de418888b049a0bec20184050812508c03b817f02ae25bc508814b0ade420c845845f141901de12687af07f2100c20481250066153c2df862111461a3408381350fa620940d781cf036606c447888f514221ecc2b78077141923c6387930919d61cd20d7c3f9080e102408c85e912e623c44b781af130a505a346c8930b7e4d440e785e91b7e25bc39c8687852e505a0e7c403080a10245328a130ade4ad4520846508d64842079c15512be29f412687b1039e16fc31088a711461f7c4458831119636444ca8e790bd229d46b6899502960bec0d98a3707b21a1c536942301e6287c0bac2ed07060d02079c1d50f6209341bc8d31256a05d40bf80330cc203ca343c1b3035a1ec41fc8403080a101c20494a70ade287c5258379261234c495a868d0d0e05d4361949908ca11ac23f920c9b23101c2048d910352069c53a8119146d36464af824d14fa1ec40e785bf0c42228c6b6c95f03aa093430389e907da1efc06f8930839f257c0ea8a7d049a055420184090a9e04940e78d53914e1f7c486c38102fd0756202840902b2055c70c41cf8f6207520aac6df02aa257c53e87b1039e07564988dff25ce298a0e7c8a711960e040bac7b1080a102439a8b0f0e1e38620aac1551ada14fc6c88617080e10246e185b51b6636444b18d910dbe075449c83bb0f5e073c97f8175049a188445387df1aa62794486838100f6060a6a9c3ed25fe05d447680db01be03a46ba892282eb049417d8027080600640ba930f1eda03446a98f149b87185c6e1936b1b6624e432c86470caa193c70a89ba9d3b037c07c4e158f5e1b7c1268621114e232c70a83810e693856386870f134136fe20284090e1a1c3c6df4dc38e8e1e943d78607080a101c20481a3047208ec2b584ef1c2a174449a898f12ce260c4c0824d07da05643868dc29c2b1014203823b09de1e9420482390ad6) (q (ReplayFast.packedGroup 6 0x257c1bf86590e0a101c204839304d204b486590c521820fbc85d83bd064228dc80b81190a8229d42c790c6825b281c0138655057227a400c895f00560a9c51b812d029e0f5412981bb28020ec43d38353045210b2096c409080e27a41538a37023229d420294a714da182c134932303aa191c32a84030a9e04b4111812b1ce22652111c3ed080e10248119015204e16641678a02825b09341228a7b0be62652007c0270caa0ae408389e90c8e00145038a7d0362257c1bf88ff0cb21c141fc8405080e1024991826921da438c85c90e721461ba437182a705560aa413a827704e628dc3fd8a1f0232529c53a8a6d0b1e145c874800f0a8204b480d41b1800a041c5038a7d06fa15cc536857d0b0229ec52586910445056e283892c8113022468341078806196432380050e0a102400c8107005610ac0a7854f081a06c41b684851caa17bc0ad8a77035648c44c7415b8806196432380050e0a102400c8107005610ac0a7854f081a39542f785e502b625ac4fd8df713fd056e3d681b106da100c32c8647000a1c142048019020e00ac215814f0a9e16fc20686e7097e1df446e88cb1dee1e54760815a897f191c00286590e0a100c20285790bde3a846ab8a3a890b100c32c8647000a1c142048019020e00ac215814f0a9e009c010895b128224d4a2689570bde3a844a641b1885600642048005080619643238705020e00ac0a7854f0caa1adc2f781b088fb299c4ad837d128106c6201840508124bfc0d88477232910ae129847d08560fda23ec36d07de11f2215c6590c8e0014382842b080610241038d8488fb37ac002840d020e11f44a089fb1caa17f4488939b13fe4bfc2e1807b1ec511f623e8647000a103432a86590e0a121437386b71bd629cc2fe84bf273229da25fc5c304d243e2242c26921f911f66f58005081a041c32c86470e0a195432784070812267449c89bb136e1eb4373920523f6163c90494330be617f43c789ad049a4de2216c6470857195420184071c021ada206c6590056009c32a83bb057210344ce83c5079e27bc4b581bb2802094c1d887a705ea2d941a994c304530084114440d804e195415c83bb0cb200ac01083cd07960f044b189a504a606eca0094c307621e9c17a8b6506a608a66ff8d20820f0014114840d079a0f2c0838962881b009c32a82b907761964015899d078a0f3c4f7896b03760ec417a838916c908a6114801900422ef2114c22906834c8c7ac41b18042193c0d842298042193c1c4828b03d30fbca7b41b185163d62083c6590c8e001438281430caa100c2048e710a9d0016002857d000a041c0d88581149506c60838a7d000a15cc536870d0362051c12b81e884471c34a6a893083d31a4422c8021003224c404394d524da0ddc50f4107820e04dc0024107800a041c0f4858112ed087e6ff898083d31164010801926460e340438f58820f001408383bb04ae0e341fb4107800a051c2b981b10b0207a42e887af049218844518835114e232c1118107043e29ca111c4030812153c32386550bca1ada10fca6514821c34348873906da0d0c1a382d907a637b451541e98ba21ebc1248621114e232c20384090dbe14fc9b887470e9e1d342da8a2114ca29cc3488730836300142c08a45021b100c2028d07004200640434077880a101c9be4005800a01dc086898b036237ac53841b1836239520e7cdff1b3506c6002810d12ae29dc03b898b03d218240ad814b14f61eb46eb8e9b080610242fe8dff0a9e297c36f81b1125603cc12581cf0ade29a439a88cf111e08bc2c9942283d30db4aa041cf9256255c0108019080e1024522808500fa13f47bd858f1f0106c63a686090f5a375c74d892b0eea03cc12588e10fea068c68d415b880a1024386870f1ba90436086807702b503ee3e480fa835b0f649b1415b880a101c6ff857902b6241448e89230bc617cc9cd856d124e24840d6892482b715e46ff86590056008432380270caa193c00c8405080e056c49a8949129e15b42f185f3273625444aa894d035b10a423d85c72459056e6ff802107f2100c00c8405080e1024042856d02b63a544c08a5b11f228f46be85e3029601f45268a5d0b8e3df47c48f771df63db4240847f0a2e1454215842d00821034970415b880e056c4bb8e870bc64e6c5208a3b08f6171c03d8f7c82b7101403e84fd02b610a47ba415b8ada101c4c185e30be64e6c5328a4f08f6171c7be415589fa01f4070824b02b2156c9c6888c821b01dc0108019080a101c4af89950bc629d42bc856d149629b46ff939b14c624c40428a59085201f423d8f7280ef001403b8a7b021a3a8452c410d8bde35f203bc0051d4201dc4ab8a7714aa24ac079810d1bfe297c35e89e0821b1eb41228dd71d3610142038409021a29c42f2936b0b6a068c11c87a50e8e15ac9628a68821b1eb41228dd71d36101420486090e9a06a41178eeb116a285c3868dd281e7037c4f040778396009c00c80cf0c8e195420184070d6e17bc26a40059d420012006c9cf0706282c1399416800b003407980050ba21ebc1248621114620d40aa8407081201dc08689d514a204645129427135904362e887af049218844518835021a29cc4ee815b024a06b45159427136d06be06f8926835b17443d782490c42229c46588310fbe05d450994171a620a5c95a417587a6) (ReplayFast.packedGroup 6 0x38243b585ff25de039c0be8e79030b03049e7896682fb093c05e83c9279e18644ee40e7849e27cc06093cf138d037603b87b1001a0014704892701ba17fc2fd890512420754977891081bb00147048927001a0554488817d120a039c48c825701b905f6002800d02aa244403b80210c9e094406e8b1107c624641c4819f077a0a2ca7b40779212041c3d880051c12093ca1588a902da05f40c285ff136e26b44b18077017e26bc6ba80db01fd06160be87b1020e00140068e09004e00644db89ad00ee17044d78d751332036c11d83ed01a61014204939d12c602fc6ef88ed201615547fd417d8d6600120aac40308121c0c0a3854e820f0034002810702aa1acc48e8cb7115205b41278a3b135203049e789d082ab160400641078b02247427f8dff147903c62018409028617fc2a740e7877e17146ae40dd8cb200ac32a83d725ea0fdc1c482f4801b00140c28223001a250407389571c12255449a80dd114a1fac12485c503521c0c0158021004e100c00c84091202041c0f280f1024a1414744854e820f196432386550c9e08a2078c9011c12255449a80dd115205b412493cf1279039e0068223126a001470489550056008401380190be215e44a48d7d129a172448080d10a064ee206ec7b112a5003611180051c12100c204815902aa1c0c0068987048a03743ed88a301ce153c092890c81cf38242df85f12a5e29c206ec0051c12088c0068987048a05540ac860b105e039c4ee83ed0f7e068c0d38a2b265e037450982d906f236aa073c0051c1200340d789dc801b00140aa822301ce03c4083870302b2100c20483e1001a1f6c3e4817d030604941b6854f259a17ec4c5892b14aa03cc05f80f8801b0f84083870302b2182c2a88e09005600840138403081220bc006817593163a6c49581a901e61efa078c0e702aa088c00281750fb6041c417870302b2182c2a88e0900560084013840308120f84078800d8c1e17c412c92cd0a9e1e341c1875d1c220724006811303664e420bac0e7000a055438181590446100c204810707c203c42f892cd0a9e0db49e440f180f624aa073c61702aa088c0c28551000a039c22c858a81cf09343d8870302b2182c202840701ce04940ba8ecb102a3a7c45388a3043e0db43ef888b112606a42e288e7263605f4a1e83bb07ee08c411a85410f1a0ccc3a388c709de0894a4984e101e2248a112c3e907da273a0bac175120a1414359897e82eb09343d881591aa6254a073c24d0f621c0c0ac860b080610242a785bf0bf654bc45388af111650f410f81a901ce05d4202840701b6137c2778a4d0a0a248a10fc8a71062228c482821f044a1efc06f8966844b068c0d9897301ba4cbc16c930912dd087e1f6896681cf093420187030812153c2df952f114e222ca1185170a2a22bc3d881590c1606a40738175a9262ff41f483ed139e05d44e540e7849a100c38184090a9e16fca9788a7111650f42fd87b10ed60aac477892101ce523c0ba8909044a2462073c05b049a056438683f9043e393ca6e81290cc209dc07386ee85570934a9788a7111650f402d88a902da1ec43b58e9901c202fc47382ab1c9e09dca6e42ab82f203f213bc661290222e20aac159044606140028e091ce625ac4fd815513fe1ec4722949282ab15e44f8891102aa37fc4fa4223830a00141118941055209dc9c189ff1222141435989f284ef001411185ff04ee4e0c4ff427782b2100c20487b1049a393c74f86df26c1088e2ff840308121c0c6c04185800a1acc002818504ee255c111802b0042009c00c894d0556141448042ab927a368c4aa8021003200ac013894d0b821ec430e88a310d6139c6ff894e85530db4588427784ee4e0c0024277830a00141118da312aa0bec0158021004e100c00c8409029e24d42a786df04ee255c1548939079235f44a694430b92177a154c6590c8e195432789bf017a240213bcda312aa0bec3d88953114e232c23e8b0e845302f44df4223830a001432c802b0042191c01386550c9e00642ff85f10bf6179c49a8957129a25543d889bf03ab0f24a1241b186fe1f7c465817f06421cd20c2c005030a17fc1f181b10422009c00c81d48363001401380190362075635980d28363001417d81850bfe151c1f1878d0eba196401582f70f4a2c4492a93231a9506160ac837f05f61c34002802b0032053c0d8821f030a09140ea898a830b1c341bf815905f60064015814f043e009c32a82b90c8e1dac32c84030c9e10240bf87db0fba1f8c44387eb105a233ca11943d030a153c6d186df0e6e088c11489630f1e26dc2e493bf135908a61348403080e0c941939023203e0f242ec42238cf20fe42018407210a423c814904908ba198c12d80430d36105442387fd0a2a09a44db41858cb2191c32a864f0b7e17c42fd878f131629541e48184843f100c20487b1049a30dc0bf86df0fbe153c45385bf2a5d06c600c82fb0056053c1bf8005025607544c5824d025606c448241d58af225dc4828c39043d06c609581b1102a13fc10f41b18256259c06f83ed02b20dfc3058403081206c42a78da30dbe261c58788cf115608bc2c9952e83631ec4095815906fe1dac73c850500f64ef2083c24504962412002c107000a270a096d017207a0c34826400f87aa397a002c00f004e195415c81070c8e00145038a7d0362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54a0cac12713ce15ec4ef82490dbe04a403c89cd034e079c2c187e9106a1fb441889c500f227340d381cb0052005c49d814f02a60db41c589c902ae0b6c1ce834c8253099c1c783e1067d049e0e582670052007c0128263002e049c094893b032a053c1c78e651392265c48580cf01060dd405e807b1da90b762e8857b13bd06560e586df00f227340a9838f07de0e7a0a9c26704c639941a189c9138a0dc416d812b209d04a6093876b0dbe0e4443b807903960f9c13381470685049e36f826713c61b9c4e280911276051c1c68342812302442e885d313be4e644e94091848a278c3d68079139a099c1318381024e02444e4816f0706275c1a181592791024603c89cd13c61eb41228127070202449f141278e9e4bb43ee4099848a1d240a9409180f6242a03cc8f304ce098c132810d001e276c4b286090352065419983d313ce0ec41d985cb0e9a08c411c87a506d60fdc4e4836d071e0e341f589e312761eb4387824502ae024436f86e10dca0d14092812703ce1fb43f487df1062224c3df88b102f64c24a0b92a726a2026434b8079022209ea093c19504ce099400789650666049c4f3409184ce09940078965032a0f4c1d8823107660fdc1c6893b04c608e43d2836b13920ccc4f3838f13c60db408689db11e60244093c3cf132d02460ab82450e1e1eb41f5874d0b9606a43048779280a122446e88df11ae04a409388311196210c11788b12612505c39992a726a2024434b86cb0d1e09ea0cac26704ca003c4b2865b0c9227141a093190762279c118823b047a0f341fb839f032a0b7c38282dd072204ac49d42df84ce31d487e42dd84ce0994007834126320ec4118823b047a0ecc1fb819513ce0e7c13182390f4a0dac4e48965138a0f3408689db0b963aac16e89de832b279c1cf8965138a0f3432d864904c6005c73b819510ee1c148af90fd051e3d9a16ec9c511e6099c012826320ee41ec828901d206a17bc353854905be0b744e9907120da11fc24080430cd609ea1cfc965138a0f341338029002e1b9c4f183911276053c0958c8f20390d064e2826704ca003c4b2810d13b606a41dd83d713ce172c1cf893b048a4f3409584c10fe6278c2bd834113bd0e7e4e2839f0afa277a1cfc3d713ce0e7c373858313c50e7e1eb89e704ce09940078965021a276c3a683bb0a350d0608689db0b8a092445780f2821b071c086433384ce09941ed9318864f124c633432587065502167c7a507a6371c1da42ab885221ac44384e90f363a3a149c70f02ae1f7c41888cb02fe4c2439a8125284109de0d98755073e08a61658225903620e2111c3b50762087e352811484331cf43d541e5a53a104a0eaccc91756172c66041cf8e2e1a120d7c049010d061614b90ae82eb24bc03f8a4882cb3fa48ff81dd20e5043613382650ece0ee2083c2490b9e141405f86228057076c10c40218cce105200cc28b18810016083802102ea00640438005035e2832002c0190042021c0c281750c9e0a2c0b2810d000a3c7c13989d0800b006401080870c9e0a2c002865900561d0c4e8838f04e60bd44f88f2f1e020c3478e41af880610146834185800a160c002857f035e06144a44175800a0e2c0ba41af810201ec48e418580fe24020bac34125fe160c002416582ea11640108019010e4c8c0b2417582ea00140838583129105f626c911a82eb041c9918021003205cc042816586da3d620adc85328dd0556235919a820f15fc00240f38f5e1882078c0df0fde5522044c3d516c901de3d2878c804f3ee4a8c400d8a0a093c65b80c127e90016002800d004e4a5c53b4027801a001403b800d125a37fc53084ff13ca009c4ad824b000a38245398e3309ce21b430f40778d66295a013c00d125a00344f280df000a15f453b824f25de06ac2c08a4702b615cc535816500fe36b4419400d81121604044857300ee009c0068005147e03c40798925049e32dc454816d13b20e2458889b31c2e260a079c00d00ee009c0448573147e03c4508821513b103c6283892481bb1a441bb94d4811303742b78077080a0374203840909da001435984f5294e009c01084030032101404489491d96229c46587b112922834387926705265022073c24d1d3d037603b80270caa193c00686470cb2254412680051c12299447d87b107f2100c20284070d6637fc5278a5b0b8250bc27b847b0c4217fc91592171146260c2a08893118e48dc84687530ea2198c400867926cd01de00680051c12196401086470caa193c00c84070afa17c42b68a650af228fc4a88dff124a02146be8a5b09fa01f4527847b1ef5009e006800514d215cc4ab84050812529c50b837902ae3824538892b0496009c3ed8b670ade2912013c92b01e6182474d882f0f7e05d46d581b305b20f74517400d800a38242028407001a15f40138a71125601dc3598dff14aa297c23d922b0852037203bc0050afa01da06ec581148901de35981cf14a9009e0028107004e141c28086b31241009e00280270806006420380770bf635ec002800d01ba093c07886df0552393a03bc7b1020e0374a1588a902da01dc00680051c12009c00c80d301ce05540c2817d02860f8c1084185849e02f49e789d5138e07544ee417d8f62041c06e942b115205b41278077030a25fa073c7b1020e0374a1588a902da093c03b800d000a) (ReplayFast.packedGroup 6 0x49d4a06877328c509ae00f801704d60b7404182570dd909ee13382631a8909ae1708029003e005c1ce827b055e020c135832507b609cc50e83c514110f6e13182651e020af478d426b804a099400b80cf04d6369c1e28340873b00a4133802504c6099400b800f07660ec406787a50472009c1b5839d04e628721cec029079e09cc4b642e184ce09941ce8907125e0f6c1e783c505c10e76133826500f60dcc1ed839d12ba0abc502827b0792003c4c943db80ea0b721b8c26304ca0dc21cfc02904c627b4504826904e642921cec3cf07960f141ce8969055e24ca1cec26704ca003c13d813712890dfe1318265057a51e21b9c0290cb6099c324865704c619444e089bf04ae21dc15783f7137a1c144cd83890dce267c139914322be0c1485a4371a26a0a3c85d434192e202f448b4333a8920402171c7af0c4909ae4e0892f004a099400b82e282eb0094132801704d624bc4e080910af205d4437939b05c7033c4c980bd1b4d09ae135809105b909ae014802504c6099400b82e3019e09ac1e783cb004e25a4139888312d909ae171833300524b34133801f04c6099400b89a312c20ecc1d883cd0f4a08e44cd836b04da0e344cf89bd010624dc2bc82730f5a23941354333878a0f1c4b042e3a73621ba170c917001e240a16fc26704ca0dc20a9ca7902a626e41338265079e0f14516800f1311054e4dc8929004a005c16f80cf131202f40a98fa685bf00a4133826304ca003c51682a7226a42ec1398269142a0c944fe42dd84c607a47ac42af84ce3a12136c267071e09b2156c2ad055e268c1e48970855f0ef41df8960855b266c4f683c312d109ee13d899b13da0f14502427b84f60f041e589a284f727041de8a3484db1bfc19f426b802e0094067865b0c92195c328891b12ea269c05e826a8123007c00b809084d7098c109cdd91da23b3a0f3c1bd1015054e13181531f7a05ee1488fec82a7098c13282bf028344d4094c2912321049e2828fe8813346347f44091810616140434079825601ec0c04029932e050449d80291392055c094812700f22734479826306ea024410981e702f627141f0954513ce259413586ff02a6543409282dd013109ae09386ff21d9084e0488129071e0b7c4e24091828224ec094801f002e024410981951215084e04881410252007c1318265002e084c89a828f01063cd2109c26b04da23cc03c89cd025200a44e48091055e0ab4109829106660b8c170827a8667099c8d94213828224ec094801f04c6005c485808300f63c820bdc26704c6099486e91a722f60d048a2409182f600a44e48091066e0fcc1ce417b805227240a08079139a27141c981e68123050449d812907c20f7c4f3809112c900a64cb80290706271413480290706271409483ef042500a60a0893b04ce098c0b789d702b204a403c89cd0052099400b8e6506ca0d8c4f1870704660fdc0bd89e716220f844b2814f138a265c0d3812b06fe406c63782bf207d05ee0a0893b13c605643d681411276049c485824b00f60e04939414184ce098c0a08d451391050612b812700f227340128263002e05ec1c88333138a4bbc0a089e712ca265c1cf8ded1216033c05e837306961bfc7e1439f80f227340bd8391066627140a08965034e4bbc4f38997025220ec3f8890b017a37f42c389de866705ec1c88079066627320bdc17b04ae0e720a0c26702820f7c19e439d93c60ddc1b9c079139a23cc133802504c6099400b83f7132e242c0f389c507be259406780bd1f763f147e88fa506830abc15682e305c209b4135827a83cf0b6c0f3417b825201e44e68267071a271416d899704d21572094c079139a04a403c89cd02f625941e1899682f70dcc4f38341070627241c6893b02ae0e3c4f1870f06da0eec0938079139a242c0bd824b00f6049493a89df0bf24efc979821086e701e44e683c5132d0dc67a183971e990d061dd8079139a099c1a089c5067e0cf438189e7078e0dc21a0c079139a0efc1e089651622279a094c1291389049e09383bb0dbe01e44e68267068227141a2899707860dc60a5896482f724ec0ab801f04ca005c485808300f605ec3ed882f2612505c1cb8f03069b0a447a1417b849601ec0bd4341824e01e44e68129877a265a093c129138a049c4f386e713c60d0416f8996868304a44e2812713ce1b9c4f18079139a099c1318e6513920cce16d899703cf099c1b781e685bf09a403c89cd04ce0e2c4e482db0ab9049e093896516220f8c09489c504ce007c131801704260c346479141051e186c7a34213921601e44e68267003e005c86782db13920e2449d8195810601ec7844129824e259436f826707be052c1a241278dbe099c09389e7032a24ec09489c507c20cfc1a2836d070604944e4815712760914485807b02f61f743f087eb02da4d1c4cb4129832a24ec09489e3039600a400b82fb06fe04ac0a7821305be0fbc80e42df84ce0fbc647421384ce413c186901a832b04a44f1812713ce01e44e6826704c64bbc4e28195262e27244cb837305b6079e13490cc832b049c4f392ef138a01e44e6838913920b6c0ca8269132d0656133855c8253049c4f386df04ce04a44e2819506460c3c095831b219a0e4449d41958dbe049c4f3812900f227340e58029002e15ec4ef81950b7e17144ed875b0426160c49d814f07de)) (q (ReplayFast.packedGroup 6 0xf8c2f6458581da00b22adc5e9037a0942155c0a7009a131c06940018002002409940fb81c2056403e82ab01f5142e2fe81bd024e124c06684d4800b0014285422b800a08aa2acc00515ed130e00284c2838300140e04549800a4f9228dc0050de1145e00295468273001409c4515800a4cf227ac005265513a600292b882c700140b14161800a05820b4c00502d100b6002802c89cf001432e44dd89920ac2260cd651e2d12fe2338cf889030fec67c803d270d007e83482912035005e00683ef0902005c00f826309132ef47ac4481801a0fbc2404485a8f253ec7814481803e098c00b80831eb111f63488eae88f700f42084449852a0162216c6ff068510ae14d840d851a3f0415f913a88133eec1488fe2828309240a044078492390a06ec70f01b910161dd8d5087d300f460143db9a162b5a1cfc0ed08910e6601d862e86ff19ac3c94373871232821b8c4d31d050d060828d9e85bf041473442dd820a34ea168c1051d590ab60828ea884f7041471d426d820a3832133c1051b9508be0828d7083a7041474841b3820a3a920d8c1051d6106560828e7e82831ebc9c941278bca4f0a086c4592695041e1e692308123378c6ad402987d6380a012c7b1282900360148025012200341538140801b04340068907270626e408389ab0a0a00941f441078d660432048c025003e005c048808305b902461338265021a4c6400689a3004a04dc13d839e804b041c0068029003e098c1328017004a241c15383bd121e04dc1928083122609cc84f837f07b50096006810d04a617b458881070052098c1328195004a09cc093802904e6099c13189bd136a18240d98091026e266c16d90a1063a050c81840918052037c1f6801f002e020c0488936804b00a406f836d07da099c13181b1136a267c30481b302de09ec4d88025126d06c61de81b1026e09ec4f541b1877a00a4153801f04c6099400b808303620c944a1807b1e363c0c14882de836300a406f836d07da099c131839313f224fc0b786090366092c03d89f702b231fa0cac00d020e007c00b887704da2d540418195133e0ef44f541958052099c1318273032a266c49b82db00f63c720cac029054e0ef40ca893e820f00341338265021a4c64014801f04c6005c48b8107146206c41368b551346251404189ed141209a403d82731e01041e1338265021a4c640838945036304341338265263200a4131827b134628241398127804e1acc9794107801a099c132810d2632041c3d893831459041e1338265021a4c6448b81071412099c132810d2632098c0b78a270e1a0564305800d024e0c944f64127849600a406f800d021a0fb40d887cd0fce17fc0d18253041e02d403d80f8820f05cc1338265021a4c6448b8029003e005c041807b04e60f6c4d140918496316c1cb8194804b0564125807b18fd0036117826704ca043498c82ad004a240c1338265021a4c644b8800d0052098c44192ef012225b40938932804b041c1338265021a4c640148025002e241c48b80cf03a5041e083822f85ba0246048800c83a70a9c2024107821a099c1329319055a0034966836d048e00a406f826704ca043498c83ed003e098c00b888304da4bbc0418107141228c44a2870f04e601ec0ab834f1a4a20cc3e8822f03a603e2083c01f002e003408692ef010609b444182470052099c13181a70786041c50c8959024f09cc03d8195072e3c72083c00d1106267c00f8017021a4bbc0418107072e049c0cac02904c60994139807b1e35049e08692ef0cb6192432b8651137d041e32d86490cae19444df802901be0fb41338c5b020a389a006c107001a26e4093860712c209241338265021a4c644d181a700520fb4156839707324bbc1368937137a1ec40ca836d0706267c387829318b60b444594195821a099c2044127801a049c13190a5003e005c1a0899f04f6241c0ca8936868309cc0144127801a26e44b08249024e00a4203826704c605bc4d8827b06e624dc4de828d051e0a443d8927a824f005c01280cf120e258408682631f7a02fc206400d820e099c132810d263200a40128017054e28b40068341057e033c48b826704ca043498c86b3024e288a1a0c00d00520a9c0128017019e099c132810d263225c47d380c3068100361338265021a4c6401482a7055a09b45188917001a0d063598a22820f0d04086802912c226e448380df06e210ac41182d50f22041c206442b821a241c1b8802901be258412487d102021414206c6b313550dc61338265021a4c6432d86490cae19441b8807b055a4bbc4df440784e6267a1a0c40704ce09940869319004a098c00b80cf06823f1ca888fa08283099485d826302811026381833e880f099c132810d263200a40128017019e10144c48903080e0ab4136898d001a1acc4bd4407821a09947e386b3018225ea202c10d04ca0f0c7e380bd01861acc48f4403820a394a1fcc86128dd0fa6131915882f705ec7d3425184a254ca1cec5790c050dce133826307390b861e2913484d70d8c0bac23307ed054e12993e0821b05d40a9802907da099c00f826304ca005c170826b1382241c1b987af01be093c0b9808305ba0fa44cf827302ae3c7478d83971346043400789b5292625821f4c65b04ce192432b82630ca205bc4d882af13760e761c58e64855f05643d783810e1a) (ReplayFast.packedGroup 6 0x20ac32a45958006106422c863b1dde1652338c67b0189165600184a90b7e37046db85950cc6103c0208cd48cbb010465946558006106422c84a90c2218546d88d871b8237446e28dcd04ba01041fd810b00be104442387b50f6622f4047883d1b9118ee001841908b212a42df8d871b8237442ca85b5821614de020813525a6104227dc60f0c22075441385c50b862eb2227c0f50a6d0f765f48beb0b862fba1dace671dea381a120c6c10d8609046e840c580b2379c1488de707ba016432b8ddd086237042278d1f076a08046de87731a3e108c02c80030952176c20780c5109a36dc45d83090ddd0ed602c8de707ba10c42278d1f04ba195c07184fb1bba16742df87a707761e341da44238d7e1b042118dd0876b012c6e083fb1bba16d46e88199076a36dc1958b44876b1b046de87a70c1e08f430882d906120ed4a7c8ba3117e0e5c3fe8db50d2a2eea2dacdbd0f4e183c11e86111dde108c6db83b50ca62e8c5dd83971b6916763b984fb87de36f2227cdc11bba000c25485bf024a153c09b8eef10a236dc3ec889707de1652218c0030832344a1eec059000616fc11b823d07ba106442d8d5501360774092820b01f61f9402c80030c1e18446e6846117522eac2e186b317590f7602c829104bf16fc6ee8dc11aaa026c09288cd0a9e09067778db682ff2a7c54c85c3153504de3318041082d03ee138827d052e348a012c8a902da3812001c0030c1e097c0128c650b7e1e9c07d8cd901f6000c307825f004a1b1207dc0030c1e097c0128c650b7e08f42c886b8804b097c00180250cda03ec09b83dd0c1e09040bf8c8c87bb1e9c11e83dd29720ee2120c2410f520dac154c271026105fe3078c1119360b6c1348db6826f03ec012860f04be000c5298c110f4e090411e87a90d722ed437a878909ea0f2470f83b50b6a326c1b594d081f7184430985a10c2a0ac4307825f0006336c608826901cf37242c78dd0804b184430a82b10c1e184412f800319b630441348dc90b1e3744777852f0b39000e12f80030c22113c07d817f0006184412f80250cea03ec0738c0e81f7097c001844f004a19d42e28b73152a13fc073c2691b99009600186b90b7e1e9ca8040038006097c308802506da039c272837b2a821a32073c2a9004b000c12f85bf046e08f43088615004a2a1c27284fb0b86334c09b94111962039c092820b016a03ec5754137804a097c30884310afe04da27dc0250c22097c00184e5086204dc54381590c2a333466f84fb0afe32aa27dc7af09f602049de417f89fe2b92073ccd3049a05640bf87db110e5044658939f01cd10c62df823d086216460a58d1a8863184412f8003004a139432e85bf046e08f434682691b7210c4338447d95d6170c5724431849a097c54381590e1a1ec43088615024a14bc61b8dd10dce337c2c782b11b9100962df87a7046e08f41f1878d0a8e0832001c003004a11f412f844f0d7a2e0a012c003004910a60229495010d04dea0e8ce4800716fc11b823d02860834001825f0c2204dc1f1865d0d1a0fbc1348db887cb006c043400386da11f40b9825f0b7e09043078237047a184430a8143273a068410692c1008a160441580d31c8e0f6c0478da11d26383c740869b08620bec1f28003150e1f4c4299459091a170c2148cb0886310c418b8dcc8863184c30a8c6118be10a4628402588fa097c2c18bb7004a1ae42df87a72a020df433a402588fa18ec12f85bf0d72160c5db870d0f6218445d98b730f4e540433a8269004a0eec1eb8ba108622e6c1c48db8804b1ae4227825f0b7e1e9c3c68a9509fe009223ec61104be17140e5844f0cfa1a5c2df87a72a02160c33a8cdd0e1a0df423e85811955039e0ac80e689cb13945a6421b8b022e92012c61104be2ecc32a86b90c0a1b7c38186f90cea2edc386837d004a393ca05859104362642362c3e118c91ae612f860f0c221a9c6718cdb0b962ed2353c6971772170c5d946978b8a174466f468d84be183c30886878bf631a233ac25f0c1e184496c465d981e170c60a459d8b3a36bc6c3830d1b1916764018e2f06163772227c25f0c1e184430a8ccd199e17145d743ff88ea344a12fc3ff0c2a184412f849f1d2612ec25b8d6f1cce1854308849f1a2637243ce84751a71015602a8057012d0ffe1ff84b1096a12b47358d131ae50ffe25884ad1cd601646e6829d08ea34f212fc44f095a12d46b984b11cd6344c3508e0f013e097c02683ff0c96194c34a86130c220164071949701a6149c00d8ea725923a042a1854508ea3acc68f859d1a79196e14e8dcc889f1a8434f864b0ca61a5474984bb096e35bc7338d130cb6113c73e465b9c16097c1fe805901c601343098611292e034c293808f1d2e150c2a284751d46347c69c859d8cc21b04019810b0b39196600894948caf19843328ddc8cab19f431d40fb849603ea285c5a91a7d009e01391351f7a0afc85242cf8f5e37ca093c1bd024e1084285417587060b3c0ba83668c9f05d436a46498d561ac427346478026006c056808303365492317c045185904e607580ed0271188e08b8cf68c330be417a833102b90ca617c82f5065205722fdcc6318ca171c63c45f99722172c63c45e385aa1e5c9e245df8646413a2ecc06f1a4d07ae2e581ea8b6b09c409892f88b3b015c9704599a1fa0c3c867458784a6))) (q (q (ReplayFast.packedGroup 6 0x1ed43e288b90192017402d949281371aac0978dc11ad2026c15f82c31c0e39341e99352825f026c04e80030742134c0978031008a3a0c06983470036347207dc00304fe0e8204dc0fb1cd600c4415809b1cc103ee02c809d1cf600c403a80570006183c309861518da31ac07d872f1c6a067c598824d02b2051e9dd952e81f703ec02b861518a615fc0d540fb806220ac730814700b1026e00183a109b209fc7334055812a024c1da403180b2015414d803080ab348c01880030742026c0bc853d04fa0162018c00307420acc10282b31a4603ec6aa8059025e361c20583fb0062341402b800307420154235866304fa05dc21c853f0a5212a420a8ddd1ba2211c428884d0482042c429887b0fb222eca7892770a3e1bbc09a86010e5606a43a68db51dea372404a87b30c7a097424684e107e10ace3ce800307420acc29e8d32856703ec68c844900ae131c428880911220b0c15944c780060e8472c827f1a7103ee26380fb1a79131e07d865b00b110e602b80030742183c3088dc10cc614fc29488db1bba3744428884d0482042c3ec88bb0dde10e409a427d80ae000c1d08dc10cc611ac9a08dd10a663bbc6ee84311b6d040e02b800307424d0475385331dde3acc2188e2881f72d8c07d8d390f3a372207dc003074214f402c80fb1a46131c6e040fb81c6199427d84ab0bb6010c2098847053a03ec13e87b510a61fe426c843728de014c0818d2889f734cc14e8dc0898f176c07184ab0f46015442387b5053a03eca4383f0889334b43ce8db88863199c2ce442f821214da154c27f1b91097e001853d0741081629e8dc080af08141f78056840b02741028ddd1cba0c740978dae840b000c1d082051b7a0c8c2a08d92840b0c7c190809b825e361a02bc057013a392404d8e31063e36e2099c0230575026e02b809d1c92000c1d08db90646363c04d82050266358211ec12f1a3d08de0088c828267000c1d0860f0c2222da02bc003074202742a08056825f000c2a083a0813b000c29f83a080af015c6ee831b1b0d015e18b83191b5d000e099854702661654097817300b2000c254860f0c26195c2a2852f0b16116411b8057013a37046e88ddd0d8219da04ec0570536016202bc13300b2049404d812f02e6015c6dc8d6105220a7404e86351a5908de0998125013604bc0b9805705f608dc6dc8d611c920c3418f8e1d0c4638c211bc37b025d04ce0978173046e131c77787a900ae1d14099834314cd08de0998059052a04c20a3c4611cd504ce02c8057026604c41488db88267000c2548d1f00b2015c0998e35026e213445d88510fb2198c09781730c1e18442638e491dde387444b830f0d86072c3778343055104ce097817300ae000c30786130f521122097c12f02620164148825e825f016412f829b00b2097c2cb80571a5a04bc68f82911ad60272097c0030952016412f866500ae04bc71a92c710a21f6402185bf024a04cc2a78eef1c3904be02b80030b7e08dc11e8419028e10bc2a284fb1c6e10c409744fb80b20a6c12f41478f52015c3a2825f0b2e01646968d4f06321cbc0d5854b028e4c02224c4190a86484a097c20b1c7a0164230812f09f5097e12f805900ae36e46e085431bba10c41208d550136077459b831b1922230a12fc59700b2000c254866304be01046918d7f0bf2362c6e2845d081e4cdc315425f80b2198c2cb80030952105c42688bb04be348c6c58dc508ba18ac22481308c57015c6dc80590c1e1ea430887451bba1cbc1208cc3198e170c928413380ae04240998301061e39222cec30f2669097e20585971a461124098859d04bd112602b84491b7117e602b8db900b2026c6aa82950b3b016404e85810c69165e02c829f00b2015c14e8db88b2b015c3d485470e89152e30786130b15131e02b80030b7e183c30987a90e8a50b42c5448790a621ec31b442386860d1c1e982f8855317e42e885c3171d098641282e683a301047a28844825f1acc00140e7821203160ee81d080af0314073805700061064309861525f5039e062805700ca160400184191a92000c2df86110c2a202c009808280af031400185bf0c22185402b862b00ca067c71f8c211015015e062827100b2025c154800300ae15142958d1f01ce119426880030b7e08dc11e820b0d6613ea073c0c504e2025c2df8237047a353c6a0812f041634640ee80e708c234f2073c0030c2213ec3b58ba9160e1314073412f8006131c69c8d3d0b1e165a02bc0c504e2016404b82a90b7e04bc54b866300ae353c13081250a96153c7778d2a84c30314154805904e2025c0978a9700ae353c00184a90cc6103c42688bb1a3e14bc6918d4110ea0aca02bc00309520164331840f109a22ec06282a90c1e184c02b8d1f0332162c393829d1bba108c2ce86ea80af01642df81250a9e3bbc02b829d1b6d015e02c80c504e2025c00184a90cc6103c42387b5295e00dc02b83fd01c6184c308861504c204243d9808f0a96121c3fe86bf0a4e00742ca883d1d45165604f80951c36040c6c14487811e184430a8695090e129c751454b800612a4207884d117621443ec830f0d86225c37781cb0ed613ea097c46508ba34ca062c60f0c2603142a5812f0e86154a097c12f1b6203ec02c412f80b20314148812e8a970fbc6f380590c2618443388d1f052203ec2ca854b0b42) (ReplayFast.packedGroup 6 0x1a9e05e86a68e6308f439847ed8a9e0904293474d80b2025c3a647e9827e00b2376c6ed05651c6e38d80588fcb18ec71f47e3a41e13523e2c4ab200110b61ad842c8f574cb43a2871905150ea635283a88247048c2a747a98ece3dfa3d3c3f10ed1024604893852756444a2afc55f0b151e8e0228ec309b9035e12180d68f3f08f49ef470980361c2238dc4c708aa1c6c27a479d825653821d4c3a926a51e5624b84f08f27106423b4791800211523c7c1cd05051df635486af0f0a1de639580588eef1e941d283668eeb43b4866830f20351d563aa8edb08d63ff208cc6030a5204623b7c719070e1bea3b1c6e721d90e161c293208eb30164064872b05151d567f88ff908ca3b623a9d0e521c2136487147518d3a1d363b084e68e9330ec38f84e68e7f17445c441eb8f5a07aa399cd2f0f76119c69b455f8abe153a220c4410d091cc6120854e8e53192c394472b8e421c742734289809a0a22351c6a300b11ca632987248e271cfc02c470b8d42139a384c02302e11bc65418ac528762b22377c14724b10e9e1d380ad05691bb61d380568dd71e1402c45698e8201621dac3b50ad23d7c22d8f5c8ad3118c23491ea80df01bc2b44487890e3fa222fd17d230e119c8c04155a326117c0aa8f3888bf117422f8f428dd31adc3ab84e6890f47fc8fc9073090e47f2372c5170e891b8e06180c115251b5e8048fdc8d8f13c4aaf8d068d8b1e343d2868509d11afe1f883a10d6d1ae62b184768d4f069c20340a5814a088c15a4695815e52d233dc0a3019d00de89b8f1b205e44f48989139006e19ea346c72507e119f67cb8fe71fde3f4c46a930b004119ee0ef85948cef1a046f0467587e2139a338d18122fe12b48c2465b847608d410646578f4a1d122b2d2d70aca3c2c23691088acb119c2348f1686c31594340836102e216243924655a39a0c8c82e461b8c36480a1dad1f51ec2117c8f7416182c20ed2323c04d09a2034a063d0bb21f243cc86790f70aaa49a4063463da1e61364878419b8ac611420c5c19b0316090a31dc18d033a015a31bc31b21f907960f288bc8c67090c069462f81920a2a086c10d0c5d00e601c87d70f8a3882315c10b22390436086862b1801043608684fd183118bea1b8ab28c5713fc60245998e1e1662311cac31591186e19190728c2b051c17a46138b661a8c253459d8b3a2a8a308cacf09fe321a307c60f19e213f4580460f8a0e2bd22ddc4c30b7518163ad81c8890f042c0ee8039090e1f4c09a4601a50e4e542d045f99f4a43a40ee901a893312642db45db8ba2170c5d445698ad22e4a2ecc0af094916765f58bdd01ba2f822ccc27306ee3da2218cde90b3240721fec3eb02ae20da0bac2ed07a605d20e6c06d00d2015a02dc667007a1b0c1fe8109251a10c41878595108e213412292bd039a209445d88d505d21bbc0ab874f0f5a1dec92d88c10c02016c3fb444f806e12e422740fb80c6018407d4167a862059c29345978cce4d122cac89725a600822aac4b11c55152e3ae83d70f1914ce99984f08a3f02b402b45158e324c0a27dc25303760f5410444a18946128435185b88893015c2a4844889c70f5c626400180021762270c00118591376000862e898f0004a9b448d8002191a10cc0010431122e00095568893000473b4439800234821f8c0011a690ed60008d58874300046a641138002044a159c00116b50aa60008c0c84ff000436b427d8002555212fc0011e81090e00094bc84830004a9e423d80025532102c00126f505e6000956082ef0004950414780024f52098c001280504be0008514823b000463d410380024d7207dc00124ad038e00087588193000497c409d800223aa04bc0012555016600087aa80af00041214055800254f408e4031808e186a004c00104c61dfc35692f909cd001e5e486a6800700ec01c901a800308f400183a104fe03ec00080c900aa010402c809d0ede211c3da8103006204bc68280c900aa010402c809d0ede2124438884d1176211c42987b50cc6038c0818057012e04c426c8ddd086e0904003800900ba016c377848b0a6e392c2844001819201540208059013a1dbc424887110a220243ec88470f6a038c081840b0062015c1488891012e379c26c84370012000429b81730c6a362405e850c81f701646e48291026205dc02c8de700aa010404e876f108e2094205803100ae0a6c3688e3901f6362416182bf1ca2382c35086c7056e38941ca8e2281f7379c6a48030813b015402c80c9006212e425580fb1ade05e46f381470c6a0a6c0cf809c82f30a440a3417780060e84308861509ba3a8a0a3c0c900aa12ac00182a9074104be45e882b1b89040e3bb8054819301543bb805500620164331882b1d02343c03a805700060e8430285411b420104081853f0a5210547598ea7108e214442686c102161ed443d87d9117614742ba8135166e53e42aa81a9048a060c3ed88930f7e4e9402d84e31171027671c8b631ac1026e5798cd115d213fc670405584be00c44158e611cd603ec73384d9013a39ec03a80030742183c3098615025e35a4257805908c201546658ccf194e14a42c0857f1cde2d2c6688555049a1cbc0a34055806220ac7308e6b00b211846e0812f1ad218cc07d8e67095e015426c8d0900ae183c30886150d66026c60c854d182e306c3ff88070f5e)) (q (ReplayFast.packedGroup 6 0x131c48c49a594ce2cbc1be8b5093471ec458f492d9822302c27f8aaa800304f40f78001005923ce127824914fd1c06479892c8deb172c67d44e78dea1c0427349a19eb60c8c778498b803a262a4cfc6a50ed12676064890489df046c17a406f80de13ba4ccd3110ec9265e76a8fe3053a3e924cac0df26dd264e6098381163924fe49f8b2306ee2c5a4c8c72b06d1263e1fb82312671263602c84c70e49262e00d81c90399262608d82f8930f072400043278bca0c9a3f4c14d0fd126168f28f55053a43924c1c48b04e60b6c89f49818b962bea4bfca6716920df4596497794ce2c8c1be8b148cab195486e497582360bda49bcb6501a923ce533837d126d2116479884523a5254e4a9885a92e754748f94039807221041e8493b8e2624ec0ed908720464084415901692773eb49138fa110563eaa389cf9f03b64052096c12d12760c2c19191788b6308f438941e7a98617f40f345a78b4e16c426a4971929e11524b7d3250f1925b68d7830b20e51f069c089510f82489c8438217012a486c1489160928f0c7c84a461b8c3643d249ad287086116ee25685bb128e24d24b5cc35157125a690f9381223d259e3da847892cb25949c091eb23da4554413918a92cb43c485d90ef214a20ac8794963a08240d4837882720e1257e81c9093052240924aed23d233a48d440891be92930a4490347138ed21c4a218c405086122d625c88b4922b24544a4885a92b71e9c1044959923e43ea4abd1bb05ce48924aac9551fee077c7cc495583c2076c8424953a7d624544a4c9492a0924e67d390cf203a43bc49c90f892a300ec137494fa5a2131a4a6c77f0ef125269138291095e486a4a3c4bd1ffd125621e849509cd25163b48058923708e448d494383fa07cc02b49418c824cfa496c92d035524fe1c0837517f1110622084e8927b1a14324493b9f1e432a496c381125924e60ee842e8237047c08d80568d471a8c252493786de2cfa49acff5096a485a499c309063e434a494d221125248da498c1790c5d24be1bd8b1c925b0ddc595403b808600ea495d1ff200a076c84849298966401a493c6d110db00f4436403b807600fc7cc403983b600e237bc53f0dee168c26a45af900a20fc1e845a58b5e169426a49258cde1314a2a49238a7e1352490d2d10191247e48f831d060a416248fd1b3061641e248ec31f2701246e119820886c301b41b0444f88d2113a07dc01b01f5002635a80089057116c41545958082165234bc5cf0d2d18663698618920f1b6c483449984924a52247c6d3091d07160e284988c9f0e2c3274649802e192246ec6db11b9246635786a9002e139a078c24701e100ae01f802a922f0fac5e14915a2c645842578fbe828331a46228c6502822e22489c31d063e41aa488c01325a9243e0778056921b05742d047f7a202429c87f9103104e42f2246c0a909190f9600983e48f3b31446588caf174a2d0c65582450f391f16a4e94c905cd16f63fb826306c516ee2569235200a12cc90f44ad895a1f12298c5bd0a6216ea479c84511e612ec7ec48f3908a475a091c12306891f1647992190f8913d635784f509d230ea3a4c74900b1242e1e381409213098c3d2872b0139241e1d282f2920b07341434903a90a2faa480c58b0a5e529a3d3c1bd0f4d23fe5fb827317b123f67bc847691f71d6c02c47a79cda06ec3d348f191e223ec87d82991ec923ee14d829f1e1123c68e590dd053a3d4236ac6d521ba429414a90fa8dab23c414d828d22b910b62a2854329fd0cee19d8331085a1b5237dc72b0d09146e28d87170df523e60648284812f192c3298725012d23de263879091eb131465148f3a43e48647fb45db8ff60a12232c4651e2107560ea85db175a171466248f1a28a0a448e548ef801a083c10880470a9107060e085b68beb43e42fa8f6291db0afc79a48eb9f660b0486341c385860af47e641bf875a4f1a0b1c64d038616b401681bf25a102ce11c80b302c5239e41b82bd28f23cea472d31108ad2386a7b950928f20b046ec48dfa9e6159415e8f3c91bb0ebc08f82f891af312c6228c4d285e311a46acfd721ba0afc8bd48d38d5e1aa428b86e50efe0162466c50b28c90ece1db81bf0c2a0eca463d18f1fd60afc87c48c38ae607623b3c7672905070e0e281c30ed1073e23981ce917f0a44a9048b79f4e43d425d90f890b7234c42d8fa8916b12ac80148b3868a2bfc17c48af9eae479c14e90e8912f198c6888692912715fc6894891988212de79584bb096e489a256c4bb095a12dc7f94385965209cc59e42ed85da0e12447cdd91db922369ac93fd0036115a40dc81b1865220e7ef82e71fa121be15f91728443198c110486d80823e4a38fc71f0d09110638f844090d7451c86f829123b121a614a829b214d2186146917090b7234ca8d4845aa52478c25c8fe0881310247d24843a2fa3f6415f90de907719bca2a4839a26e0a448cb4837a1563c3a175c33105d505ee0bd8fbc84430884349483388da3c32231c46108c63c5a416d30b05cd20ae25588278d36027c26c926b1179206e1398c84902b1a949a940b98172120202dc8cd00b5200e8069127057e46820cdc0010336015a039c0730a91200611e814706891fee35486af09d21de23fcc7850d3a1ada3fbc72b06cd1fd639593208fe71a743b447ef815a3aea19ac3351cb5) (q (ReplayFast.packedGroup 6 0x212c42d8a11053612be45a84ae930b261451b8f8505363c4251bc29f05324482508c84b10b60a6c49449cb93963e3414d8f14931f10f42794963815613ca4aecf791eb11c2ea5189628d2f3c4c07a8fb082c719440b146138d2e28421c3c3d7131d049e00b812686f302bc309426584ca1c2a19dc38706750a4e1bc82928bb7098c2ed46c788b21b1a078c3ed01e114c6261853082c7192c0b142af849a0aba28dc00d0a351e568ff9005233a0b044ae45cb984a307c2e58b7a887f10fc3ca4a35878a3132519d18b057e3f9a37ac6f517962f3c2e18bc685fb0c445a282fc816702cc4c848eb91d62742518d511127510fe21f8a14945f135423784ec91d7009c45f88bd21e501c623b94f711e201c460e48c787ea28ba0e1c1c311d6231a517c56f11d22ccc09f8171138128b651181e103be3e523c9d50b1e11138606580cd002e07bc00084e10f2528ae05884d494532fbc5b585d117d5289e0098d02944b052409e802c9257167ca2b46f58dea17442e28cfe82cb059449541b7841a06dc0de8526944741748e481dd1fad045e08b8e8b13e20bc250bc5c916f527de35092f5278d26a6a8888be9167285c23b4121824222ca099c13300b123ce3c189bd074118de06a8aa317c627dc5b543158caa1c2429142f3849a23ca08fc2f505e6047c9754099862a18dc04c491381822a3a32ac5d91352148a0e1c1c3118d18de16182bd1f950c567d790c3058243d2189c5c116c10c4632a8311062618dc80e4313862a0c4c81646558caa244c8768321203517de01e85f691fb23f47ac4a21a33a0e5c8df4311862e0c4418c907a8237046c1784a1f8092013c7c58f1305223ca2508d4c114210c2618494f693a327448784767846a1d9a50ec43d09d9286e34e926f07660d541f84a19a5b217042e78b8e81a3196c0684a17a4be31020d7c065035d27be7bc84ec83f70f1c27841f183da082a0b2c96d02c9040e0fd81f102050dfe4f7837f2216198488448ef84a623ba50ac3c709e51e5601683c70f29284e33f93e693db199434549cf8b1649fc4f6446b88d6273c23384691f2100060fc80009423338c2e48cfc941f2b245668a8f12162af2378c6f10355225644a8a7e941b051c9ed84f092db077c0f08f9a921b052c2ff890c860b25b418e830520a9225654e8a9b112a2a42505c07b1979281e297943493f310f423b46f58dea3402474c123272a23a24e3cc77189231cc4858b8c8c3b281c4e34025804a18722a4c5491a35110622087488bcf23ec2f380769023406480e9027202e204481141678c9a16840b347e98fd22002487c1cd06ae243a4e9c23b046a08221e6c0ab29690d4e1a98355075e39b402b428f93a60a3a1dfcc43077e534c5d643bf879a0efc64c49e9864240aa147c31f1f220a3c8b849d3863e0a741488f2e861327e44f4830913a6428414b90d89413547c87749cf9ee211b49144307860e40924e3cbb907822e8248ec56f264d1f1e00589548f87124c27989c725a1085e92594f7042631044e78837012a247410b81db0f861f1c3ea8851251210448824495892a202a4fac50b11d1247684389f5123a3bf41488ee8940f0f341df8c9c8b0b02cc1b543c781d616120a0c3c7028111ae921922308d63e1a499c61b0c5a24ca502c4f301d6148a224c00d04224954927814928620a0422448e991d20d12501c1db205527fe99482b093f7111c38f49f9a9ee27a44ea49d9a9ee084c25c89d893ef02fc10949f586fe113a499c933299927664ec8321210d2456a3c8f36911f310448a84b90956223a48ecf2f1e46247478049f38ef2497a257d21b095e3fe24f8c6db28010ebe02b83af12e9002e368800a93df0dfc3348665245127b6a0785b693d7248414349e9860a0c7c7a7829d2389279e81d8f2a93cb53dc79581e10425278e7d380f521e9278614e8f6093bf43e49c091f093bb17ec64049db837a16da4ecd10b1ee20a3c8b449d784224ba431648dd850a1e3c46e80c893ab3c6489782972169274e78c83091e090f1e6348b89078e31122d7d3eb244e25cc8f995150b5e0e6201cd02500723eba4e8d1f70522455a493c37f081e211c42887b50f8e27447d5803d124d274645c84792165249e8888fab177e42fa01cc1db0071002e493841110a21f640058f931f6251ec7d9400b882221443e389d103b614dc005821693a3405c5df902892cb259487a4827a10240dc821907f104e41f24e7d3812a2a47cc33487c0921b0d142a7890d024524ce49991c0939b1e943a445d98d3e17624a3d0f9203a07747d3461b8c36251c8918321204910e6767829f1f6907fe0fc863283eb07fc0fa84388c0b0a14064875d050a0a0c3c780c90036007430249cb85320a7c89546a587860f3c64c41338d4a0eb409982a88ecf08ec47b41c7838e1d9a4e4cbab09fe2e9a4e3c23b0761261e4b8801b003a261a4e2cab3017e2dea28fc72b234502a6054851e938714042818ab2831306244e0c2430ec926fe08b825e8dc71b8c97249bd8ac22632371c6e3193d1c5e0f08b72859f055c16747158e8a1c5438b864893772a245ac49b999762b8427f8cc8936f1ebc762499f875a267a4dacb7b151613fc5ba49b3878e2c624d8cb71078e2fea4d7c5710fd926b65908b0312162c6244ac70f112926ae05584a4816708fc05949a98156015a4d3c23d0efe) (ReplayFast.packedGroup 6 0x24441f783f508e601d41b684590706511c0908031065604740298f2701f615040d1935f0ade049417d93fd1482052c297805f10f220f440580070b76070c3ca896b163a03a410b405fa7fa023c04c80b90952017a05cd3fd013252d42dd805f804e070c05c8181070a26ec2e8805e8173009c3ee87e1103205b410f80b9172e09cc5c040b9804e09740e1837f01723f24a8883cf03c2249c65293ef15a5087e013825d06fe087c170827523e622fc86790f7059a044405b848084eb3f24a8883c5124e13fc5e6421f804e09741e180b9a3e622fc86790f7059a044405c408f9482023c0748217135a2c9210bc3fd05e64f4a074c0df01d22ab2090c037033e0e0ca2382fb12224ff41f783f50a6a0dfc239836d08b220041a28329042e192494d852302420e749af85bb000e070c4b489df16e61f0449d42178a6a0d1415483951002511c48893fd08e601d422c864b0ce6204c38f86850952149c38387a527f60edca9c84f30346350c96d880b0b7e4e6417d8039004e097404c82fb06fe087c14887f7081e088401483fb108e0e1417989bb0f62188445388cb0e6a1b843fe874b0406017e5848273160900a617d8099043e009c14887f704420d1416c837f042e092c014827500be09e46188cbd185d087e0138803043e28c47e495110b6a40aa014c099004e0dfc14887f7081e211c42887b50fb223ac1488a3100524454810910f1be23eaa014c8b9254a137c27f80291739085e04c8027042e2254518821f917e43ea10bc099004e0a443fb840f04422124438850d0a2218f417987b10c4228c44538293152100e62d78965007224ec4da416f90021c9433a40378b0200da0a9cab11566170c55b408f97b62da45ea890b17b101c61c1868c806f0fbc0388037072611dc7bc808f0ade094c00b81530d561ac42fe877909c204f40a494c309aa10fc1bc41539026524423b888d002e15e42a0814902a61964472800082a7094c0a989d7249e495432a84f1188223841848902811f11dc03880371ef2094c1c9808f0e4610ec35c844302de01640a383af12b606de05080ee811f11dc03880371ef2094c1c98017011e1aac35885fd0e5608346bc836b037633d2047c47700e200dc7bc949104a6023c099c1b70a9d023e2bc847710262234a4884270b7e14a42f4808f016a519462094f702660a3c4ea83211dd2405414b902a826706ac09981ad98ca31845978a0b158104ce099816391ce12ac3eb4133962a2fbc5f58aa30f5e4992047c25308b213ec4e9891b12ea19542188a44806f01c41c98477002e00dc2a08a270a5e4d7c3b283ef1ef204cc35586b109aa1de40478a070ec21252047ca270eca023a099c541026650d40038f2a8267289c3b28541011f26fc4ee403787de023c2a785130ade01c49af837f072611dc2138459002e04cc25486ab0d621cac7bc8163016a13342cf860108620dac3988779035608e4293821f044616344e38f2b29ee155c51487d71112239c2078819108e214ca2c9479006e0d341644163802e11dc35586b11ef20e4c395856f00b21cc42d281670c9104ce40983f51ef22234099815d0b4228ea099c0d5126a04ca047c3ef08ee06b42648f790bca14a42bc801700e20e4c35586b10e5612a4388805108b201642c2874d13f211140b1808f075a10c49258c4129ee084c10b82c3106e53f41f488510fb20bbc07a80bd0d2e4a2477442ef951e0f3c566408f80a2005c1d882ef005a023c1bf8c4129ee23841098a45136a0a3c4b981db089e3ba22c2c769278e1b6c2c241ad80e211dc2b7857907de180c40983931ef222343d487110266186c4ec861d29ed04ce470863680e30fbc0998071070606b419586dd099a15bc47446dd8d621aac26a84770ade50b44fa84c70db906b60998383107e094c0d6483f826601c41c1883f099a231a41fd35f068a11dc92f8017029a04fc515843f0e2f16a4620465f9f9243ba2d4cf2b042653dc47081e113690ff65fa83fd27da0fb45e9413380e20e0c1f7845908ee497c26984c90a8214a42b7834514260d1417d813314890f462d2852685c32a445468a9f15160a9c13982e084070f3c9ab40718706204c1f783f5040601c40d6c14b035a048a038c0d508ee497c2b7888d00e22244795821311c21c5a101c477070652444de83f507de16a40e586b70cbe524440984770706497c52394970cb2080c08a834505f20ca41ca92b10ade14a40b884570c66135c01782fb08b201c462083d111ce1f5c2558411108e214442987d928de51e479f92891dd91f5ea7e82bd12290f461e88841107e1f5c4278805082a09bc84392892209291ea4883830a8204822d4c38307de0e742a080d508ee5244409925f05f611642b78529131a22342d48a45911e238410b49bd8d3a26f41f849dd9e56084ca7b830903c22e145b583c5172924a668a84308f531ea41aa92a8895f12bc49445c78b8e2772520c6070c1618346744a3d89f2141463649218ba2173c575461395362a542e68a9e8bf728645c845c78d0e17ec2e08c7c800f184c0038bb5179a171c5e2477b92420a12157c7af055e1dea23ec47d15f62904573447d947a11f2520c5c71601174e2e685d3172128fe02c8685098528f62e685c115f925268ad894921f128ee0ae83b1047601522fbccf9097217da51bc2952241284614d8946916b))))) (q (q (q (ReplayFast.packedGroup 6 0x282c5be86490ca6191411e800b0dc9104624984d518ce287420d84c2881f18842df8a2f09261acca0943fd9516093c3d883af0c4a22a40b68a8b049e0ebc1fdcb6901be0fa6080807f0b022dc21d7c50515150eb69fe88e0870b0e84422403b807621b21b5c37b281903f63e780fc86ab13b4279823f0ca90d361878e228673141c553432d8a0e2aaa00ec015003a021a194c96f06890c9e03080ee862b27ec27a404f9f12013c771430786b20a12182cda70f260b0c47642f9965a316462e94c70eda3152179c24d136d0bbe02c83590c5d046e2a28476814b046c27781bb0ec202941db417d82fa444a170c53d08ed0b362e7813e85932f846048bf10a4a2fea149c147133e016213cc3890509085e2638454815f02bc10b8e6c84eb473c1468090822b27fca5d40a5822a029432984ee84b71dfc4c64245815e128a10fc9cb115d085e2d984a48247048c0d54215939a15aa08fc6d3023d07fe90089e121e905060ff85d3028107fe634873f18c9079ea33949c837306e47a684671e9106e62368469237506b60d686a5175a0f145cf41ad936230220c2c31b28e905be146916682cf0a5414d872f2169055639d8155057e1d520a9c91f19de25620a6c6670f71046608c914e82832e542e78c80827f307c50b8c10811f286404792d882472f445ee8beb042a2f82090c28f13d2275208ec4cf10750466895828d22dd0446a0985ca818f0c14869830721e9023e2fd85c918f1017e3ef888b27664fdca1e405b8372494c39486a280a71d344df403980b62a2a01bc6af0d521bec3fd403181aa012c0ff4029894216da005c57f005219b400b800b0f3e1aa44d3894d090611da005c0290e0600c42398029007215e411e8649095200c41c18075066e0cb419c82fb0dbe0db422c819f0a7e14b4488853527fa511c34287070f4a002ca4d804525b6020c0e58053011e00dc3fb91f3057a20e201bc05f283e211c3da8037018e1c2c15e9045208e22f481740c78a6e042c08491b1057a45da01bd15912be00dc15e810922e9017e063805f2046405c80a882b2041031e4af862b006d023e04787f7104e46e412d803f026a1f4c3ea880504de18c433287b32436027c8cb408fa702204402fc5370216042486a400ba7fa15bc2548459002e514c02f84d7087e0c9c017800b004e070c4d489391f92023c20882c1108e259c85f400b801602ec37a815304962fd493994cf0f5a3092005c9490016459202fc4a900be009c0e189a912723f2404782c12192405c86290b70cc602e608880c4811f3e4c66b8fa280bf017c4da87c7128e1b444b9405fa2b2002ca824039870600a433683370672005c409856f02dd00c6014823d0ade11dc018864913f21a0c22284a90af200a4296853f0b0215bc19b832d06720bec00b83f5070600e4a4d93ff00be03342a4405f8b3e05c412180cf005e116445994f71e56017c47387d70822211c4298485057a15548938071830a3c4a02fc9b503be20449f590868073514c26a80b10e2d00c611e866d102601c435b402987de00e401480310d5e1aa400b805f08e6067c1c986c50f061de202fc039005200c435986af00ca19dc02c817707421d6c676819f1a92244429a839311de0fd429181c909da243a01cc3ef0062005c01c86a90d5e273402c847719da110201cc581002e00c40148477084e1acc35786a906da0e4c1fa872b0ff63de40bb83a111f627e40b386290a9e04944df8309007206b40d540398612310451e86f0805300c435986af0d520db422c801700be01d41c18473033e244429a83f525364ff4a2384410af2005c1f086c50b7e0bec2a0890d10020d140b785e70a520be43398315072a4bac27681a3011e00e404c8027005225ac1398b3a811f216c4a989a9004d017e2c0847700621acc35786a9002e0f841c18f790882017c06a93ff1219017e00b80310d521abc23b8f7908820fd41f086b300be0cac4fb838307c2005c2bc814b0bce15040a6813f18820c540fd85a880bf005c23b8f7908820e0c1f08801131a23cc3ae812280b72a945588ab3155e245c55a403792be14dca824031806e01d422c8473033e244429a83f507de4ff402f805b00624c3408e934f0a823c9c07d81bb03ce06f495f85790a5e16ec12f808f03861a1c13487f7018e0f2c1de8c9c811f30446058aab1346304a02dc579011e00dc0cf805f072624449fe83ef0a6a11cc22c80170ade02e435586b10e561de43428a3f0ea219246e7825f0e6210c42fe8711099203a4276809900b6060205cc08f00be00dc0cf891127fa0fbc239856f07260d241fa853500ea116400b929b017213b42798a150a46274c017815d04be10c4507814101d2026406085050cfa28d464040e997de2fac5b5890b17bd02e6a4893fd296a046421881ab01d2009c4d4885b18d22b0463280b918bd016e013897314622744a8b88bf0aba28247d3901d1b76016a08cc35504be256c9548119271d03a607481aa811f00dc0cf805f072624449fe83ef07ea11cc03a93a106b20d4431a864d102603244ad84310e8e06ac047890f06f2068c2b784d50b7e4e6407480990302048459a8b3905e6080a0c0cb8b172213fc5474121948209140908ac918563204639815901e104863d88203159a2c7c63840e997de2a8c5f28beb01731eb458f408f8f8613b202fc037033e) (ReplayFast.packedGroup 6 0x22a01cc4ed088e287417c8553042a0be4278823f046a08ec06d84ed088e287426b803881e3141ca248e048073192c32086830ca226441028047003a189c34186510c9a192c32080390d6e23cc9c4825b271d00e60228047005e007432684a90d6613546f785e50b7e14fc211837f003a19cc32682f5007234bc39987bb025a088420a837d108e056c2774039835600e407886d702464534348842b2241048e55f80bd170d03c608280f1024630f462a8b87122e315a078cc2b187e31e45648b9118e632040d4815f01e1048e2838ac515762b1c48b8a8e80732fac01c8be10a0e048a12dc94d04b50be650e93d8859b17f432d42158c9602c42994201944a514a0fcc1ab06ee30fa0f7c0451be9071695785588313062477f909d053a40b20c4d09d205a0a6c83593b5031211d4844419b8712511a0c4d09d205a102c005829b20d505a617f8192829f005c18a413f99ce44aa08bd1a520260afc89741138df226ba06cc179027e0b3406c40e38c4613f42838c6c811b08ec11a820a80a70eec4b68031842205e2000c54126be00c400080d50a8a15043b286b31332012c2cf8189029e14bc0e28b33011a19ec0298e3f01c6061c19583b102260ed40ea85f48227253c22940e38d6615142a08f592abe341c053c1d5043d014e000854513322ccc2b7800b08ae00042724031800203542a287650d662664025859f0312053c0508b33011a19ec018856f00164b6c22b40318776151471f8031035a05d41d8832b05063d62018cd0708a6066c34183f51eb1000601886b30a8a07e40f780170062032c51281cd0a8208049ee812f1eb2002c053804b0002050c0a5852f1bea1aac35889db01c6014c2c540e382d20852029c5451a0e1ac42a38f5900160db409285710e820be449e864d002e014c18440a78a824d7a018c54126fe012c06984dd002e1964018823f03f208040f780a72622066c2a0854700ee08fc0a186af01c6125408989010e8a0d5c34241138296050c089857107262d92053c4dd0096034c0538541002e14bc32c81c1006208fc723814b0402151ca4884f107b616142a481171266171c46b8a2123fd161626e803110263dac0a182010a8214bca538b5526be162a2aec00b16c9137632c81f9028607bc018823f0ade012c06980a70a8a002c27884dd08af046c7ac868308ad155e2e8898089cb062496d416b82d60d8a164c2c9180d0c4e27285cd0625155601e889889f3010409a92d3082d13de49684f9156613dc55644f989f2141460c45498376045c1d84525852a0a6c854451b90d221aa288c2390dd913ee23c90e089eb1c4c8524353828e0d4a0f2d0e521be00f40f244efa3c2452c14890e283cb43ac87090a321c6198c0f244e1852244ca02fc1ab17d6017c5f343298e1202a2183c7a501920c1a09dc3e30bfe094c0a58703064a04ec194433381be1ec403f833289bf19b424182188563281415844a187c20e4a24ac4830f1a1ada241c69d0dd1080e2e88202890301940248475010d11c6033847101091116032853a8327471486d8481088906260c981888903436c221829b235911a61a283ef0685113e17d892b0861111614e8f4e8317062c4884443833e022c19ac475001506460228ec307ca22841024187866a08040c8818713810b3e5ee8be117de2fac55182cf162911069318f79189d10fe9898eca8877243c3c741f183e2525c17b41f183e20842207cbbb0fde082a0d1c58f1e25017e393897700be2a8c58a87b100f638b202fcaa30c2e13fc2828be517c62a8c58a815917d61ec4393805f17c225dc6f9405f8af22fac2bf85810ade2f9c20c8b1503561ec40ac8aa3049e182c793899b12ee2f440058a0b11fa017c1f680df084e14d404188a70fce13cc276822b008e068c11a84c90416103a20dc7210c910ff6551807f17c101be11f806e87f70fd402b4119a29e54ac08c41c987a607221f4c2bf230d0ebe1538c4486a70d4c277436f98b231745f08c51165a2afc3d785cd26610abe05e953a82f30abc5818a8b0b0215f45b88b7b0a0e0abc5818a8b049e05e45bf82e3115205b41fd4179855e2c0c545824f06de095c1c483f716d2037c0bc8b7d196e22a40b683e882f305e43c0851486df0abc58192ef055e2c0c1b78b7d07fa11021b7c2af1606095c5b68b6b06de0e4443b83d716d218144c18b6e855f10fc1578a8b16f60ebc5bf87af049a1894454816d00f610ea157cb7b055e106a1d7c43f16f609341d78b7108360204545844316fa1ec41c08ecb277a22a4113938c8887110c2b88b76888710fc5bd83af08361be428a8b6d08862dc4126843d0fb61f7c41788a70c3e16fc2a58b6f262a2dac1c783e10a35110e1bd837516d61dbc5b643af875e10fc5bd857f16fa1ec41268625115205b41c08a8b00f64d6c9de43af887e2dec1d784418d662dca21fc57916e210fc5b48a8b00fa037c125856d16ee05641c0939927a22dcc3f08503271910fe2bd8b7c887b0564a89443ba4c22da220dcb710a0e2a2a157cb7b055e0ebc20c8b72855f2dec545850716e20ebc157858116050abe5b882af0ade2dda157cb71136a2dcc5bd841b16d20fb4276849316f213cc06d8a8b00f6093c082815908762df41c093b30fb61f7435988870f7e23045bf94132846166c157443b8afe2dc220dca8b12c2109c21d843d16ee)) (q (ReplayFast.packedGroup 6 0x1376201847b87de0a6c13d44798f4208b43038bd905220b5a22bc29d05a110de1b695410e0110ce15a8098861b06ec1ea820c807b00f4096430b8caa16ea113c1cd13d501f603e824b114e22a43ef816d0306089c24a428d8ef218520f2cfb703ba44b20bed12503ba409a07bc77501ee0624185819281ef0c342ef40af8072516c276403d888602bc22c847300ba00f40be88470f6a03dc8a891dd08f222f426b91e10d2a0f3426e94b482fb110c057845909ca1024260847a81ef110c02e803d015e11cc22c84e50982079448893fd02fa103449780f682fb42cc889847909ae52d40be41e58b0202ba07bc40d27010176146914c807b02bc2c080af0982116422184e5081200f43318413109221c43db884710a61ed4239840b002e01d429a891127fa115c0f284d7142a1434284804701ee007c02e829109f5017601e8663082621243db88470f6a452485191330cf210dc21982bf0d260174386922f24ea2c7222bc52505360a5433c909f0d261c9c1c08377132626945938b3b054e05d45a041e5a96a0794148914922961364a378ae3181644cc05e82c304d20ad45d786d507b2317a057c443098213bc8a680af08ce012a057c44309de45341f2808b09ca102401e84c122a2144422b88470f6a02bc8ee8479117a135ca5a91e08a23110c277808b081602bc8e744ef8116102c2608443051a012c233845b04ea02be2b981d928b6192c33f803909d602bc31d427584ea45aa260c443095255b409684e5081213bc25c828c88131304204412d90d6146c096428d8a220a3414d916c8a2328dc85644c189820a3414d8fc089df453425c840889cb4a6c05080a309bb18ec48844c19f6a0a547cf44bf9f6a280c87d44b1952a2edc5d789a317690ae667682b8893f0c640c4449584964f02238c0eb1449119692984f0882b137c3a2433582120c0427c419b882a3bcc0cd901d20f20a6c19a905c83371054779901d20f20a6c148905d206a066c0454415a03a0a7483c43a987520fcc20a899c88c7198c25f4055847606f402a44579bca104c33190ea803f007c819408187160a0a020d54f00fe0204542402180820082229c6c32595082612982088893077c0ed90108317062c94d414d89a2133c108930f02f100860a6802088572c2c549403586ae1e3a019c035204a00cc78841a983520262214c4291bf206b2214c11111be0752211c3ef11c101be05882b3102a01bc02c434f82ae09cc06f807b11c61f343e48831103e0d3c3cd82d6882b08ec28843e9809211c21dac069050d00ee205803a86575394224431593ce53da17fc00d0fd10be62a186f685df1c7450642b984c627ca03cc37b00f10a962828abe84f3316462984ff157d02a605482b883d7317455f8b8717c207ac62b425b894a258c24f4229898208a42318832845311948864221945a288c7f081db20cd07262a593c6829f273428b858a80972ffc0e4804b26be4b349da814f04420c1c1f883a1015a204c18282792a9d08860a781c900964b349da82210dc6084a110d3f30095053e025935f0be60352025cad5195a053c0258ca718661af411080b508524fbc6208acb0f9108860e48bff029e30cc0258ca715aa32b4127822916ca088456c88230fa2498403a954f071202645e08c4084432ffc0e4822084532b545ff86e31ace088615280988097053c5ff81c926b2012c40980990cb210a41438c4080974d645ff81c91472012c04c414f87b632b45ff81c91472088465886a90d5e012c1148ba50dc60be41fb9359029e0d54279875b02ba03b417787791926206c1e18fbc829f072461993591472012c11486e3174a2ffc12d8f7909e2053c11d876725d61d6c6498cab054e0f0c5f642f997fe072411882570116553c76b83c326b24bac649425b934e1aa45ff81c926b23de4619814f04b61d6c3ae87831956324c2e287ca84b71e342d588f684531abc35482530bda0d547bc814f045201643bc88f70ece145c02d84f084531e943c1924f041e02bc278404b81aa196498880d304a617b4025946506aa13c438d87830cb508861ed81c90ed65244409822110ee022c11480d5292e1964aa28b5505ea0a2c9ac8c51001e290ca7b4229839221dcaa7808b17fe4d641824221839232bc110887316ca2d0c045954f01aa1b8c1c08ed484430f6c3b58cad15aa13fc1fa8c3326b2204c5ff81c9276a0884076828704520d540ae8c93048f0a9c2424229847e08ec9ac8bff039228e427587910ac20164241866f0cda238424294f711ce18cc15e946f005e2754a7e88531c25088640984f309e23de47b5869f0caa015c929849d01aa0eb210accb10b8632aa0f1c53d26bd07260f18c93039232c45ff8ad507760fbc61993c701be0a9c10a83df174a1b8c1149426842b2ffc628826921920b1c85c8817052a081640f82d283c72ffc56a83bb07a60f546288ba501aa1b8c1348247055e20741f787d11f4a3ed4619829f1d39072656a878907c60f5c1f08ba501aa1b8c64981a7048e31445ff83bb055e09a440e8fb70fe20fbc0f1831b1f4906a60d4865f08ce05ba0d4c1a91f920af416184671f9d06a6a918467146505be7da90c90582548a0afc3e921d5056e1ef81c8826f19bc47a40ada6664ff45e080ad06ae0fea01fc4b1026d00d601a803f1df104b60b79108807300e450e81238b06) (q (ReplayFast.packedGroup 6 0x1ec65f842702b22e940a88c390d222ed45d78c972ab21eb4140403f84362c34070827517622a5403d827b04964ecc3ed88872846144c3ef88a70fc205b465f842702b21c34393897912fa15e45da84b12a5e13cc2df80db04762e0c07c83ed016e05c43d894cf021e325c2c986c10aea1a243478bb3110a220493881b50c7e2ee435d803e843703841388691043509c65c180d5152a15f45da824f01c21ec413d8275176253742cc8b9b071209c407a8fe284e3095c070857d176a1ec45c18275176216645cd838907ee0eec13d870d0e72234440688c9106a207c46787d1152a037c0bc824f01f20a8c15082bf04d209c416a8b89262e1e5c0ba82d907362e8213dc27b04fe1604586427f8702038213dc0e104fe2e94070827b0afa2ed213aca950ade2e94070856d04ea2ed20a8c0e10f6237cc54a41018d4202a2070cbb702a22edc16e82d701c22ebc4bd81011e4e234c40984150e322e0c1438b9b06ea09cc01e8f1e82032edc16e8293152a093c4bd8ba50a0e040417188d31771040616b8a95115205b416f810081c32edc07082d7952a01fc03d8ba50b122c32070cbb701c205462c18b0c81c32edc16e8a95052613fc12792a30f92207c1998b9b0e321f343ef80e102f22e0c35e82d715b209c41538369174205440ba836b17110cce54a88d917050b765db838b17360e445868157152a01ec1b68293281a1f840b682dd174a141c24a82df81be2e0a16eca95176e0e44586807b07162e6c0ab836d052650343ed882f176e0e2c5cd838f171215dc5c18eb517610b4635486af0a2e0e82149cbb70af62ed2140c5f1177109fe1c08b0c84f72a5413ac507049e0ccc5c14267a2a647a212dd13f052246aa12ac29521690246048812d00ba0a6c22d827481fb03f465b424585260d1202ac0550a9d08be000854e843b1ec4078417f82fe155c57e85c516010856283850504290866309892129d22c020f9c317093d038e071827883a72a8c5f58bd1049e265465b41cf8cce105a0e3c9c9152506ce064828683631dfc0d0c059032b161c35989a70efe1b3448c80c90d52150c12d89a709da1e2435987872706151c10884e508ee061e1ed8c40807f00fca224171807e1f9a09cc03f116103be35983da8197032c09b800b1026160448894b51e4e0a1c01e40cb826e002c47e4043826e1a7c23b800b1eb2524402180d528ca33cc0fe949716ba07cc275805706c2142c02c406d8f161e14357869f002e1df437587490a2e01b409c80cb09e6556447c83ef047626ac077927082731abc00b869f0dd6145c3c2877d0b02128447c81139eb200f6ab6803c81df162c11f8235002e04e40d0852b0079032e35780170d3e1e143a4877d094609141e680130036008c31783ef07e6015c244817080db1e1435780170d3e1d243be84c724be0fbc7ac847328b5010e336850e805b010c016877f043100b6021873d07e2065433686b7005a011403685830c6901b6324893d039e476a016c187032a4ffc021873d07e219b435b8649099a044c29f8f5911fa00b4141806900da2ccc053c94316c900b63418d0713de4d7c140802d014e087c21488f0814f0cec1f381c7014d00b600b80cd0196094c01680ef04fd0656021873d0d9e01620c3c7430085044e33684d10df21ada021c8930226134c021864900021cc2021c64d02261c5400586ab002e1ac49da851700b20db435984cd09a6010c28a83ef07ea21dc1c7935f27fe061c3d38e5f041a1da429789da830f113c16788df187a2afc5c38b2d069e309a089c187071e065434e87a5030e062c005836d01aa525c021851507de21dc00093ff0862003c0d886b70d7e23ec08941b18d5e4b3c12a836f11be0b3a0cac569030f19640ca4043808619640c381958cae24c42728f58830f010ca4b838f030d010e38a838f0e2a010c2cf818787161852021c0170d561ac428b80590e2a051c35984d30f4e0e2c377890704a6083201fc21d008600fc16881b10682074c0d94043845e0b740218195030e0114033819f294108be13d82d10536099a0e9d45111b5028e05080a30fc9010e01f81b303a60b7c0218dfb045d010e43e885500860b42156c9c51821061e0c3822f83620d020c3c03f030e06ce29681b2830f00fc29f821d1bf621fc44e840b045e182430381871d1a0ab2136c0c102f108b6161831d0a99087601f854305bd074e2a1803e8363151c01fc1b1007e074c16f826d045d074e0e984590362182423782d1032a518442c88810a8a0d04941852b0365074e1168403007e06c411781d305be199c10e422d880600fc0d8822f03a608b429e82ac845b182430384b5045a3af2201c03f036208bc13682df124a0b7422b826684db0b4413682ad04ce100c402839909b9100e440889b0a5206ca136c26d0ee6100c23d826684db1824303885f097a1752116c8631102227c44d85d70366077429c8340843b12cc5af8ebc830f08bc15684bd05bd03fe25e81e10aa9010e22e9460807f00fc68986470af24c442f0403f84ce0b7c16893ff04da06c402180ff020a074c248886710a6202442388ad0536100c13d8371030e0ab401f8340820b51942668da501a903fe9ff826d0c1a1824305860701fe2bc45598af915f60af420183710a424c4431c854e81ff0b449ff826d016a041410e822d01fe1f2440f8479057a) (ReplayFast.packedGroup 6 0x1fe3b58ac918ca030461580df008601fc0ae8c4d054e0b2c08e8205102d01fe95882b11ef205ea021c81318ca2b2402180cb07de3164204850300fe4e8476f40398072115207cc81f106a03e2092cabd189a14146224043899a01b440980d503de010c09285191ed6250a092c4cd01aa01b408281ef008600b415584cb293e33cc1b884f3047e04942af83ef25ed050634f806d0d6d049e27683da81e7000c3318107219a17e40794107857e1382073d0cd01ce43a2079c10909f101f63d7837b020e05e4079807d049a185c17d845902820e2c55a86e70d221cdc21f88cf0a020434455812682831ebc03e8141011211020a0c17308b232a43d7824d0c2e2abc21e8e2d0fbe140408688a7024f2aac09381410c4103ce1bd810702f21ebc03e824d0c2e116455281c90a022aac0e28ab10b86365c9a480f283930dec0b9845919524fa203ec50700fa50aa0e2c127021905be7bc84f28253548c0b782bd05863f3a092c8cd00b1047609490ba806304942df81dd006103460e48475023a344c2a2852b0a8620ec49280d106220d1c0e2939901c5072623a892509da0fa42b9803928b507160cd91c7090e0c5c87a41c191860fa20dacfed1fae0a6c7d341a7877e50d40ea4171a1f642ec87890f302e23c2205fc0bf04d900867f28fd71fb23f7c19086c10041068601f891302f105a65ff8691182505062e18ab08237046c86f90e7219a20b4209411b84de4e043ff91a904c2475208ad49d21cd028e1dd8405068a06aa047cd7725ed00de003803703c60f6a01bc53d0a5600ac27684f3047600dc9388136806f00ac15884ec800f14f4295802b083a001c27984ed04760ac400b927110260712003c52b0a7a1074003885d022a1ada003c0730a86151429e84750af215bc2bf85810146107420f84f7000e14f40398037043e0fbc0e140378a8614f42a5854500e600ac01b85db0c9a03243fc8211011e0d1c234842d07ea2372047c08f12520bf2003c4f70136005ca4888130906046c1f78059043e3d64392800706ba0c942e3837d01ed046e1088007038500de00b803711c1028e20e81c9297100de01b84a11eb101ce06a80730a7a028c2a28d7881a311d49da40a381aa0134129863280e70fbc039893681430bc44f882f480e714ac02680d5040e0aac069865913b601cc1f183d513d63d62039c475014501c602c83a504bd0036006839306ae090c144400d809a046c038800d014235e4039820c8143046c218808f1e5501c605080d0806707f4319402b88de344c29e846f0cde109400880330055013e7bc8f2a80671fe410b856100b100ae038846f0cde109400985452ada492c2958543009e00cc0a0802b0cd221d40eb88c510120e64766829d1f3900ae0c4844902160c7409a87d5100a05a4015822d0b1a148c91d41699dce0a7480941418a8611bc2a2956d00e214ac0278033042219bc212801103360504905829d1ecd0506237832311e253dc33b925f01ca10b42b6814111f6023a019c21102d200cc4a388b7007d05a60c481e51f6e00fc25d91228067492c0b4902b1f2619840f0803f097600ca0b4c1d703be198401f8fb509764482027c211080219bc21280132496013c0d08fb321f240a4896912b1be2076c08586c10cc21f4c01f887b250614742c685510a46039488c90b1012a11fc0b441a18bea06840c492492022042c4f641a18cd20684085868b053a403a0d0c29d213501c6295807108de150c892956d0cde1094027829d248901c6ab6852b00e23ec4806829d1dc101c6ab6852b00e212ec91f911d053a3e02038c46f0cde1094009956d0a8a14ac2a18071224e42649238f8b03ba0c8c01f8211247e03d45558ac110060f6415a40718342150c29585452ada492c14e829f2252409c0be807121ce497c961834921aa0c3c22941a188de19bc212852b0a863de450f4033806640940eb90f482d309745004123853a3b7a04fc31902d1024e1a587c4808b1e3c0de877a803f49aca574003a036000c778829d20d1000e00f8045012612a40014093a0d2024c22c883b20be119c8324093a0ca406c049903f013e3e5415f804520d21994032956d20be06849c08311024606d204fc093207e019480d81ef0a76419483184591ef2027c34d906109b21bf41ff905e808b41a4049903f00ca098c80d9065288e0a1c7bc81b320c21dfc230881301fe0bec0ba92d1034e3e5402281ef09a614b40e041a789520afc2a693810ffe417c42981f282471e140d940ff8d661e7c2bf81228007406c0328093207e000c7ca84d103de14ec82f906520c611647bc809f0d361d7c8304093a7fa0ea443989108007000c0c4901b20d219940d38093108e073c240905e8127419c80d82bf01260194131885303e6417c07f905d036a1ad435687850eb107ce262862720ca418ca449060836b0afc04986d10aaa0bec07b81cb07ce0e940d941a7a0360afc04986650a7a132482f906520c6118c2339381108e17dc17d8311101e072c3c58f3125bd068625584b920c607bc7ca419584a60c320b8d48b09b20fe442b416d8bca1da20acc15903e626820accf071b323ba202ac1f700a9054600b88d280ef065403b410f8eb6068498f40f9834e0a9c2f140e18fba1f843f5816d268d02de40984de807f02dc01f8178816f038413d8a9504362c3412582751762)))) (q (q (ReplayFast.packedGroup 6 0x12a400484d50b4619cc17d84590a8605040cd81b50062070c09488d503ba0a6c32f8663112e05261c0865c8283084417d8459028204a40bc8955270212fa0a0c21108b205040bc822112aa225c3938381127e2c940ba89b282830bec22c81c31f92198c44b852d0282000c14d8f930582405a0a0c1df0cba14dc1c0810b21ce0b0c7ef40318062277a09ec77f0365048e3bf80650365044e3c4808b276a21ca07cc6530da61fd2079c6af028221ca060c0170ef203244c4805d0c2e043456f8409025a046403b83770122322c2e88b9880ef03cc0af406f8b6652b431d406d847a168a015c0770c2e0f6c2df802b00671d6c63380330936016400b84e70cfe2bb4279403380da1e32015c61707b601dc2df806f0a0e141465885d1007e06f4015825301f100ae1ed8017005606f4089881329de0304279823501da00cc105822b120a3d62089c13d02920f1c50a84f10182112c24e8a2480df01bc2e6850115c101be03b8617043206f41ed85bf00dd00ce11a823f0cb6005401993ae8183516c0728f58805706f41cf8521196a16dc3d2849d086a289422384c30cda00ac285406f84a6164456080c100de03e61f780f1841e08349888e4080df2aac1298ad50112010c568806f15720a9c22f40c186f60df4060858315d101de30b8077042a11f203bc0f10a02141c2df8ae50b8a00fc1f1813b15562ae403b8ac100b205dc134881516ae2b42078c04b0a0a170456d40c390c244ba05fc1a1017e030c55140d198520ebc5f1407faaba558a012ca85004a2cbc060807f07760f5c1f18b41007e2c7405e8b2701be0a9c13480f9102e0b1203fc0d1004a2cbc58e82690182252c021807f0016437446989a481a32c740608025165e252c1de83c9168200fc3ae94010d5e1aa408940c1804a2cbc5428b530182034458e83cb04d201d4a7b89e30cb20376409828681a303c40608b53004a2cbc54280dd12224a6c58e83cb04d203447d380bd0aba00fa078c041011603760608b53004a2cbc58e83cb04d23c22060c0dd169e15ec5a98025165e2d4437380f11686030404580410d223e42078c0dd0af22d3a060c0dd169e15e458e85431686009459780c1011609a47ac8f790e75030606e8b4f0e86030206ec3bb16a6009459780dd07aa2c745a081230b7e0c4c0de80f102ca09a40b98151134a0fbc8764165804a094c1ea8d9d02ca06f40c981738a8e0f545a08b1d04a600941058659005a250468b840f0f462c9c143824682cb18b40f840f1963a009459786df0dce2d44134815101e20b1c11293f882a300940a88b2e82471d3c542824f004a2cbc9b886df0dce2d44091815185b20b6c59d838b1ac5048e542824f0f5e1884451883527f203c61538b2681bb0eec5a9803f163a12644528819150a00941578b2e804b2a140918b4f004a0eec1f083df07a62c745a9803f0d4e2d02012c123169e2a140788b510f62054409d8703007e037458e80bd164e179c06f8b4d0b8a506401283c309fe2d045a59359070d03760788b51024603720a8c12302a203c45a880dd950a2d3c1c18b3b01ba05945a1415196a603c45a88123169e0bec54280432a822c7406a803f280e02f41e78b27080e3fac7f380df034a15040cd821d03a103c60918b4f150a55141c7803f02a22c745a980bd164e1ebc06f80f10afe2d0a0b2c0430015048e2bc8a85164e037c02080c12a8a36a401f83bb07a62c745a088e301f21f22060cb4316a2010404581e3018101fe5a1808b1a0e01047bc80c116a2022c03f8c408183341c7bc8f59150a1a447c284fd16964d6458e83ef11bd01fe5a1807f011601040218b271a0e3de47968f5904e60e2c59d407f9686119c23680431686022c6838f791e460a447854043806e010c1f780c10d52005c33780730056151403f87a509061d743c18685056e04760b28211013205e203fd56d008601fc02c40c1808619bc35b83f12ada01fe1838c40808755b44c24027806e3102006cac918ca03044fe8043001a04740b9807f10e62d9446986af004e2cd406a87a514ce0e1208ed35901624ffc9fe8a3d095e22d442d848d024501fe0bd86431902010c03f811c82f752444098c8100861adc132869f02390036021866f001a32044099491026e099408e400d8cde010c5648c2b01be319406089fd0d52009c08987570eba1d6c3bf84e90f06313463c82a704ee0f0c5c8825316224f7417b817b0712193c19586470316344c9888485123a00320bdc36d187e09cc1698821106250a463985710ae60e4a013cc2b13fa010c354811302f6313415380590ef2145c61f88f903f209cc2428027031644ca0bdc75d0ef20eca089d3c727fa27dc3ae80230519010e5648c650182010c089817b03520f5c9e3404380da010a089c3ef18ca22d432c80d507c6204c143811283530fbc6158c6513fa19bc0a0817b09c61df43c588d3054e07e4338417b8cde05041f78ac918ca0304409817b189a0f546ed8409274227bc51e898482f7204c3378141077630ac5648c65018227f4153827718f23dbc298411d95923194060876b185605ec33786b707e206a450d8307189a0a9c1e2811d226906a6564887316ca2cd45c88ddb00f60f3c0688ed682f731940b98b6501aa22d20b9c00b18b2237c0c581a880ff01fc1dd83cf078a2e446268253001e02240ae89ab06a5) (ReplayFast.packedGroup 6 0xfc00e85351222005c004847506fe11cc22c807507e61e8c01e806527fa020c0179447069214542bc856f0efa4e840d9803b0c82192c32686730d020f4425480870a9e179403789eb00e20e5402a800301ee046c4218597108e20941a6888310de433202aca6700aa1eec697837d112d01560d58b3515062cc43968b1e807b00f402a83d307ae0e9400e853500b200ec0a3841b0c29015600e8535007a11cc12f83e10076051c15486490e4224f201ec01d07e61e8c014803f122211d422c8009068600f40e58089056a15fc2bc856f00aa10dc00180f700be210c2ca825b219901561f1816b06c6020c11c8def0075011e181831b203100f60148009003a0fcc3d1803f122211d422c857f0af215bc9fe8409068600f4380800301ee017c0af952d1086165c25c8077108e1e2c41283e7020e0e541a690cc807b005c1b1836504721e941dc877d07cd00a601f801d0a6a244400b800908ea0dfc22c8047261a020c07d80630a8200a41f98103025e14bc9a783a702b615fc17d832f0b1a0d8c260812d081204646af8847109a21ec45d803d127e01840b3829b052a3434857403d807a4e040838134807b04548664029803a011c041854101f64c34488847508e600245b2852f269e0cfc79383f7028e08c4014880b007900a62dc80290f4a24f201fc01d00aa0024986803e80ab0074004803f00ca020c017891127fa18d429a801708ea0dfc23984590f560a0c9d081b30c82192c043832700da015c119825907e616f41a3928b0ade168402f8e7514ce015202bc06d0c82192c043868106924ff422c83f70ade1df43fc809106860f4c1ad89eb00ae16b42d984d4812319043fc84a90c9a0f440c48d4700e2064c084809109aa17f41f3839505ca20a442787bd08264874978946f2331024641e84c9286a082c1f3408789da13cc11a823f07ee1ddc2de825f0d3e3c9c1a183e107a6032c15486b1092627ac4c8406d86220fcc036406f868e0d0c1e98147055205b43bc406d85f600c40a381ed05ea01c41af8056803b160400e405586fe062408b8e75053644a49a0910a807f099c061829b04a900ee40993a1007900764398017003a00f4032828327421df4409401d8ae6160c2be887303220f9400e803b033a065c00486ab0d661ac401f83270c7601b4037815b00aa0eac1d18e6d1212021a02ac01d07ce097c02a81af010f0174071803101ee34bc04f8303030a4062037c191003a005c2f294351ede153c1a18925009206bc05982a880db090429585a70a4d00fe00e9531015e108426484930fd900ee35093330fde18ea018c18903260c0407b4009801215f40458579001300c401d819f001200f201dc0310012150c045800b007900c600b80090cda150c25486b30d5600c404589110a6a11cc005823d127a192428b872b0ce6250429f854705f655049fe92db0076263c208823507ee0bac0968119081202ec37a8111070201da01dc4a91016163430c852d025a00ec01f893f00c20a6c04d4061881a43644018093216500fe01d80b9013643aa018c5830b020f9401884cd0992005c355819f0cda002428f819d032e1acc25485430ae608f4036879f05f6550443993fd07a60bac01f8493130e10240968119022207540488076807f0f949fe8017107a07641938a3f0f4a0304204812d00ba043403b92e306ee024464440318b02150c018853b124500c61f2818d033e150c00880610a7e135405380ce801300fc33680650012067c01885810226160c9ef403f8012160405b800907ca044c0328087088a19b40cf803104c6150c29f82f909aa192c34080c9007e01bc40540b7822602da01fc4930ed20bb4141403184c6193407c828a8013048c296803f0a7e0194041801327fa00bc31a930d04c619b42a1808b047a00c400480e70d3e032c3ac80ff05f60cc409e858d0b66116400580b907e61e3c1a4810b018a0a6c09f904b1f3a0afc4a8410b8cd6199491287c52375031614d813f12a2200c08587c5238646ec0628fd4827f1ffc4038825109e105c4ab40b988b2000c3cc80b9026904f61e98768817302e48d4884323aa3f640f3854c81734e046f2884710f602e47e8949d1fbd02e615f918522e602e48c14135a3b23f8c0af938081cf14fc2a1863501cd00fe29f86350a8600fc073c4d5016f204c9d0403f807e14fc0328083005e18d498682630cda150c34f86b7121212a402c86cf0116002c036800901fe19cc19882fb01363ea4883901f21a2077408481350fa6209443d852d220a1b2ca4e82e90b1a0e543b4409b88b2198c44b8413108e14b441280b701363e4c7d88fa30d323e9205bd02921d2435c34c91248137026c2fc817d03ba0ddc17390188137116404d90cd0292406204dc4590136000c813837705cd026e19a80e6807f14fc032808300264ff431a930d0cda150c7da813f22564424890902b097a00fc34f86b70116116400480ff06620bec21790d8807f098c33684d513de00fc01288130d6e4fcc10884df1a2e13dc19b809b0702057a004c63512224ff49868543001601941088031001200fc1108025070202dc0948141142102de1318c13027a02da0a0c1c30252077c0f0829b1f25002600480fe806318d448885430cda12a42dd869f094a1adc48488fa801318d4986854300160cf43698065010600bc48893fd04c6)) (q (ReplayFast.packedGroup 6 0x141c55b807d150100ce7968f0108ce0a3c2a18f22805f30245eb8bf1078209cc4328f24804700441f780130d5614cc4f793b5002a008c015802d11c100ae27880eb09da01ac1c9858b088e0bfc324402389da0066177838b0c92111c2c54011802612a435993b5002a00ac4dc8023005200bc7bc83ef07ea0e0c1c780350f1e0c1c1418285002219343d380190cf61f8a017cf79021a038c01d83cb07de05c2011c0130d6600ac4dc93b5005e32e401180e300761e7c37389d4804700bc65c80130d6600ac4dc810d276a005435886ab002e0db41f783f50706008c1f5870f0b16053c01984d30a7e15042f2824511c100ce35886ab002e1d243a394f7079e0f143d68f2b0ee61cd44648139006608f436c88010a8a016a019d4f70d56192449e844d0ac602a447388e109b606dc5d38131192900be1c780130d6600ac4dc810d276a038c1e581e8805704349da80130d66183c01580e300760f2c114955f03d100ae009810d276a005435583ef07ea0e0c01393ff27fa00a40548213065253dc16185630451008e3088c8880270f6c1b6803700260054045801b07de0fd49ac80230056035410988e1111e0ab419686e280570f6c27880ed01d608ec04594f7002e03c451285bf041202d4016802b11be270c608802518264934555402b87b613c406d808b0096058c6548c051cae2aa2011c3db006e004c00a801b26b2022c1f794f707ea008c15884f300be057411d81ad0bd203c2011c0172922204c2d183db26b20fd41f784eb00460e0c015815d1ed61952015c0172922204c2d194f713120d145ae814b042623840d683390559008e24294f706a60c24011812501a20e5c01781b918b1008e0ae85d90761006e40983b502dd004e1ed86af0d5200dc00b93b5002a053c35f81770dd600cc00d80130576148c09389ef09e2013c11d823501e2035447080d880370f6c35786a9002e006c0119311142a07ec15c94b1096e3cac470802b1821006e1ed82bb0a46034c256812713de2384608802b009d006601b81371a26133c00c810d02f227bc4f24019899e04dc68986ab009a0064299806900320fd4014935327fa02a410994f7272a006c1618aef02fe08a441b80f508a2159c0d1404d8d56005426781371a260134028806980523caa028c1d5272a4d4a026c4a911c204a418281c31ef20a7421581d502e237e4352402791be134400c8098803b005c1688027002e1acc03688d3276a00b4108854524aa493c08783f51882195418586c70039009e9c1801716220fd41f186b3005a1aa407782d101e2493c232401d8d66012a00cc30508da04a200ac1990032007400a858107de0e341c4839104ae4ed40c780270f3e06c44fb86b30c0a035c4704027803a0fbc1c683890722123c36980230cda1c149fe811e803315f400e838d0722009ca768257003a0e341c880271a2e0e241f785810032063c0548941050a4ed429f852d29ee3cac02682c9001e069a026c1530d22308c55a8507018d009e0c78581071200741f78257276a14fc013821102f2181418a4027802a095c3598632803b0134013825707de0e341c483910b0215f400c843109164cec0bc88dd276a0072026c18f0b024ed4013857d071a0fbc1c4839104ae013421888dd0ae601bc470404d84ae01342b9806e809b026407188e1008b0a0c034816e804f15f41c680150b020fbc1c48257276a063c1218633019e0b3412180cf0c66005c0b080a5086237d435984f1008a038c620401da9ee084c090828f03b613d414b8ee8802b16049da8014803316740d54015871216041f7838d0722095c0a28573004e15f400c818f002a0044141806f0c2a0334026801d099a1acca7b84f10f3e08ec218822301d2237c0d6401d8d6631043cf830901c50066013857d028a15cc1c48011050616041f783910032035429f82510cb60074278818680330fbc01380d50ab615f40268257028a15cc1c48011002a16041c68391031e01bc050800f003204cc2ff81f512e20d5200cc64d0ca6115400c92b1024d009e0a2838900220a0c0288421004d01c60d583fd03a501be1598097015101b635786a90a2e1baa032c253032a0004974406380f60f2403c812b01c1018634f84ec80bf000c683405b845e135202bc43905360a647724031806203da023c4a901aa16ea018c0310632011a02ac00308ed00fe12c86290be217742f9803f27320e749ec403fa7e6096431485f1007d014e4c581b2807f17749668259273203542be839d0af6078c2a0853f1eb20ea401f83d300a632a44bb81591daa3d4c78380bf0da1014e7ac8f7902aa1e744bf82b1109500fe4c589ea807b11cc7ac403b81c609a40864035847200d2017c501054900a635080ac804316fc029401d837a016a004c2490405000e221801d01160074004847308ea244429a803f005200bc9668311068e008401e865707ee2d9430a8701046a4b6c00184f327fa511c75b856f00be00ec219403d8afe002400e847308ea00fc014802f00420d1c18892cd12221c045b2800307ee02749fe92db046a13cc2b7805f013200ee46a818103b61022010c347259a14d4488851516ca0fdc9fe92db046208cc11a84f300420edc02c825f0e424e84135402186220d1c0d584590f4a4ec41b3856f0b42017c09480990e5e060400188d503b60f3c010402f8052) (q (ReplayFast.packedGroup 6 0x5504071803b0f3e0df43b1400196660754141800106e64ea2002c015003e002c02f80130d561acc358800700063d64002800f09aa00fc00881c70036005c00e8007007e005408683cf0e8e0de4004800d15ba095c1f980bd168e01ec76b40118d561acc358801f002e13cc0228493046a08fc010400f802a007c00984c909da0014005805f000e00fc0e386b3003604341e780031eb21aac3588017001e0fdc0068011003b1de447c4011847216b41d580210ef5003e003800307e623c2006c007133a1d1c004800f017a2b72002c00700063d6400986b3000a17ac5b28253011207dc113400580264e6c003800b00063d6400a801f0d561ac400b84d50022053c02c800d06f2094c105878f000a2402008c143011d003600b800d09e5002e00a801f00261acc09b84ed0a8a133c0018d130952001c00881470c9200fc0868f590d0203240df800b0a861c5465c837d01c60d1c1e983f30fe62374a9a89ce8027004c00f801507b6008c40984f3076a001c00e4023802a007c1ed81270562005c03080070d5e1d6c02c80f3029d008600387790b7a1b6c3f9877707ed00560018014803f000c003895c803b000c7ac401988320154003803d08323de402a400b8032003c0af829d21721d4c871800b21c1006676a8f33057e3c1a008c0110832010a008c0110027001c01f4011800e150c1a180190816004407180128023010c26286ab000e19bc27684f1047e16f492f8011000e3d6200dc60f137100662a180070a8a00c2002c0052abe001c7ac857103b1001602f857b07b6001400c86b3137100162bd83db00be071c00387150a8e15ec1ed80170bfa00b435886ab0a2e001c38a80050d0a032437f801d28a6351c1f9820a803315ec1ed858300be006437986ff0e7a09e449e8649019204343a38009168e018c56e40198af60f6c00387148027004c00ac0071309004e009800709020172009c00723a6440c14d92208023019c23a8049010a07042b98038801f015c4cb400d81da11c4046400b812a1a6c00f4007800e4d7c29f83ef00161e0ca71400b800e002c007935f0a7a00540458011001a4ffc058888e801b002c00a8007001e4d7c29f853d07de0044006801301163104a7b88e1020a058a009c08b06da32a458d8aa917ae3104a7b801317e20e0c1c58be12ab60a3c4ea401381be092c13981571e46060c25c92b30fc10036008800d1026001c005800f07de4d7c29e853f002a022c12c805f29e615942358f6b063e040446f8c410a062a045518ab715420e3c1c18771156a29bc5524011801a204c003800b07de4d7c29e853f002a022c12c836d00960094020805f29e615942358f6b063e040446f8be3155630541c7838304961dc4609816925022fca007c00704b2004c18383f1006a02a4006801127063694007949112890046003935f04b2004c2a0801080270d4446e4011800e4d7c18383f104b200443c195650f164bd40294011801a035400580071ef24d7c29e805f009614fc18383f104b2204c142890507060e2c2d5885b07de01646f485ad03d606aa006c0070bde4d7c003400b8af2001e003800b00063102005c00b0d66001c00a8443001a004c1dd8f79002232a400c8d070a8a053200ccbd7180a2c6c5548c0901be09349b782e28023001c1fa80351ef2004c1dd800d002a008c3d284430052002c35586b3003200440138099005a1334121858b139e27bc21d827d0ed206ec0ea4013800e110c1f781fe801b004c005c0070022110c62080290046003400580730cde15143fc811c801b001c00a84431882008c0148019003600342c5802d07de02040ff809907ea0e3c1c581cd004208dc2a481bd003a1dea011c30700b1006e00384431882005c92f86832abe1fec00d400d8f4a001c2218c41002200541f781ff07ea00d42b58571242a49fc297852d00be195430d804b0b76011c05a865901ba1b2409d80a300e2003455f807f01f900660088007223e490414e80031f0500462a08015000e00ac0458c41003215c401580e5000e00a400c802d002200543a0805907e21d1c011805f071616fc1b6802f071e0fbc30d8099059d00be36f83ef0132301458d82f3181100ae00c800b0cde133c3a086be8033006429e800a8033005404580071882006400a835706b23de490740198022006434e80230f4a000c003802b1ef23102015c007002a0fd423b920f006a3102011c66f26990066001800711f23102008c015002e1aa4357878b0f06016416887790e920e4c400898d00060b840a740078022002c0038011002710640054011802a022c00c80130022133405884230022008c00a80130d56557c01783570056129c6a180ab07f500be47c828306f20fd40e6402b87164ea2011c0150032004c0088017092e124c04584c9099a008c2c5839f0d660fbc9ac8027038608040ea402381160fbc1c58045075900660098011021a005424984c9099a1aac359808b00460fbc1fa80451e56044403294e5072616c400c402381161ac400b86ab0ef2124c26486b307de0fd41c1838b26b21e7c00c8f7906a213cc3e183b480333cac08883dd00ca4f7412f83088023004c00a801113de13b400c802300220fbc00a80130d660db401782cf071e00aa017d3b500220fbc4f7802329ee004c3558533090a005465484d70d6612a4017803311fe) (ReplayFast.packedGroup 1 0x30002006400f804308ed000600986b3002a007c00284cd09da001c01f801b005a32e4269800b00be000c7ac821f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34791 : (runProg 6 (evenMask 217) (s34791,get4 s34791 0) p34791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h82 h84 h86 h88 h96 h104 h106 h108 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u88 Z2889 88) 118) 120)
  have u116 := (R u120 (R u118 (R u88 Z2898 88) 118) 120)
  have u128 := (R u120 (R u118 (R u88 Z2900 88) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7012,(R u1 Z3 1)⟩,⟨Z714,Z4414,(R (R Z7715 u104 104) u116 116),Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5374 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2394,Z6304,Z2394,Z2394⟩⟩,⟨⟨(R u20 Z161 20),Z3703,(R Z7130 u104 104),(R u20 Z161 20)⟩,⟨Z963,(R (R Z4735 u72 72) u86 86),Z963,Z963⟩,⟨Z1880,Z5583,Z1880,Z1880⟩,⟨(R u113 Z2635 113),(R Z6576 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3976 u72 72),(R Z7249 u82 82),(R Z378 u24 24)⟩,⟨Z1291,(R Z4900 u72 72),Z1291,Z1291⟩,⟨Z2041,Z5871,Z2041,Z2041⟩,⟨(R u106 Z3008 106),(R Z6748 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z589 u44 44),Z4160,(R Z7427 u104 104),(R Z589 u44 44)⟩,⟨(R u20 Z1414 20),(R Z5090 u87 87),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6099,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3210,(R Z6863 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7044 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4476,(R (R Z7751 u104 104) u116 116),(R u15 Z732 15)⟩,⟨(R u106 Z1756 106),(R Z5411 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2477 u44 44),Z6412,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7175 u82 82),(R u65 Z221 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R (R Z4784 u72 72) u86 86) u87 87),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1919,Z5694,Z1919,Z1919⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6627,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u72 72),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1307,(R Z4948 u86 86),Z1307,Z1307⟩,⟨(R u106 Z2110 106),(R Z5963 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3062 127),Z6768,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z612,(R Z4264 u86 86),(R Z7476 u116 116),Z612⟩,⟨Z1478,Z5129,Z1478,Z1478⟩,⟨Z2319,(R Z6144 u104 104),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z6902 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,Z7071,(R u1 Z44 1)⟩,⟨(R u79 Z753 79),Z4572,(R (R Z7827 u104 104) u116 116),(R u79 Z753 79)⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨(R u113 Z2525 113),Z6479,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z263,Z3847,(R Z7194 u82 82),Z263⟩,⟨Z1084,(R Z4817 u72 72),Z1084,Z1084⟩,⟨(R Z1948 u54 54),Z5779,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2920 49),(R Z6691 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z497,Z4068,Z7321,Z497⟩,⟨Z1337,Z4993,Z1337,Z1337⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6008,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u108 Z3107 108),Z6789,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4310 u86 86),(R Z7617 u104 104),(R u79 Z657 79)⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨Z2350,(R Z6196 u82 82),Z2350,Z2350⟩,⟨Z3375,(R Z6929 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,Z7109,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1824,Z5553,Z1824,Z1824⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7229 u82 82),(R u15 Z309 15)⟩,⟨Z1247,(R Z4867 u72 72),Z1247,Z1247⟩,⟨Z1989,Z5812,Z1989,Z1989⟩,⟨Z2966,Z6725,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z539 79),(R Z4126 u86 86),Z7354,(R u79 Z539 79)⟩,⟨Z1387,Z5050,Z1387,Z1387⟩,⟨(R u108 Z2223 108),Z6056,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),(R Z6832 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R Z4356 u87 87),(R Z7664 u116 116),Z691⟩,⟨(R u96 Z1539 96),(R Z5330 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2377,Z6236,Z2377,Z2377⟩,⟨Z3436,Z6978,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z7021 u104 104),(R u1 Z9 1)⟩,⟨Z718,Z4422,Z7729,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5381 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6316,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z191 u84 84),Z3718,Z7136,(R Z191 u84 84)⟩,⟨(R Z967 u84 84),(R Z4750 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1892,Z5613,Z1892,Z1892⟩,⟨(R u20 Z2656 20),(R Z6591 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3988 u72 72) u86 86),(R (R Z7254 u82 82) u116 116),(R u1 Z414 1)⟩,⟨Z1295,Z4908,Z1295,Z1295⟩,⟨(R Z2051 u56 56),Z5914,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u63 Z3019 63),(R Z6753 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4174,Z7433,(R u108 Z595 108)⟩,⟨(R u96 Z1426 96),Z5106,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2288 108),Z6108,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u118 Z3221 118),Z6870,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3560,(R Z7049 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z736 15),Z4492,(R Z7767 u116 116),(R u15 Z736 15)⟩,⟨Z1770,(R Z5422 u87 87),Z1770,Z1770⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6424 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7179 u82 82),(R u65 Z232 65)⟩,⟨Z1026,(R (R Z4789 u72 72) u86 86),Z1026,Z1026⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R u120 (R u118 Z2781 118) 120),(R Z6639 u104 104),(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨Z470,(R Z4034 u72 72),(R Z7282 u82 82),Z470⟩,⟨Z1315,(R Z4962 u87 87),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5972,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3073,Z6773,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R Z4276 u86 86),Z7568,(R u15 Z622 15)⟩,⟨Z1482,Z5152,Z1482,Z1482⟩,⟨Z2329,(R Z6159 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z6907 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7078,(R u65 Z65 65)⟩,⟨(R u15 Z762 15),Z4586,(R Z7850 u116 116),(R u15 Z762 15)⟩,⟨Z1809,Z5526,Z1809,Z1809⟩,⟨(R u113 Z2529 113),Z6492,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z272,Z3858,(R (R Z7199 u82 82) u116 116),Z272⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z4822 u72 72),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u118 Z1958 118),Z5785,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2930 49),(R Z6707 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4084,Z7334,(R u106 Z503 106)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u106 Z2179 106),(R Z6020 u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3125 63),Z6808,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4318 u87 87),Z7639,Z669⟩,⟨Z1517,Z5186,Z1517,Z1517⟩,⟨Z2357,(R Z6204 u82 82),Z2357,Z2357⟩,⟨Z3392,Z6936,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z7115 u116 116),(R u65 Z126 65)⟩,⟨(R u20 Z875 20),Z4680,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1831,Z5558,Z1831,Z1831⟩,⟨(R u49 Z2550 49),(R Z6543 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R Z7234 u82 82),(R u15 Z320 15)⟩,⟨Z1260,(R Z4874 u72 72),Z1260,Z1260⟩,⟨Z2002,Z5824,Z2002,Z2002⟩,⟨Z2980,(R Z6731 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z551 79),Z4134,Z7361,(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),(R (R Z5073 u86 86) u87 87),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨Z3175,Z6839,Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4368 u87 87),(R Z7686 u116 116),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5335 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u106 Z2381 106),Z6255,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3451,(R Z6985 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7033,(R u65 Z19 65)⟩,⟨Z722,Z4448,Z7735,Z722⟩,⟨(R Z1734 u42 42),(R Z5386 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6327,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3724,(R Z7154 u104 104),(R u1 Z195 1)⟩,⟨(R u20 Z974 20),(R Z4755 u72 72),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨(R u20 Z2667 20),(R Z6603 u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u72 72),(R Z7261 u82 82),(R u1 Z426 1)⟩,⟨Z1299,Z4917,Z1299,Z1299⟩,⟨(R Z2056 u56 56),Z5930,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 Z3030 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z603,Z4185,(R Z7441 u116 116),Z603⟩,⟨(R u96 Z1439 96),Z5111,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2301,Z6125,Z2301,Z2301⟩,⟨(R u63 Z3234 63),(R Z6882 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7055,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4506,(R Z7781 u104 104),(R u79 Z742 79)⟩,⟨Z1785,(R Z5439 u87 87),Z1785,Z1785⟩,⟨(R u49 Z2512 49),Z6452,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7184 u82 82),(R u65 Z239 65)⟩,⟨Z1046,(R (R Z4794 u72 72) u86 86),Z1046,Z1046⟩,⟨Z1929,Z5760,Z1929,Z1929⟩,⟨(R u120 (R u118 Z2791 118) 120),(R Z6651 u104 104),(R u120 (R u118 Z2791 118) 120),(R u120 (R u118 Z2791 118) 120)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4048 u72 72),Z7294,(R Z482 u42 42)⟩,⟨Z1321,Z4971,Z1321,Z1321⟩,⟨(R u106 Z2167 106),Z5991,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3092 u44 44),Z6780,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4290 u86 86),Z7582,(R u15 Z633 15)⟩,⟨(R Z1494 u95 95),Z5159,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2339,(R Z6172 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3270 63),(R Z6911 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3641,Z7096,(R Z87 u82 82)⟩,⟨(R u79 Z785 79),Z4604,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,Z5542,Z1813,Z1813⟩,⟨(R u113 Z2533 113),Z6504,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3864,(R Z7217 u82 82),(R Z295 u72 72)⟩,⟨Z1145,(R Z4840 u72 72),Z1145,Z1145⟩,⟨(R u118 Z1969 118),Z5794,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2946 113),Z6715,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4098,(R Z7340 u116 116),Z512⟩,⟨Z1369,Z5027,Z1369,Z1369⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z6818,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z678,(R Z4332 u87 87),Z7644,Z678⟩,⟨(R Z1521 u32 32),(R (R Z5313 u86 86) u87 87),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2364,(R Z6212 u82 82),Z2364,Z2364⟩,⟨Z3397,Z6959,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,Z7120,(R u65 Z130 65)⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨Z1848,Z5565,Z1848,Z1848⟩,⟨(R u113 Z2575 113),Z6555,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z354,Z3902,(R Z7239 u82 82),Z354⟩,⟨Z1282,(R Z4879 u72 72),Z1282,Z1282⟩,⟨(R (R Z2027 u104 104) u119 119),Z5834,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z2992,Z6736,Z2992,Z2992⟩⟩,⟨⟨Z562,Z4142,(R Z7396 u116 116),Z562⟩,⟨Z1397,(R Z5078 u86 86),Z1397,Z1397⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6075 u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3190,Z6847,Z3190,Z3190⟩⟩,⟨⟨Z703,Z4384,Z7693,Z703⟩,⟨(R u96 Z1644 96),(R Z5342 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 Z2386 106),(R Z6268 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7040 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z728 15),Z4462,Z7744,(R u15 Z728 15)⟩,⟨(R u106 Z1749 106),(R Z5393 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2468,(R Z6340 u116 116),Z2468,Z2468⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R Z7160 u116 116),(R u1 Z207 1)⟩,⟨(R u20 Z984 20),(R Z4763 u72 72),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1906,Z5671,Z1906,Z1906⟩,⟨(R u49 Z2717 49),Z6615,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4004 u72 72),(R Z7268 u82 82),(R u65 Z441 65)⟩,⟨Z1303,(R Z4940 u86 86),Z1303,Z1303⟩,⟨(R Z2104 u42 42),Z5956,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6763 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4256 u86 86) u87 87),Z7452,(R u108 Z607 108)⟩,⟨Z1456,Z5117,Z1456,Z1456⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨(R u63 Z3239 63),Z6891,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R Z7061 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4554,(R Z7802 u104 104),(R u79 Z747 79)⟩,⟨Z1789,(R Z5484 u87 87),Z1789,Z1789⟩,⟨(R u49 Z2517 49),Z6464,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z255,Z3794,(R Z7190 u82 82),Z255⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z4804 u72 72) u87 87),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨(R u63 Z2820 63),(R Z6663 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4060 u86 86),Z7303,(R u106 Z489 106)⟩,⟨Z1330,Z4978,Z1330,Z1330⟩,⟨(R u106 Z2171 106),Z6000,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3096 u44 44),Z6784,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4298 u86 86),Z7591,(R u79 Z646 79)⟩,⟨(R Z1499 u95 95),Z5164,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2344,(R Z6188 u82 82),Z2344,Z2344⟩,⟨Z3324,Z6917,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z7104 u116 116),(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4620,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u113 Z2537 113),Z6520,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3874,(R (R Z7224 u82 82) u116 116),(R (R Z299 u72 72) u86 86)⟩,⟨Z1235,(R Z4862 u72 72),Z1235,Z1235⟩,⟨Z1978,Z5806,Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z6721,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4114,(R Z7346 u104 104),(R u15 Z519 15)⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨(R Z2212 u44 44),Z6043,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6826 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z685,(R Z4348 u87 87),(R Z7649 u116 116),Z685⟩,⟨Z1532,(R (R Z5323 u86 86) u87 87),Z1532,Z1532⟩,⟨(R Z2373 u42 42),(R (R Z6224 u82 82) u116 116),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3696,(R Z7125 u116 116),(R u20 Z155 20)⟩,⟨(R u20 Z925 20),Z4718,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6567,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3942,(R Z7244 u82 82),(R Z374 u24 24)⟩,⟨Z1287,(R Z4890 u72 72),Z1287,Z1287⟩,⟨Z2034,Z5859,Z2034,Z2034⟩,⟨(R u106 Z3003 106),(R Z6741 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z579,Z4153,Z7422,Z579⟩,⟨Z1404,(R Z5083 u86 86),Z1404,Z1404⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6087,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3200,(R Z6853 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z708,Z4402,(R Z7705 u104 104),Z708⟩,⟨Z1659,(R Z5350 u86 86),Z1659,Z1659⟩,⟨Z2390,(R Z6284 u116 116),Z2390,Z2390⟩,⟨Z3463,(R Z6998 u116 116),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7013 u116 116),(R u1 Z5 1)⟩,⟨Z715,Z4416,(R Z7717 u104 104),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5377 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2398,Z6308,Z2398,Z2398⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3704,Z7131,(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4737 u72 72),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1885,Z5586,Z1885,Z1885⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z3978 u72 72),(R (R Z7250 u82 82) u104 104),(R Z379 u24 24)⟩,⟨Z1292,(R Z4905 u86 86),Z1292,Z1292⟩,⟨Z2043,Z5882,Z2043,Z2043⟩,⟨(R u106 Z3010 106),(R Z6749 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4168,Z7428,(R Z590 u44 44)⟩,⟨(R u96 Z1421 96),(R Z5093 u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6100,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u118 Z3211 118),(R Z6865 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7045 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z733 15),Z4478,(R Z7753 u104 104),(R u15 Z733 15)⟩,⟨(R u106 Z1758 106),(R Z5413 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2478,Z6416,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z7176 u82 82),(R u65 Z225 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4785 u72 72) u86 86),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1920,Z5701,Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4020 u72 72),(R (R Z7277 u82 82) u104 104),(R u65 Z452 65)⟩,⟨Z1308,(R Z4950 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2115 106),(R Z5964 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3063 127),Z6769,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4266 u86 86),(R Z7483 u116 116),Z618⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z6904 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7072,(R u1 Z45 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4574,(R (R Z7831 u104 104) u116 116),(R (R u79 Z757 79) u95 95)⟩,⟨Z1800,Z5522,Z1800,Z1800⟩,⟨(R u113 Z2526 113),Z6480,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z267,Z3848,(R (R Z7195 u82 82) u104 104),Z267⟩,⟨Z1093,(R Z4818 u72 72),Z1093,Z1093⟩,⟨Z1955,Z5781,Z1955,Z1955⟩,⟨(R u49 Z2921 49),(R Z6692 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4070,Z7331,(R u106 Z498 106)⟩,⟨(R Z1338 u82 82),Z5012,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6015,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6790 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4312 u86 86),(R Z7627 u116 116),(R u79 Z658 79)⟩,⟨Z1508,Z5179,Z1508,Z1508⟩,⟨Z2351,(R Z6199 u82 82),Z2351,Z2351⟩,⟨Z3376,Z6931,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z7110,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,Z5554,Z1825,Z1825⟩,⟨(R u49 Z2544 49),Z6537,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7230 u82 82),(R u15 Z315 15)⟩,⟨Z1248,(R Z4868 u72 72),Z1248,Z1248⟩,⟨Z1990,Z5813,Z1990,Z1990⟩,⟨Z2969,Z6727,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z543 79),(R Z4128 u86 86),(R Z7355 u104 104),(R u79 Z543 79)⟩,⟨(R Z1388 u95 95),Z5052,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2224 108),Z6059,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z6835,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R Z4362 u87 87),(R Z7669 u104 104),Z692⟩,⟨(R u96 Z1542 96),(R Z5331 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2378,Z6244,Z2378,Z2378⟩,⟨Z3437,(R Z6979 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7023,(R u1 Z12 1)⟩,⟨Z719,Z4424,(R Z7731 u116 116),Z719⟩,⟨Z1712,(R Z5382 u86 86),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6320,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3719,Z7139,(R (R Z192 u72 72) u84 84)⟩,⟨(R Z969 u87 87),(R (R Z4752 u72 72) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,Z5616,Z1893,Z1893⟩,⟨(R u20 Z2657 20),(R Z6592 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3990 u72 72) u87 87),(R Z7256 u82 82),(R u1 Z415 1)⟩,⟨Z1296,Z4911,Z1296,Z1296⟩,⟨Z2052,Z5918,Z2052,Z2052⟩,⟨(R u63 Z3023 63),(R Z6754 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z599,Z4176,Z7434,Z599⟩,⟨(R u96 Z1427 96),Z5107,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2293 108),Z6112,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u118 Z3223 118),(R Z6871 u116 116),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z7050 u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z4496,(R Z7769 u104 104),(R u15 Z737 15)⟩,⟨Z1773,(R Z5427 u87 87),Z1773,Z1773⟩,⟨(R u49 Z2509 49),Z6436,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7180 u82 82),(R u65 Z233 65)⟩,⟨Z1027,(R (R Z4790 u72 72) u86 86),Z1027,Z1027⟩,⟨Z1925,Z5756,Z1925,Z1925⟩,⟨(R u120 (R u118 Z2782 118) 120),(R Z6640 u104 104),(R u120 (R u118 Z2782 118) 120),(R u120 (R u118 Z2782 118) 120)⟩⟩,⟨⟨Z471,(R Z4036 u72 72),(R (R Z7287 u82 82) u116 116),Z471⟩,⟨Z1317,Z4966,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5980,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3082,Z6775,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z630 15),(R Z4278 u86 86),(R Z7575 u116 116),(R u15 Z630 15)⟩,⟨Z1483,Z5153,Z1483,Z1483⟩,⟨Z2330,(R Z6160 u116 116),Z2330,Z2330⟩,⟨(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R Z6908 u82 82),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7079 u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z4588,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,Z5527,Z1810,Z1810⟩,⟨(R u113 Z2530 113),Z6495,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z282,Z3860,(R Z7201 u82 82),Z282⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4824 u72 72),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1959,Z5790,Z1959,Z1959⟩,⟨(R u49 Z2932 49),(R Z6708 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4086,Z7335,(R u106 Z504 106)⟩,⟨Z1343,Z5021,Z1343,Z1343⟩,⟨(R u106 Z2180 106),Z6025,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3126 63),Z6814,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,(R Z4320 u87 87),(R Z7640 u116 116),Z671⟩,⟨Z1518,Z5188,Z1518,Z1518⟩,⟨Z2358,(R (R Z6207 u82 82) u104 104),Z2358,Z2358⟩,⟨Z3393,(R Z6939 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7117,(R u65 Z127 65)⟩,⟨(R u20 Z876 20),Z4688,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1834,Z5560,Z1834,Z1834⟩,⟨(R u49 Z2551 49),(R Z6544 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R Z7235 u82 82) u116 116),(R u79 Z341 79)⟩,⟨Z1261,(R Z4875 u72 72),Z1261,Z1261⟩,⟨Z2016,Z5828,Z2016,Z2016⟩,⟨(R Z2986 u42 42),Z6732,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4136,(R Z7367 u116 116),(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),(R Z5074 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3177,(R Z6841 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z696,Z4370,Z7688,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5336 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2383,Z6256,Z2383,Z2383⟩,⟨Z3452,Z6988,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7035 u116 116),(R u65 Z20 65)⟩,⟨Z723,Z4452,(R Z7738 u116 116),Z723⟩,⟨Z1735,(R Z5388 u86 86),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6328,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R (R Z7155 u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R u20 Z978 20),(R Z4758 u72 72),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1899,Z5663,Z1899,Z1899⟩,⟨(R Z2668 u56 56),(R Z6604 u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3998 u72 72),(R (R Z7262 u82 82) u116 116),(R u65 Z434 65)⟩,⟨Z1300,Z4920,Z1300,Z1300⟩,⟨Z2083,Z5938,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6758 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4186,Z7444,(R u108 Z604 108)⟩,⟨(R Z1444 u84 84),Z5113,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2302,Z6128,Z2302,Z2302⟩,⟨(R u63 Z3235 63),(R Z6884 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7056,(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z4508,(R Z7795 u116 116),(R u79 Z743 79)⟩,⟨Z1786,(R Z5464 u87 87),Z1786,Z1786⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z244,Z3771,(R (R Z7185 u82 82) u116 116),Z244⟩,⟨Z1048,(R (R Z4795 u72 72) u86 86),Z1048,Z1048⟩,⟨Z1931,Z5762,Z1931,Z1931⟩,⟨(R u120 (R u118 Z2793 118) 120),(R Z6652 u104 104),(R u120 (R u118 Z2793 118) 120),(R u120 (R u118 Z2793 118) 120)⟩⟩,⟨⟨(R Z483 u42 42),Z4050,Z7295,(R Z483 u42 42)⟩,⟨Z1324,Z4974,Z1324,Z1324⟩,⟨(R u106 Z2168 106),Z5992,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3093,Z6781,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R Z4292 u86 86),(R Z7585 u116 116),(R u15 Z634 15)⟩,⟨(R Z1495 u95 95),Z5160,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2341,(R Z6175 u82 82),Z2341,Z2341⟩,⟨Z3317,(R Z6913 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7097,Z88⟩,⟨(R u96 (R u79 Z787 79) 96),Z4606,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨(R u113 Z2534 113),(R Z6507 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3866,(R (R Z7220 u82 82) u104 104),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1150 u24 24),(R Z4848 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u118 Z1970 118),Z5795,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4100,Z7342,(R u15 Z513 15)⟩,⟨Z1370,Z5028,Z1370,Z1370⟩,⟨Z2203,(R Z6035 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3138 63),Z6819,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z679,(R Z4334 u87 87),(R Z7645 u104 104),Z679⟩,⟨(R u96 Z1527 96),(R (R Z5314 u86 86) u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2368,(R Z6219 u82 82),Z2368,Z2368⟩,⟨Z3412,Z6960,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3691,(R Z7121 u104 104),Z139⟩,⟨(R u20 Z922 20),Z4704,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z1853 108),Z5573,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2594,Z6556,Z2594,Z2594⟩⟩,⟨⟨Z357,(R Z3915 u87 87),(R Z7240 u82 82),Z357⟩,⟨Z1283,(R Z4881 u72 72),Z1283,Z1283⟩,⟨(R (R Z2028 u104 104) u119 119),Z5853,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u106 Z2994 106),Z6737,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z565,Z4144,Z7411,Z565⟩,⟨Z1398,(R Z5079 u86 86),Z1398,Z1398⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6076 u104 104),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3196,Z6848,Z3196,Z3196⟩⟩,⟨⟨Z705,Z4388,(R Z7694 u116 116),Z705⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5343 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u106 Z2387 106),Z6272,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7041 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z729 15),Z4464,(R Z7745 u116 116),(R u15 Z729 15)⟩,⟨Z1750,(R Z5396 u86 86),Z1750,Z1750⟩,⟨Z2469,Z6348,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z211 1),Z3742,(R Z7167 u116 116),(R u1 Z211 1)⟩,⟨(R u20 Z985 20),(R Z4764 u72 72),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1911,Z5676,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u72 72),(R (R Z7269 u82 82) u116 116),(R u65 Z446 65)⟩,⟨Z1304,(R Z4942 u86 86),Z1304,Z1304⟩,⟨(R Z2105 u42 42),Z5957,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),Z6764,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,(R Z4258 u86 86),(R Z7458 u116 116),Z608⟩,⟨Z1469,Z5118,Z1469,Z1469⟩,⟨Z2314,Z6139,Z2314,Z2314⟩,⟨(R u63 Z3241 63),(R Z6894 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R Z7065 u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4556,(R Z7816 u116 116),(R u79 Z748 79)⟩,⟨Z1796,(R Z5495 u87 87),Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R Z6467 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z256,Z3823,(R Z7191 u82 82),Z256⟩,⟨(R Z1075 u87 87),(R Z4813 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1939,Z5767,Z1939,Z1939⟩,⟨(R u63 Z2821 63),(R Z6664 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z491,(R Z4062 u87 87),(R Z7304 u116 116),Z491⟩,⟨Z1333,Z4982,Z1333,Z1333⟩,⟨(R u106 Z2172 106),(R Z6003 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3097 u44 44),Z6785,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4300 u86 86),(R Z7594 u116 116),(R u79 Z647 79)⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨Z2345,(R Z6189 u82 82),Z2345,Z2345⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,Z7106,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,Z5549,Z1819,Z1819⟩,⟨(R u113 Z2538 113),(R Z6524 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z300,Z3875,(R Z7226 u82 82),Z300⟩,⟨Z1236,(R Z4863 u72 72),Z1236,Z1236⟩,⟨Z1980,Z5807,Z1980,Z1980⟩,⟨(R u113 Z2956 113),Z6722,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4116,Z7349,(R u15 Z525 15)⟩,⟨Z1381,Z5043,Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z6044,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z6828,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4350 u87 87),(R Z7653 u104 104),Z688⟩,⟨Z1533,(R (R Z5326 u86 86) u87 87),Z1533,Z1533⟩,⟨(R Z2374 u42 42),(R Z6231 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3432,Z6974,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3697,Z7127,(R u20 Z158 20)⟩,⟨(R u20 Z926 20),Z4720,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,Z5579,Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z6568,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z375,Z3950,(R (R Z7245 u82 82) u116 116),Z375⟩,⟨Z1288,(R Z4894 u72 72),Z1288,Z1288⟩,⟨Z2035,Z5864,Z2035,Z2035⟩,⟨Z3004,Z6744,Z3004,Z3004⟩⟩,⟨⟨Z586,Z4154,Z7423,Z586⟩,⟨(R u20 Z1408 20),(R Z5084 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6088,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3201 u54 54),(R Z6856 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z709,Z4404,Z7711,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u106 Z2391 106),Z6291,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3465,Z7005,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R Z7018 u104 104),(R u1 Z6 1)⟩,⟨Z716,Z4418,Z7722,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5378 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,Z6311,Z2401,Z2401⟩⟩,⟨⟨(R Z189 u72 72),Z3706,Z7133,(R Z189 u72 72)⟩,⟨(R (R Z965 u84 84) u87 87),(R Z4742 u72 72),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z1886,Z5608,Z1886,Z1886⟩,⟨(R (R Z2645 u116 116) u119 119),Z6587,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨Z406,(R Z3980 u72 72),(R Z7251 u82 82),Z406⟩,⟨Z1293,(R Z4906 u87 87),Z1293,Z1293⟩,⟨Z2045,(R Z5886 u82 82),Z2045,Z2045⟩,⟨Z3013,(R Z6751 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z591 u44 44),Z4169,Z7430,(R Z591 u44 44)⟩,⟨Z1423,Z5103,Z1423,Z1423⟩,⟨(R u108 Z2286 108),(R Z6103 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u118 Z3212 118),(R (R Z6866 u104 104) u116 116),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R (R Z7046 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z734 15),Z4480,(R Z7756 u116 116),(R u15 Z734 15)⟩,⟨Z1761,(R Z5414 u86 86),Z1761,Z1761⟩,⟨(R Z2479 u44 44),Z6420,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7177 u82 82),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4786 u72 72) u86 86),Z1023,Z1023⟩,⟨Z1922,Z5704,Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R Z6631 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,(R Z4028 u72 72),(R Z7279 u82 82),Z459⟩,⟨Z1312,(R Z4951 u86 86),Z1312,Z1312⟩,⟨(R u106 Z2116 106),Z5967,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3068,Z6771,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R Z4268 u86 86),(R Z7487 u116 116),(R u15 Z619 15)⟩,⟨Z1480,Z5148,Z1480,Z1480⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R Z6905 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7073,(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4576,(R Z7837 u116 116),(R u15 Z759 15)⟩,⟨Z1801,Z5523,Z1801,Z1801⟩,⟨(R u113 Z2527 113),(R Z6483 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z269,Z3849,(R Z7196 u82 82),Z269⟩,⟨(R Z1097 u24 24),(R Z4820 u72 72),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u118 Z1956 118),Z5782,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2926 49),Z6699,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4074,Z7332,(R u106 Z500 106)⟩,⟨(R Z1339 u82 82),Z5016,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6016,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6792,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4314 u87 87),(R Z7631 u116 116),(R u79 Z659 79)⟩,⟨Z1509,Z5183,Z1509,Z1509⟩,⟨Z2352,(R Z6200 u82 82),Z2352,Z2352⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7111 u104 104),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4676,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨(R u49 Z2545 49),Z6539,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R (R Z7231 u82 82) u104 104),(R u15 Z317 15)⟩,⟨Z1256,(R Z4871 u72 72),Z1256,Z1256⟩,⟨Z1993,Z5816,Z1993,Z1993⟩,⟨Z2976,(R Z6728 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z544 79),(R Z4130 u87 87),Z7358,(R u79 Z544 79)⟩,⟨(R Z1389 u95 95),Z5053,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2225 108),Z6060,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),(R Z6836 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4364 u87 87),(R (R Z7670 u104 104) u116 116),Z693⟩,⟨Z1545,(R Z5332 u86 86),Z1545,Z1545⟩,⟨(R u106 Z2379 106),Z6248,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3439,Z6981,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R Z7024 u116 116),(R u1 Z15 1)⟩,⟨Z720,Z4432,Z7733,Z720⟩,⟨Z1724,(R Z5384 u86 86),Z1724,Z1724⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3721,(R Z7145 u104 104),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z972 20),(R (R Z4753 u72 72) u87 87),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1894,Z5621,Z1894,Z1894⟩,⟨Z2661,Z6599,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3992 u72 72) u87 87),(R (R Z7258 u82 82) u104 104),(R u1 Z421 1)⟩,⟨Z1297,Z4912,Z1297,Z1297⟩,⟨(R Z2053 u56 56),Z5922,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z3024 63),(R Z6755 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4182,(R Z7437 u104 104),(R u108 Z600 108)⟩,⟨(R u96 Z1432 96),Z5109,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R Z3226 u128 128),(R Z6878 u116 116),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7052 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z739 15),Z4498,Z7772,(R u15 Z739 15)⟩,⟨Z1774,(R Z5429 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2510 49),(R Z6440 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R (R Z7181 u82 82) u104 104),(R u65 Z237 65)⟩,⟨Z1031,(R (R Z4791 u72 72) u86 86),Z1031,Z1031⟩,⟨Z1926,Z5757,Z1926,Z1926⟩,⟨(R u118 Z2787 118),(R (R Z6643 u104 104) u116 116),(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨Z473,(R Z4044 u72 72),(R Z7289 u82 82),Z473⟩,⟨Z1318,Z4969,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5984,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3084,(R Z6776 u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z631 15),(R Z4280 u86 86),Z7577,(R u15 Z631 15)⟩,⟨Z1491,Z5156,Z1491,Z1491⟩,⟨Z2331,Z6167,Z2331,Z2331⟩,⟨(R u63 Z3265 63),(R Z6909 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7081,(R u65 Z68 65)⟩,⟨(R u15 Z765 15),Z4592,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1811,Z5528,Z1811,Z1811⟩,⟨(R u113 Z2531 113),Z6496,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z291,Z3861,(R Z7215 u82 82),Z291⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4825 u72 72),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u118 Z1960 118),Z5791,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2940 113),Z6713,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4088,(R Z7336 u104 104),(R u106 Z505 106)⟩,⟨Z1364,Z5024,Z1364,Z1364⟩,⟨(R u106 Z2181 106),Z6027,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3127 63),(R Z6815 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R Z4322 u87 87),Z7642,Z676⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨Z2362,(R (R Z6208 u82 82) u104 104),Z2362,Z2362⟩,⟨Z3394,Z6942,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7118,(R u65 Z128 65)⟩,⟨(R u20 Z877 20),Z4692,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1837,Z5562,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6547,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,(R Z7237 u82 82),(R u79 Z344 79)⟩,⟨Z1262,(R Z4877 u72 72),Z1262,Z1262⟩,⟨(R (R Z2024 u104 104) u119 119),Z5830,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R Z2989 u42 42),Z6733,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4138,(R (R Z7380 u104 104) u116 116),(R u79 Z556 79)⟩,⟨Z1394,(R Z5075 u86 86),Z1394,Z1394⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6071,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3183,Z6844,Z3183,Z3183⟩⟩,⟨⟨Z697,Z4374,Z7689,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨Z3454,(R Z6989 u116 116),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7037 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),Z4454,Z7740,(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),(R Z5389 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6336,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R Z7157 u104 104),(R u1 Z201 1)⟩,⟨(R u20 Z979 20),(R Z4759 u72 72),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1900,Z5664,Z1900,Z1900⟩,⟨Z2700,Z6607,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),(R Z4000 u72 72),(R Z7264 u82 82),(R u65 Z437 65)⟩,⟨Z1301,(R Z4938 u86 86),Z1301,Z1301⟩,⟨Z2095,(R Z5942 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R Z6760 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z605,Z4188,(R Z7446 u104 104),Z605⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨(R u63 Z3237 63),Z6889,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7057,(R u1 Z38 1)⟩,⟨(R u79 Z744 79),Z4510,(R Z7799 u104 104),(R u79 Z744 79)⟩,⟨Z1787,(R Z5473 u87 87),Z1787,Z1787⟩,⟨(R u49 Z2515 49),Z6456,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z247,Z3773,(R Z7187 u82 82),Z247⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4797 u72 72) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1933,Z5763,Z1933,Z1933⟩,⟨(R u118 Z2796 118),Z6659,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R Z484 u42 42),Z4052,Z7296,(R Z484 u42 42)⟩,⟨Z1326,Z4975,Z1326,Z1326⟩,⟨(R u106 Z2169 106),Z5995,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3094 u44 44),Z6782,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z643,(R Z4294 u86 86),Z7587,Z643⟩,⟨(R Z1496 u95 95),Z5161,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2342,(R Z6176 u82 82),Z2342,Z2342⟩,⟨Z3318,(R (R Z6914 u82 82) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7100 u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4608,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,Z5545,Z1815,Z1815⟩,⟨(R u113 Z2535 113),Z6512,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3868,(R Z7221 u82 82),(R (R Z297 u72 72) u86 86)⟩,⟨(R Z1153 u24 24),(R Z4859 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1972 u104 104),Z5802,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2952 113),Z6719,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4104,Z7343,(R u15 Z517 15)⟩,⟨Z1371,Z5030,Z1371,Z1371⟩,⟨Z2204,(R Z6036 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3140 63),(R Z6822 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,(R Z4336 u87 87),Z7646,Z682⟩,⟨(R u96 Z1529 96),(R (R Z5315 u86 86) u87 87),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2369 u42 42),(R Z6220 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3417,(R Z6968 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3692,Z7122,Z141⟩,⟨(R u20 Z923 20),Z4708,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u108 Z1859 108),Z5575,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2595 49),(R Z6559 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z366,Z3922,(R (R Z7241 u82 82) u104 104),Z366⟩,⟨Z1285,(R Z4882 u72 72),Z1285,Z1285⟩,⟨Z2031,Z5856,Z2031,Z2031⟩,⟨(R u106 Z2997 106),Z6739,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z567,Z4150,(R Z7416 u104 104),Z567⟩,⟨(R u20 Z1402 20),(R Z5080 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u108 Z2273 108),Z6079,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3198 u54 54),(R Z6849 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z706,Z4392,(R Z7698 u104 104),Z706⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5346 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2388,Z6279,Z2388,Z2388⟩,⟨Z3460,(R Z6994 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z7042 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4466,Z7747,(R u15 Z730 15)⟩,⟨(R u106 Z1752 106),(R Z5404 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2475 u44 44),Z6404,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),Z3745,(R Z7171 u116 116),(R u1 Z212 1)⟩,⟨(R u20 Z986 20),(R Z4766 u72 72),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1912,Z5679,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6619 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u72 72),(R (R Z7272 u82 82) u104 104),(R u65 Z447 65)⟩,⟨Z1305,(R Z4943 u86 86),Z1305,Z1305⟩,⟨(R Z2107 u42 42),Z5959,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z6766,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4260 u86 86),(R Z7470 u104 104),(R u108 Z609 108)⟩,⟨Z1470,Z5123,Z1470,Z1470⟩,⟨Z2316,Z6140,Z2316,Z2316⟩,⟨(R u63 Z3242 63),(R Z6898 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7069,(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4560,(R Z7819 u104 104),(R u79 Z750 79)⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨(R u49 Z2520 49),(R Z6468 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z261,Z3830,(R Z7192 u82 82),Z261⟩,⟨Z1081,(R Z4814 u72 72),Z1081,Z1081⟩,⟨Z1942,Z5774,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6671,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4064 u87 87),Z7306,(R u106 Z492 106)⟩,⟨(R Z1335 u82 82),Z4987,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6004 u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6786 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4306 u86 86),Z7596,(R u79 Z648 79)⟩,⟨Z1505,Z5167,Z1505,Z1505⟩,⟨Z2347,(R Z6192 u82 82),Z2347,Z2347⟩,⟨Z3326,Z6921,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,Z7107,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,Z5550,Z1821,Z1821⟩,⟨(R u113 Z2540 113),Z6532,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3876,(R Z7227 u82 82),(R u15 Z305 15)⟩,⟨Z1238,(R Z4864 u72 72),Z1238,Z1238⟩,⟨Z1983,Z5809,Z1983,Z1983⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4118,(R Z7350 u116 116),(R u15 Z530 15)⟩,⟨Z1382,Z5047,Z1382,Z1382⟩,⟨(R u108 Z2217 108),Z6051,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),Z6829,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4352 u87 87),(R Z7657 u116 116),Z689⟩,⟨Z1536,(R Z5327 u86 86),Z1536,Z1536⟩,⟨(R u106 Z2375 106),(R Z6232 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3433,(R Z6975 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3699,Z7128,Z159⟩,⟨(R u20 Z927 20),Z4732,(R u20 Z927 20),(R u20 Z927 20)⟩,⟨Z1874,Z5580,Z1874,Z1874⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3954,(R Z7247 u82 82),(R Z376 u24 24)⟩,⟨Z1289,(R Z4897 u72 72),Z1289,Z1289⟩,⟨Z2037,Z5865,Z2037,Z2037⟩,⟨(R u106 Z3005 106),(R Z6745 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z587 u44 44),Z4155,Z7424,(R Z587 u44 44)⟩,⟨(R u20 Z1409 20),(R Z5086 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6091 u116 116),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3203 u54 54),Z6859,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z711,Z4406,(R Z7712 u104 104),Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u106 Z2392 106),Z6292,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3467,(R Z7006 u116 116),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R (R Z7019 u104 104) u116 116),(R u1 Z8 1)⟩,⟨Z717,Z4420,(R Z7727 u116 116),Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5380 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6312,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3716,(R Z7134 u116 116),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4745 u72 72),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1887,Z5609,Z1887,Z1887⟩,⟨Z2655,Z6588,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3986 u72 72) u86 86),(R Z7253 u82 82),(R u1 Z411 1)⟩,⟨Z1294,Z4907,Z1294,Z1294⟩,⟨Z2048,Z5890,Z2048,Z2048⟩,⟨Z3018,(R Z6752 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z594,Z4172,(R Z7431 u116 116),Z594⟩,⟨Z1424,Z5105,Z1424,Z1424⟩,⟨(R u108 Z2287 108),(R Z6104 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u118 Z3220 118),(R Z6868 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R Z7047 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),Z4490,(R Z7763 u116 116),(R u15 Z735 15)⟩,⟨Z1765,(R Z5421 u87 87),Z1765,Z1765⟩,⟨(R u108 Z2493 108),(R Z6423 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7178 u82 82),(R u65 Z227 65)⟩,⟨Z1025,(R (R Z4787 u72 72) u86 86),Z1025,Z1025⟩,⟨Z1923,Z5753,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6632 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z460,(R Z4032 u72 72),(R (R Z7280 u82 82) u116 116),Z460⟩,⟨Z1314,(R Z4957 u87 87),Z1314,Z1314⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨Z3071,(R Z6772 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4274 u86 86),Z7567,(R u15 Z621 15)⟩,⟨Z1481,Z5149,Z1481,Z1481⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z6906 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7074,(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z4584,(R Z7841 u116 116),(R u15 Z760 15)⟩,⟨Z1808,Z5524,Z1808,Z1808⟩,⟨(R u113 Z2528 113),(R Z6484 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z270,Z3854,(R Z7198 u82 82),Z270⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4821 u72 72),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1957,Z5784,Z1957,Z1957⟩,⟨(R u49 Z2929 49),Z6700,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4076,Z7333,(R u106 Z501 106)⟩,⟨(R Z1340 u82 82),Z5017,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6019 u116 116),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3124,Z6807,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R Z4316 u87 87),(R Z7636 u104 104),(R u79 Z660 79)⟩,⟨Z1510,Z5185,Z1510,Z1510⟩,⟨Z2356,(R Z6203 u82 82),Z2356,Z2356⟩,⟨Z3380,Z6935,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z7114,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4678,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,Z5557,Z1830,Z1830⟩,⟨(R u49 Z2549 49),Z6540,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R Z7232 u82 82),(R u15 Z318 15)⟩,⟨Z1259,(R Z4872 u72 72),Z1259,Z1259⟩,⟨Z2001,Z5823,Z2001,Z2001⟩,⟨Z2978,Z6730,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),(R Z4132 u87 87),(R Z7359 u116 116),(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),Z5056,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2230,Z6063,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6838,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4366 u87 87),(R Z7682 u116 116),Z694⟩,⟨(R Z1551 u86 86),(R Z5334 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u106 Z2380 106),Z6252,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3449,Z6982,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7031 u116 116),(R u1 Z18 1)⟩,⟨Z721,Z4436,(R Z7734 u104 104),Z721⟩,⟨(R Z1733 u42 42),(R Z5385 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6324 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z194,Z3722,Z7148,Z194⟩,⟨(R u20 Z973 20),(R Z4754 u72 72),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1896,Z5628,Z1896,Z1896⟩,⟨(R u20 Z2662 20),Z6600,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3994 u72 72),(R Z7259 u82 82),(R u1 Z424 1)⟩,⟨Z1298,Z4916,Z1298,Z1298⟩,⟨(R Z2055 u56 56),(R Z5926 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 Z3025 63),(R Z6756 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4184,Z7440,(R u108 Z601 108)⟩,⟨(R u96 Z1433 96),Z5110,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6880,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7053,Z35⟩,⟨(R u15 Z741 15),Z4500,(R (R Z7779 u104 104) u116 116),(R u15 Z741 15)⟩,⟨Z1782,(R Z5437 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z7182 u82 82),(R u65 Z238 65)⟩,⟨Z1032,(R (R Z4793 u72 72) u86 86),Z1032,Z1032⟩,⟨Z1928,Z5759,Z1928,Z1928⟩,⟨(R u120 (R u118 Z2790 118) 120),(R (R Z6644 u104 104) u116 116),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4046 u72 72),(R (R Z7291 u82 82) u116 116),(R Z481 u42 42)⟩,⟨Z1320,Z4970,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5988,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,Z6778,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z632 15),(R Z4284 u86 86),(R Z7581 u104 104),(R u15 Z632 15)⟩,⟨Z1492,Z5157,Z1492,Z1492⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7095,(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4600,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,Z5530,Z1812,Z1812⟩,⟨(R u113 Z2532 113),Z6500,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3863,(R Z7216 u82 82),(R (R Z294 u72 72) u86 86)⟩,⟨Z1141,(R Z4828 u72 72),Z1141,Z1141⟩,⟨(R u118 Z1967 118),Z5792,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2943 113),(R Z6714 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z506,Z4092,Z7339,Z506⟩,⟨Z1366,Z5025,Z1366,Z1366⟩,⟨(R u106 Z2187 106),Z6028,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z677,(R Z4324 u87 87),Z7643,Z677⟩,⟨Z1520,Z5192,Z1520,Z1520⟩,⟨Z2363,(R Z6211 u82 82),Z2363,Z2363⟩,⟨Z3395,(R Z6943 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,Z7119,(R u65 Z129 65)⟩,⟨Z889,Z4694,Z889,Z889⟩,⟨(R u108 Z1846 108),Z5564,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6548,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3894 u72 72),(R Z7238 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1273,(R Z4878 u72 72),Z1273,Z1273⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2990 u42 42),Z6735,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R Z7392 u116 116),(R u79 Z557 79)⟩,⟨(R u20 Z1396 20),(R Z5076 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6072,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3189,(R Z6845 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z702,Z4376,(R Z7690 u104 104),Z702⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5339 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u106 Z2385 106),Z6264,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3455,Z6991,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7038 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z727 15),Z4456,(R Z7741 u104 104),(R u15 Z727 15)⟩,⟨(R Z1737 u42 42),(R Z5392 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2454,(R Z6339 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z206 1),Z3739,Z7159,(R u1 Z206 1)⟩,⟨(R u20 Z980 20),(R Z4760 u72 72),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1901,Z5667,Z1901,Z1901⟩,⟨(R u49 Z2712 49),Z6608,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4002 u72 72),(R (R Z7265 u82 82) u104 104),(R u65 Z440 65)⟩,⟨Z1302,(R Z4939 u86 86),Z1302,Z1302⟩,⟨Z2096,Z5955,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4254 u86 86) u87 87),(R Z7450 u116 116),(R u108 Z606 108)⟩,⟨Z1452,Z5115,Z1452,Z1452⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨(R u63 Z3238 63),Z6890,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7058,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4512,(R (R Z7800 u104 104) u116 116),(R u79 Z746 79)⟩,⟨Z1788,(R Z5477 u87 87),Z1788,Z1788⟩,⟨(R u49 Z2516 49),Z6460,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z250,Z3774,(R Z7189 u82 82),Z250⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z4798 u72 72) u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z1935,Z5764,Z1935,Z1935⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6660,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4058 u86 86),Z7297,(R Z485 u42 42)⟩,⟨Z1327,Z4977,Z1327,Z1327⟩,⟨(R u106 Z2170 106),Z5996,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3095 u44 44),Z6783,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4296 u86 86),Z7589,(R u79 Z645 79)⟩,⟨(R Z1497 u95 95),Z5163,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2343,(R Z6184 u82 82),Z2343,Z2343⟩,⟨Z3320,(R Z6916 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7103,(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4616,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1817,Z5546,Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z6519,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3873,(R Z7223 u82 82),(R Z298 u86 86)⟩,⟨(R Z1154 u24 24),(R Z4860 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6720,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4108,Z7344,(R u15 Z518 15)⟩,⟨Z1375,Z5032,Z1375,Z1375⟩,⟨(R Z2210 u44 44),Z6040,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z684,(R Z4346 u87 87),Z7648,Z684⟩,⟨(R u96 Z1530 96),(R (R Z5317 u86 86) u87 87),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2370 u42 42),(R (R Z6223 u82 82) u116 116),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3418,Z6971,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z150,Z3694,Z7124,Z150⟩,⟨(R u20 Z924 20),Z4716,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5576,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2596 49),(R Z6560 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z368,Z3938,(R Z7242 u82 82),Z368⟩,⟨Z1286,(R Z4889 u72 72),Z1286,Z1286⟩,⟨Z2032,Z5858,Z2032,Z2032⟩,⟨(R u106 Z3001 106),Z6740,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z576,Z4152,Z7417,Z576⟩,⟨(R u20 Z1403 20),(R Z5082 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u108 Z2276 108),Z6080,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3199 u54 54),Z6852,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z707,Z4398,(R Z7702 u116 116),Z707⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5348 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2389,Z6280,Z2389,Z2389⟩,⟨Z3462,Z6997,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z7043 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4468,(R Z7750 u104 104),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),(R Z5408 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2476 u44 44),Z6408,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R Z7173 u82 82),(R u1 Z213 1)⟩,⟨(R u20 Z990 20),(R Z4767 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1918,Z5683,Z1918,Z1918⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6620 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4014 u72 72),(R (R Z7274 u82 82) u104 104),(R u65 Z449 65)⟩,⟨Z1306,(R Z4947 u86 86),Z1306,Z1306⟩,⟨(R Z2108 u42 42),Z5960,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),Z6767,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4262 u86 86),(R (R Z7471 u104 104) u116 116),(R u108 Z611 108)⟩,⟨Z1471,Z5128,Z1471,Z1471⟩,⟨Z2318,(R Z6143 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3243 63),(R Z6901 u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,Z7070,(R u1 Z43 1)⟩,⟨(R u79 Z751 79),Z4568,(R (R Z7820 u104 104) u116 116),(R u79 Z751 79)⟩,⟨Z1798,Z5517,Z1798,Z1798⟩,⟨(R u49 Z2524 49),Z6472,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3842,(R Z7193 u82 82),Z262⟩,⟨Z1082,(R Z4816 u72 72),Z1082,Z1082⟩,⟨(R Z1945 u54 54),Z5775,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z495 106),Z4066,Z7320,(R u106 Z495 106)⟩,⟨(R Z1336 u82 82),Z4989,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6007,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3101,Z6787,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R Z4308 u86 86),(R Z7614 u104 104),(R u79 Z656 79)⟩,⟨Z1506,Z5171,Z1506,Z1506⟩,⟨Z2348,(R Z6195 u82 82),Z2348,Z2348⟩,⟨Z3327,Z6922,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z7108,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,Z5551,Z1822,Z1822⟩,⟨Z2541,Z6535,Z2541,Z2541⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R Z7228 u82 82),(R u15 Z308 15)⟩,⟨Z1239,(R Z4866 u72 72),Z1239,Z1239⟩,⟨Z1984,Z5810,Z1984,Z1984⟩,⟨Z2965,(R Z6724 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4120,Z7352,(R u15 Z531 15)⟩,⟨Z1383,Z5049,Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z6052,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),Z6830,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R Z4354 u87 87),(R Z7660 u104 104),Z690⟩,⟨(R u96 Z1538 96),(R Z5328 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2376,Z6235,Z2376,Z2376⟩,⟨Z3434,Z6976,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3701,Z7129,(R u20 Z160 20)⟩,⟨Z943,(R Z4733 u72 72),Z943,Z943⟩,⟨Z1879,Z5582,Z1879,Z1879⟩,⟨(R u113 Z2634 113),(R Z6575 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3970,(R Z7248 u82 82),(R Z377 u24 24)⟩,⟨Z1290,(R Z4899 u72 72),Z1290,Z1290⟩,⟨Z2039,Z5868,Z2039,Z2039⟩,⟨(R u106 Z3007 106),Z6747,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z588 u44 44),Z4156,Z7426,(R Z588 u44 44)⟩,⟨Z1410,(R Z5087 u86 86),Z1410,Z1410⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6092 u116 116),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u118 Z3208 118),Z6862,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z712,Z4408,(R Z7714 u104 104),Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5373 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u106 Z2393 106),Z6303,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3488,(R Z7009 u104 104),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34791 ok34791)
