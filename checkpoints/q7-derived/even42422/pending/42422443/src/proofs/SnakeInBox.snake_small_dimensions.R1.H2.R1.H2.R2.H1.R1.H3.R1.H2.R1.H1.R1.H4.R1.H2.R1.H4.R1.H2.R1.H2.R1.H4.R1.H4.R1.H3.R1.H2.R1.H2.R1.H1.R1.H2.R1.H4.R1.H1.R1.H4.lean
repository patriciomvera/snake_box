import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s18576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 79170474541072) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 1044940126306500620) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 945847186716229670) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980598971)) (node (node (lf 2885804043) (lf 1134999473395925016) (lf 2885804043) (lf 2885804043)) (node (lf 3288719377) (lf 882810542942093372) (lf 3288719377) (lf 3288719377)) (node (lf 1567320846287716436) (lf 9002920932959310135346) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3375385)) (node (node (lf 14161240211) (lf 7895981175048344272936) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 7231871349203642138632) (lf 33539064487979) (lf 33539064487979)) (lf 16712016103) (lf 3342675)) (node (node (lf 121508719730837) (lf 981902372551442484) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012421) (lf 765688905688498188) (lf 7047012421) (lf 7047012421)) (lf 9224480056519836713138) (lf 117660831105048))) (node (node (node (lf 873778601320824964) (lf 6420241635954756255760) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1044936279962468488) (lf 1044916484390510612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327403610181) (lf 846770192460939306) (lf 64327403610181) (lf 64327403610181)) (lf 114852675792889672121417788)) (node (node (lf 9887652997285959254020) (lf 138546787024920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376620322962) (lf 1098986074036666436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 876645) (lf 8560262128882793775160) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 10000416900) (lf 6715398563727063498796) (lf 10000416900) (lf 10000416900)) (node (lf 8389107771) (lf 846751500763267080) (lf 8389107771) (lf 8389107771)) (lf 16040943787) (lf 3309929)) (node (node (lf 1564833) (lf 9298140911126400680014) (lf 1564833) (lf 1564833)) (node (lf 7047094281) (lf 7231970430594467725324) (lf 7047094281) (lf 7047094281)) (lf 136355885498596) (lf 107213926858796))) (node (node (node (lf 1613957) (lf 837748699420852240) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 945860936517435434) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068054) (lf 846777889042399280) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1007735)) (node (node (lf 9731956871) (lf 6420223628153316507676) (lf 9731956871) (lf 9731956871)) (node (lf 11437512781245968695318) (lf 1044953867785855064) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7315726437) (lf 9002920942854914785348) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 48929945329673) (lf 9297978762848117375020) (lf 48929945329673) (lf 48929945329673)) (node (lf 1135011022429847708) (lf 828737103596027912) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16980484269) (lf 3539321)) (node (node (lf 1319057) (lf 120959097626716) (lf 1319057) (lf 1319057)) (node (lf 15906611403) (lf 828743699055116308) (lf 15906611403) (lf 15906611403)) (lf 16577781975) (lf 117660831105076))) (node (node (node (lf 1677860873) (lf 9298122862643030704144) (lf 1677860873) (lf 1677860873)) (node (lf 12684992653) (lf 129755190755376) (lf 12684992653) (lf 12684992653)) (node (lf 51133398278219) (lf 1044943972181000240) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 720655664502898824) (lf 837755296490618908) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 7231754255613330292744) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274535) (lf 990900775847329862) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 14698127515) (lf 9297996778346138517550) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 8707754990291166740488) (lf 1663171) (lf 1663171)) (lf 1949932) (lf 107212047581200)) (node (node (lf 88859811120685952419553314) (lf 990866691188293640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556239) (lf 7969885233938512265236) (lf 61028197556239) (lf 61028197556239)) (lf 136905641238745) (lf 1117005970372755534)))) (node (node (node (node (lf 155659) (lf 6346382602065745772560) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 860278798225293332) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361344659) (lf 8560090982201348735014) (lf 133605361344659) (lf 133605361344659)) (lf 16846250171)) (node (node (lf 11476770955) (lf 837764092583575576) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 1044940129527726140) (lf 3288670225) (lf 3288670225)) (node (lf 14832853149) (lf 9003074055346641010738) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 29139004497941) (lf 783718697629237288) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446215706) (lf 7969741112153366380552) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 15638241449) (lf 3391835)) (node (node (lf 8117414157133615939732) (lf 7896134305132256542774) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436399625) (lf 8707628891700623392780) (lf 5436399625) (lf 5436399625)) (lf 68727597867093) (lf 783712100156727324))) (node (node (node (lf 4630585349) (lf 774698306382430224) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 860288695038050342) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132995510293) (lf 9002812842170206535722) (lf 51132995510293) (lf 51132995510293)) (lf 139105067180221)) (node (node (lf 11610988683) (lf 113255335444504) (lf 11610988683) (lf 11610988683)) (node (lf 33538661834773) (lf 990900776048754758) (lf 33538661834773) (lf 33538661834773)) (node (lf 1892581) (lf 8707755018878469062716) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 1677910035) (lf 7895990184446622285868) (lf 1677910035) (lf 1677910035)) (node (lf 4094074925) (lf 74772159791112) (lf 4094074925) (lf 4094074925)) (lf 1941613) (lf 3309933)) (node (node (lf 1237135) (lf 1117012562409111636) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 8707709956493916209164) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 981891932693938220))) (node (node (node (lf 2617368583) (lf 819734302656217104) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898317) (lf 105015708942384) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973401685) (lf 1044936275599491120) (lf 5973401685) (lf 5973401685)) (lf 2056439)) (node (node (lf 11745222791) (lf 6862963500321660567580) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 1062970465587028060) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 1098986069003206724) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 84628054252200188107210772) (lf 8043744281021662281772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 846751502105542664) (lf 1564847) (lf 1564847)) (lf 1958123) (lf 3391869)) (node (node (lf 11611218053) (lf 666607518017028104) (lf 11611218053) (lf 11611218053)) (node (lf 14832672909) (lf 6936804515414115024916) (lf 14832672909) (lf 14832672909)) (lf 66528306077753) (lf 138551552344116))) (node (node (node (lf 92918464454791) (lf 774704900767711256) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 860290894866645042) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 127550328799280) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 87970662170760) (lf 9150404801462079504412) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279119913) (lf 8707493781512778776584) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040927463) (lf 9002956972751445442630) (lf 16040927463) (lf 16040927463)) (lf 3457353)) (node (node (lf 51129237020685) (lf 9298276001523035996206) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 1062924286098538504) (lf 125357547602052) (lf 125357547602052)) (lf 7852679251) (lf 927848735286345744)) (node (node (lf 100616656707719) (lf 1098983321566609416) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 9002920916466635718676) (lf 113813078204559) (lf 113813078204559)) (lf 1121531563521933528) (lf 136352529055828)))) (node (node (node (node (lf 1204357) (lf 9150287701274697891856) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 860290892853379092) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 8560136018197622521894) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727732084845)) (node (node (lf 11476885643) (lf 95661001654296) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 909834883244310596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980353181) (lf 882806687403638840) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 46732801187861) (lf 819747494782468136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 765686706665242632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7449976939) (lf 3318163)) (node (node (lf 778273) (lf 963883575726997582) (lf 778273) (lf 778273)) (node (lf 5973352517) (lf 76971183046668) (lf 5973352517) (lf 5973352517)) (lf 112434676557187077582389300) (lf 878304192388087836))) (node (node (node (lf 9463472261) (lf 9297933711458680799248) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 909832139229970470) (lf 96218878664843) (lf 96218878664843)) (node (lf 103366625961301253300994070) (lf 846770193803214890) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104127525053)) (node (node (lf 11611021453) (lf 1135020364117164056) (lf 11611021453) (lf 11611021453)) (node (lf 64325524332597) (lf 1044946177043005514) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925351) (lf 7748524331441874059332) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 5838921751) (lf 94563637559340) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 1044909887320358920) (lf 8389107757) (lf 8389107757)) (lf 13429788191944845590572) (lf 3178869)) (node (node (lf 2214830105) (lf 9298276025712291807322) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 8707745985290935238668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798679) (lf 107214061338670))) (node (node (node (lf 11208302727) (lf 7896134284241535614992) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 111063492804656) (lf 59927477755949) (lf 59927477755949)) (node (lf 66526426882073) (lf 1044938474622779440) (lf 66526426882073) (lf 66526426882073)) (lf 2023615)) (node (node (lf 26939175837705) (lf 9150359765465805717532) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 1099005860212703327) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 8560262135479863541828) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 1269787) (lf 837765192095268910) (lf 1269787) (lf 1269787)) (node (lf 1441222253261226016) (lf 882780299124572168) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 16040943823) (lf 3539325)) (node (node (lf 125355869667460) (lf 860290892048072712) (lf 125355869667460) (lf 125355869667460)) (node (lf 120959836651660) (lf 7305793440084505690132) (lf 120959836651660) (lf 120959836651660)) (lf 113643749955258445950812216) (lf 927848738104918074))) (node (node (node (lf 756683911430455428) (lf 837755296490422296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328842320922066958) (lf 1044940128856637490) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1126020867820241050) (lf 1044953867785797680) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326221)) (node (node (lf 5570207763) (lf 8043708243428550230044) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 666607517010395144) (lf 8120639513) (lf 8120639513)) (node (lf 16040911047) (lf 1098989367538090058) (lf 16040911047) (lf 16040911047)) (lf 3440975)) (node (node (lf 85837127537679366701088780) (lf 1116992771199516724) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 8707836055084459556872) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147) (lf 1135014318145765392)) (node (node (lf 1035923583082487942) (lf 860278797688422412) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130855776895118) (lf 9002983966861419020308) (lf 130855776895118) (lf 130855776895118)) (lf 1121530463204868280) (lf 1135026965952036954)))) (node (node (node (node (lf 1597575) (lf 756683905725431824) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 945837291984273428) (lf 12416524425) (lf 12416524425)) (node (lf 51132995624981) (lf 8560235097389424853030) (lf 51132995624981) (lf 51132995624981)) (lf 68727329235005)) (node (node (lf 24740957921293) (lf 100059182432280) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266796662930) (lf 1044942878508122180) (lf 102266796662930) (lf 102266796662930)) (node (lf 14832836769) (lf 8560181064089500958776) (lf 14832836769) (lf 14832836769)) (lf 3440927)) (node (node (lf 83418980840616371454885892) (lf 1116985074618368040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 7969759126551875895304) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3309923)) (node (node (lf 10551960966120767406094) (lf 8043744299713359953998) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5973254153) (lf 7231952416195958210572) (lf 5973254153) (lf 5973254153)) (lf 139104933028069) (lf 1116999920441557020))) (node (node (node (lf 10000375941) (lf 7895990169053459496976) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064430763) (lf 1098983323579875366) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 135804250415303) (lf 828760191729549360) (lf 135804250415303) (lf 135804250415303)) (lf 1139548160517701820)) (node (node (lf 3154255887) (lf 981902372551442456) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1062964968028889170) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925315) (lf 8707755023276515573828) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 14429642887) (lf 819749695819005996) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 9002812823478508863496) (lf 103916399599773) (lf 103916399599773)) (lf 15906676909) (lf 3375481)) (node (node (lf 270361) (lf 105015709261880) (lf 270361) (lf 270361)) (node (lf 15772377291) (lf 747678905225494548) (lf 15772377291) (lf 15772377291)) (lf 16712130775) (lf 107214597963828))) (node (node (node (lf 13355901063) (lf 1116971880478834704) (lf 13355901063) (lf 13355901063)) (node (lf 11611234445) (lf 118760074313776) (lf 11611234445) (lf 11611234445)) (node (lf 8120901657) (lf 972885277557686320) (lf 8120901657) (lf 8120901657)) (lf 1056893)) (node (node (lf 82209907356971112272592904) (lf 7600842270470639566876) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279136309) (lf 6272523563778688778248) (lf 66524279136309) (lf 66524279136309)) (node (lf 1941733) (lf 8707908145663846449220) (lf 1941733) (lf 1941733)) (lf 3522881)) (node (node (lf 6107389979) (lf 6863008546213539004462) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 9002893888271801679880) (lf 614467) (lf 614467)) (lf 16040714415) (lf 3506559)) (node (node (lf 56628540203047) (lf 909801897895477256) (lf 56628540203047) (lf 56628540203047)) (node (lf 129757137633420) (lf 7969876226739257507860) (lf 129757137633420) (lf 129757137633420)) (lf 136905775554793) (lf 1135014320964337722))) (node (node (node (lf 1138699) (lf 783718697226534936) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 105015709139000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605909) (lf 9002857882564526833714) (lf 68725718605909) (lf 68725718605909)) (lf 3227925)) (node (node (lf 12013707411) (lf 6420241649148895789096) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 747672308155727880) (lf 16644513974) (lf 16644513974)) (node (lf 1908841) (lf 1098993765584617552) (lf 1908841) (lf 1908841)) (lf 3162451)) (node (node (lf 85837127663781805736230924) (lf 963883575726948404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 6936642381429482881036) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577880243) (lf 13086654488)) (node (node (lf 26940786663433) (lf 860290892316508172) (lf 26940786663433) (lf 26940786663433)) (node (lf 184723389923344) (lf 828753594659766310) (lf 184723389923344) (lf 184723389923344)) (lf 8255135803) (lf 774698303697911824))))) (node (node (node (node (node (lf 155653) (lf 1116971880478343184) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 1044912086343999500) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 972868784883105830) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315739)) (node (node (lf 5033517067) (lf 783720896249823256) (lf 5033517067) (lf 5033517067)) (node (lf 3288703017) (lf 882808887433527356) (lf 3288703017) (lf 3288703017)) (node (lf 1567303803656110108) (lf 1098976173398556722) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3408153)) (node (node (lf 14161436819) (lf 8043555127638289121320) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 7453232278088559411208) (lf 32439015923739) (lf 32439015923739)) (lf 15638257833) (lf 3359063)) (node (node (lf 121508719730829) (lf 1117012562409111604) (lf 121508719730829) (lf 121508719730829)) (node (lf 4765294601) (lf 6936741460621285212172) (lf 4765294601) (lf 4765294601)) (lf 2007157) (lf 136352529055768))) (node (node (node (lf 1089541) (lf 774698304234946576) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 860280998456541222) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 93463857463338) (lf 48933972254741) (lf 48933972254741)) (lf 114852675792886373586534460)) (node (node (lf 9887652997286160605188) (lf 1116992771199516696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538930286643) (lf 1098986069003329604) (lf 33538930286643) (lf 33538930286643)) (node (lf 876647) (lf 882808886426894396) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 85771907383428) (lf 6862972516317008347180) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 882780298319101960) (lf 33539064504349) (lf 33539064504349)) (lf 16846250187) (lf 3178861)) (node (node (lf 1269911) (lf 9298276019115222040654) (lf 1269911) (lf 1269911)) (node (lf 7047159817) (lf 7305757406889440149516) (lf 7047159817) (lf 7047159817)) (lf 138554908754148) (lf 927848737165393964))) (node (node (node (lf 1105927) (lf 79170474770448) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 972882534281707562) (lf 33538393350187) (lf 33538393350187)) (node (lf 1108004270018969750) (lf 882806686598234160) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1007711)) (node (node (lf 11745239183) (lf 6420241642551826022428) (lf 11745239183) (lf 11745239183)) (node (lf 11437512781245968597014) (lf 1062968272133914712) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7852597349) (lf 972885277557784644) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 48932092846101) (lf 9297996777246626889772) (lf 48932092846101) (lf 48932092846101)) (node (lf 138551150084252) (lf 7969822176946659196936) (lf 138551150084252) (lf 138551150084252)) (lf 1957999) (lf 3187075)) (node (node (lf 319523) (lf 127556167467103) (lf 319523) (lf 319523)) (node (lf 14832722061) (lf 81369229557780) (lf 14832722061) (lf 14832722061)) (lf 16577781943) (lf 119859854393396))) (node (node (node (lf 2751602697) (lf 9150566924451595370512) (lf 2751602697) (lf 2751602697)) (node (lf 15906349229) (lf 129749620613168) (lf 15906349229) (lf 15906349229)) (node (lf 67626072694859) (lf 115454224498736) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 720655664502898824) (lf 85767544537116) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825639465) (lf 7305541231908302716936) (lf 3825639465) (lf 3825639465)) (node (lf 7449927719) (lf 1044943972181082182) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 14698373275) (lf 9150512897748741242926) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 9002902895471056437256) (lf 1728707) (lf 1728707)) (lf 1949928) (lf 878296495001272336)) (node (node (lf 88859811084653856798556166) (lf 1044909887320743944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 8560181044298291658772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641238713) (lf 1135020368882270286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6420169578360718196752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786848227336) (lf 860280997248581652) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1089990970954113218) (lf 9002812839971183280166) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846119099)) (node (node (lf 13624254603) (lf 94563637493784) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1062954528037240892) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 846777890384609336) (lf 16980353243) (lf 16980353243)) (lf 3375389)) (node (node (lf 46731190542357) (lf 6715398561528040243240) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 8560036922513145774088) (lf 103916399648939) (lf 103916399648939)) (lf 136904835899561) (lf 3490139)) (node (node (lf 8117414157133615939724) (lf 1116992771199762486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159879) (lf 828739301008605196) (lf 7047159879) (lf 7047159879)) (lf 68727597867061) (lf 783712101566103580))) (node (node (node (lf 1409392645) (lf 7895981161854204739600) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 860290894061338662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 828755795293700138) (lf 64327672045589) (lf 64327672045589)) (lf 139104664527069)) (node (node (lf 86321394720901) (lf 963883575726948376) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 1044943972181205062) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925349) (lf 1044938474622943292) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 1677910023) (lf 9150368781461153497132) (lf 1677910023) (lf 1677910023)) (node (lf 4094074909) (lf 945830694041813000) (lf 4094074909) (lf 4094074909)) (lf 1639378441399517284) (lf 3342701)) (node (node (lf 1564823) (lf 1135026961187029076) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 7305793435686459179020) (lf 58829979639883) (lf 58829979639883)) (lf 8121147479) (lf 1135014320024813612))) (node (node (node (lf 4765048839) (lf 9150404794865009737744) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 105015977410608) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106603545) (lf 1098979471933243440) (lf 48934106603545) (lf 48934106603545)) (lf 2056431)) (node (node (lf 13892706439) (lf 7600833263271384809500) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 1062977068226936936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 7969939303522319876164) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 84628054252196339615170568) (lf 9150566939844758159404) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094107697) (lf 8560136001704948105224) (lf 4094107697) (lf 4094107697)) (lf 1958119) (lf 3416479)) (node (node (lf 15369347241) (lf 860278797419986952) (lf 15369347241) (lf 15369347241)) (node (lf 15906414733) (lf 9002839851673342902292) (lf 15906414733) (lf 15906414733)) (lf 66527500640313) (lf 927848737836482614))) (node (node (node (lf 92918464454789) (lf 783712100156669976) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189349415) (lf 882810542271004722) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139091) (lf 129749620490288) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 87970662154376) (lf 9297978754052024352796) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524279119897) (lf 6124985639985762959368) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577798375) (lf 8560262136579375169606) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 51131384569877) (lf 837769590141796404) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1098953083654373384) (lf 1630279) (lf 1630279)) (lf 7852679219) (lf 107212048072720)) (node (node (lf 127005875314855) (lf 1098953083654496264) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 945837291111841812) (lf 131405532717199) (lf 131405532717199)) (lf 1121531563521933496) (lf 138551552344148)))) (node (node (node (node (lf 1597573) (lf 9297861653864642740240) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 882810540257738772) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327403610195) (lf 882796791798988838) (lf 64327403610195) (lf 64327403610195)) (lf 70926889558125)) (node (node (lf 13624369291) (lf 95663149137944) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 945863680263340100) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 7969876246530466807864) (lf 778331) (lf 778331)) (lf 3522845)) (node (node (lf 83417800140907063963435012) (lf 1116985074618105896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 6789167505832317108232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3514795)) (node (node (lf 221207) (lf 981897974504915022) (lf 221207) (lf 221207)) (node (lf 7047094341) (lf 1044912086343614476) (lf 7047094341) (lf 7047094341)) (lf 112434528969722038816768052) (lf 927848736091652124))) (node (node (node (lf 10000343173) (lf 783705503489703952) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 990896932522786854) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215052822) (lf 8707709972986590625834) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548161054703836)) (node (node (lf 11610988677) (lf 117653516222488) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864341) (lf 972892981051457618) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 7969885260326791331908) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 12282159251) (lf 1116987273641361452) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 1062924286098276360) (lf 8389107741) (lf 8389107741)) (lf 1639378441399468076) (lf 3277173)) (node (node (lf 2214830097) (lf 105013293342740) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 8560181039900245147660) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986667575) (lf 963877534318641198))) (node (node (node (lf 13355786375) (lf 8043708236831480463376) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 111057050353712) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120901717) (lf 1062952873400696880) (lf 8120901717) (lf 8120901717)) (lf 1958079)) (node (node (lf 44531361882121) (lf 9297933718055750565916) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1099008064269221996) (lf 1515577) (lf 1515577)) (node (lf 1908965) (lf 8707836088069808390212) (lf 1908965) (lf 1908965)) (lf 3408193)) (node (node (lf 3959660571) (lf 95663149187118) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 7969876220142187741192) (lf 1597507) (lf 1597507)) (lf 16040943791) (lf 3359103)) (node (node (lf 15302197380) (lf 882810539452432392) (lf 15302197380) (lf 15302197380)) (node (lf 129755929673868) (lf 7453367392674450538516) (lf 129755929673868) (lf 129755929673868)) (lf 113643491687329514818043960) (lf 107214866645050))) (node (node (node (lf 92368171745412) (lf 1116978477548142616) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 860290895269298232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126020867820175514) (lf 1062977062656868400) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457297)) (node (node (lf 5570453523) (lf 9150512887853136592924) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 8559955857719852957704) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040911015) (lf 8117513259410799607882) (lf 16040911015) (lf 16040911015)) (lf 3490127)) (node (node (lf 85837127663781805736280084) (lf 1135007169977434164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 8707908112678497615880) (lf 118211393151111) (lf 118211393151111)) (lf 16443662547) (lf 107213658325016)) (node (node (lf 1035927981128999046) (lf 860280996711710732) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130855776862350) (lf 9003056024455457079316) (lf 130855776862350) (lf 130855776862350)) (lf 2056315) (lf 1135043458626453624)))) (node (node (node (node (lf 1204363) (lf 6715371526736136437776) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 972882532805312532) (lf 15637881001) (lf 15637881001)) (node (lf 64327135158341) (lf 8560262118987189125158) (lf 64327135158341) (lf 64327135158341)) (lf 68726792364093)) (node (node (lf 80999653353768227677749252) (lf 102258474123288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133053390700723) (lf 1044942872669577284) (lf 133053390700723) (lf 133053390700723)) (node (lf 1802456) (lf 972878680488017976) (lf 1802456) (lf 1802456)) (lf 3473695)) (node (node (lf 85771907383428) (lf 1134999473396285480) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124085) (lf 8560054936911655288840) (lf 4094124085) (lf 4094124085)) (lf 16846266603) (lf 3342691)) (node (node (lf 1319067) (lf 9150548944137946316878) (lf 1319067) (lf 1319067)) (node (lf 7046995977) (lf 828739302619283468) (lf 7046995977) (lf 7046995977)) (lf 1135043461982863588) (lf 1135014318951071772))) (node (node (node (lf 1155205) (lf 9150368766067990708240) (lf 1155205) (lf 1155205)) (node (lf 1053937981860438154) (lf 105014769352746) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311441649815) (lf 97861903990832) (lf 119311441649815) (lf 119311441649815)) (lf 1139544861982818492)) (node (node (lf 5301739535) (lf 1117010363385823256) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 990910678095855704) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1990851) (lf 9002902928456405270596) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 14429905047) (lf 7896026213243641315372) (lf 14429905047) (lf 14429905047)) (node (lf 103916332482716) (lf 6936804508817045258248) (lf 103916332482716) (lf 103916332482716)) (lf 2072813) (lf 3424633)) (node (node (lf 270353) (lf 107764958093380) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 8560036929110215540756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743) (lf 107214866432052))) (node (node (node (lf 13356032135) (lf 1134986279256752144) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 120959097602096) (lf 15906218155) (lf 15906218155)) (node (lf 16711885015) (lf 1044942872669356080) (lf 16711885015) (lf 16711885015)) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 9150368772665060474908) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 630578717843881992) (lf 3825655849) (lf 3825655849)) (node (lf 16443547845) (lf 7748542346939895201862) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 10537361555) (lf 819750795330633774) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 891787498379329544) (lf 680003) (lf 680003)) (lf 16040960233) (lf 3539327)) (node (node (lf 56628003266567) (lf 945830694914506760) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 9002893894868871446548) (lf 1695823) (lf 1695823)) (lf 136905775554777) (lf 113262784577614))) (node (node (node (lf 1006739467) (lf 92362466721816) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 972882535221231672) (lf 3288719405) (lf 3288719405)) (node (lf 51133398294557) (lf 882803388868755506) (lf 51133398294557) (lf 51133398294557)) (lf 3277077)) (node (node (lf 14161191059) (lf 774711498374479912) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 6567788562548890320904) (lf 136351858475176) (lf 136351858475176)) (node (lf 8121032805) (lf 1044953867785797712) (lf 8121032805) (lf 8121032805)) (lf 3195219)) (node (node (lf 121506572230805) (lf 1117005965339246644) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 7969660049559096819724) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846315731) (lf 107214597963800)) (node (node (lf 57727649128487) (lf 882810539720867852) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 846767993437683750) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 783705503086870544))))) (node (node (node (node (node (lf 286725) (lf 1134986279256260624) (lf 286725) (lf 286725)) (node (lf 57728186064937) (lf 1062954524816015372) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 1044926379994775590) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315707)) (node (node (lf 9597722763) (lf 94561490010136) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 945860937725395004) (lf 26941055115281) (lf 26941055115281)) (node (lf 1810651) (lf 9002983983354093436978) (lf 1810651) (lf 1810651)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 9150359772062875484200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 747672310303211528) (lf 67623924949035) (lf 67623924949035)) (lf 136904835915945) (lf 3424599)) (node (node (lf 6936696433977169445004) (lf 1135026961187029044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973352519) (lf 7231889365801174908940) (lf 5973352519) (lf 5973352519)) (lf 68727597867123) (lf 138551552344088))) (node (node (node (lf 872488965) (lf 6715389541134645952528) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 105014500917286) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610133) (lf 1044928579018031146) (lf 64327403610133) (lf 64327403610133)) (lf 139105067245789)) (node (node (lf 86321394720907) (lf 1135007169977434136) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 945864779774967878) (lf 31339638579221) (lf 31339638579221)) (node (lf 942187) (lf 8560172059089269456956) (lf 942187) (lf 942187)) (lf 3227943)) (node (node (lf 10470203524) (lf 7600842279266732589100) (lf 10470203524) (lf 10470203524)) (node (lf 68723570860085) (lf 891787497708060680) (lf 68723570860085) (lf 68723570860085)) (lf 16846250155) (lf 3244397)) (node (node (lf 1269903) (lf 981902372551442516) (lf 1269903) (lf 1269903)) (node (lf 12101460473105837752328) (lf 846753701128798220) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 138555110105316) (lf 107213927120940))) (node (node (node (lf 2617319431) (lf 1116971880478572560) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 1044940128319766570) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108003719927611542) (lf 891813885987192880) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974943)) (node (node (lf 13892722831) (lf 774704901304713244) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1098997069152944216) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258181) (lf 1044942872669454404) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 48932092846089) (lf 1116987273641623596) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 8560117987306438590472) (lf 1564859) (lf 1564859)) (lf 7449927759) (lf 3219847)) (node (node (lf 352291) (lf 860264503768612872) (lf 352291) (lf 352291)) (node (lf 15906463885) (lf 1044916484390125588) (lf 15906463885) (lf 15906463885)) (lf 16577650871) (lf 136352529055796))) (node (node (node (lf 2751668233) (lf 9298140877041540218896) (lf 2751668233) (lf 2751668233)) (node (lf 15906218125) (lf 134153237332016) (lf 15906218125) (lf 15906218125)) (node (lf 104576584825608357357961242) (lf 118753162035248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326211)) (node (node (lf 79724123619464) (lf 1116978477548339228) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 7969624018563054534664) (lf 3825639449) (lf 3825639449)) (node (lf 7986798631) (lf 1062958370958999622) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 1286173) (lf 1116988373153251374) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 972852292208951304) (lf 1613893) (lf 1613893)) (lf 1933544) (lf 79168327147536)) (node (node (lf 88859811120685952352403462) (lf 1062954524547579912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929432590) (lf 9002902902068126203924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905641107641) (lf 117660831105108)))) (node (node (node (node (lf 1106053) (lf 702640710196887568) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 105013292957716) (lf 12416524455) (lf 12416524455)) (node (lf 1089988771729391762) (lf 828753596270444582) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9298289549712696230074)) (node (node (lf 11476787339) (lf 1116987273641295896) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 1098983325056270396) (lf 32439284441139) (lf 32439284441139)) (node (lf 2072797) (lf 8117414170323392626744) (lf 2072797) (lf 2072797)) (lf 3391773)) (node (node (lf 29138736029701) (lf 7600842277067709333544) (lf 29138736029701) (lf 29138736029701)) (node (lf 138001394393259) (lf 8707610875103090622472) (lf 138001394393259) (lf 138001394393259)) (lf 16712016041) (lf 3244381)) (node (node (lf 270363) (lf 927843783457488954) (lf 270363) (lf 270363)) (node (lf 5973270537) (lf 846753699786522636) (lf 5973270537) (lf 5973270537)) (lf 66528305913909) (lf 107212853116956))) (node (node (node (lf 4630618117) (lf 8043555114444149587984) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 882810541465698342) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 7969822195638356869162) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527037)) (node (node (lf 95118293082253) (lf 981897974504865816) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 1098987168514957382) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 8707908141265799938108) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 3691192343) (lf 9297942734051098345516) (lf 3691192343) (lf 3691192343)) (node (lf 8389107765) (lf 972852292208689160) (lf 8389107765) (lf 8389107765)) (lf 1639370194860933164) (lf 3285391)) (node (node (lf 1564815) (lf 9150566962934502342742) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 882782498147827724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8121147447) (lf 107214061076526))) (node (node (node (lf 9597689991) (lf 9297978747454954586128) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 107764957872176) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 103359462211632) (lf 8120901719) (lf 8120901719)) (lf 2056383)) (node (node (lf 13892968591) (lf 774704903452196892) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1062977062656868447) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 8117513256112264724548) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 84628054252200188107210760) (lf 9298276000423524368428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441222253529727008) (lf 8707709954294892953608) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1958095) (lf 3441021)) (node (node (lf 11544100996) (lf 105012487651336) (lf 11544100996) (lf 11544100996)) (node (lf 15906611341) (lf 846758099175309332) (lf 15906611341) (lf 15906611341)) (lf 113643749955258445950943320) (lf 107214598209590))) (node (node (node (lf 756683911430455428) (lf 85765396856856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349391) (lf 882803389875388466) (lf 26941189349391) (lf 26941189349391)) (node (lf 1126020867820241098) (lf 134148203872304) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 1204243) (lf 9297996768450533867548) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 666607514862911496) (lf 3825541145) (lf 3825541145)) (node (lf 15638257863) (lf 8707836089169320017990) (lf 15638257863) (lf 15638257863)) (lf 3195211)) (node (node (lf 51131384569869) (lf 100061195714612) (lf 51131384569869) (lf 51131384569869)) (node (lf 5839118407) (lf 8560235080896750436360) (lf 5839118407) (lf 5839118407)) (lf 7718199347) (lf 963877532305375248)) (node (node (lf 819750800968704134) (lf 860268902083624972) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130855776895174) (lf 1098959680724140052) (lf 130855776895174) (lf 130855776895174)) (lf 1121531563521802424) (lf 981902379597906006)))) (node (node (node (node (lf 1138823) (lf 6346436645261274316816) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 882786897200971796) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 8560172046994641551398) (lf 51132995625029) (lf 51132995625029)) (lf 68727329366109)) (node (node (lf 13624500363) (lf 1116988373152940056) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 972885278027612228) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 8560172056890246201400) (lf 778327) (lf 778327)) (lf 3359007)) (node (node (lf 83418980732527781374738436) (lf 9150404808059149271080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 6936741458422261956616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3162467)) (node (node (lf 778267) (lf 1117005965339295822) (lf 778267) (lf 778267)) (node (lf 5436383241) (lf 1062926485121531916) (lf 5436383241) (lf 5436383241)) (lf 112434676543674628493180980) (lf 107212853379100))) (node (node (node (lf 1122437) (lf 6715398548333900709904) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 1044940128051331110) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 882798990822244394) (lf 119311441748167) (lf 119311441748167)) (lf 1139548161054703804)) (node (node (lf 11611119757) (lf 119852807913496) (lf 11611119757) (lf 11611119757)) (node (lf 64325524299797) (lf 990907373118521426) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892547) (lf 8117459212916736180292) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 14429642899) (lf 1135001672419278892) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 1098953083654111240) (lf 68723570810909) (lf 68723570810909)) (lf 1941739) (lf 3309941)) (node (node (lf 270365) (lf 105014501302310) (lf 270365) (lf 270365)) (node (lf 14698537163) (lf 8707754992490189996044) (lf 14698537163) (lf 14698537163)) (lf 16712130803) (lf 1116999921649516590))) (node (node (node (lf 11208351879) (lf 9150512881256066826256) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 12818448432) (lf 59927477723149) (lf 59927477723149)) (node (lf 5973385241) (lf 891820483057057840) (lf 5973385241) (lf 5973385241)) (lf 137455464202430)) (node (node (lf 44533509398541) (lf 783712100559470620) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 5460866824533992112136) (lf 3825655861) (lf 3825655861)) (node (lf 16443613413) (lf 9002983993249698086980) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 6107144219) (lf 1116988373152989230) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (lf 16040911055) (lf 3383707)) (node (node (lf 15302230148) (lf 882780300131205128) (lf 15302230148) (lf 15302230148)) (node (lf 129757137682572) (lf 882786896194338836) (lf 129757137682572) (lf 129757137682572)) (lf 113643749955258445145505848) (lf 963877535123947578))) (node (node (node (lf 92368641532038) (lf 1134992876326060056) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 882810542673657912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126020317460381850) (lf 1099005860212703280) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490065)) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 12416630952) (lf 9002677715489687502856) (lf 12416630952) (lf 12416630952)) (node (lf 16577781959) (lf 9002956974950468698186) (lf 16577781959) (lf 16577781959)) (lf 3211601)) (node (node (lf 85837127663781805736280076) (lf 1116994970222805044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 9003056017858387312648) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16443662515) (lf 107213926793240)) (node (node (lf 1384489) (lf 105012756086796) (lf 1384489) (lf 1384489)) (node (lf 1071970524325265550) (lf 8560054953404329705510) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8389615707) (lf 702640708586242064)))) (node (node (node (node (lf 1597579) (lf 756683907872915472) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 972858889748545556) (lf 15637749897) (lf 15637749897)) (node (lf 46734814781461) (lf 8707908129171172032550) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658419772)) (node (node (lf 9887652990688889487364) (lf 119852807651352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133053122240658) (lf 1062957277017636932) (lf 133053122240658) (lf 133053122240658)) (node (lf 1802400) (lf 1044936275599687736) (lf 1802400) (lf 1802400)) (lf 3490079)) (node (node (lf 85771907383428) (lf 9298275998224501112872) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124077) (lf 801715503818473480) (lf 4094124077) (lf 4094124077)) (lf 15906726059) (lf 3178857)) (node (node (lf 1319063) (lf 9298122896727891165262) (lf 1319063) (lf 1319063)) (node (lf 7047159889) (lf 7969822179145682452492) (lf 7047159889) (lf 7047159889)) (lf 1135043461982863588) (lf 107213658423336))) (node (node (node (lf 1220741) (lf 9297942718657935556624) (lf 1220741) (lf 1220741)) (node (lf 1053944578930204810) (lf 860290894329774122) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1108004270019068102) (lf 1044932977064558640) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056887)) (node (node (lf 5301985295) (lf 1117012562409111576) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 990910671653404760) (lf 1499191) (lf 1499191)) (node (lf 1089999768121016514) (lf 909834882237677636) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3277107)) (node (node (lf 31337759301653) (lf 8043600165833586163756) (lf 31337759301653) (lf 31337759301653)) (node (lf 138551150198956) (lf 7231952413996934955016) (lf 138551150198956) (lf 138551150198956)) (lf 16980484269) (lf 3449251)) (node (node (lf 10805813393) (lf 115461539487826) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 6789167512429386874900) (lf 14832722117) (lf 14832722117)) (lf 16577880279) (lf 113262784528436))) (node (node (node (lf 1122313) (lf 8043744265628499492880) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 120952655151152) (lf 103915460059277) (lf 103915460059277)) (node (lf 16644776150) (lf 108857020432432) (lf 16644776150) (lf 16644776150)) (lf 3162371)) (node (node (lf 82209907429036952849072136) (lf 9297942725255005323292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 6789032397843495747592) (lf 3825655833) (lf 3825655833)) (node (lf 2007269) (lf 945864778902536262) (lf 2007269) (lf 2007269)) (lf 3178821)) (node (node (lf 10537361547) (lf 9150404811357684154414) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 7969885227341442498568) (lf 1614019) (lf 1614019)) (lf 15973843176) (lf 13086654499)) (node (node (lf 56628540137479) (lf 972882532000006152) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139655) (lf 891794095449096212) (lf 44535523139655) (lf 44535523139655)) (lf 136905775456473) (lf 963883583041880142))) (node (node (node (lf 2885787659) (lf 819747494782369816) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 1062954527768805432) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605853) (lf 9002893911361545863218) (lf 68725718605853) (lf 68725718605853)) (lf 3293461)) (node (node (lf 12013723795) (lf 6715389554328785485864) (lf 12013723795) (lf 12013723795)) (node (lf 16644513960) (lf 6789149491433807593480) (lf 16644513960) (lf 16644513960)) (node (lf 8121032745) (lf 1098999263142838352) (lf 8121032745) (lf 8121032745)) (lf 3227987)) (node (node (lf 103914386137229) (lf 119852807913524) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436399685) (lf 747674507178983436) (lf 5436399685) (lf 5436399685)) (lf 16846315699) (lf 113262784528408)) (node (node (lf 31338833174537) (lf 882782499154460684) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 882796790993518630) (lf 50033618231379) (lf 50033618231379)) (lf 16980599019) (lf 79168327057424))))) (node (node (node (node (node (lf 90119) (lf 6198808649475800924176) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 1098983321835044876) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 1098969576328527910) (lf 133605361377491) (lf 133605361377491)) (lf 16846250203)) (node (node (lf 10403029131) (lf 819749693805658136) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 972882535489667132) (lf 3288702993) (lf 3288702993)) (node (lf 16980353243) (lf 9003056040948131495986) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 1220629) (lf 9297933724652820332584) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281242) (lf 7748380183268449107976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16712016101) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 1135043453861691444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094343) (lf 765688907835981836) (lf 7047094343) (lf 7047094343)) (lf 68727597867109) (lf 878296495806578716))) (node (node (node (lf 1409359877) (lf 7600833256674315042832) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 860285396503117862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327672045637) (lf 1062942977795948586) (lf 64327672045637) (lf 64327672045637)) (lf 139105067180253)) (node (node (lf 95118293049483) (lf 1135009369000722456) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 972886383981690950) (lf 64325255864371) (lf 64325255864371)) (node (lf 106994141370981130044981282) (lf 8707746011679214305340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 1237015) (lf 783720898799976492) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 909801896485978120) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 3260781)) (node (node (lf 1564827) (lf 1117010363385823316) (lf 1564827) (lf 1564827)) (node (lf 12101532535097922191368) (lf 8560136003903971360780) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 8121147507) (lf 963877534184423468))) (node (node (node (lf 4764803079) (lf 1134986279256490000) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416811) (lf 105015306240048) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777753) (lf 101160438923312) (lf 1777753) (lf 1777753)) (lf 14093889000144529899614)) (node (node (lf 11745222795) (lf 6715389547731715719196) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1044956066809110620) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 1062957271447371844) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 84628054144109948558278664) (lf 1135001672419541036) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 7231970428395444469768) (lf 1564855) (lf 1564855)) (lf 7449731119) (lf 3375485)) (node (node (lf 417827) (lf 630578720997998600) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 9002812830075578630164) (lf 15906611397) (lf 15906611397)) (lf 2039929) (lf 138546787147828))) (node (node (node (lf 79790579942186610048679940) (lf 9298275985030361579536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763674252) (lf 860288695843356722) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 104576584825608357357895706) (lf 120952453726256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227913)) (node (node (lf 87970662170764) (lf 1134992876326256668) (lf 87970662170764) (lf 87970662170764)) (node (lf 8120639541) (lf 8559919828922833928200) (lf 8120639541) (lf 8120639541)) (node (lf 6912794663) (lf 1098987168514834502) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 33537050976269) (lf 1135002771931168814) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 1044909887320621064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1990771) (lf 107212047810576)) (node (node (lf 100617059377319) (lf 1062924286098661384) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 7748542319452104507412) (lf 131405532717255) (lf 131405532717255)) (lf 136904835801273) (lf 119859854393428)))) (node (node (node (node (lf 1138821) (lf 702640712344371216) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 860288693830090772) (lf 11342766217) (lf 11342766217)) (node (lf 1089990970752647314) (lf 8560118003799113007142) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2072701)) (node (node (lf 13624270987) (lf 1135001672419213336) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 891820484734795844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810589) (lf 7305793459875714990136) (lf 1810589) (lf 1810589)) (lf 3473693)) (node (node (lf 46732801155093) (lf 783718699776720936) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010609527555859234970) (lf 9002758780282980319240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1117020816129425576) (lf 3277149)) (node (node (lf 270359) (lf 7896134307331279798330) (lf 270359) (lf 270359)) (node (lf 7047012361) (lf 882782497342357516) (lf 7047012361) (lf 7047012361)) (lf 68727329169461) (lf 878301993364799516))) (node (node (node (lf 4630683653) (lf 9150359758868735950864) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 882796792805621798) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761367) (lf 7231970447087142141994) (lf 1761367) (lf 1761367)) (lf 139104664395965)) (node (node (lf 10537279629) (lf 1117005965339246616) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286613) (lf 972888583004946506) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876163) (lf 891820483728162884) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 5838675991) (lf 837764092583641132) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 990866690986606600) (lf 4094009373) (lf 4094009373)) (lf 1639378441399517228) (lf 3482023)) (node (node (lf 855771900466610318) (lf 9298140915524447191126) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12175256455500754599946) (lf 8560172032700990390284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986896983) (lf 927848737299611694))) (node (node (node (lf 10134560903) (lf 927820693713305616) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 107758515421232) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973401625) (lf 990895278289027120) (lf 5973401625) (lf 5973401625)) (lf 2023663)) (node (node (lf 1187857) (lf 7895981168451274506268) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1099005865245966440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443580645) (lf 9002956971651933814852) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 819750793317351470) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1441222253529661472) (lf 7305793433487435923464) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 1958063) (lf 3506557)) (node (node (lf 15302230184) (lf 860288693024784392) (lf 15302230184) (lf 15302230184)) (node (lf 129757137682628) (lf 9002857866071852417044) (lf 129757137682628) (lf 129757137682628)) (lf 113643749955258445950943288) (lf 1135014320695902262))) (node (node (node (lf 79174032212100) (lf 819740897712504856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328842871013457934) (lf 972882534818578482) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 990912328639266970) (lf 1044950569250865200) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 3422724115) (lf 7896134290838605381660) (lf 3422724115) (lf 3422724115)) (node (lf 8120639529) (lf 7305577260705321746440) (lf 8120639529) (lf 8120639529)) (node (lf 15638257831) (lf 8707908146763358076998) (lf 15638257831) (lf 15638257831)) (lf 3260747)) (node (node (lf 85835946946058649289785356) (lf 963870381587218484) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 8560262102494514708488) (lf 47834057990151) (lf 47834057990151)) (lf 16577896691) (lf 1116999919636250640)) (node (node (lf 1035927981531660455) (lf 666609717040283660) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813011087502) (lf 7969939277134040809492) (lf 113813011087502) (lf 113813011087502)) (lf 1121531562716496056) (lf 1135024766928781398)))) (node (node (node (node (lf 1204359) (lf 6420223621556246741008) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 891794096455729172) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045651) (lf 8560199068592405823526) (lf 64327672045651) (lf 64327672045651)) (lf 68727329366077)) (node (node (lf 1155085) (lf 1135002771930857496) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 990899676537126980) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 891813886658396216) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 83418980840614172431630340) (lf 9297978760649094119464) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 765686708812726280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181262891) (lf 3260771)) (node (node (lf 778263) (lf 1135020364117213262) (lf 778263) (lf 778263)) (node (lf 7047159877) (lf 9002812825677532119052) (lf 7047159877) (lf 7047159877)) (lf 139104933028083) (lf 981891931620196380))) (node (node (node (lf 13221568645) (lf 783705505637187600) (lf 13221568645) (lf 13221568645)) (node (lf 837765199746654346) (lf 1062954526560845862) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311441748119) (lf 891806190077001770) (lf 119311441748119) (lf 119311441748119)) (lf 1139548161054572732)) (node (node (lf 6346382602072256233604) (lf 136347495596056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716799950966136882) (lf 1044950569250971730) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1990891) (lf 8560181070686570725444) (lf 1990891) (lf 1990891)) (lf 3506479)) (node (node (lf 12282159239) (lf 6863008545114027376684) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 8560090965708674318344) (lf 68723570745373) (lf 68723570745373)) (lf 1941733) (lf 3252619)) (node (node (lf 2214797329) (lf 105015306608690) (lf 2214797329) (lf 2214797329)) (node (lf 15772278987) (lf 8707908114877520871436) (lf 15772278987) (lf 15772278987)) (lf 16712130791) (lf 1135014320159031342))) (node (node (node (lf 13355835527) (lf 981863889644453904) (lf 13355835527) (lf 13355835527)) (node (lf 12684992683) (lf 115461539381296) (lf 12684992683) (lf 12684992683)) (node (lf 66526426865689) (lf 107757508788272) (lf 66526426865689) (lf 66526426865689)) (lf 8658067577)) (node (node (lf 44533509398537) (lf 6862972507520915324956) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772813337) (lf 6124949611188743929864) (lf 31339772813337) (lf 31339772813337)) (node (lf 15906676933) (lf 9003002007648207601732) (lf 15906676933) (lf 15906676933)) (lf 3506497)) (node (node (lf 6107127827) (lf 1135002771930906670) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 8707745983091911983112) (lf 581699) (lf 581699)) (lf 16040911023) (lf 3441023)) (node (node (lf 1368103) (lf 891787499385962504) (lf 1368103) (lf 1368103)) (node (lf 1062970471896088716) (lf 7748515297854340235284) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 113643749955257345633878072) (lf 981891933633462330))) (node (node (node (lf 92368641532036) (lf 774711497837576216) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 882806688410271800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 9002839868166017318962) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 10403094675) (lf 9150566931048665137180) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475176) (lf 6272640657369000624136) (lf 136351858475176) (lf 136351858475176)) (node (lf 15503777959) (lf 9003002010946742485066) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 85837127663780156267462668) (lf 1135009369000722484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 6789068428839538032652) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577880275) (lf 107214061027352)) (node (node (lf 31339370061863) (lf 860288693293219852) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436465169) (lf 801731996492890150) (lf 5436465169) (lf 5436465169)) (lf 8389615675) (lf 756683904919994384)))) (node (node (node (node (lf 1597587) (lf 9297915697060171284496) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 1044940126843371540) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158293) (lf 9003056034351061729318) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658288700)) (node (node (lf 9887652997286160605194) (lf 136347495333912) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133053390676114) (lf 1062957271447494724) (lf 133053390676114) (lf 133053390676114)) (node (lf 1769632) (lf 1098979471933440056) (lf 1769632) (lf 1769632)) (lf 3522847)) (node (node (lf 10470203538) (lf 783720896652492844) (lf 10470203538) (lf 10470203538)) (node (lf 4094124061) (lf 828737101985349640) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 3211625)) (node (node (lf 1319055) (lf 9150566958536455831630) (lf 1319055) (lf 1319055)) (node (lf 5973352457) (lf 8560117989505461846028) (lf 5973352457) (lf 5973352457)) (lf 138555110105330) (lf 878297596391964716))) (node (node (node (lf 13221666949) (lf 819734300642934800) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 882810541734133802) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972895731106496662) (lf 1098976173398310960) (lf 972895731106496662) (lf 972895731106496662)) (lf 1056863)) (node (node (lf 9731956875) (lf 6346436651858344083484) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1044953873624399960) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 8117477227315245695044) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 31337759285257) (lf 9150404810258172526636) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198940) (lf 7305739390291907379208) (lf 138551150198940) (lf 138551150198940)) (lf 1941677) (lf 3506553)) (node (node (lf 1319069) (lf 118760074371160) (lf 1319069) (lf 1319069)) (node (lf 15906463941) (lf 7969759133148945661972) (lf 15906463941) (lf 15906463941)) (lf 16577880247) (lf 13086916660))) (node (node (node (lf 22541666230281) (lf 9150548910053085855760) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 127556167467056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 972886377069330480) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 88520417976457) (lf 819740897712701468) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 6936606350433440595976) (lf 8120639543) (lf 8120639543)) (node (lf 1876165) (lf 972886377069412422) (lf 1876165) (lf 1876165)) (lf 3227973)) (node (node (lf 12550643867) (lf 9297978763947629002798) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 8560181037701221892104) (lf 1630403) (lf 1630403)) (lf 15973843176) (lf 13086916643)) (node (node (lf 88858040197222780681601030) (lf 972852292678778888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028197556295) (lf 7748524305053594992660) (lf 61028197556295) (lf 61028197556295)) (lf 136905775456441) (lf 981897981551394894))) (node (node (node (lf 5033271307) (lf 1116985074618007576) (lf 5033271307) (lf 5033271307)) (node (lf 26941189333009) (lf 1098983324787834936) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718556701) (lf 9002902918560800620594) (lf 68725718556701) (lf 68725718556701)) (lf 3326229)) (node (node (lf 14161207443) (lf 7600833269868454576168) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 6936723444023752441864) (lf 1531963) (lf 1531963)) (node (lf 13282196222757368004648) (lf 9002984000946279481426) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277139)) (node (node (lf 121506572181645) (lf 136347495596084) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973270597) (lf 8560036924712169029644) (lf 5973270597) (lf 5973270597)) (lf 16309182643) (lf 13086916632)) (node (node (lf 57728185999399) (lf 972882532268441612) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 91264834207782) (lf 50033618214931) (lf 50033618214931)) (lf 16980599003) (lf 819734300642705424))))))
set_option maxRecDepth 524288 in
private def p18576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15341f9406d802a01b2233c5f508cd1d0e01a81cc8e7b2e4c639824d18491cde29f8d428e5f153c13a4713820615fc14f46238e66188a310c61f098e188214bc347052d155e1a4855681af093406b4711849e2e22385c4c71a790c3e1a2830e82b3124c0ac46db9b12228a35cc5170d71119e2498466851f00bc6a241c7838e0a3a114c1c5045108b60e2822c8457071411541e1838607820f1c1c303c5077e0e181de83cb070c0f243b186b20ec2149c1c705250d9e1aa836688070d6c201440186b61002202c35b08090f8e24b83e28d331b6c34c46d98db61b620ccc71303311a4638986908de71c4c37946cf8e261c2a33ac7130ce91a26389868880171b3c00546718d9e19c2360c6cf0d81198e38886628def1c4437b466f8e2219ba374c72f0dd11ad639786b48d8b1cf436247058e7a1c12373c73d0dcd1cce3a587488e131d2c38447178eaa1c5a332c7550cc91c0e3aa87028d971d5436546c78eaa1b1a396c72d0e651c3e396870e8e1b1cdc386466d8e6e19b237ac7450de91c563a187148cbb1d0c32e46f98e861be2323c75b0c8d1c6e3ac86468e331d5c32347178ea6191a253c717094d1c5638a84a68d3f1c6c253469d8e32129a0ccc69d03311a6e34d81988d331a7c0cc46958d320662332c6950331002e332800a8cc7198c005465d8cba002a232c49308c910c624a84308867125421943e5892e0f921d7c359075d0ece1ac83b2875b0d641d6436986ba0da26bec3451af9360e1b18d829adb145c6b64d2b86aa34aa299c3490a6536562688d0e84eb0d2413a43bb86c20eea165c34705950b3e1a382ce85a30d1c168440b86c6102a18bc345062d0c461a2831088230d8c208437b86be0dea166c34705990de61af837886eb0d7c1ba437786be0dda207c363081d364e2a685a49b0b13646c24d3189ba3542665c3471a612fbe085897e97b303a402a81f08d0b1cf434246978d2e0662354c73d0d511c1e38987068d931cf43644bd78a9e157a187c22f061d109633e873488430324063802088272f64209842508422f5a5eccbef083e106c5ec4bef97de10b4665440d86c610326c8c349018614ca6c7c4cd0a1d1a4e36d869282b305642fc83fd08c90da601b83689b1b13bc2874d8b8a96152425e473b8e7a1cea6c4c2ef05e20b7c43e4d6196962b9c0b38af2922b137c6b0440d8afe1032451c9151145029e0ae80a70309361e29e8634881b040c2064d85807609940e84313868a0c4a359c6cf0d65245617682dd1229228e45182db10fd360e07d840e9b0300cc08e801700d90a460e382909aff0d8c07d840c9afb18041894d7b86c61032334c7110cd135e61af84ed06f135de65d8cc107ba33226bac4ef03dd0c561a283149ae70d1430083149ae3057c0c54ba98a4e025411e4b958cae162c30f4b8d837a02b40734279869209e25c1c4dd03a9035e03e85150136035c5c54b8197022e245c1824717512e26680824317112e065c08b8d04962e52619c24f1865089e0e2807d044d155e13a85538aae154c25e4b8b838a01f411646ab849a1aaa4a5c94b11ee02644314145971605140a08b7697172e7409f8b7a81af347433540d381ae2c7c0698b8a81af035406b8adc96272c4c5de8141185925c66848d7105ba0bc44b84d719a12227c16f8898823700f408d4b7f840e07e45bf4d6f961a2ccc0fd8b7297fb2ff41008c5a9ad300b46b44d6d838a020c1164d6b84c2358a6b4c4c906cd1aae264851506aa071403e802d045a1aac1b346e38e221b8a6b3c4df0082074a2cec4dd0b3919f6388867c9acb00ec0e64d638076075233fc6cf0cfd358602081d09abf123c24e4d5d822205ca6adc0c507e1356606180e69aaf19641a6471f898e1c7a6aac5fb0ca9354e2ef86548d73020c11540eb8e861ae2072c0eb033e03926a8c03d03a5353e01480251759353626981d0852f008468582970599352e01d81d08d1b06840d680e28bfb1d2c34645fb8bfa17ec25e446782aa119a689c0cd1a2535261a286090a9219526a3c57f02060a7269dc4a71a7614c26a2c2ad085a03bc08c4d438a9e15826a0c6010ca934fe38187550d0134f630a85309943137c6504d3b8e461d0c38a4d39819e01ba69bc617094134d601a806e9a671b7c392c7370e4934be30b85948d5734bc3554ca19942324a698c5c502760b32650c4d319360e4c6504d2f8e861b72696c015001e01ba695c4cb005e10b41b34d298b8a04ec220467b8e5a19ea693c5d90ca934960a685d51a471a24389873e9a4315342b045338a9e09e2092c5ff08e1047e26981ce80ef0494008811e80eb01dc00680748a5f177432a44a18a6612842974d1f8a2614c207ac0f701ea06ba68dc2471a35346635c87430e61344e2ac83f084ef0d2413b46eb9a261aaa002c7430dd5000e00280030556346268ec7430d55346e00280010a2a08aa38fc6170a611bfe00d811a8cc3198437f465f8cbe1c7a68cc3010ad60a4a35ec6610d79345e26f81d49a2b1bac689c7430e451a8e3a286a284e70d241394d118d461d1435646a18e861a82687c35d06d11abe39b86ae9a1b03ec09146738e5e19ca685c137026600822d2c3b507e101a6034806b0041167e2d284ad0b3d342617382d505ca228a619c253048a30ca683c5750539341617282e70f05340e01c81229a030954128824b1701) (ReplayFast.packedGroup 6 0x28241528d8985ea28a26b9c27d144935c601a8d5989ba074a646c345068e0a6c14c84ad0022074a645c05103d9313e1968d568afb14342af45798afa15e25ebc1c1093d182e0b1860b08e10b0e2d9813105850c2619b822506112e36630838318b52de609d8444927716ac2e84101825a04bc49d40ff820203fc0d74b3b806604724c3c00f002a01ca4c1c5090ac925fe0dc832d0cb20b941a64489891212724bdc559019a0fca4aac51d047524ce11d808d0112039a489c5750b4123960aa847b1ab9085e2ac8216914701840a6489f8a4a08f2422c109036205ca07cc0f905311f1609d84428d270d8c1b0846e842f033413c4215852e12f2109c6930c3d079e0d2847282bf079c13a82730c9e06a416740db89ee016c1bd40ad819a228a055c6710dc9029605288450382127405680ab091a261a056c0a5108a070424e847701b502ae052884506660cc44728933015a02aa06dc0a5108a036c0af80ab016224cc13d828312aa244c061853301d2079c10b821312e215941e68c8c8157029442280ab02bd02966af88e5014a0ccc4c3815f01b61f1414482870502244c4998bd712a902960af80a5113e12740cf8289050e0a04489893312aa153c29982770ac615840f38215042e097c4b880d292eb0f042b0489f91ca02940af80d501b6227c03b897f02162de41e68d888c77193431c415f82be1aa4247815e861f0d146e7415f82be2cbc187415f861e36ec0af4601834a03a20afc8e5036a057c4c3430f861e25ec42288e501b61f1429d86390c76192c300855d12ea133c18f85fb0a0601d448982fd113e018c1768b3a92f7123418747538a7a1582187c987108a0c3c4728333093a067c3a980a508fa260c6c98dbc8ea7036c627430f91ca06d40afcdc50da61ccc36b86910d9e19641998da8814b0c3c4bd81bd014a2e34489815f015a24cc13d8955018614cc10780e882bf02944bd830f037a02ae0728d5912aa09ec6458932814b0c3c4bd81bd01b61f1452a8c4d1b7e24cc198831d130e25d40af8601062635cc6f080a5015635c411d80c301d206bc3a980fd00413786300815f062606f407281851bbf00cc5f7c0f9024125ee18780db11ca2fbc6df8933065e09ec14189551226030c2a785330ac6079c10a897a9bbb12ac25b85a09bb713740e74dd980ee2f0a6ebc03509b207526dfc30f01620394645c53f1baa365c2b2497b92e2322a1a7c34f02ea1a4436b430f861e25ec4224d718956358a4bdc93301b60a1c626832f11ca0cc46d08986861f21146df8d71016a0a044aa8dd3130e2e3448980db0f8a0c3c4ba8321174a03444bd8b489bab08742b24d71816a36840df80db189a261c1908975091e35c26dfc8451b7e0a0439b89549ba714f46a14dbf91ca036c6268333130e0c7c4ba86010a7a36fa0aec4d3043635420adc15b02ba008218ac6710e550c3e18a819f02be0c3c18a818501f200f42104dd18b7a19526e7c605062615e62bc86549b9b00f45c14dcb807a075218ac15f0629372601680a09b0f014c0374bd78a9e0d2429e8bd70a12140c2fd8d870caa371e2b785a09b8b0ccc32c834e9b7f123431c4315845e36fc32583148613054c2fb83089b87147411c4dc189b6343a4bdc21d0751036e6af80da88cb1b3c232420b83ce0b3c0d4853281b7036c6dd80db108a082c29d8d888417082c4998845050e2fba105cdc1108a036c105853d12f5370606d853d1b12036c29e8bef0502350c4aa4bef91ca227c03b8bef178536ee0e08daa9b730d3469e814c9a17342c16743e5817a0f926cfc60b08e925ee0588565043a03921eac13108650ea629f856481b7261c4728dbb0686082c18c853f1a4215846a1897b0a86255405e8659036a0f54422828101b60d3c04b83a887ab070459784851b710ea636b86d30d9e1bcc348873307c636a41d483d481b70a0405c834f1b3e036a060c0c101d136fe11782769b7736ec4228d890a7e0d0a6dec3f712f536ee10581c1165e12141a18db99b5e14fc05885610aca039407385490a1202fc1b48db787760f4a349c6930ea136d60e08db3818a03a25c6c28304fa0a244998955108a030c5c64db180a207c26d7c54d018a348407383c507e136b627781f09b57123424e4d5f837e357a6c4c3f71b1136a623b8485130625fc0aa85f508ca05cc20f861e9a8b35140a34da789b2073a6d2c06301b9038e0d280e29b47058c3058472850b042c0b9420b84160a146d0c4910d51367e33a86d69b3b00d40e94d9b81862e226ccc4cf0a1d3626690897a850b239414284771b12211403a89130512227c02f8d670eb62b6c04c893304c60f626c4c477165f070424e428591ca227c6c48075108a244c032820b091a0a145974d898382244c032820b06320bb46c4849c9b2f00d43aa4d898362121c4bf8983021611540aa814f02e635162fe86829a7b1a2436b46a9837e1272105c20b037e357c105c2fd1226227c03288e50362261c18c8343067e0bb46ab86d50d5234f41058b1f1ace00d462180730702014c6224d3d851209f44228955018608bc5c4c54f04ed228e2ac82768eb709846b2468f8ce61a3a3acc03500e50a16489827f050a2554499854f04c6095c2af82750d67134c6c6469d8dc61a7234fc6b30d3d1d5e01e875589a6074a3a9c04d009e06ba3a5c6630d391d260cc871a8e8b)) (q (ReplayFast.packedGroup 6 0x19341a489ed141635ac31a8a11141a0ac44e2416d991a210429480f90ca625dc0b68a0e92ef0d141a38299053612b425b8349003608fc0768c8d108214a46b68ad3084a01e4326897713f628fc6b586351502274452649c58c2e09ac4ab49778a5201e43268349138a35ac31a897714ae2a1452089d184d60ad430b8956938b27144fb49778a52193431a867d14e6086410d89d107362a2233ec42d005e0d1415a8617147225dc39a831f0cf9210654e8841140a27944fc8a7c9bc3096418e49f9868a0d1c14d84ad1ad62a2c1a58a6093cb323410c821b13ca0e6c565484181f2239c42089f7191a271610c821b138a0e6c5004841868a27e41318841067927e64fc834b13e936f63708d2a95a72b4c26584c7153b27ec4738a9c95a70d141a38a23099228c450388e715a514b628a852c9b270d9c699852c9ae71b8c6954d6d868a0d1c5184d2f808a04fc0334a39883e15a46974a238516288a07cc345068e03e251bc5c90b251c2e28a870a80f301e451ac6530ac51ac6358866f02fd01e603c8347069208446ba469f899e343a28bc5170d3e35b2411c8230502247a516c25b027928ae14088f88303060408e493b825e24ec514cd230291289e26a862b0b3511a6234840a922337844884a258b92029217bc34705ed288e1a28347154228c45354a0980fa02724f8c3450692272e2938095047d1c1e383871a936b145438a467d8cfa046249fc497017a06623a8c2df0ffd19e621a867780a60dea30dc6e306cd10961a28347020615fc150403f807e365218ec3450692364a181c04104db137c68741838082343a0bec2dd127d04f61a283491b85038616f82dd01af045c212859280f301e4512409b82fa0cea03cc079004635cc04d821d139600a46ca8a2c8137194c2af8079004635cc26c88e703aa27c413180251456272c1a58219145101e63298079063a157c512809b145635cc10d834b1451026e03c831d0136035c326834504c235ac19d84dd030618ca06bc31d141235cc32980e101ae186a070c9f1144a0c746b9865301c2034409e89ca81c30c746b9865301c204f610e855e81c30c7409e8a29141206b40d089cb01c204fc3fe413d9ae6194c0b6409b863201e418e8a37141235cc1a2833f067a059412081c90396095c1308a2313e2145404d817f0ce21cac06b8a29043628d4089c4c10a59035e1a28347054a0acc6de409b93e201e40d081a7030e059403c831d146e14545128a091bc60d141a4809b02260464136813d12a20a0406b426d9ae6194c1a3897305ba28a42be82f8827b06e423b8a25141226d41a383490bee196433b8a390c3e168c3a787510aea1b645138d5706060b7409e894f04da066233bca09085a37aa04dc07d0cee19e468e866d04560a0404d431d868a0c746f68263067937b618e88e713e228241a281a1034e28ac0c281671b520d141a38dec863b28241a28347108228ac18e8ded856a0aa46deca39144e28c62ba829a863b0c74420c8e7068a06840d382630c6236f218ec8e714120d140d081a7145621040c288e1063a14f446248e789b209946b14841868a059c18f832f13e209944974079868a0d1c07c803d144e01e451c884111ce28dc26c81d51462098c5118a2b05560c0447083330a7a25da473c84100f228e41a3834501f2289c32685291bda28ac31a82ab0c2e239c6f8c31f12ed37b603c852910820d14326833f14671234319484180f20d1c1a280f9144e00f432683491082075425584d9047228dc5118ded030218cc19e484180f228e41a3834501f2289c6b981ad03420d245188a23146628dc131826514562894155830112a20d2c1408a29108208640704a33868e0d1407c8a2700f228c45118d73039609040b28a390a2a37b46b5818113e228cc03e870b062a02826f6c529147219341a28a2b0c6a0aac30b830112ed28c66b9865304b6095c5128a2b0696186e514816d8436157a03cc345007a0d2426e81d5048205b403b81650c36288c12c89f1014201e403f8a308c370594120817f016a27c20bfc07d014105b601e84dd03aa05b429f8a3682db37b4338872b0cd63474515803d09ba0754120816d13e205fc519861b094105fe0bf807682db28ac01e84dd03aa09041a3834501f2289c0b68a3311d6288c03b8491007a13741a283490b4612dc11f8def80360482475c3010a2a2e2a0b6c0970a5219341a281a1034e0d1c23b816d0c36062c31c88eb11da0a344734ded807a13740ea8257144609041318a370a2a19c4395852d099237ae6878a2c946328c4293823e9bcf0d1c2f282f89b7f133c2d04d0382fe340a6dec187067536a6470832111cd364e04482369b1303ec0904d739b520d1c1a48d73191a289c6b38a2d1b2636a41a38a391b7a28246f1802f085a36fc2b582910d7e03ac33e8731022e164c1788d889b7f32341568a269b7b28e41a2834701f200f46df8a2703a60a9c2698a2905ef36f417b4d939b2628e42658de69bd300fc6874d939b520d1c1a48d739b2624446b9894e9bcf359c5164da9868e0bd46d44de589b60da26f1c345068e03b40778299144d36a66d48de11451360e2b98d829bc30b6c16e887a9b9f0d1c17a4dbf94720d1c01e81d309a628d46de80a505ee17245144dbd868e194417a85ea9b530d1c6468a271b2628e41538d889b27323451383471a62) (ReplayFast.packedGroup 6 0x12f2735c77509791e8e3d184bc9cd31e9425e409f85be027a733c485093911b6242846c9ccb00c40394e638b561c0c39c85d49cc315cc2f4414f821e053a495ce53039d053e2c6814e8baf15cc2d045d38bae18f42e947638ec612f21acc82f050224aa138c35904e1246e2c6858b1235251e2c68946826b110c09a843c9cbf023411d4e5b9cb6259472ec58f0149396e2c5858912a518762c5861c9a7b34f44bf46238cae25fc196858b0c45325e64e8c970702324272cc2f105ce2212498c58b0b1224c2729c5371ca52f666d88bd89caf09ec3fd492585022492726c0611c993956140892c91070a044414a2b94521742410c30b04710aee2c582ba850728ac72a828304fa208272aca2b102a09ec40b4a2b85120a1c5154e5389a61592728c13b05a1028e72880a311893946084810b1261187630e86410ba1393e242849a9c9b04bc6ff8d3f9a7e053209ac135081d392e6f68e49879a2cba6ffc459025e392269ecd3d1bfd39261b68e478b5610ca70ac48708e532360dc8109065632340a546238c461b4a691c5ad025a3492615c26b1855071613581c499df053469185d099db04ec1674ce59a3a35a25dac383176933665748e15176d334e090801700dd30de5db8e4717612dc622985890bad2c5e5b98cd9070633ba4fbcb69198e0e0c672473f89ce27da344c19d093d063e61a8c3707062c5a0c6c1b50666355a0bcc17916e22d841bf8b5682f305e465c838d19a505e61c1839919d905de0bb818d02f1053e2eb873f0d12052e0a7818f0295391e1c08bb49c37064c0b94c0f86f203241394b9f9c82016c70d4b9988ba127a3a8c65b1b710b5e16b875105c20bac41f42d79096029416b880295fb2b745cf839b173122ce4598b4503f62bf2459c20703f2303a226c44d08a622ca6dcc1b91b71391610c87429c87122c3194e4180b607c271fc34d0c36175271ec05908760dea519c64b146538ee32b858b0ba138e632b85ad025a1d22027c051009e0b42546c00d1519078e68881e29c6f0b7c4434e3591fe0db44804e3386da10ca718c149032605ba717c3a1029938b61c7839b1971251e49889470b1625126b7c2071add028e08788cc813f16b42ea40018146000404f469d8d3a34aa714c0531af132ae1ca8caa983f307c0fc8b74928738a4196831b128538ae05282e5111938a649a8321125d389e0de81849c4b0e045d14e2380a60de2710c56b1c3f03bc1494e1d87362ba270dc5591c0938661cd8ba09c2f00f40e64e1587362ec26b9c0ef1bd5145e1628d7313c90246048823a86b30d6428b493b88a224ea14bc4bb052d28de2618a369a5f07f46974d41868a3502707c02d06cd347e2648d1e91d7092c4754d69849a383a671c13719c512260df84888d730d546b441c5838a1ae26a6c0351a99384e06287449c23004c6c54e0f80fa14541154181807a0602090c03302411f162e287c49c1b13a42758654858316b41604e0b8aca0f2c0724d4d843a35322c0c64f0c9616046c54e0980b20dda659ce09072a0e246594e0996ba0df45a94e078a3e0eea702c4f106f1338e0f482ce996f381c7028ce3071e32da702ce071c0a2d441c38b549c0f38246718e07196d38267028b4e9c0f338c1d08cae996f32dc6624ce3872a0e6c1c18ce2996f0e841c48cb69c0b38145b3838116b538161c9837d16bd365e10e8d9685ef34c46a884d305ed380e2bc829e9c0303140d74dff837205223c0c78109791c360da81bb03721fd237ec70d0df937f66b2821b11ce15926fdc551097937e624283b51bef12740cd819f08e637d632583f08113022411e4df38c9618ca6f6c1c101cd37ae2b582909bc7086403945e589ba1792512c2b31449371620f85929b27083c6b84d73802e0a724dac1c5098226d269dc0b500ed34ce0a48c8d9a7a0d32385c355084e1c2c6998d6897171b943388a0896f31384022820103c51c662b682bf05210ffe28e823c86df0ffc1b7865c89af135c68745cd8b9a1cec38c418989220622542c26115092b4e13181d48e1709343854a9d84ce3732546c015016d2a1626e8d6294ff003c0ea4a4189b2354251ec2631b4d28e61318a2389b2372a505c05306ed281e2898a058992364a071c19b01c527e617f823c93ef012c0f149f38bce143a4f6c07f01390ec603f8513076127a628a824d1715279616281f293a30b1414e474b80fe144c3a549c58b8a2de24bbc26b14b125ce30d85d091bf371433286d0869f06d41a7425d84ba0c72420c93f0e351f1e315867d89aa168a33dc009052514c628a85308bcb17942d0461b8db21d020ecc079038619341a383490b06185c31a89571a7607644b94591823219ec37083668103186c39a404983860204024800a85330d141a3896b063e237a0b6cd730e5214c2070c345068e35b414d8c8d095a03845118a071ad62a34532834b14fe086410d89e907362b3a070c345068e0a6414d84ad096e0d2400d823f0ace03b44208d6d01f22b4c03c816d12ee16446b589fb13e627d413580e08b2303e46b68841068e0d1414d84ad096e0d2414c801b047e05b44bb856701da14a456984250c9a18d42c88a3f148219f451e4591856601e428a85910c2e2a04070826b14950386216802f05660d1c1a480e1129d164603c81c3068e0d244ab89730f8e076416f87150e6216424bbc52900f2))) (q (q (ReplayFast.packedGroup 6 0xa044b440b38d1e0362054c64f0436175c671850901660f94054463985e20a041738890815318e4194854d0c9e1ebc05446398c9e0ca43b480a88167086c32785d719c613e4416850907ca1ecc2a6864f06521a7c31c80a99b1602a405982968207040c20747b38f660b9417388028f67029417887fc8ec73324673838316d5175e41685d7088e1a7c24d8921091a0a043b1845911251d8e45d88948d3f1a7c22c88e48d3f200c22a88588baf1534284855b0652192c3b1848d093a18cc0cd80a901661a7c1e78e070bae04923b1c21b12e21ecc3ff8329016a13e43b147ff8a9a0a042cf896312d2396c1fb8c9e8f670ca441687b309f202d44b8832b0e1a21243ff47b392e2200c052884b10ce04b432c8d33016a20423d7c2810eee1ebc3d982f11c9922ee14088db12ba25a416e812d00c2196419988ed1b711ffe16b88bb0ffd21ae018806e87cb13a428485490a9a0f92426c58b0b1a216a3b1c281109a1b9c3b1432b86560cb4199880c8657204c1958846909b06ec32d8281116e220c36a85ad0e76257c5b8895a9093196c0dc88b711061b542d6873b10922dc442647b5900620444338e1b10b11db614081bb116e21ac19988968ed30a043da46398eda1da43b786390ec1249e0cd849c924b06c40848e30924306fc24f489388a6224a476c45512c923962298800912b0a0444a48bb8b5a220a361c6c305a114e628485390ac921be16f886e905b0ca429f8dd51059039e06280e6916f196c1a64889818a0fba441c65b1c7d209e413888307420e1c5ae488396de0e24675482d8f0e0ca2226c44d089e116422a89a6889b113445b8449117520ae6598b6519860e0c66f482796ca33ec1c78cde904b2d94661839b19f5208e00d829e8f5313c41ba421592e21e9c67182148f4f341405282f10ef11e8e18d832b065a23b23d0c19d1d051e7e0978d328f0f02c4072476391aa0ccc4ab46f186560c6c46b46e786560cb446e459d8aea1672043c087010a06ba238c05706f1102620484708c03066c30043299ca60ca40e7413b827639b416843298652394c0ea8d6300d60392082c2e102091b0e0ce8e808577042415d460b85e2182a194c54f00d20ca42c0c2871cad0ca62a7832900d209ec03483a50b0220f41788d5f101620dc305c4571c3516061438068865301a4143858100d2153c1d282f10372196c4198329069a1b5439d853b091615942c1845909f2174a2c0c27b00d1122e29d8a32874b09ec143883a8647101c2c042b78d860ada0a6c05d02990bce1b1860b0fe1054622e849a829328a42ea41058cae06c422b810b0b1224ba080cc3317010246203848b08e101a67298091125614343278101029217bc2f58151097615d42b98b2f0aca357c72583cd00ee06940d480bf01ca041403441518a9615342a48e691cd638443d184bd165e116c1b1835f003e1e9c1b68d5f090a1e1c08e87a902160ff45ef41498a9a14340a481510a960dd42b28219064505be19588e482a3152c2a686e6829338440ea41018a9e0244495850d0a9615343278883124e05bc411810f08aa1b9c3b18101025e17ac2cb893105ca34f2098c061074904063b182d305e604040dc8151029216cc34087031c66249409846e78c9e116c7308e7087cb193c6718ccb027638147368444874b0db4097845507ca1bc434286e70e0a051c1d2841d08611d8e4158281125104c6413813110550d660da832b06990c8e07283cb196d0546490828110490246048854f110605446af886882a307042a48933165e11dc446888b0c96054218bc1b50666355c30d8e7a82a306d432d8e59110a04442c6832b069a1b5436b86c50d220ae41918d5d051622240a883168123153c04883591cea1d8c6af88d08ec7251405282e51c3636ec4a640919abe024231cc65b1cc50be6084832b05f10c4627c856485f306c46a5834c82df152c2a4854f1ca61d8c6c582810f3d0246048854f02de39f46dd880882df02446dd816f05f206c405180771cb2152c2a4854f1ca6249c22b865b0622208c2c6832b1d0e3a144978bc908ee11ec2b9833b0c1624f2188c5a10f421634742416f9cb202446dd81b10146152c2a4854f1ca6192c49384570cb60c441a686d50dae1a1434881490296064c097817302de11dc23d80d1105a1d8c41584070a76182c19d86388123152c2a4854f1ca6192c0484927924e0a0441449319caa20c2048ce59068601dc051859f12622f3c5e5894305f202443d0832d1cfd3a1e0dc832b1a660d340c986d70d22357270dc10b03720ccc23f8d571a971b5436b86850d22386a497c12d0b5a28aa464c19d08810c4e6a581d1006a0392188c3130622231418f892e86270c642a585490c9602443d08d8b06561e1a188c32b0636232209bc2cd059604dc0f84091852a0c4404883129d0b01dc0518bca9d0706a40744e818352039a73fc7ab097925ce178897f0b1625ca441c8830ff139f614088c2928f14ec31949358a96143a191c15306463572498c931128e24d270dce1b029137ee2aa8dfa9c9b11440db8e4c9cf7195c2c485d09cf3123c5974e7785ca34ca73ace75111a11544a24e7588b2114c4454131826238ca731ce631bfd34ce0dc8d328f431e8425e4e7385ca0292699c109065634ca738c441087a04e41bc4e6f86c60d7c21e417d85e205f2736c3630afe) (ReplayFast.packedGroup 6 0x279a062c0530986293c25f8a770b92081426f852b09fe1c7407586f902422a4c33c8435096613dc2068d7f1af628bc5368a1501da0ab40624121892612542b4841f080a285407681208a5700d402984e1145e083c03944df80a612fc53b84f909be2a4c2b480870df21cc42408a37142a0ac451c8a8289bf19e42788562897f00d46f14481856628da010c4df0041100628983ad1a2a14aa1d7cab5086a2af20dec3c315210086010826c82b7125c24983ae818b0afc6f5408b8926022a043c493092a15a42004021895e12fc2548493092a134c0ad839507260e441be89e313862b045558e231c7a014c33b8435156e106c2b484010cc21b840de80c506ce34ac011802d1442280c0438020837b01bc011836682b7134c54d838707422a3c4ea80531a6a134c54d8387151e0e844ea839d152a12a433b8435152615a471180531c7a125c06780c502b606f437d86f507f106f62498495080a03b40788b3b1429056e4dd84af037a06bc01a815a882f035452740df892612542b4841701be1bf420040df8926185420b8480810f021c06f886a8eb30704037408b8c2a1202010c02101be03d2042c08501160fc21d6c4970926144c1d643af80fe0eba136c26d15460e541c9837d13d62b445568053043a1d62136c26d13d60e84568856d89a2060a136c03704d90a462b6829090cb096c4aa4227849e0c04135822690c3144c1d940418082345a42fcd9d095236c242dc5970b3237ea426c54f0c71016e02d884c90b3141c28084bc90ab153424e819f07e5213627b8378909717042214849861a227a3f9c8490fd61fcc2c687c89093211c3f4858b0f7d211e2c48e5c8aef15ec2bb8654905b16f432a857b0889201612b880288e335e4276847100b614ca401c21b023d1ffe27781f28ae315c42b786548f6b06cc19b809902e91ece26e85a28f5f0a240dd83f71b4916de53d81ae8a7b14f42b245b58b6e16d425e479f86d610ca3c5c54d0ac5114609784511c8d18c60db88a286f718c40c3405980b20dea3c4c5b908851dbe1728c8c802f12c425b80168edb12a42568e71026a005e207801706f1085610a8b2d18e20e6c62c4215842a0e8c1cb8b228ed30dd43d4875189ea1952399c91b0e651d2e06d82790ab21ea2399c0a51232163c48e470d89661682379cc5718ce10a45e146e79b42167a038c4b308e10136038804d00a60fca02bc37b00ae0fc2369c68f0abd1a7e32585608d1f141c28085fa8c83140c28485fa8c7314342b145d386be174a0a5cc97029632541be8c988c47009c697461d8bfe385230dc5c519d9175e27b8e4083b3131c0ec436f86ae0dba279c4f3173d174e27884bc827704ec69445a980a63812028c051080d169e27981ee8a732c7c624820117f113ee43b82f11209112e571838115cd101e27981f087cb15a42ca43e387fa042c5f54295852a315c1f18b22852b0a541f1837d16490a5614a8b2887c70e241ca8c54869b0d341cf839116450d36594839918ad0aee15d8c64866b2cb4638820118050c8e191832b965231a41cd8c5686470c8c1c983a116450c8e598839518b503a63d0860101d23804238431186222cc4592838116450c465c6838f07363152183cc9116820e6c64e42c185822d2c5a3839316910b0616083a10736328a160ccab19490aee596839518b1040e2bf8102852b0e0c62e4249988631141c18b1e842b2cc41cc8c5a825708540958c5b06fa318210acc5718ba0e04634419398420934629417d84923404613417382fa38dc446414b992e0e4c1c38c8e821b0434178886e82570e1c1c98c5482530e0c5d9411b985e2c541ca8c30821b23a416e887281b30b040c983068153357c19480d90a7a02a40e4848d07b214e468740d9865214fc06c810d112a159427c82810d3e224444986390eda162c30d85d2821b20b406c87f5100a0ccc38688030ffa1ecc62786d50da61cec39988e51c7619045ca847f1001036608d882d02e6175c2a68543036e0bc4140865b11ba1e243c588d911aa02ec2c5832d12fe116403083f70daa1b5c36989730ea21a1439d86750de61ccc2d385a9025204ac0a585d301b20f8c30e810d09f61d2a0b9c811102620343d9832b12fe196c36a86d30e761ccc0b985290c46187423b8447093505ce4bf86d50e76162c22c83110ba505be5cd80d11681046e08d817302de0a04305865705e211640308c8d12a505ce08d816f05e20a0432d89570dce0d6436a86d70d0a1a444b38457191a0344492416f823620b40b7832b0f66182c0d88d570daa1b1415d884282df20b419587b3023606c42a585490ee2211c32d88b702121da436a86d710c21b143488173097a167c426885b057205bc145832310c905ce0e58328823720b4194864f0d1e0f940b9834d05a602944b88109066a046c19f85391b160a5466582cd033a2e6208dc2d3065220b42a6876f07ee152c2a4864f0392072c10a801b02362f321a6c82d07ca19640b980a5050201844768c8c82e720b43d9882d07ca0ccc32c868f03620ca4327834d0dae1a4429c8d8b014a0424225885f0f3e127c24d847702e606740aa8441080e218a225c12f1a66112c42c479f888e1ed23b7c8550502258a1f2c3e510cd0a1623f82848ed311443cf40f7806603dc08e469f8502225a054c0a907520ca2347c7690edd175e14088da87cb)) (q (ReplayFast.packedGroup 6 0x42c22b8416828f00fc5eb803f0936048401f8021092e124c247849f0342051c45688f110a6264c22a810b00c228744ef80331a19051e2a683630aee0fcc1f8840b06e2032a090c03f033e127a07bc4970926022c4c940cb876e12f2062cab70836107c1dd409387da0fbc32781a90889023e1f683ef0c96079a043c1631b3d00fe0438497092a00fc04980c5011e37e44c840c58242125c24a8df91339023e0478093091200fc0438447006200841368497092a03140cd819d033e1264239846f077a1924325840d0bce0fc416688ab11de262416e8e1a818b399c049c03f04da124c24a89a501ee12344d7858f1301023e01f826d011e12142498495135a12344d28589135d023e01f80f7010e37dc0438da3007e111c0188645092e064424a899b131e22ac178888301960c84030899d1b76214201fc26d08b6023c0108031088e021c062838701260ef40a3808b092e1aa424e819b0d2611cc237860707f610d40a488af11e6268c085847f007e2a5c1be8aa8828f0fc40cf849c81270e1c1368031088e021c22d808f018a11dc242848f0116356c1f6836b086a0ebc018826d092606540c88197136222f447b8863021601840a386830d0e17f4374828502e20e9c30b894b06ca14fc049438784da00840188447010e116c04780c5070e0ef4242854d01150ebe13684930b1216344c2408b892e124c0454387892e124c2ad84e90a9a153c28780a914a6298c26384010b1218544cf848514b903162468dbb1b56067c21b80c5035f15341f840c5892e124c429899f018a22b2090c487124e1872047c08f08b609b42498485091a26a44d5858b12f903a630186070979023e22d8031092e0fe40478df91329023e018844708b6021c1fc8da30c8a125c0c88df91152263417880cb11060184190884f1b76265a043c497092a021c09083b50062023c07481af1336111c1368645032210dc4ce88ab05e2032c44183950c2e2a5c1df8ac8835f125424b8b2f1156214403081ae81d3125424b8121076a021c0478361006209b40748991091223bc23f899d09160e1a074c495092e111c3228191133610dc455899d05e21864441408782420ed4047826d092e021c22d8437132a211c4d1408782420ed4047844700620084136849701d22b1c1de88a9010e0faa074c121076a0ee40478361088e00c41368645092e064421b8149132e22a417880cb110601741c480610c32213c4e08aa9038213b40744149804200c4136858907d20bc4065814907120eba21bc5ff128d0fa624b88b11b5617fc07681a109161952090c08f088e00c4136849301ee0fa41fc8121117a163444e4121892618fc0908b2f0d52218c47b80a500c21dba090c031024200c41368389075e105e17881498c8a06440cb863f02910ebe215841f075e2aa21fcc447092606f44d488b505e2032c02e80611b6a215a1f5cab705e210d406583891555037e555837d1535021e018826d01be021c5668661077e0f143708a9b1406132c70743e9811e116c07b403f86d200fc4e48a19071210d450b43bd958e109c21583bb953637a451043878a761b4c31941af958e2784286807481ef111c018826d092e124c0c88197092a266459786a910aa153442e88f506d612740d088b9134a018408581470d0e1ba41d3841b084e2ad42bb840a818b0bc403080ca811f023c1e084850926125424b8d211331024e54f841b1571023e0478031077a2a6c24280c50042116c049850f12ea153c0548a4e812713b42818a8f071227544c380751c260eea047c485018a126404781a501260eec3a2849304da121422d8499011e0e542478447006210d407b88b51352048617880ca81ef10b420d8a1901ee276a065c6450322065c31f8d24811f1214062826d092e124c090843701960eec4c9800f011e123c2168d0d136606ba065c121086a032c0d6865307e5032e2428121086e06bc70083eb019610d42bb840f002201bc1be839513ad04861c38120875b10ec1f481ae870f123c03b412184da132c1e181210836021c33086e11a560d9c01689ee82430484010845b06fa0e5455289db09da087428741bd892e124c4c94121806209b455b8a210836021c3308dbc81ff003c37f40ed89d616f425e40c5877209b424b8493076e116c24689930117267c2c489a0806303b40458387018a0e4c07f89fd037a0e4c24b83ad0dda0e8437a89d507f2014c0188d3881ff03b41c3826d0726130c24b83a113aa014c25f852b14ee172409084ff01fe1c82090c205149d03fe37b841707f103b60108182811703b4045802106d2120a045c3a1004209b4045842b06d20482045c26d018a1854045870f0e4e137c2504037806e361a076c38701da09b40628393098626ec54b80df0c2a2a4c2008a91074203fc4ea44df848201021c3c39300420e1c1d08a8f06d2275a076c39d07262a5401084de818b03b40628393153d056e01d80b6818b056c076826d07260e844ea8387018a2a3a208c387151d03fe02984350cf2282c25983b507d2104407f80110eb1056e076839d07262a52076c0ed07960f1c1df815a89bf0e841b489de82b700840ad836904da120c21583a10241120e1d089e082b700841b4815b0742271a0adc3690906056c1d089d889070da4377870f074227841b48493090605a4090cde9139103b601083690742) (ReplayFast.packedGroup 6 0x1be42898079038626fc0248a6f084a2acc2b480f108060f94231836f0e2a164c08b85ab08a2184c2718706809303ac0e1856b01de1c5432e81dd1bd5002e03c81c3137e00f407c8a6f0ad61c5427384e109ca138c5538abf1c522774022800b01e6055c02485930b2a195c308861508ca1c6a024c4d3035606b40d081a7054e074c10d85b680070124001819b1565012628a84c9137e01e450d809b0d7201240d18a6e8137286c28a84c906ca26fc03c80e114de34ac024c2ad01de15ac017835503861b7437286e101d61c5433f80490e5a37ac14984e3051e045c2c9859502a60c140d88e3880071094537856b0a2a13241aa807903860d140ed89ff037a2afc27089b5094e1b7435e836700062a1c130809a83b703ec2128a6f0e161aac55d8301037f060454341bd89a6132403c81bd0e461ca452c8d1d0dc609ac68d83668337068c537856b099201e41fd80f3033606fc1b386b913fe29641358d1b1a3a1c8c0de41bf8a2a13241aa807903861b7436f8d1d0e2a1c940de89ff00fa35a40ed802d0cb906f628a8a59048e1c7c0d7cd6b150d068e28a84c906ca0d5403c81c301f210940708a1b156600b403e86b901e215a436e865d1a3a1c540ed8d68833706ac32884410952066c2698abe83370e6c4ee83810cee2a9a0cbc4b3095a143a0cac53f0ac106460618ded02f72cbc1e68560816302c40618dec81af15a407880d682e313545694163825a1a620a8ce451bfa0392018c325006105260798290828f14342b240ab8156000209ec7c50bae186a092c2e7065a162c15c41218b760b3207bcd8b0abd037e151896a81b30aa40b388e0819700ac0b380a0818b03143298560818b29341a283490196036409e8a3f018a090c491831b123d03660658319149a06840d3834904b6099451f80c513f603645358d6d01f22a845098185056a059c46a40d993f60c6403c83450342069c1a383490602089c4ac86ad057e1a8c53a80d905ee284c0c2816711ad036603c82190436274c5bc8a9881972a041318a81068a06840d38a39067a0cec473837a818b01e41358a3e812317846cc404d8796158201fc1e3045500c616c828d0bee162c15b86c70d960362010c4950c7e065c0c88493092e19140108583006203140268999037a116c456899f012223c4178803e8123125c02680310926031424a899908b61b9c010404d81ee0134062845b0195013606280f708b600842ff8dab0336024402684350b4236fc26d80de81ef03142238031092e065c31f84951abe22ac4778e7712f103d62768374818b393c01080310c86125c2498195032218fc24d89930b06123424789a111e20314456404d890e049201fc10b08ae28aa018c0f5006205246fc804d028e127c0ce80cf0042153424680f7024200fc2cd41478062124c0a88bd7028d054601881499bf2124c22d89a9116a111c01085830c8a06440cb863f07f20bc41d08cee809b00c42498b2f009a051e6fc8856809b03d424d845b088e00c401085830c8a124c0c881970c7e37e445a89a900c2013207ac031092612546fc89a4809b0bc46774031809a00c42e38151091a03d209ac2df062d03d6010804d0b8e167a026cdf90062124c24a89ad1172115407a892117ae23d442e810b00c2013450e89df0a1a360207ac4930062125445c80210bc20132062c3330115013601880210b06190c2498195032218fc24a8d5f0a9a157447a853b135e14fc0458337129100c60108031033e06b424f845b093a12342a68571144e03d42cd403f8b720084220840f002237042a6803f018a1434026412189aa03d6267855c8197167c010408b88fe084c1424031835e0d8404580f50062008409080cb086a0fcc6fd84cf01bd032e010808b01ea048406540f58aaa0dc41f940cb8a9a0fcc1b880ca81bf037c1c9841081970fcc1b9803108b6032c1c983a11526275407a849903822a5c03784190066285207ac4f90116008424e8a270ab9032e01883f30872022c01080cb13762a6c09a8654819700c41f984390116116c01083950196195409a8ab713c6107420a8a21158e00cc24c83ad01ea05ec08e41358a460d8426784bc8197068424e8a271a41022e018845b0042022c2a68570811715cc2ba8567092612541a38079137a26dc07984051bce1c044dc86c11a121c62018c0210062032c327808b0ae605c2045c64f1cde154401081350116136c2e9408b8042022c6fd40cb80420fc41f980f706e204840458361019504861b084db019500c601885a481ef15c42b9856f03561102018c0f7004200c42b9864f1cde37ea07bc02109b6022e267803f807e2a541ce8a9a807f0e4c1c88ac08063193c018844107ce022a010c03f1c9e0082062c0c5152a0e544ef40c5873e0e444ea408b834606a46fa8474806310fc21e81a90c9e0fca010c03f092606540c88197092a058c01089af093e07040df88b910ba23d44d28455021601841998d45050900860b18147007e00c4010826d01ee05241af81e701160484062849f0a9a06741f88441076e03b20f3c49f0b72232207bc0f7007e051c0b8c689088103de01f84970926193c24f819f01ee0fc44c940f7807e051c24f819d087e0d7c2e085b90b7a058c010826d019603da0b1c03f091a126a0a4c4970926127c0ce819f037e110c3c4864f07e6264c4cf88ad11e2)))) (q (q (q (ReplayFast.packedGroup 6 0x48c247835f06c20d8c0a9841b06fa336a0a9c4bb095e166c00f801306c20d8c67a841d023a2fa2091c35d06c20d8c65f8cf3083633da018c5ad05be174200ecd5f069e00743ca84bb095e02dc2cd82ff0366007c009835f06c6048c3c682990062271422e408b891e2cbc15c401d869e02dc00e81530cb6022a0a9c36106c617cc2fc846d0fe1022e05b801d011602c612f87e281170d3c05b801d0fd6022c1498153051a12143f880b10f6e153c0c8831f0ee208ac0ca87aa8163125c0a9835f06c6151c05e86470e361b3c0ac87ef138a1f3c3c281b102c5007600e808b88ee0a3200ec08b0efe022c12d834f0cae17dc0a981b104ba007405887b103321f6c184830501721daa184c35f06c20d8c6fc809307da0c642a187488333125c14740b184ba06c41a7826d0fb6063424b86d7033202c418b401d81160c9c1a7865702a60bfc00e84b9047a1e9418487b10456366c3b5430984ba06c40a983090d9a1a4449f87b50fb60c143b5408b864e0d3c2c480b70cae17dc30f874f0d221d3439d81530366022c42287a7064a1742045c08b0ef10ae60d980190026117415c425b869e0d7c1b1825a816f0d741b0848d07a202dc1e7425b8b5616b412d437187ba0cea1b7cbed08362f521a7c4bb095e0a34246859b069d0a36597828c869f357c3cc825f0fc21fa400f835d00260d843c1811d02160cdc19d834f17aa0f745e9434f88360df45f6433b86ba0d7c5f2841b17a10cde1af836106c62f9c5f583dd17bd02de00e80131b4236ec2a080b6857301bc15c429386be0d8c2d58292865f0d841b185f70bea1eec04387c2864b12ec25784b9096a0d7c1b185ab0b5a1e044e2877a8633125424987ec860b0d7c1b08888831b0bc40c642f786be0d8c3e589c50fb90a4e2d68292851f151c42041b38366113c224877e83670bdc0d983050efd06ce223828f060a06ca18bc0bb0ed50c1622a8447051e114c3c142f78fca12ec25784b9096a11543c042d98faa021c3f6422b850e02641a741b388b21fa20bbc5bb059502ce0bb81b30165002e005822a85730d741af882a856f08440f9429986ba0d8c2098cd517e2107467f42938f9e27143f7425f86be0d8412f41918a9e0642018c7910f3600c43c7408b83621f243f9808b0f7d0a46257801303a50a3e2dc8e6e851b357c00e835d00260d841e783d10a7e02da136c55906be0d8406683f484bf15341f6416182c21a4a12ec35f06c604b4097825b8f9a27143f240f7895212cc28080f6848f0a24404423380a63992005c333001508ae00587a31be108a62b0856309da363a113c4f50b8a19da109c46b0c19078e28c851b0ca9078640c8281121104ee2e2813a83bb0cbc40941db8aa612f428e827683b316cc0978d3f07a9071631783d8837f193c2f741bd8b2e166425e41af838a30d20d6c2511a6d035606a8167000106ae13e8289106d023628e808c822f12dc08b41a38c9e158a0cdc3010cf608b2046c3ff0472023413c418b818609e2044c51d04be02220bec31917021c440be41818302205403287f88303018c030887682ff171472841578d6227a208bc2330aad03ee0fd84e10982010c13586ad0d46197c0f082df09fd03ce1348d6881e3141c2da4049895612dc2d1404384d635a2001c00306060312005c7a31b51000e0218a1b0016025c0018ac306ca06840d380d9150e0614024816714de35b42128ac508260ad4471404980062b0c0058097008603645438a2d14860c0402440d9868a06840d3826306760dec19e40498086286c0058097068a06840d38a87030a0362021c00b012e000c5618a2d148601e41a281a1034e0d2451c80f9150e29bc1808a5904d6254415586f1065a2b140c5862b12c1002e0018ac311ce27fa001c345068e000c562800b146229ba005c003158a01e40d581ad0342069c0058a430086012435686a309ba00ec5428a8701e20a8c0e985b70436086452c8abf13ba09ac5bc40f1950a2a1c1808079068a0d244bb89508093010c0058a4300062b1426e81af0a2a01e4125830112ee08a2021c9ff005a002c5218003158a1324294804302ca01245438167153a286a024c24d00f20d1419f860f0a622964391826b19c9010e126807902fe19ac68e89771ad1002e0018ac5099201e40d58345035a06840d383470ca20d244e58aaf0a26002c54380f1008605946f089ff030a095403f80a10cd619c469880050dca0ecc1b3845f0092360c2db844115660afc15183fd12dd03c60168de113fd010e0058a8700062b1403c81ab035a06840d380431a6201242db809b857e0a8c14c40498432086c4ee839b157d010e0058a8706920d144e58aaf143603bc6f0835500f2070c0d689ff04aa01fc0b380a10cd61974021804513ba00d46f6806e80170d241a289cb04ba000c562852906ca0f5c317848f068a0cfa001c00308362acc2168a1b01f6109c55d800b1a0627fa005c003085a286c2138abb08362acc07d8181150e185c2128a6f099209540058aaf13e2290c29886eb11d5002e001842d1436109c55d841b156603ec0c08a8704aa14a42128a6f001615ac1aa851303b1002e15581be800713241aa8345068e0d240018a4313962abc2898de113fe00b435c807f0dba1b9437080050cfe1cb41d983b107b6002c50d8049055a0ad45378a870536095c25b88208093) (ReplayFast.packedGroup 6 0xa5a14ec579053901ce1a280730ca90bce22788ce85d704ac2d48322854f0c2c3894291854e0a42170c2ad1ae50b660ba85ec8103171c0408592857315ac15f8d731a32120215bc2591ac90a662b489b4852f14d42b0429389a608446a8405f80be0002148c2bf02910a3e27782b6851b1b8c13d42858b2a129438f427b898a00bc1b342718bce0bf2136c333064221c212fc5350a6e04c2036c00f00d909760dc865b1a45096e2eb87c481af0acc09f80d6845f17fc721422b899e168a04ac0950a4e08ea105c64b00e615720f3c5d71a26016a0edc64f0bd506f6286878a8377349c2b88525026106ce27887508027004c0ed41b1802606f207bc01301ed03c600980f0822f004c08b40e9802603a2076c01301d906660098640831b004c3474175802616d20b1c0131a150586009885a82b3004c42c41558026362a0a9c0130aad053e0098d548297004c2fd4131802612f2091c64b0ac5033e22b80ce816306ec05840d991ce036205dc0bb0f5d0476107885e820b116c0f340db80261082067c2eb029d02de17282f8816716fc14b409f8cb6027a058c28106a1024e21a80da811f176c32a40878c9e17a200ec82b0033007400c839106fe2d6a039c0130c0a182442c401d80322d3c1c28b5080330e341cf8399195d004e0098019097e023c148401380260d7c1ae801d052214340a5401f967a2cfc1be8b408027004c039801f06ba0d7c10e812a80e7007c1ae835f0529004e009877305c61de200fc073003e004c144877280e701cc009876080e7004c00f81910ee609f43bb401f803e0074009877504f621343bb401f80260b4c00e84bb095e1de416a877b0b76007c28680928027004c17682e5011e1e7200fc50d0bd5004e16982e505ba021c00c8013003e01ca049c53d0b45007e107801d0976007c14f81770f71023e00e835d06be143465b408785ba02cc04782e505da0b4c05b87670f3a0c14257801301621ef43d6854706be0d8c4e287c1025e1d741b080870f861d9c18c801d03720bfc6dd87c91cf2024c32c832f0f1a022c19980b902aa11f40eb80ce81271d9c73c878d024e0d8c1b08087063206e404981550cca1a543458705023a11f41998105050a1daa08ec1b30fde1fac1fe836d086104160dc812702aa199434581a9066605d404b8dec8127007c0098165023a0d8c1b0808705fe00740d9835d06be024c3f3810b06da2f845e88bdf06762f742f0839317c5033e33286970d360a3c13d87470e121ad42d785b10c4209c423340b785ca0bb416980b7003a16ec105879c816f02dc172835f06c627140dc87ad0f82151c3df83f7026102de17282ed016e1e743d68281019e007400c835d00260d7c286806f062102e60aa88de816f09b43de408f811e0b74059c2e50f71023e17682e5011e0b4c25780130f3a02c60af822f03a9023e04780b90f59023e3b387ad017a0c143de408b8b760b3a00ec0b70116357c3cd801d0162023c25d84af0b36007c1ae80130f0a0474085836f066d024e1b0836305b1022e058834f0b1202ca00ec35f06c20d8c00e809301150076058808f097612bc2cd801d069e0d841b187e30fa216240438cf90fbe0ff43ee8d5f0209022e058808f003a0d3c00f801306c20d8c05985890fb21fbc3c2808701161fc408e83e30f3502ce058808f097612bc2cd801f06ba004c1b18cc919f2107420a836f19fa123c08e40b18246023c1b084bb095e166c05887f319e102c60a9808f069e1fac32b836306c200743e980870fce17d4249825b0ebe12ec257859b06a60d7c1d581590b0e16140b08cdd08c23384247879502c615142a383e10e2a02c43d881910dba1dac1b38e0f066600a4059416386c60d8400e87d3010e1f9c2fa8493069e195c12d87170da206343bf416186c60d8400e87d3010e1f9c249825b069e06cc1af83df07020db438b87e50e7227142ea87cd05c21dfa0acc1b306be339c1ef83810b99054e1b084bb095e166c1ae835f0fe635da058c5870b0a1a72047c08f0fd60d7c1b083630162271404987cd0fb61dfc09681531abe1e520a9c36306c200743e980870fce17d41a7865704b600840aa81b1051e0fdc3d881910ed502c604780b10247097c3ed40b187ee1dac22e8bd6811f12ec257859b011e357c058812306fa107400f801306be04745f24123811e0d7c05884bb095e166c1b1837d19d102c66af808f003e004c1af8363083610b41be811d17bd023e047848f011e048c25d84af0b360d741af836106c605843f98cd71aee333c2308162811f048c25d84af0b360d3c1ae835f06c20d8c058808f02a605642c4879b05e611ec6668cb507fa0f743f780930fc505661ae836319ae333c230879708fe0bca0a9c4bb095e166c00e834f06ba1f643eb858908f2335a047c4bb095e166c00e834f06ba0d7c1b08363010e023c3ec87d10b1235da058c123097612bc2cd834f06ba0d7c1b18153199e32c42c483dd0161054e1ae84bb095e166c0a9836106be35dc1a78485020a05641fe816384be1f7a0acc35d06c20d7c6bb825f0fb904161af836106c610bc04982f70fc61e4c082877c82a7048c25d84af0b3600741a7801f00260d7c1b083630b12107c3ec80870fe20ff43f780930fc604741b84123897612bc2cd835d06c2048c3f98cc0824712ec257859b06c60d843f98cf5082a)) (q (ReplayFast.packedGroup 6 0x34840a3856110ee241c47c88ff00d206e405e8b2f17ae116c6af8485120222fc481812f0171039e0a881f301ce068c2b180690a9a035e06b82ea83b3375c11040d781ae382a073c10f03e61434073801311f9039e28681f3021e21dc18b81510372140416e8b2f17ae070422d83c701ce0dd44808e35191e0e540ec41e7965e07040c880e717b213bc11940af868e14d412f81dd0af20b42027c4f30529004e28085070b760d1c2ad81e3009e03943d083cb078a02bc1978159002615e414382d10bce079c00e404f8b760d1c0f1855b0a02141c4c3815902ea15e41ff804f1b3607c473286c2821f07d4087423383e615942b18069078e0baa073c0e71c2608cc6d9433785da0b6c443432386462512199c65b0cb22532191c88d11a2386c4a64317888e2f5a186c57502a90bbe17782ed1119096e43b82dd11f905fe12d817e83e709040f9810e802713346c884ef00250c1e17182ef014901462a7805082eb05d403942f9860e0be41d0839519290be659e83931689035e6f285ea804f009c06b42c9871232e2163c00d1a1d0a7628385010bba14bc14e852504710a1e1a3813103ba15e409b424590f60b9c43f419398a22c841008bfa82fb05f404a8193170108d600a8d7883e707cc7248234848709b443a423583e609042b282178a12358a0f9c24101ca08740c341db812a28ec1258a608333239c07241879bae15920a2cc71072631620a1cc43188e0df46224129873a316a090c57902b1040673881a907e102561818095058e04a42ad84cd020209040a1814517121cbc0d480c909de36343ff82c9100604820a2c51d030e18a40a24187869213341868e0d1b1d050e0948503012a0d24163855b099a04041208d4d04220234299872f042e08d40cf8471026200740a1849c812b0b1c0808a390646090414181290a1a0c5c163810103b602540d381a1068a07cc12183c7030e0662121c12904820314401833314f1066629d8340812b0c8c12082830252160428683a508b20254163855b0202090c0a1845d0d5209120a1c50d0ab6123c0cc8142848b06646e842438646090417c82828287374422e4095858e040451c8317058e0c8c0948241012a0a1c4018d4d0486050c09f8245163102562ad851d12aa397c04a800f002a34b41f88d7909ae007217cc2c705f204a2199c395139d0b1e09482c70482047a13cc4851b6d031e1a4827904ea14bc0638848858f04a42868241058d066628485030c92066414e8340865f1404039814f06810ca62698dca864b193c2f64323862e076c072431782520404189c4d31ad50c46276884a853b0d1432a8d4905390b1e194856084a7094c59e83911681094e1cc839f192109466498c9b072a2d0a0edc2411a9a04a6094831104a204a410c803504822e0c0ed825284a3094409441f38b020bc41d2412983e6040412082c701ee157c729854d008235ac0ea800d06f204a2163c1f30482094e194855e83e714ec08082411abe0d0a042c08506f104a61918253025104d62d6813480ab01540f94129858e112c1cd8128837f0bd40df431184821d0a187c54f0ac50c362a7834902ea1952182c2dd122d0b1e5d58baf071e2b8214ec605026109461208dd6828b0c3419e4143828a2b540a18ae48487090c1288b130282091456e4287977e09145bd4251985a09145ce424396ee09145de41b383660de20eec5c30b7e04c208dc5230ca90236046827482030904080811f048204043a181dd023624546b2829c83bb090408087430236090408089151aca090a08dc2411b4e04060ee832f02360402121c251049e336208dc1dd065e090402084d903aa003c01a886502360cbc0ee824109b207540078865006a0104121824f15b22e141ca8b8683bb0cbc120804103ba0a1c18982c709a6353410881d5062e085c0068d7907060c92163c1dd065e0904020828706260c1401a820f03aa085c2548e23064a0e04163825319590c16143832f03ba0904020829d86220c5a143c24109b20754007829d048213640ea803503ba010416041dd865e09040208251049e0a1c5d881dd09a6353410881d515d2085c0068d79176907761278251065e0a1c5db81dd048201041828221042e00d40ea84a91c4630da182c32f050e0944127824100822ec41078e1c850f090426c81d5001e0a1c14ec2110e5e14cc28e83ff034a0c12143c1dd048213640ea8035049e0cbc020834b15f907761278251065e0904020821b04323364120832f041a0864072834909b20754008854f0e5e14cc04681a5061e0a7414381dc853b0a746a0432f8482358c4738982864b32a41298ba28627329c1298ba082370c4c192811b072a09145d2410189be0904080809507a50c965d08245185d0c8e58b8e2d16ae0e045b040c387960f146ad80c2858f0b1c5d343118622094c70c8ba686230c44656431982ea17aa071c0e31c4d0c5e5a6825315bd0a7614e8d7c86272c541228ade83b7076c2be430f834a067c51181848593075c03c85790592078c09840c380b632da009c0c30026153c6cd8601061e02220eec33103b90b1e7128ba0853b0b1c14e43118736329a182c55b06090c262f785f109aa05d2182c503099a0c3c098410f9ca60c4a085c30502161ff408887f48217042c087880c860b20044218109101d0be6281825e85ef193c2b042978a92) (ReplayFast.packedGroup 6 0x31d20bacc5702ea31920bfc201180105ee56d820116f905d62118bc281bf0afc06f4173969607e4608415784fa20e20a8c2811215052e14481e0828b206413e8832821b043405240998a360262099cc4118960aac61c410d85e221b2085c201177103fe0a88c66819b087c09040c98022274425989e4815b08c406d405b815a016a038c74b019203341bb405b80e2016c2548c0e81b7036c13940f183f6081c5874071815a016c0a9807104e503b61cd8b2881a706940cf81848153077405480d3072e0e8c5a840d3815233141cc8b66815f0c6c19688a681530e7c1c8839d16a9027e0078dee8133189c2bd8212811b116c1bb408591360c84450405980b20b9c16a898a80b3029416f896c8043052c31a401f804214fc0108d5f0a760d0c04280210a6e007c29a83190a7601640c3817680b3008400f853b00b208840ab809f06620b02042c01f0442051402cc01f05f100862b2801f811a016400f85030a1a14fc0428099012a008204cc53f1abe13342ad801301860a5471e80af02e60b5c086809915b62e3c1ca8b90810b14fc6af84cd0ab6004c1e68085093a06740578173012a0a52046c01f0a1a01640098d5f0a7614fc04680d302fe20bc3fc88311012182c414408d803e140c02c825f0a7e357c286855b00260f34042849d093606740d0882d08b9007e02c801f011a156c29a80f1015102360a2801f80b2007c266855b0026357c29d853f0a6a05d404683410506065200fc0590ab608a4009853f049202540c0801e815314340a7834702ee022c09981ba80b3016428680ed00b214340b7405980b206f42b08d211a8625c405481e70529016602c80d30ac213a42a48d431a42004c6af814701fe134c28780a902162f02076c5610a9234840a3800f0ea9016607689710c36117402c40ed81da09640de872f02f615820a1c0690ac103b60a180ed0a12348414b8a7f028d050e10b80ed828603b436d861b08b9050e0a181830ac2350c0bdc0a902f5060e26983d9090a0f4c0e8800f030615820a1cd211abe004c5468d790ac201a40a141e986fa2bba0dec1970ac2134c0aa41bb80e6380a0ccc42d140906560058c4082b70df45b1408582b62a3404241839a42381a0bfc09502f7310c58f8395188d04de0168a0481ef145450240ed8aca03b407b8136827b05ec3fb413781da030409b8325032904de09b80ed0a02141c0a7834702ee15d40aa813c826f04dc0768507030504de129825081db030409b84d101d904de0608737026e175c00e4137826e016436d41379a42126c17b8485026e32843b6844c826f0304076c93503290176188813101da017207bc50701ee350c17b85611aea04dc18685ec82f70a0443c40598c360bdc00e82cf09da01620b7c03b0ea9053e0a7819880af015c07a416384da090c18f88a68183058c06081bb0182004c0b181e9099a14042ad849f0302067c0d0816f04ee0a0c58f815702f60a1a060c17f002607a40608181163e01a42b1417f8026058c0f484cd1b1a127c0608181033e06f458f41638ac207a4009818100d205fc58f409f82c6027a0ccc1991221079e02d81e683d3047c04a8915042906ee29a830882df1474283850101e206ec2f640d381a605bc62341e78c360dd470484f5059d077641281dd16de0e4c5a941dd87420e5466841d983ba0b2a0e0c1371ae9068e1458cca83330b940d1414f85c60bb416d8898827b17640a78571045504e609e81ed0bae07bc09c884a82ff0664171817e826b04d463441bd8a660a0a0d1c2d510f9066644282ed11f506465e28c75055a30f208dc51f0235061e2ba867c82ff0b9443b4145860e09141788e72825305140bf812918ad05fe1c8839718d105160a28c6482f70d1c2dd81e282c70bb416d88a482af0cdc12d4151978610ac636414d8c9217a20a3c27907b104d61c58c5c825b06840c2412783ba058a081cd29020605fa090c01300e9045e15982b8804f107c0134113812a1cf2018c65b0061043e255811681d3025408940d994720362073c30b095a095c25588230479035612780d481af09340ab40c3869a0aea034c09500d1030617784fa817f06ac40e8281121d02f66d6800d0ea902e62ad812080bb15dc22040138026365c02e40b3916614e204fc305110101ae32b858b0b9d004e3c3801280bb0ea4009cdbb0025008672c8e2a802706440f98013062e05446af802117ae11740e08daf00d602cc0b9832309f20ccc05c81b9017a097404f805d0e82039436c817b00d20d4205ec941118e182c49c40b9911e221c4348135111502ce1a381c10c36171466589c509de2f64081857f0a1203a40aa865480d735e471480c0804300840a88565017202f40f581e904be066403580b3017e392a05ec1e7004102e62b281990042083c2b28c8b0b4e030c07240218aca05440ec8013021e07cc43b890506660084034856280430c5c0f98151021e0bc40dc81a3188e0d4462486d50d0a008416788fd025a38ba010c127029a1e82009c013004214340f34021817a05440f981a30ac606f403480d68027054408781f30042039c2868877002602e42b0401381ce14340f9810f10ee0c5c47c81510042156c00988fd05ba29e46238c9b181a0a7461540e782a202f40c38220817b00840a8810f03e621dc2b180b980d223ec1728c468043043c0f9802101ce))) (q (q (ReplayFast.packedGroup 6 0x218438f814908be29946c18a56813702140ae8a4b010a01e452480f90136291a042c0251b2e08a45248a0d139a04fc525834502c61504246863a804b02d4096402181b20d140d081a7004200940428a5f1496298406f8a4b141a08a452482af068a0d246a689cd027e07ca042c02501b201e41a281a1034e0d2404a826b010a0384491831f064201840c4892c81c30214012802101b2038429f8aca81c308a4070834b14f903861a281a1034e037e13281850a82002a042c02101b22a24545853f02b1009601c80d901f200940428a8914d208a4113815114e5021603c80d9004a09ac04a864d068a0d2406f8dcd1246021431b849103dd037e06c8039044614fc133402581f201e41a2834714be292c52382290602037c5244021844603643268529004200e4133817d1b9a03e431a808514be292c5328a47045200940cd408581b201e41a2834904d6248c49683210459020e1098a0c804314a411180d900f20d141a480210452297c5448a1f04d608cc04b80e1010629c2010c5290446036403c8347069200841358233012e03840428a1114e629a415f82a5129d021603c826b068a0d241a58a0f14ce020e1548100804314a406c8345068e297c5068a4b1492365c1578083139a291c09f814f12e228c401080848107088c2948a4b03b603142648079068a0d1c18082bf01de24dc0e380e904ce1aec52d86af0786020c5284233812a03641a281a1034e0d2413381851246018418f822d951205661a4815882a301e41a3834903ee0afc097815110350566097815881b30364115c07903ae08a46cb801e8453086c6e741df83be35a2113cd970d19036632980d90abd089621681168383004c05841998a2a06620a2c4ef0381038e0b2807681a7038c0698533028907ae10d82fc82f307ac0bc821b0372359c6cb89f7072a0b220f5c1791b2e06e45b0821b1ace2d5c1be8b6882f3079c006821b1ace365c0bc84ed1a420de2041c24b0602020c0f5421f84aa085210bcbad02ce328a10ac617098e0a12109c167149507a663a856b187905b60f4839502d907a60f48af08337185c26385150a621c8c68e80eb0ad6066a105caf3166e07845ba41f391362244112888483e3192c1e184091c0d07be18f806083bf34440ef41ed80ba08a20ecc1b10c6501762b1805d0ac107566cb8128822b00ac0658167001204520d4cbed035207545ed41a98ada06a20eac39507262bd46cb8bf2818314bc6a980c083532fcc5f6839306062f6a0c5c20f024102be22d8788810b02bc0424087810e158a0a6c5630a9a0baa02ec53f00b901560d482cd00a904ce6d6801e823f239c69d83290ac9009609982a30562009208ec6490c9e0532080c30112a101365678617159500e63298563009a00e43aa404d8ca6013409740fb80260512079c4551c3503a60b58429005f00bc2c840a38ad23712001c53f00060176020812e8007004c03a805d0006007202ec53f1229015e1c2839f1649000e009853f00ae0d240018283139a0e7c52a405789da133428780c10bbe178c2ad8d5303c6028c2bd80570782126a02bc4ed00ae040402e40c79b1a007a04ec227059500960f7809d0482098c130825719122e5c61f8c290a2a031c59c802501a2282433586711a3a1cac0218d6901d2302c13480bd190d031e0f7809d04c6322412b8c290a2a09845cb8c3f03da31dc6cb8c8701f603a46058723023a3474079409d83de010463e809d172e0c4c0f88c86813b010463e81ef03da31dc01681f31a9a134c08f832904222ce40ea8bc71816003c61f809500d2034431183990cce3214336809d141201fc6148c810a4e08ec0ec80c703160b5a0f9cc87008231f40f8c393190507be63c81ed18ee0d2c61f40bd842202f20f6c19f167207b4643821b1ace31f41c1839918fe06e464241ed833e2ce41d08c8283cf086c3aa41b989a6086c27689f2833f0864090418380fa1abc336872513d20284193853082b3004c14140f181e2307a0a6c655011e371a053c07f1a3e0c546e4409f813e029a010c5050a160082096c1a7025904be10d81e68177004c6c680b180ea007a051c159029900ce0198cd2813312b4254851680e30d6c14c406190d201c44618061119e04bc0518013101207bc04c80bb0c621a0434287030daa10cc71980b106d6232c32c83f311a6067c6d540bb80c20bca04cc1ef00e2230c03088cf0026202431e80b10daa1a14097844f0c6101c60f78061119e113c04c8013101204bc05186310d021c0c038863912f623446ff88ca8133004c40481b900c2233c09788bf03060bb422786310d021a1c34287030ce61b5405d8351119618f43cf897a80c3018446880a308b616e424f849b020a06842bb865503da02642b041ed80e6082c3e385e880c3004c4048061119a028c2b184f90cb6033c46240a3814607b42a688ca83db0fdc0f640a390d201a40518dd883df0b9446241ed80262022072c12101c904c61658575026107ae28a822c807f139c01f41e78422087400f41e1855a3882076c0ed18ad077603482ea8307025412388be82e735bc0c1404b82e6081c0fd8afe807f09ac025803e82172f140858aec83a3185c0dec515029506ee5dd8c19083a30520cac4a90e19061e5b981fb1619060e6398b7303f230720b6c38317b9052e263816c828b052c0a241818402) (ReplayFast.packedGroup 6 0x1e0fa812103ea009404a8049005e00b401c804d000e07ec0048a3d02e61ae450386dd01ee2c0c0758af704ae385c6ed81cf17522bac07880e705fe078457d4009804a001c0fd8049009a00e4017809503ea012c03f81730d721b9436f86710e4a34dc0788d3115d603545824007809a00e40178049004a07d4021800700f2061a003c04b161600b404b809503ea1ae436e86e50d4219fc338805f01e234c46ac8af31ac200440658001000e002413f8119026e0aa42518b3703ca0af4683405f8d721b7c39281ac808700940268b0b007200bc02481f5147a05cc35c86dd1a3a03ac0218b1b04ae385c6ed81cf039a12ac073800f13f2082a026c039009200bc0168025012a07d410380d103f2017c0788ddb009a28f412b8c1d17ea2e2c35c404d840e07e4068804d177602540fa804b02ce018460e80ab0d71018629f8dda80bf009410381f9009200bc01c80d1009a2eec04b809503ea017c0258167056a034c009880c80bf00b451e8c1d0d721b7437280eb0ce228244f68bf5182e095c5d482ff06160784604404d805a02540fa8a411a62385c60e80f10d721b9436f86710e4a28245fa8257035a012a01cc049004a07d401c8203040e07e4059804d177600f469880f10836362460c404d86ca041c2168423037603c40268c1a807301240128039161607dc059805f15e610b4211841d01e22dbc0268b6c80bf07d401e8d3101e2106c6c48b6c8073012401281f5040a07ec059803915d600f469880f1083636245834039885a108c20e80f116120134583402f809200940fa8039005e01840fd805f15ae10b401d8d5901e101860178049007200940fa8ae700763564078811f085a2bca017c02f009300940fa8049040e07e46b38c14809300940fa804903f6359c580404983ea359c5aa4039804a07d40178049009600e402f8ae700c22bca02fc02503ea07ec56b806115d5012601281f5009207ec3ad8ad6809307d43ad8ae6807300bc012809503ea00e45738d85007605cc6ac80f1056e185c0de8b1a807300bc012809503ea13140fd827b15ae1b7c6c28725056e05cc2968af6805f009404a81f516fe081c0fc8d8500761d6c6088c1d039a356415b80f117ea185c28a8d3b02962eea012c1f5005e359c5fe8071004a2e4c473875b056e00ec6b28c73032630946ac82410a2a00e430b8d3b0296042a012c07103ea009403c8c72804b00940c9802f03ea359c5fe804904aa1ae437286df0cfe19c4392805f021634c469b803880bf04540b3805e804b025c038802f03ea359c5fe8049147a31cc35c86dd01d601ec0128c250226018a012c1f5039a003c0e784ab1c2e042c6ed807101ce08f401281e903220bfc70f40638d721b94338802900c6282203dc0290482095c07b8c2480e300bc0fa8d6707362ff2024c02f00e202cc03d810b085a108c20e8039066a0134024407b805e07d401e8d310072106c6c4804880e308240fe8c04809305fc637402f83ea2be459881ff0166359c5918049166a34c4085802f084610745968b2b009b15cc2f2402f83ea012459a8ddb005e14fc599402f966207d457c8049166a356401d817b1bb609040118d310216359c591802f0326095c07b8b10805f07d46b38b230d721b94338867f0dba1a8436f8ddb048235640118011098a13840b38183022a032c00081b7000e002403d802f05522c7468382bd03ca04dc288826f0d6e19d41c980dc809307d45988d671646160c024810b085a0134008803b02f601fc59986b900e21b7c25285670ad615a43928b1d16560a7c17f86ab16220a9c0c982550e3d01fe0fa80798a7e369a038cb310b060124085804d007605ec0fa8af91ace2c8c21684c506aa13840e186b90dba1b8436f80eb136a1c5439687251622144c59380711752073c17f81e1163a039c0c982b5043d01c61208070809b07d46b38b2303a6073426c82411666013456d825904c22c440e88192809b07d457c8b3103a6136459981cd0482359c591842d06aa138435c86dd0dc21b7c3968725009a26d4588807184ae064c15a8214809b07d40e681d309b22ccc6b38b230d721b7436f872500e22cac12084a50ad61c7c58e81930e26095c17f86ab162101260fa8b311ace2c8c01c8e17007a29040268b3300c205ec35c86dd0dbe1c94024807184822cc457c84e100e22c4412b8d370325018669d8e16809b2c8c20d80499b122caa01ccb350302301a012cbf7163a080461e4021841a02640e9400b98d2311c6368a2517850016181800509f228d2002c3450ca60d24010822b148a00146e1855e800b00940628021000a08ac5228de114020d241a289cb156202545168acb0016183c07180a68017036411583451512002c06280d9004200141158a45145a2b2c1a4834513962ac46f08a01151202540d08165014e0134024809f047d009606c8021000a08ac1a48345148a272c5588de114022a2404a80c5004a287c0b38a2d1596029c307800a800b008406c80c500f20d140d081a7068e0d2452f8a4b1476272c52880051b860c7411c823714c227d425b801b04aa0a845238039057e29240ae81850106018201cc255068a0d1c49b831f0642029a002c349068a272c5288a4b018a01e41208085007227d4016807f01360594050866b0ce203ac002872b01f208a45168a471492298415f82a30a26)) (q (ReplayFast.packedGroup 6 0x20140008029006d0006000807b02da06640c7401d80fe00b2008c01d0022029c03f8d71005900860208560803701fc007c0410ac9002626880ac80030004002c0411a8500060138001008600146cb8b510012324410d815d037202140078bd51986304c0a081f910f5002600080271b2e0b4c01e85d7003d000602183a90002002400d4001804200242f382fb195e00840668b51008e010466380090002010c00282bd005602f4017825718262eb461a81f904d6077a010c0090242007c00480011b5a00343aa800980fe012a000c0090002086c025400180aa010c1d48caf008e00241ab80130086001404a875502de057400e800d00462eb45ea8cc901a2003c40c876503f2304c010828f18f6016407786bf0cc619bc03e8c3504ae085c000400f803a33240ae8bd502de2eb40208cc7055a0ad463d8ca30042095c0128c348013004c0028c91001201145d6803516a2080c068804b19221d5c00787f6806b002402180350eaa0ea2022cc910086013c0024009992225ec1348caf0086001404a81f50392072c0258211043a304c004804916a2011439f86a70d4a19a4357805104b2036c139815304ea014c0d281f080a3004c0028bad1a9e0344028806680b30af416282e118f501560908b5080a30b74172883e809f09841a58ca28087001404d803d80fe009e0138041198d009e2948564804b304c28a807d0446025c00280e501a207e401e826b195e016c40b401d8bc607aa008c07f060601c42f084cf032e1794063400f96a204fc5ea4003800613bc008800f1ba602f2008c0b50171003e03f809b000600446c684d1001e1582008c07f0136000c283818d1b2e00442a78407058e003e03f8051009d000e03f800f00060074021856103da1d4c09083cb01360a5200ec003001e01fc009855b0a9602446f983c9016201fc138800380fe007417e8003003a01fc0cb809902a9000e0018560803b004c0c685010a0e000c007807f00ea15842a68549004e0b640ec83c9003a00943d4400f80aa010469085610a92152c013822f06060f4c0078e0680ab14ec2b085490a960154013c1b1004d01562b08d2100fe08bc1818013003e0f4c0368e0680a732f40d78c12808314fc020807900fe1e2c0ee805c801f003c0f3404b8256012c02e808f00d1012e0908cb68057079c007800d00fe05bc0258d671b2e200c0f585e70006099c015823f00a61534702801c80a7177c039404b815607aa024c15f0462020a010c021001a032201fc0490ac900f604a803e80670a240ab402f82de1592015c5210a4a00ba014c02f0a9a3812013c4cf01590016181800503aa0014061400b9ace0a52002c303001600140768c69052a024c0dc801e8017002c6368c63000a009c5e1803d0606315c20d80ed18d200a408f8b910d721b74075802b17de30ea015c15d188e0a441498bfe805331ac0058c6d004e2f0c002830318c6315c20d80ed18d205746238a39189a0ac45948569052a134c265802909da02040564027801600ac181802680570014634830301d9002e0158365000a0cac04f8294800b067c1818c4700662f0c62b8d9718d2002c61d800518da08940c58bfe800b311c0198bc30016137401a81d31b260012019c0130065002e0058ddf1785002e0058120800b00145ff402798ae318c6cb8b2918da132c0138295006f134c27680ac804f171c2f38027188d001616981d7000a01fc1104005843a31a461d800518da0894015c30318ad001627c82d303ae08840028c3b057e0a946f28c570702317404e896c800b1374002821d006a00ac6f28c57083a318c2b9812b00a619e421a806f09e211a46ad8a0a8057041c1b48174800b30ec1078bff043a31a410c8c47020e00ac0028de50de5001610c8c47043a31a41078bff187600ac26e8bff188e30ec15f82a5006e02942e58c65032a01646ee8005026100de0bb896c8057041c63680ff022d002e10c8c4700160864623804b006d002e10e820f043200d4633800b0146319c08385751706017c1578c4d150a05c412b8b9100aa31ac611802b01ae0bfc14f829b01fa022a02fc57518ce1ecc6d0805f189a02240b58c630832238a005c107001616746d0805f189a0abc0b5810c8097041c10e82190096002c26e89128097087418180a309ba15d42d186250096058417540a3843a31a41818c57098a083c5ff85c7043231b41598225085a30ec0448c6301460a3439a4037843a319409a812917ae00da05cc4cd015902d6001855b0085015602a8b90816712c425580ac80f701ec3b140ad80fe143a055c5e7014f0c3c0018d428143357c19f409f89da024603f809080ef167c39980770351026e6d3814280f701ec1ca815a811f14fc047409980fe004c26880b0811f01fc2b24043831a010a044c40d0c36351a042c20d0bad020e087812680ff0c0c097407b999232ec1c48b5880e308746f280cd099e178405d405f8c5a0c0c54281c480ab05a45e140498796012429f856300d20532024c50d0a02000c2ad83cb0bce177403980490112017c0e0805504ee0512031c50d017d001e27c8006800b001408e4061800a046a02fc0050171013600281b2809700140474049800a078a021c0050a5d00e60028768805f00146a9402d8eaa359c0068132804b04ec17a401b82420072008c00501810026007801b0159) (q (ReplayFast.packedGroup 4 0x51a009c447093e067400d812100220104226801301660c440048019046a051a009c01b02420c0c0544011803604840098011001d004e010801f0a9e004a00fc03f001e006c18186b3003d008e0208d20803b01042ae4007800e004c0074007800e00ac007400781f6357c0168289005a000c0128027005e0ba4011803b0b16195c1ac86d50d921cec00e8029007a16b4018806b088e07ec00382c3027200ca014c003005e0ba401d858b036a195c1ac86d5003a1b1401a8109127604940d18032804f09f40164025805a008c0128003004e195c01484fd00ca033c01b402d805a026c0218da106720282021c8c105020112016c16500960444011800300ed007600182fc8027365c00e40038082350c2b28003002609f4144803b1abe00d4021804905da03ca009c0410aca357c0018d4300a2013c009802d008a115423f8659016e011a028c281000201041fb8d431a422432009c01300c500ce0098032809f004c09e404b802602fa024c0130355011e0098818808b004c40340438026202a01ec013106900ee009883c806f004c407403580261fea017c013107500b6009881e8053004c3fa402780262042012c0131025008e001800e802300ec0f34001801e365c002801d1b2e00440208179060605740f38803001a008c120869f0056) (ReplayFast.packedGroup 3 0x11801b0242000400780b3002201040028021000e152c0048147046a0a52000c00f000600540068001002201042ee8d9507a601840a340038002023400d81210006002a000c01b0242004c00b800d003a000400b800d00320e2400d8003002635e462f4017803604840098001003e005c07a8d951965007e0548dc1010d0076091804d104d006600d81210026000c5964013888e126c242801b024200041ce839f070a004c00c8123061e00745af8039020606fa00cc01b000600042238121002e03d402b4017893e067424d84850022010405781051af2005c00680151b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18576 : (runProg 6 (evenMask 217) (s18576,get4 s18576 0) p18576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h32 h36 h76 h82 h88 h90 h100 h102 h104 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u112 Z3298 112) 120) 127)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4744 u76 76) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z6090,Z980,Z980⟩,⟨Z2104,(R Z7314 u88 88),Z2104,Z2104⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z206 1),(R Z4936 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1190 32),Z6494,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2369 u38 38) u48 48),Z7611,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3432⟩,⟨⟨(R u65 Z450 65),Z5202,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z6769,Z1452,Z1452⟩,(R u120 Z2678 120),Z3706⟩,⟨⟨Z716,(R Z5572 u90 90),Z716,Z716⟩,⟨(R u36 Z1821 36),(R Z6932 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2961,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4784,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1021 u88 88),Z6159,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2150,(R Z7400 u88 88),Z2150,Z2150⟩,Z3201⟩,⟨⟨(R Z272 u38 38),(R (R Z4978 u76 76) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1287 u81 81),Z6566,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2510 49),Z7679,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3498⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5314,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u32 Z1504 32),(R Z6795 u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2739 113),Z3799⟩,⟨⟨(R u79 Z745 79),Z5831,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1837 36),Z6982,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z3015 u90 90) u106 106),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4814 u90 90),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1076,Z6326,Z1076,Z1076⟩,⟨(R Z2238 u111 111),(R Z7501 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z331 79),Z5058,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u31 31),Z6679,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2542 49),Z7747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3561⟩,⟨⟨Z580,Z5351,Z580,Z580⟩,⟨(R Z1550 u96 96),(R Z6822 u104 104),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u102 Z2799 102),Z3864⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5939,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u102 Z1958 102),(R Z7083 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3061 127),(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4893,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u82 Z1119 82),(R Z6394 u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2300,(R Z7536 u88 88),Z2300,Z2300⟩,Z3324⟩,⟨⟨(R Z400 u88 88),(R Z5103 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,Z6721,Z1404,Z1404⟩,⟨(R u49 Z2598 49),(R Z7778 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u79 Z648 79),Z5453,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6854,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R Z3976 u76 76)⟩,⟨⟨Z939,Z6015,Z939,Z939⟩,⟨Z1993,Z7140,Z1993,Z1993⟩,Z3111,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4752,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z6106,Z990,Z990⟩,⟨Z2128,Z7329,Z2128,Z2128⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z226 65),(R Z4940 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1199 32),Z6522,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u112 Z2378 112),Z7632,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z471,(R Z5208 u90 90),Z471,Z471⟩,⟨(R Z1471 u31 31),Z6774,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u120 Z2686 120),Z3735⟩,⟨⟨Z720,Z5626,Z720,Z720⟩,⟨(R u36 Z1825 36),Z6944,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2977,Z4129⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4792 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1045,Z6246,Z1045,Z1045⟩,⟨Z2154,Z7422,Z2154,Z2154⟩,Z3212⟩,⟨⟨(R u102 Z283 102),(R (R Z5029 u76 76) u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1294,Z6587,Z1294,Z1294⟩,⟨(R u113 Z2525 113),Z7703,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3510⟩,⟨⟨(R u15 Z513 15),Z5321,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1511 32),(R (R Z6799 u88 88) u104 104),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2753,Z3816⟩,⟨⟨(R u79 Z751 79),(R Z5845 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6990,Z1871,Z1871⟩,(R u63 Z3023 63),Z4296⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4831 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1084,(R Z6354 u88 88),Z1084,Z1084⟩,⟨(R u36 Z2244 36),(R Z7509 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z343 79),Z5076,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z6695,Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z7753 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z588,Z5403,Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6832 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 (R u120 Z2834 120) 127),Z3874⟩,⟨⟨(R u82 Z902 82),Z5959,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u102 Z1968 102),Z7107,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3086,(R Z4420 u90 90)⟩⟩,⟨⟨⟨Z173,(R Z4905 u76 76),Z173,Z173⟩,⟨Z1129,Z6406,Z1129,Z1129⟩,⟨Z2326,(R (R Z7549 u88 88) u104 104),Z2326,Z2326⟩,Z3357⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5125,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1409,Z6729,Z1409,Z1409⟩,⟨(R u113 Z2621 113),Z7786,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3656⟩,⟨⟨Z689,Z5508,Z689,Z689⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6867 u104 104),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u49 Z2920 49),Z4020⟩,⟨⟨Z951,Z6026,Z951,Z951⟩,⟨Z2016,Z7151,Z2016,Z2016⟩,(R Z3118 u128 128),(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4766,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1000 82),Z6126,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2135,Z7350,Z2135,Z2135⟩,Z3182⟩,⟨⟨(R u65 Z237 65),(R (R Z4952 u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,Z6539,Z1259,Z1259⟩,⟨(R u102 Z2394 102),(R Z7645 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3456⟩,⟨⟨Z478,(R Z5222 u90 90),Z478,Z478⟩,⟨Z1495,(R Z6779 u88 88),Z1495,Z1495⟩,(R u49 Z2701 49),Z3756⟩,⟨⟨(R u15 Z730 15),(R Z5817 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1829 36),(R (R Z6952 u88 88) u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2987,Z4144⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4798,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1052,Z6262,Z1052,Z1052⟩,⟨Z2211,(R Z7437 u104 104),Z2211,Z2211⟩,Z3223⟩,⟨⟨(R u102 Z289 102),(R Z5035 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1301,Z6618,Z1301,Z1301⟩,⟨(R u113 Z2530 113),Z7735,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨(R u15 Z531 15),(R (R Z5333 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1515 32),(R Z6803 u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2778 u38 38),Z3842⟩,⟨⟨(R u15 Z759 15),Z5868,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z6999,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3035 63),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R Z6370 u88 88),Z1091,Z1091⟩,⟨Z2252,(R Z7519 u88 88),Z2252,Z2252⟩,(R u127 Z3259 127)⟩,⟨⟨Z365,Z5086,Z365,Z365⟩,⟨Z1393,Z6707,Z1393,Z1393⟩,⟨(R u113 Z2570 113),Z7760,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3614⟩,⟨⟨Z618,(R Z5419 u90 90),Z618,Z618⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6841 u104 104),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u127 Z2846 127),Z3879⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z5986,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7128,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3094,Z4484⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4909 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1155 u31 31),Z6438,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2344 u111 111),(R Z7558 u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3380⟩,⟨⟨(R u1 Z415 1),Z5167,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1413 32),(R Z6741 u104 104),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2632 113),(R Z7802 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3683⟩,⟨⟨Z693,(R Z5519 u90 90),Z693,Z693⟩,⟨Z1808,Z6876,Z1808,Z1808⟩,(R u113 Z2943 113),Z4048⟩,⟨⟨(R Z966 u81 81),Z6038,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7166,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R Z3123 u128 128),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4770 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1010 82),Z6147,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2143,Z7385,Z2143,Z2143⟩,Z3196⟩,⟨⟨Z261,(R (R Z4966 u76 76) u90 90),Z261,Z261⟩,⟨(R (R Z1282 u81 81) u90 90),Z6558,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u112 Z2493 112),Z7657,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3463⟩,⟨⟨Z484,(R Z5296 u106 106),Z484,Z484⟩,⟨Z1500,Z6788,Z1500,Z1500⟩,(R u113 Z2727 113),Z3773⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5823,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1833 36),Z6972,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3002,Z4184⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4807,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u81 81),Z6290,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2223,(R Z7489 u88 88),Z2223,Z2223⟩,(R Z3227 u128 128)⟩,⟨⟨(R u15 Z308 15),(R Z5042 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,Z6667,Z1311,Z1311⟩,⟨(R u113 Z2535 113),Z7739,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u79 Z556 79),(R Z5345 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,Z6817,Z1534,Z1534⟩,(R u120 Z2792 120),Z3858⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5907,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u102 Z1905 102),(R Z7054 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3050 127),(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4887 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1108 82),(R Z6382 u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u36 Z2262 36),(R Z7526 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z375,Z5094,Z375,Z375⟩,⟨Z1398,Z6716,Z1398,Z1398⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7766,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3619⟩,⟨⟨(R u15 Z634 15),Z5431,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2852 127),Z3885⟩,⟨⟨Z935,Z5999,Z935,Z935⟩,⟨(R (R u102 Z1976 102) u104 104),Z7132,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3099,Z4512⟩⟩,⟨⟨⟨Z194,(R Z4922 u76 76),Z194,Z194⟩,⟨(R Z1180 u88 88),(R Z6466 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2354,Z7587,Z2354,Z2354⟩,Z3415⟩,⟨⟨(R u65 Z440 65),Z5193,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6765 u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2647,(R Z7822 u104 104),Z2647,Z2647⟩,Z3697⟩,⟨⟨Z697,(R Z5560 u90 90),Z697,Z697⟩,⟨(R Z1814 u100 100),Z6890,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2953 113),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z976,Z6058,Z976,Z976⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R Z7308 u88 88),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,(R u63 Z3140 63),(R Z4735 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4749 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z987,Z6091,Z987,Z987⟩,⟨Z2107,(R Z7315 u88 88),Z2107,Z2107⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z213 1),(R Z4937 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1193 32),Z6495,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7617 u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3433⟩,⟨⟨(R u65 Z452 65),Z5203,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z6771,Z1464,Z1464⟩,(R u120 Z2680 120),Z3716⟩,⟨⟨Z717,(R Z5579 u90 90),Z717,Z717⟩,⟨(R u36 Z1822 36),Z6935,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2965,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4785 u90 90),Z35,Z35⟩,⟨Z1023,Z6234,Z1023,Z1023⟩,⟨Z2151,(R (R Z7404 u88 88) u104 104),Z2151,Z2151⟩,Z3203⟩,⟨⟨(R Z273 u38 38),(R Z4989 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1289,Z6567,Z1289,Z1289⟩,⟨(R u49 Z2514 49),(R Z7690 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5315,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1506,(R Z6796 u88 88),Z1506,Z1506⟩,(R u113 Z2743 113),Z3810⟩,⟨⟨(R u79 Z747 79),Z5837,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1838 36),Z6983,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z3016 u90 90) u106 106),Z4284⟩⟩,⟨⟨⟨Z88,(R (R Z4819 u90 90) u106 106),Z88,Z88⟩,⟨Z1078,Z6330,Z1078,Z1078⟩,⟨(R Z2240 u111 111),(R Z7502 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z334 79),Z5073,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u31 31),Z6682,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2543 49),(R Z7749 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3563⟩,⟨⟨Z581,Z5362,Z581,Z581⟩,⟨(R (R Z1552 u90 90) u96 96),Z6824,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2806,Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5943,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),(R (R Z7088 u88 88) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3062 127),(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4896,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1120 82),(R Z6395 u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2312,(R (R Z7546 u88 88) u104 104),Z2312,Z2312⟩,Z3325⟩,⟨⟨(R Z401 u104 104),(R (R Z5108 u90 90) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1405 32),Z6722,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2607 49),(R Z7779 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),Z5486,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6855,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),Z3988⟩,⟨⟨Z940,Z6019,Z940,Z940⟩,⟨Z2001,Z7142,Z2001,Z2001⟩,Z3112,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4753,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z996 u18 18),Z6110,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R Z2130 u106 106),Z7331,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4945 u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z6526,Z1235,Z1235⟩,⟨(R u102 Z2382 102),(R Z7636 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3451⟩,⟨⟨Z472,Z5209,Z472,Z472⟩,⟨Z1478,Z6776,Z1478,Z1478⟩,Z2688,Z3739⟩,⟨⟨Z721,(R Z5636 u106 106),Z721,Z721⟩,⟨(R u36 Z1826 36),(R Z6947 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2978,Z4131⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z6250,Z1046,Z1046⟩,⟨Z2155,(R Z7427 u104 104),Z2155,Z2155⟩,Z3220⟩,⟨⟨Z284,(R Z5030 u76 76),Z284,Z284⟩,⟨Z1295,Z6591,Z1295,Z1295⟩,⟨(R u113 Z2526 113),(R Z7715 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩,⟨⟨(R u15 Z517 15),Z5325,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1512 32),(R Z6800 u88 88),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R (R Z2774 u38 38) u56 56),Z3817⟩,⟨⟨(R u79 Z752 79),(R Z5846 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z6992,Z1885,Z1885⟩,(R u63 Z3024 63),Z4312⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4836,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,(R Z6358 u88 88),Z1085,Z1085⟩,⟨Z2246,(R Z7511 u88 88),Z2246,Z2246⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z344 79),Z5080,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z6702,Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z7754,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨Z589,Z5410,Z589,Z589⟩,⟨(R u32 Z1617 32),Z6836,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u127 (R u120 Z2837 120) 127),Z3875⟩,⟨⟨(R u82 Z903 82),Z5966,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u102 Z1969 102),Z7117,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3091,Z4440⟩⟩,⟨⟨⟨Z179,(R Z4906 u76 76),Z179,Z179⟩,⟨Z1130,Z6410,Z1130,Z1130⟩,⟨Z2327,(R (R Z7550 u88 88) u104 104),Z2327,Z2327⟩,Z3372⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5126,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1410,Z6732,Z1410,Z1410⟩,⟨(R u113 Z2622 113),Z7788,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨Z690,(R Z5509 u90 90),Z690,Z690⟩,⟨Z1765,(R Z6868 u104 104),Z1765,Z1765⟩,(R u49 Z2921 49),(R Z4024 u106 106)⟩,⟨⟨Z952,Z6027,Z952,Z952⟩,⟨Z2019,(R Z7152 u104 104),Z2019,Z2019⟩,(R Z3119 u128 128),(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z6130,Z1004,Z1004⟩,⟨Z2139,(R Z7355 u104 104),Z2139,Z2139⟩,Z3188⟩,⟨⟨(R u65 Z238 65),(R (R Z4959 u76 76) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,Z6547,Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7647,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3458⟩,⟨⟨Z480,(R Z5233 u90 90),Z480,Z480⟩,⟨Z1496,Z6781,Z1496,Z1496⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u15 Z731 15),(R Z5818 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1830 36),(R Z6956 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2989,Z4160⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4799 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,Z6278,Z1053,Z1053⟩,⟨Z2214,Z7442,Z2214,Z2214⟩,(R Z3224 u128 128)⟩,⟨⟨(R u102 Z292 102),(R (R Z5036 u76 76) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1304,Z6654,Z1304,Z1304⟩,⟨(R u113 Z2531 113),Z7736,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3525⟩,⟨⟨(R u79 Z550 79),(R Z5338 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1516 32),(R Z6804 u88 88),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2779 u38 38) u56 56),Z3847⟩,⟨⟨(R u15 Z760 15),Z5883,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z7006,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3037 63),Z4348⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1092,(R Z6371 u88 88),Z1092,Z1092⟩,⟨(R u36 Z2256 36),(R Z7520 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3261 127)⟩,⟨⟨Z366,Z5087,Z366,Z366⟩,⟨Z1394,Z6710,Z1394,Z1394⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7761,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R (R Z5424 u90 90) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,Z6843,Z1659,Z1659⟩,(R u127 Z2847 127),Z3880⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5990,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7129,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3095,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4919 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),Z6450,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2345 u111 111),(R Z7564 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),Z5170,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,Z6745,Z1429,Z1429⟩,⟨(R u113 Z2633 113),Z7804,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3686⟩,⟨⟨Z694,(R Z5520 u90 90),Z694,Z694⟩,⟨Z1809,Z6881,Z1809,Z1809⟩,(R u113 Z2946 113),(R Z4056 u76 76)⟩,⟨⟨(R Z967 u81 81),Z6042,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7171,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3124,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1011 82),Z6150,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2144,Z7389,Z2144,Z2144⟩,Z3197⟩,⟨⟨Z268,(R (R Z4967 u76 76) u90 90),Z268,Z268⟩,⟨(R (R Z1283 u81 81) u90 90),Z6559,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z7668 u104 104),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3464⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5297 u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1501 32),Z6790,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u113 Z2731 113),Z3774⟩,⟨⟨(R u79 Z742 79),Z5826,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),(R Z6975 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z3012 u106 106),Z4188⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4811,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1072 u81 81),(R Z6294 u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2224,(R (R Z7494 u88 88) u104 104),Z2224,Z2224⟩,(R Z3229 u128 128)⟩,⟨⟨(R u15 Z309 15),(R Z5045 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),Z6674,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u113 Z2537 113),Z7740,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3557⟩,⟨⟨(R u79 Z557 79),Z5346,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6818,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u120 (R u102 Z2793 102) 120),Z3860⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5915,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1923,Z7065,Z1923,Z1923⟩,(R u127 Z3051 127),(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4888 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1109 82),(R Z6386 u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u112 Z2274 112),(R Z7528 u88 88),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z377,Z5100,Z377,Z377⟩,⟨(R u32 Z1399 32),(R Z6717 u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2575 113),Z7770,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3620⟩,⟨⟨(R u79 Z645 79),(R Z5436 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6849 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2886 120),Z3886⟩,⟨⟨Z936,Z6007,Z936,Z936⟩,⟨Z1977,Z7136,Z1977,Z1977⟩,Z3100,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4923 u76 76) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1184 32),Z6474,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2355,(R Z7590 u104 104),Z2355,Z2355⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R Z5194 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6766,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u36 Z2661 36),(R Z7824 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3699⟩,⟨⟨Z704,(R Z5564 u90 90),Z704,Z704⟩,⟨(R Z1815 u100 100),Z6896,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2955 113),(R Z4072 u76 76)⟩,⟨⟨Z977,Z6062,Z977,Z977⟩,⟨Z2083,(R Z7309 u88 88),Z2083,Z2083⟩,(R u127 Z3151 127),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4750 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z988,Z6094,Z988,Z988⟩,⟨Z2109,(R Z7317 u88 88),Z2109,Z2109⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4938 u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,Z6510,Z1194,Z1194⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7626,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3434⟩,⟨⟨Z455,Z5206,Z455,Z455⟩,⟨Z1465,(R Z6772 u104 104),Z1465,Z1465⟩,Z2682,Z3719⟩,⟨⟨Z718,(R Z5580 u90 90),Z718,Z718⟩,⟨(R u36 Z1823 36),Z6936,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2966,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z6238 u88 88),Z1025,Z1025⟩,⟨Z2152,(R Z7408 u88 88),Z2152,Z2152⟩,Z3209⟩,⟨⟨Z275,(R Z4990 u76 76),Z275,Z275⟩,⟨Z1291,Z6579,Z1291,Z1291⟩,⟨(R u49 Z2518 49),Z7694,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3501⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5319,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1507,(R Z6797 u88 88),Z1507,Z1507⟩,(R u113 Z2744 113),Z3813⟩,⟨⟨(R u79 Z748 79),(R Z5838 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1840 36),(R Z6985 u104 104),(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R (R Z3017 u90 90) u106 106),(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4824 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1079,Z6338,Z1079,Z1079⟩,⟨(R Z2241 u111 111),(R Z7503 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z335 79),(R Z5074 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z6686,Z1369,Z1369⟩,⟨(R u49 Z2544 49),(R Z7751 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3566⟩,⟨⟨Z585,(R Z5401 u106 106),Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6826,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2823 63),Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5954,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1960 102),(R Z7092 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3063 127),(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4897,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z1121 82),(R Z6398 u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2318,(R (R Z7547 u88 88) u104 104),Z2318,Z2318⟩,Z3327⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5113 u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 Z1406 32),Z6726,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2609 49),(R Z7780 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3641⟩,⟨⟨Z671,(R Z5492 u106 106),Z671,Z671⟩,⟨Z1712,(R Z6864 u104 104),Z1712,Z1712⟩,(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R Z3993 u90 90)⟩,⟨⟨Z943,Z6022,Z943,Z943⟩,⟨Z2002,Z7144,Z2002,Z2002⟩,Z3113,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4754 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z998 82),(R Z6114 u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2133 u106 106),(R Z7336 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3175⟩,⟨⟨(R u65 Z232 65),(R Z4950 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z6530,Z1236,Z1236⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7639,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3452⟩,⟨⟨Z473,Z5214,Z473,Z473⟩,⟨Z1482,Z6777,Z1482,Z1482⟩,(R u120 Z2691 120),Z3745⟩,⟨⟨(R u15 Z726 15),(R Z5680 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1827 36),(R Z6948 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2981,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,Z6254,Z1048,Z1048⟩,⟨Z2156,Z7429,Z2156,Z2156⟩,Z3221⟩,⟨⟨Z287,(R Z5031 u76 76),Z287,Z287⟩,⟨Z1298,Z6599,Z1298,Z1298⟩,⟨(R u113 Z2527 113),Z7730,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3519⟩,⟨⟨(R u15 Z518 15),Z5326,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1513 32),(R Z6801 u88 88),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R Z2776 u38 38) u56 56),Z3823⟩,⟨⟨(R u79 Z754 79),Z5855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R Z6994 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3025 63),(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1086,(R Z6362 u88 88),Z1086,Z1086⟩,⟨(R u36 Z2250 36),(R (R Z7515 u88 88) u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z346 79),(R Z5081 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z6703,Z1390,Z1390⟩,⟨(R u113 Z2568 113),Z7755,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3595⟩,⟨⟨Z590,Z5417,Z590,Z590⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6837,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u127 (R u120 Z2840 120) 127),Z3876⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5974 u88 88),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u102 Z1970 102),(R Z7121 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3092,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4907 u76 76) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1132,Z6411,Z1132,Z1132⟩,⟨(R Z2342 u111 111),(R (R Z7551 u88 88) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3375⟩,⟨⟨Z406,Z5137,Z406,Z406⟩,⟨(R u32 Z1411 32),(R Z6734 u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2623 113),Z7789,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3663⟩,⟨⟨Z691,(R (R Z5514 u90 90) u106 106),Z691,Z691⟩,⟨(R u36 Z1770 36),Z6871,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2932 49),Z4028⟩,⟨⟨(R Z964 u81 81),Z6030,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7157 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3120 u128 128),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4768,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z6131,Z1005,Z1005⟩,⟨Z2141,Z7359,Z2141,Z2141⟩,Z3194⟩,⟨⟨(R u65 Z239 65),(R Z4964 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z6551,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7649,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3460⟩,⟨⟨Z481,Z5245,Z481,Z481⟩,⟨Z1497,Z6782,Z1497,Z1497⟩,(R u49 Z2707 49),Z3765⟩,⟨⟨(R u15 Z734 15),(R Z5821 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1831 36),(R Z6957 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2990,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4800,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1064,Z6282,Z1064,Z1064⟩,⟨Z2217,(R Z7446 u104 104),Z2217,Z2217⟩,(R Z3225 u128 128)⟩,⟨⟨(R u102 Z293 102),(R (R Z5037 u76 76) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1307,Z6659,Z1307,Z1307⟩,⟨(R u113 Z2532 113),Z7737,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3540⟩,⟨⟨(R u79 Z551 79),(R Z5339 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,(R Z6805 u88 88),Z1519,Z1519⟩,(R u120 (R u102 Z2782 102) 120),Z3848⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5891,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1899 102),Z7007,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3045 127),Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z6374 u88 88) u104 104),Z1096,Z1096⟩,⟨(R u36 Z2257 36),(R Z7522 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨Z369,(R Z5088 u90 90),Z369,Z369⟩,⟨(R u32 Z1395 32),Z6713,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2572 113),Z7762,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z5429 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6845,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2849 127),Z3881⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5991,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7130 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3096,Z4492⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4920 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z6454,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2347 u111 111),(R Z7565 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6747,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),Z7807,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3690⟩,⟨⟨Z695,(R Z5530 u90 90),Z695,Z695⟩,⟨(R Z1812 u100 100),Z6882,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2947 113),(R Z4060 u76 76)⟩,⟨⟨Z970,(R Z6046 u88 88),Z970,Z970⟩,⟨(R Z2029 u111 111),Z7304,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3127 63),(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4777 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1012 82),Z6151,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2145,Z7395,Z2145,Z2145⟩,Z3199⟩,⟨⟨(R Z270 u38 38),(R (R Z4974 u76 76) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6562,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R Z7670 u104 104),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3465⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5312,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u32 Z1502 32),(R Z6793 u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2733 113),Z3793⟩,⟨⟨(R u79 Z743 79),Z5827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1835 36),Z6977,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R Z3013 u90 90),(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4812,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1074 u81 81),Z6306,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2236 u111 111),(R Z7498 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),(R Z5049 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z6675,Z1341,Z1341⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7741 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3559⟩,⟨⟨Z568,Z5347,Z568,Z568⟩,⟨(R (R Z1548 u90 90) u96 96),Z6819,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u120 Z2794 120),Z3861⟩,⟨⟨(R u79 Z786 79),Z5931,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),Z7070,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3056 127),(R Z4392 u90 90)⟩⟩,⟨⟨⟨Z141,Z4889,Z141,Z141⟩,⟨Z1110,(R Z6387 u88 88),Z1110,Z1110⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z7532 u88 88) u104 104),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,Z3317⟩,⟨⟨Z378,Z5101,Z378,Z378⟩,⟨(R u32 Z1400 32),Z6719,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7776 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3632⟩,⟨⟨(R u79 Z646 79),Z5441,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6851,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z3918 u90 90)⟩,⟨⟨Z937,Z6010,Z937,Z937⟩,⟨Z1978,(R Z7138 u104 104),Z1978,Z1978⟩,Z3105,Z4628⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4924 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1187 32),Z6486,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2358,Z7596,Z2358,Z2358⟩,Z3418⟩,⟨⟨(R u65 Z446 65),Z5195,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6767,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u36 Z2667 36),(R Z7829 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3701⟩,⟨⟨Z714,(R (R Z5567 u90 90) u106 106),Z714,Z714⟩,⟨(R u36 Z1819 36),(R Z6918 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2956 113),(R Z4092 u76 76)⟩,⟨⟨Z978,Z6063,Z978,Z978⟩,⟨Z2084,(R Z7310 u88 88),Z2084,Z2084⟩,(R u127 Z3152 127),(R (R Z4737 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4751,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z6098,Z989,Z989⟩,⟨Z2121,(R Z7319 u88 88),Z2121,Z2121⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z225 65),(R Z4939 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1196 32),Z6514,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2377 112),Z7631,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨Z459,Z5207,Z459,Z459⟩,⟨(R Z1470 u31 31),Z6773,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u120 Z2684 120),Z3722⟩,⟨⟨Z719,(R Z5586 u90 90),Z719,Z719⟩,⟨(R u36 Z1824 36),(R Z6939 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2976,Z4128⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4791,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z6242,Z1044,Z1044⟩,⟨Z2153,(R Z7409 u88 88),Z2153,Z2153⟩,Z3211⟩,⟨⟨Z281,(R Z5001 u76 76),Z281,Z281⟩,⟨Z1292,Z6582,Z1292,Z1292⟩,⟨(R u49 Z2524 49),Z7695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨Z512,(R Z5320 u106 106),Z512,Z512⟩,⟨Z1510,(R Z6798 u88 88),Z1510,Z1510⟩,(R u113 Z2745 113),Z3814⟩,⟨⟨(R u79 Z749 79),(R Z5841 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1842 36),Z6989,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u63 Z3019 63),Z4292⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4825 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1080,(R Z6350 u88 88),Z1080,Z1080⟩,⟨Z2242,(R (R Z7505 u88 88) u104 104),Z2242,Z2242⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u79 Z340 79),Z5075,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,Z6691,Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z7752 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3572⟩,⟨⟨Z587,(R Z5402 u106 106),Z587,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6829,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2826 63),Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5955,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),Z7106,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3071,(R Z4419 u90 90)⟩⟩,⟨⟨⟨Z162,Z4903,Z162,Z162⟩,⟨(R Z1126 u88 88),Z6402,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2319,(R (R Z7548 u88 88) u104 104),Z2319,Z2319⟩,Z3353⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5114 u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 Z1407 32),Z6728,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2610 49),(R Z7781 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3654⟩,⟨⟨Z688,(R Z5493 u106 106),Z688,Z688⟩,⟨(R Z1737 u38 38),(R Z6866 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2912,(R Z3996 u90 90)⟩,⟨⟨Z948,Z6023,Z948,Z948⟩,⟨Z2015,Z7146,Z2015,Z2015⟩,Z3117,(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4761 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z999 82),Z6122,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2134 u106 106),Z7340,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3177⟩,⟨⟨(R u65 Z233 65),(R Z4951 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,Z6535,Z1256,Z1256⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7643,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3455⟩,⟨⟨Z475,(R Z5215 u106 106),Z475,Z475⟩,⟨Z1494,Z6778,Z1494,Z1494⟩,(R Z2697 u100 100),Z3746⟩,⟨⟨(R u15 Z727 15),Z5681,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),(R Z6949 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2984,Z4140⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,Z6255,Z1051,Z1051⟩,⟨Z2189,Z7434,Z2189,Z2189⟩,Z3222⟩,⟨⟨(R u102 Z288 102),(R Z5034 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1300,Z6610,Z1300,Z1300⟩,⟨(R u113 Z2528 113),(R Z7734 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R u15 Z519 15),(R Z5328 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1514 32),(R Z6802 u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R (R Z2777 u38 38) u56 56),Z3830⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5856,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1893 u38 38),Z6998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3030 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4876 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1090,(R Z6363 u88 88),Z1090,Z1090⟩,⟨(R u36 Z2251 36),(R Z7518 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3257 127)⟩,⟨⟨Z353,Z5082,Z353,Z353⟩,⟨Z1392,Z6706,Z1392,Z1392⟩,⟨(R u113 Z2569 113),Z7758,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3613⟩,⟨⟨Z591,(R Z5418 u90 90),Z591,Z591⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6839,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u127 (R u120 Z2841 120) 127),Z3878⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5982,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7127,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3093,Z4468⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4908 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1153 u31 31),Z6430,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2343 u111 111),(R Z7554 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3378⟩,⟨⟨(R u1 Z414 1),Z5166,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1412 32),Z6739,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2624 113),Z7794,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3666⟩,⟨⟨Z692,(R Z5515 u90 90),Z692,Z692⟩,⟨Z1783,Z6875,Z1783,Z1783⟩,(R u113 Z2940 113),Z4044⟩,⟨⟨(R Z965 u81 81),Z6031,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7158,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3122 u128 128),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z6135,Z1006,Z1006⟩,⟨Z2142,Z7374,Z2142,Z2142⟩,Z3195⟩,⟨⟨Z247,(R Z4965 u76 76),Z247,Z247⟩,⟨Z1277,Z6555,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7653 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3462⟩,⟨⟨Z483,Z5246,Z483,Z483⟩,⟨Z1499,(R Z6786 u104 104),Z1499,Z1499⟩,(R u49 Z2719 49),Z3771⟩,⟨⟨(R u15 Z737 15),(R Z5822 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1832 36),Z6970,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2992,Z4172⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4806 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u81 81),Z6286,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2219,(R Z7454 u104 104),Z2219,Z2219⟩,(R Z3226 u128 128)⟩,⟨⟨Z294,(R (R Z5040 u76 76) u106 106),Z294,Z294⟩,⟨(R Z1310 u18 18),Z6663,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u113 Z2534 113),Z7738,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3542⟩,⟨⟨(R u79 Z555 79),Z5340,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,Z6815,Z1520,Z1520⟩,(R u120 (R u102 Z2791 102) 120),Z3854⟩,⟨⟨(R u15 Z763 15),Z5903,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),Z7034,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3049 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4884 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1107 82),(R Z6378 u88 88),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2258,(R (R Z7524 u88 88) u104 104),Z2258,Z2258⟩,(R u63 Z3265 63)⟩,⟨⟨Z372,Z5090,Z372,Z372⟩,⟨Z1397,Z6715,Z1397,Z1397⟩,⟨(R u113 Z2573 113),Z7765,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3618⟩,⟨⟨(R u15 Z631 15),(R Z5430 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2850 127),Z3883⟩,⟨⟨Z917,Z5995,Z917,Z917⟩,⟨(R u102 Z1975 102),Z7131,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3097,Z4496⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4921 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z6455,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z7577,Z2348,Z2348⟩,Z3412⟩,⟨⟨(R u65 Z437 65),Z5185,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6764,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7814,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3694⟩,⟨⟨Z696,(R Z5531 u90 90),Z696,Z696⟩,⟨(R Z1813 u100 100),Z6889,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2952 113),(R Z4064 u76 76)⟩,⟨⟨Z975,Z6054,Z975,Z975⟩,⟨(R u36 Z2037 36),(R Z7307 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3128 63),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z6158,Z1016,Z1016⟩,⟨Z2146,Z7396,Z2146,Z2146⟩,Z3200⟩,⟨⟨(R Z271 u38 38),(R (R Z4977 u76 76) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6563,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R Z7672 u104 104),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3467⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5313 u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u32 Z1503 32),(R Z6794 u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2738 113),Z3794⟩,⟨⟨(R u79 Z744 79),Z5830,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1836 36),Z6979,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z3014 u90 90) u106 106),Z4256⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4813 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),Z6310,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2237 u111 111),(R Z7500 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z328 79),Z5057,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z6678,Z1343,Z1343⟩,⟨Z2541,Z7744,Z2541,Z2541⟩,Z3560⟩,⟨⟨Z579,Z5350,Z579,Z579⟩,⟨(R (R Z1549 u90 90) u96 96),Z6820,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u120 (R u102 Z2795 102) 120),Z3863⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5935,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 Z1956 102),Z7077,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3057 127),(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨Z158,Z4892,Z158,Z158⟩,⟨Z1112,(R Z6390 u88 88),Z1112,Z1112⟩,⟨Z2295,(R Z7534 u88 88),Z2295,Z2295⟩,Z3320⟩,⟨⟨Z390,(R Z5102 u90 90),Z390,Z390⟩,⟨(R u32 Z1401 32),Z6720,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7777 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3635⟩,⟨⟨(R u79 Z647 79),Z5442,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z3946 u106 106)⟩,⟨⟨Z938,Z6011,Z938,Z938⟩,⟨Z1989,Z7139,Z1989,Z1989⟩,Z3106,Z4632⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4935 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1188,Z6490,Z1188,Z1188⟩,⟨Z2367,Z7604,Z2367,Z2367⟩,Z3420⟩,⟨⟨(R u65 Z447 65),Z5200,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6768,Z1447,Z1447⟩,⟨(R Z2669 u56 56),Z7836,(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3703⟩,⟨⟨Z715,(R (R Z5570 u90 90) u106 106),Z715,Z715⟩,⟨(R u36 Z1820 36),Z6929,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u113 Z2958 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z979,Z6082,Z979,Z979⟩,⟨Z2096,(R (R Z7313 u88 88) u104 104),Z2096,Z2096⟩,(R u127 Z3153 127),(R Z4738 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18576 ok18576)
