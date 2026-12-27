import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 1564833) (lf 9664659472) (lf 1564833) (lf 1564833)) (node (lf 14027415749) (lf 7822284280641524072506) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 108862791794726) (lf 15906726061) (lf 15906726061))) (node (node (lf 9740061028098951421958) (lf 3244397) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 105559559241752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 954876377143345230) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 129755526299716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 1080971123422527516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2007219) (lf 954848889352650780) (lf 2007219) (lf 2007219)) (node (lf 66526963769369) (lf 15570821224) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599021) (lf 8707809066472044118084) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 113262784872526) (lf 14429905047) (lf 14429905047)) (node (lf 106115557073053) (lf 105564659515436) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241477) (lf 936823494652919816) (lf 15638241477) (lf 15638241477)) (lf 3375377))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 10469212184) (lf 6510092321) (lf 6510092321)) (node (lf 1941701) (lf 102262635233338) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 114360618450986) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 119853210615832) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 131949449314400) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 134154378182736) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936836693155217544) (lf 11543085091) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 95668786282536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980336853) (lf 945863680263340100) (lf 16980336853) (lf 16980336853)) (node (lf 974959) (lf 9003056061838852423768) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 774698303697911824) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 963864884700430380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 111060070252556) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 837764092583575576) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 9298113881832055013440) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 108863597101106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 107214061027363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218125) (lf 7600833263271384809500) (lf 15906218125) (lf 15906218125)) (node (lf 119311307415701) (lf 12819005460) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077753) (lf 882808885621522488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 107214061633582) (lf 14161240211) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 864783495485456424) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 1062964968028889170) (lf 1827023) (lf 1827023)) (lf 8658067577)) (node (node (lf 33537051025429) (lf 7084306408210998558736) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 7969741118750436147220) (lf 132506789388457) (lf 132506789388457)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 864791188308672536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132505178595473) (lf 14228062292) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 16375513144) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 107214866432024) (lf 5301723147) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 8855274910680699322396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415303) (lf 12616982588) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 1062963868517138488) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 1135014320964337722) (lf 10537312389) (lf 10537312389)) (node (lf 33539064438813) (lf 1134999473396383784) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 93467615510536) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 10537312397) (lf 819734305072136208) (lf 10537312397) (lf 10537312397)) (node (lf 127007486173319) (lf 864791190456238134) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 1062930883168108564) (lf 15906726059) (lf 15906726059)) (lf 3326259)))) (node (node (node (node (lf 548869) (lf 3506497) (lf 548869) (lf 548869)) (node (lf 1237135) (lf 981863890047156240) (lf 1237135) (lf 1237135)) (node (lf 1663173) (lf 116560715481146) (lf 1663173) (lf 1663173)) (node (lf 16175177901) (lf 129753513033766) (lf 16175177901) (lf 16175177901))) (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361732267) (lf 13825064984) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929188018558074372242) (lf 1080977168320561230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 127556637229126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512712200) (lf 11274616867) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134153036513428) (lf 981870487116922908) (lf 134153036513428) (lf 134153036513428)) (node (lf 14564376788) (lf 15838576735) (lf 14564376788) (lf 14564376788)) (node (lf 141304224653501) (lf 8707908145663846449220) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 48929945346057) (lf 981902379597906006) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091037) (lf 113261241024556) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 7969930263337716285448) (lf 16443547845) (lf 16443547845)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 85769960259608) (lf 319523) (lf 319523)) (node (lf 1062963874826322060) (lf 113262583201856) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943823) (lf 134151828045866) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 138546787385368) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704738771155) (lf 860280996443275272) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 134154512400466) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 963877534184423468) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980336797) (lf 936857580520210502) (lf 16980336797) (lf 16980336797)) (lf 2105595)) (node (node (lf 6107389979) (lf 9663873040) (lf 6107389979) (lf 6107389979)) (node (lf 106115624304800) (lf 1135001672419639340) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 127552744914956) (lf 16577781927) (lf 16577781927)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 954857684640038936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125265038) (lf 1135012667535917120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107241) (lf 127555295051826) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 13087211555) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 7600842270470639566876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443416725) (lf 936830092729516052) (lf 16443416725) (lf 16443416725)) (node (lf 113643749955258445950943320) (lf 936856480001851448) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 15944596496403) (lf 927848737836482614) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399583387) (lf 117659019165736) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471083827036192) (lf 5460866824533992112136) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658034801)) (node (node (lf 85835946946058649289785356) (lf 8855193839290336739344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 963865984212058158) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108541542568) (lf 103364025614356) (lf 128108541542568) (lf 128108541542568)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1080963973643681816) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 14362280022) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 114361826410556) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 117660831105048) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 13154115652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 1062977062656868408) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 7084369473998944649260) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 103363220307976) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 270363) (lf 105562780467216) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 131953610063926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234301610) (lf 8707745989688981749780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 1080943083460100112) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 12483231802) (lf 1663117) (lf 1663117)) (node (lf 9298240007368016167084) (lf 7969840207837843128358) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 92368641532038) (lf 3506545) (lf 92368641532038) (lf 92368641532038)) (node (lf 129205167055019) (lf 786456) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369477) (lf 116556286394452) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272316500) (lf 115462277578826) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520417976457) (lf 954870334661230632) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258007) (lf 1080949680529866780) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 127556167467064) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980484285) (lf 8707836089169320017990) (lf 16980484285) (lf 16980484285))) (node (node (lf 48932092846101) (lf 1135024766928781398) (lf 48932092846101) (lf 48932092846101)) (node (lf 516151) (lf 11543511084) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 666609714423037964) (lf 7449944167) (lf 7449944167)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 11611218053) (lf 819747494782369816) (lf 11611218053) (lf 11611218053)) (node (lf 61028197556295) (lf 12885688384) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 936842186350592042) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 1351139265865949196) (lf 6715371533333206204444) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14295916693) (lf 12818939916) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 94566053601324) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 9297978760649094119464) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553096568988) (lf 945866978798223434) (lf 138553096568988) (lf 138553096568988)) (lf 2056439)) (node (node (lf 14698127515) (lf 6420169578360718196752) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 819750797746552878) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 846753699786588172) (lf 66528037642343) (lf 66528037642343)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 1135001672419213336) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 117661569302606) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 13153894456) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537279629) (lf 878304191582781456) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 7084369465202851627036) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 12819185706) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1098986069003108408) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 1135014320695902262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 11275272232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 6272559592575707807752) (lf 876647) (lf 876647)) (lf 8657969217)) (node (node (lf 10478020865789331144716) (lf 7600833256674315042832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 7084387493895012302902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939)) (lf 3457327))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402121) (lf 12482723864) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 14630715482) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 129754989428796) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 138551552344088) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 113260167282716) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 13959299135) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 7969930291925018607676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 16107044931) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187757) (lf 819749698234925100) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 221199) (lf 8855301925681393827856) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 954863184614424630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 8560262109091584475156) (lf 68727060930605) (lf 68727060930605)) (lf 3309881)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 783712100156669976) (lf 4362346521) (lf 4362346521)) (node (lf 14027366541) (lf 9298113878533520130106) (lf 14027366541) (lf 14027366541)) (node (lf 7449960495) (lf 11408965674) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812045835) (lf 3277173) (lf 1812045835) (lf 1812045835)) (node (lf 1053944579064430763) (lf 113257751363608) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 46734814781461) (lf 981902372954128470) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 115462680232016) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674566190327676371080) (lf 878297596391964716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855784546461073558) (lf 94569274638376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569931) (lf 1044940129527726140) (lf 14698569931) (lf 14698569931)) (node (lf 1056863) (lf 8560262143176444936274) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210760) (lf 138551552344160) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 927836087681400876) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118569510) (lf 9395699724) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375389))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 1876141) (lf 92367030124568) (lf 1876141) (lf 1876141)) (node (lf 131405666967751) (lf 927847082797678656) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186217) (lf 7969885246033140170794) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884139) (lf 756690505747988508) (lf 130304812884139) (lf 130304812884139)) (node (lf 14564368581) (lf 945832893937762316) (lf 14564368581) (lf 14564368581)) (node (lf 1112522164304265398) (lf 1062947375842525234) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 9297996775047603634216) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778327) (lf 972891875097378896) (lf 778327) (lf 778327)) (lf 1958111)) (node (node (lf 14698373275) (lf 7822122127965194256400) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 113261375242286) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1044912086343680012) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 819750800968704134) (lf 954858784151683096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1513271052884099088) (lf 138552290541646) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1085498367919587536) (lf 14093533240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 1080971122617221136) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 9297978754052024352796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 945860936517435434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 1098989367538040888) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 927833890268758056) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 103914386186381) (lf 774698308798349328) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736546106338197510) (lf 837769594302578742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 129752305074196) (lf 7181262891) (lf 7181262891)) (lf 3195187))) (node (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 102262634922008) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 16912449632) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 10469965852) (lf 1548467) (lf 1548467)) (node (lf 66526426882073) (lf 14496235583) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227553852) (lf 8707908141265799938108) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159251) (lf 16913031292) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 7600896322462261133356) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (lf 3293449)) (node (node (lf 86441664369572614215221262) (lf 117657408552976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 1080963974181027894) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590572) (lf 97867675353126) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473723))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 138548129792016) (lf 1269911) (lf 1269911)) (node (lf 1712331) (lf 8855301948771138011194) (lf 1712331) (lf 1712331)) (node (lf 139104396091621) (lf 114360350015526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9740061028098951421956) (lf 3309933) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 1080969471201902616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 981897974907617358) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 134153572876356) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 107212853674012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548437) (lf 8855392004271011168284) (lf 1548437) (lf 1548437)) (node (lf 12691900407449987498068) (lf 15570108511) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139105067180221) (lf 8560262135479863541828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 963870385950048390) (lf 1135020368882270286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472861) (lf 7600923344060025405484) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908965) (lf 1062924286098341896) (lf 1908965) (lf 1908965)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 981870486713761816) (lf 10805813393) (lf 10805813393)) (node (lf 1613965) (lf 1135009369001033786) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 118758665027626) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3506553) (lf 2885902347) (lf 2885902347)) (node (lf 33538124898317) (lf 1135026961187029016) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 1135039055815114848) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 118761349382226) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 783718702192640040) (lf 35737953558569) (lf 35737953558569)) (node (lf 14698586269) (lf 972885278027612228) (lf 14698586269) (lf 14698586269)) (node (lf 974943) (lf 9003074076237361938520) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 783705503086870544) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 981879284820557868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047)) (lf 3359007))) (node (node (node (lf 1220741) (lf 3293523) (lf 1220741) (lf 1220741)) (node (lf 56628540137479) (lf 864785690750451736) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125297862) (lf 963875879816708160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 114361155321906) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997285959254020) (lf 113262784528419) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877763674252) (lf 774704904257503260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771093) (lf 9932890132) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305946681) (lf 972880879511109688) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738332016672) (lf 1062968266563772504) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 8658067569)) (node (node (lf 18143888187405) (lf 92368640737296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 11677925422) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 93468420816916) (lf 131957033582820) (lf 131957033582820)) (lf 3375405))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 12214255640) (lf 1384489) (lf 1384489)) (node (lf 16174948497) (lf 138552693194836) (lf 16174948497) (lf 16174948497)) (node (lf 8255348851) (lf 107764756545596) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 107215269134360) (lf 5301723143) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 837755300651417628) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441649815) (lf 12819333180) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 1098992666072973368) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295474325) (lf 13087801408) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860077) (lf 1080956277599633448) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 765686707202113544) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 12684861589) (lf 102264245534736) (lf 12684861589) (lf 12684861589)) (node (lf 127008023044231) (lf 9298023804341949300790) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 7969840197942238478356) (lf 16040943787) (lf 16040943787)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 1564815) (lf 1080943082923098128) (lf 1564815) (lf 1564815)) (node (lf 15906463941) (lf 119859250413626) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 134151559610406) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174032212100) (lf 3375473) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431499) (lf 14227767320) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206032956583854226) (lf 9298239990318203011150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 129755660517446) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79724190736521) (lf 11274838056) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1080949679992864796) (lf 1499191) (lf 1499191)) (node (lf 1777878) (lf 16376127604) (lf 1777878) (lf 1777878)) (node (lf 16980549869) (lf 9003056050843736145988) (lf 16980549869) (lf 16980549869))) (node (node (lf 18143619751945) (lf 117660831187030) (lf 18143619751945) (lf 18143619751945)) (node (lf 9298023808194401632412) (lf 116559775957036) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2007269) (lf 8707836055084459556872) (lf 2007269) (lf 2007269)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 1134992876326060056) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 801734195918815274) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 1351112876580225036) (lf 131949449314328) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 119311307530389) (lf 12818907144) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 127557845188696) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 981891932693938220) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 819747497601056808) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072789) (lf 1044943978019749958) (lf 2072789) (lf 2072789)) (lf 2105591)) (node (node (lf 10537361555) (lf 954842291477086224) (lf 10537361555) (lf 10537361555)) (node (lf 140750441922748) (lf 1080958476622889004) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 94564442800152) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 9298239982621621616704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 129754318340146) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988683) (lf 878296495001272336) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852390) (lf 8855220867485170778140) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470204565) (lf 1044940126843371540) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950812216) (lf 945863679390810168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944596496389) (lf 981891933365026870) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001394393259) (lf 119858042454056) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 76974940848136) (lf 876645) (lf 876645)) (lf 8658034785)) (node (node (lf 10477894764999764770828) (lf 756683910288834576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 963865985822670894) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957033582760) (lf 107762072190996) (lf 131957033582760) (lf 131957033582760)) (lf 3506477))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 100063611633688) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 138552827412566) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 115461338054716) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 13087014936) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 864776896805077020) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 13289119814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1099005860212703288) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 14631329882) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 100067101294636) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 270351) (lf 7600923328666862616592) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 12214796342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 7969930269934786052116) (lf 1941613) (lf 1941613)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 15906463885) (lf 138550948364346) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 8707709970787567370278) (lf 1957999) (lf 1957999))) (node (node (lf 92368641532036) (lf 3539313) (lf 92368641532036) (lf 92368641532036)) (node (lf 129204361715851) (lf 16107044888) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 1135023662652194900) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101522781798484) (lf 118760812511306) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697043081) (lf 981891932425502760) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 882808887433527356) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131196) (lf 8560262142076933308496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48932092846089) (lf 119859854639194) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7969660049559096819724) (lf 7047274567) (lf 7047274567)) (lf 3326231))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 1384581) (lf 11274616856) (lf 1384581) (lf 1384581)) (node (lf 43435743043599) (lf 131954281152576) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 1044928579018096682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 12684992683) (lf 6862945485923151052828) (lf 12684992683) (lf 12684992683)) (node (lf 134704470319301) (lf 9396019212) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 107213927415852) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 7084387486198430908456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 972888576562495562) (lf 1826911) (lf 1826911)) (lf 2056431)) (node (node (lf 12550627475) (lf 6862891436130552741904) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 7822257252446690033710) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 882782497342423052) (lf 66528037642341) (lf 66528037642341)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 819750793317302296) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 13825212494) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 13288128568) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11611021453) (lf 13087408144) (lf 11611021453) (lf 11611021453)) (node (lf 131403384971407) (lf 8043600157037493141532) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587159) (lf 105014769418282) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 936857579513495608) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 138549740404776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183)) (lf 8657838145)) (node (node (lf 10478020867438799912972) (lf 7895981161854204739600) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 115458653700116) (lf 8255283307) (lf 8255283307)) (lf 3506479))) (node (node (node (lf 22541129293829) (lf 3506535) (lf 22541129293829) (lf 22541129293829)) (node (lf 15637749897) (lf 981886979388424216) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020455122562727954) (lf 138553095848026) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 134153036005436) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 878294296783290396) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 116558702215196) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 13960208464) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227619436) (lf 7969939299124273365052) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691175955) (lf 1597560) (lf 3691175955) (lf 3691175955)) (node (lf 106115557187741) (lf 9297978762848117375020) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 115457848393736) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 778267) (lf 864770301345923088) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 9298140897932261146678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68726792429613) (lf 8707836061681529323540) (lf 68726792429613) (lf 68726792429613)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 819740897712504856) (lf 6509830169) (lf 6509830169)) (node (lf 1941713) (lf 963872581281824826) (lf 1941713) (lf 1941713)) (node (lf 7449927727) (lf 103365502009386) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981860438154) (lf 981901273039798296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327135158293) (lf 1080981565830070358) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 118761215164496) (lf 16980549861) (lf 16980549861))) (node (node (lf 936828446616682632) (lf 819749693805658147) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 774711501327269928) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16846119123) (lf 891820491177246788) (lf 16846119123) (lf 16846119123)) (node (lf 1007735) (lf 8707836095766389784658) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107194376) (lf 131954482544752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564847) (lf 8855364991469339918380) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 103363488743436) (lf 16040927463) (lf 16040927463)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 125355869667460) (lf 1134999473395925016) (lf 125355869667460) (lf 125355869667460)) (node (lf 114912858267791) (lf 8855365002464456196160) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 11945836594) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 756690507358601244) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443449557) (lf 972854491702034444) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393833) (lf 7969840214434912895026) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242289688) (lf 105564391079976) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778319) (lf 1044949469739343952) (lf 778319) (lf 778319)) (lf 1958079)) (node (node (lf 8043618171440365453450) (lf 702640713149677584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 116559910174766) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 1098955282677432332) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531660455) (lf 95663954444312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1513271053890756624) (lf 119860995244116) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837136) (lf 14496235576) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973575) (lf 107212048367632) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 1044940128319766570) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 945870276460675128) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046451145187332) (lf 107214866743354) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738222026797) (lf 954855486422417448) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (lf 141304157569216)) (node (node (lf 10805813397) (lf 95667175669776) (lf 10805813397) (lf 10805813397)) (node (lf 12027736550504384708614) (lf 9297996782744185028662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235)) (lf 3227955))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 1135009369000722456) (lf 25841543503883) (lf 25841543503883)) (node (lf 118211795902611) (lf 16107110512) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 115461874925636) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 927848736091652124) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685041813) (lf 138548935098396) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769429) (lf 14497079384) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 9003056046445689634876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 12953559213) (lf 837764095133827116) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 134149546344456) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 1319067) (lf 119856431841296) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 1135007169977974838) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 11140530214) (lf 139104396091627) (lf 139104396091627)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 927820696129224720) (lf 1269903) (lf 1269903)) (node (lf 15906513099) (lf 864793391090106426) (lf 15906513099) (lf 15906513099)) (node (lf 16175177957) (lf 118758396592166) (lf 16175177957) (lf 16175177957))) (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082665643) (lf 105561169854488) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056162730178) (lf 113257751511118) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 114362497499206) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512728588) (lf 1135014318951071772) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2007229) (lf 9298113862040845713436) (lf 2007229) (lf 2007229)) (node (lf 12691900403601495457816) (lf 15838576703) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17249050869) (lf 8707836088069808390212) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945346069) (lf 1080980471888609364) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 864785692898099244) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 8707709954294892953608) (lf 16443613413) (lf 16443613413)) (lf 3490065))) (node (node (node (lf 873778601320824964) (lf 3342663) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12953329821) (lf 85768349646872) (lf 12953329821) (lf 12953329821)) (node (lf 15906414733) (lf 9298239979323086733370) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 127554758180906) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 131948912312344) (lf 59927477723179) (lf 59927477723179)) (node (lf 14564368595) (lf 138546787582048) (lf 14564368595) (lf 14564368595)) (node (lf 8121147479) (lf 127557442535506) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 6863008542915004121128) (lf 35737953558553) (lf 35737953558553)) (node (lf 2072795) (lf 1044942878508122180) (lf 2072795) (lf 2072795)) (node (lf 909375) (lf 9003074085033454960744) (lf 909375) (lf 909375))) (node (node (lf 3959644179) (lf 819734300642705424) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 1080958476085887020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 115458116829196) (lf 16040911015) (lf 16040911015)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3342675) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 11543085080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8191291231262545068174) (lf 1080969471202164800) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323209296) (lf 115460666966066) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 117660831105059) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 774704905868115996) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 882786897200971796) (lf 16443416773) (lf 16443416773)) (node (lf 70926621024313) (lf 1044938474622779448) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 113260972589096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450662432) (lf 1062977068226936936) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658067553)) (node (node (lf 33537319477269) (lf 7600815242275805528080) (lf 33537319477269) (lf 33537319477269)) (node (lf 1459221260487139394) (lf 138550143057966) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080992019110461608) (lf 97866467393556) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 927841584031383576) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 14362083414) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 108864268189756) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 1597464) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 105563585773596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 13153894463) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 1098993765584617528) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408773) (lf 107215269593152) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 97865662087176) (lf 1892547) (lf 1892547)) (lf 3260675)) (node (node (lf 12684861581) (lf 7822257235954015617040) (lf 12684861581) (lf 12684861581)) (node (lf 1035945575865442498) (lf 113261912113206) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 7748515297854340235284) (lf 16846250155) (lf 16846250155)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 8191210140627507527822) (lf 79172891050000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 12483035194) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 846767993437749286) (lf 15906676909) (lf 15906676909))) (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 14362001432) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 963886874932985940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 134153707094086) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 114908697059469) (lf 13087604776) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 85769960816668) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777876) (lf 16375513183) (lf 1777876) (lf 1777876)) (node (lf 139104664527037) (lf 9003074065242245660740) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 1080981571400237142) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 117659287601196) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 8707908112678497615880) (lf 1876165) (lf 1876165)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 774711497837576216) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 117660629778496) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 846770192461004842) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 1351139265865949226) (lf 1135039055815114776) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14295916741) (lf 1044940126038065160) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 129756868477016) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1080971124496269356) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 8855256902879259574312) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745053) (lf 1062958370959122502) (lf 1745053) (lf 1745053)) (lf 2105583)) (node (node (lf 10537361547) (lf 79171279847440) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 1135001672419835948) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 134149814779916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3211609) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 1080958476085461016) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 1135012667536113728) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 134152364916786) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 783712105122873372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9002984002601856041108) (lf 1062930883168428052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445145505848) (lf 1044942872669356088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 107214598307894) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 11275075624) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 630578718380752904) (lf 942181) (lf 942181)) (lf 8658034753)) (node (node (lf 10478020867438799962132) (lf 6715389541134645952528) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 1080959575597514798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957033566376) (lf 108861583835156) (lf 131957033566376) (lf 131957033566376)) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766217) (lf 1135007169977434136) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020456222141603906) (lf 14630518874) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 118759872987196) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 131954482479128) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 8855301932278463594524) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 13557555274) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 1099008059235991608) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 1597536) (lf 1677910023) (lf 1677910023)) (node (lf 68723570745373) (lf 7822239236948668891180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 108860778528776) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3326211)) (node (node (lf 778273) (lf 7822284257551779889168) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 138550679928886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478765) (lf 7969939277134040809492) (lf 68726792478765) (lf 68726792478765)) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 756690501989793816) (lf 6509830173) (lf 6509830173)) (node (lf 1712325) (lf 954865382027067450) (lf 1712325) (lf 1712325)) (node (lf 7584211023) (lf 8560262118987189125158) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 129205167022219) (lf 983064) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972369429) (lf 1080980466855444564) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936103172250566740) (lf 127556905664586) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114909770817673) (lf 107213658783784) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 1134992876326813724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002650) (lf 909830485197799484) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056891) (lf 9002983999846767853648) (lf 1056891) (lf 1056891))) (node (node (lf 84628054144109948558278664) (lf 131954482479200) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581247) (lf 11543707692) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 7969741114352389636108) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 1876137) (lf 92365419511832) (lf 1876137) (lf 1876137)) (node (lf 100949364644900102929465358) (lf 12885884992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1098971775351849002) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 7084306414808068325404) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 882782499154460684) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 102265856147496) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 1062960569982378058) (lf 794719) (lf 794719)) (lf 2023663)) (node (node (lf 14698111123) (lf 85771570872336) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 936825693676175372) (lf 62129454227497) (lf 62129454227497)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 864786790262095896) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 131955220676686) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 13556596792) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11611119757) (lf 963877532305375248) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 8855256896282189807644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 860290894329774122) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 1098987168514752568) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187346) (lf 927848738104918074) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150619963546) (lf 927833888658145320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 666607515399782408) (lf 942187) (lf 942187)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 774698307187736592) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 8043618185729653817398) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 118757188632596) (lf 7315742795) (lf 7315742795)) (lf 3522863))) (node (node (node (lf 22541666164741) (lf 3178857) (lf 22541666164741) (lf 22541666164741)) (node (lf 127554691580040) (lf 102261024309272) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222074355730) (lf 16107044960) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 10469769244) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 13959422032) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658419772) (lf 8560262131081817030716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 16912449571) (lf 5838921751) (lf 5838921751)) (node (lf 12685107373) (lf 7084387488397454164012) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 118756383326216) (lf 7047258181) (lf 7047258181)) (lf 3227913)) (node (node (lf 188431) (lf 113259361976336) (lf 188431) (lf 188431)) (node (lf 12175328519691862294538) (lf 1080963973644025910) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 9002983966861419020308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 837755296490422296) (lf 4362346513) (lf 4362346513)) (node (lf 1712269) (lf 8855419042361449857082) (lf 1712269) (lf 1712269)) (node (lf 7449731119) (lf 107763548586026) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578930204810) (lf 116554675683352) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327403610181) (lf 117655798022230) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549845) (lf 127557308317776) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233932) (lf 819749694678155308) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974220161174) (lf 774711502937882664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 909834883244310596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 9002984000946279481426) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 1135039060579942512) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 954857685445673004) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375)) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3162451) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 783720896249823256) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 927847084408291392) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186193) (lf 103366038880306) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992653) (lf 9297915703657241051164) (lf 12684992653) (lf 12684992653)) (node (lf 14564368533) (lf 1062926485121916940) (lf 14564368533) (lf 14564368533)) (node (lf 66528440295481) (lf 8560262125584258891826) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 981891932828155950) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 864783493874843688) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1062963868517261392) (lf 1827035) (lf 1827035)) (lf 9445859000902036996286)) (node (node (lf 1286173) (lf 8855139796094808195088) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 7969930265536739541004) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583082487942) (lf 95665565057048) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174948559) (lf 14227865684) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 15570108472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3154255887) (lf 107212852920344) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 7600896313666168111132) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 12819251250) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 972891874627551288) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 1080971125435793466) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 1080956277062631464) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 103914654638221) (lf 7084369458605781860368) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 105565330604086) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 936830091722686484) (lf 16846266603) (lf 16846266603)) (lf 3277107))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 12885426200) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410819158163) (lf 138554572243056) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 118760409858116) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220147) (lf 927827291588378652) (lf 16443220147) (lf 16443220147)) (node (lf 53332287332377) (lf 14967046232) (lf 53332287332377) (lf 53332287332377)) (node (lf 14020102025498824900668) (lf 7969930296323065118788) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12282159239) (lf 113262784675918) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 8855274919476792344620) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 846751500763332616) (lf 15906709733) (lf 15906709733)) (lf 3178765)) (node (node (lf 1319063) (lf 9664462864) (lf 1319063) (lf 1319063)) (node (lf 15772246155) (lf 105565599039546) (lf 15772246155) (lf 15772246155)) (node (lf 16175177963) (lf 103365233573926) (lf 16175177963) (lf 16175177963)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 9298086833846011674640) (lf 1564827) (lf 1564827)) (node (lf 14027415693) (lf 9298023806540972556346) (lf 14027415693) (lf 14027415693)) (node (lf 16980517101) (lf 127554489745446) (lf 16980517101) (lf 16980517101))) (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218878664843) (lf 1135012667535654936) (lf 96218878664843) (lf 96218878664843)) (node (lf 8043744303020015894674) (lf 1135020364117311566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867109) (lf 118760544075846) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512728584) (lf 878304193193394216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2007189) (lf 963856088607408156) (lf 2007189) (lf 2007189)) (node (lf 14564376788) (lf 15839256684) (lf 14564376788) (lf 14564376788)) (node (lf 17249050861) (lf 9002983993249698086980) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759301641) (lf 116561319755860) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091053) (lf 864785694508711980) (lf 16980091053) (lf 16980091053)) (node (lf 1941733) (lf 8707745983091911983112) (lf 1941733) (lf 1941733)) (lf 3522833))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 1080949679992307736) (lf 12953329809) (lf 12953329809)) (node (lf 1941645) (lf 1135009369001230394) (lf 1941645) (lf 1941645)) (node (lf 16175194287) (lf 129753781469226) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 8053850136) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530437) (lf 1135039055815180400) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 129756465823826) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 954870334929666092) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 7084369471799921393704) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794205) (lf 909835982755938374) (lf 1794205) (lf 1794205)) (lf 115457138689183988937637950)) (node (node (lf 3959644171) (lf 864770297587499024) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705568800) (lf 94566053838892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 118756651761676) (lf 16577781959) (lf 16577781959)) (lf 3440927))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 927836086473162776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 105561170116672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132188991568) (lf 118759201898546) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731940491) (lf 119859854393379) (lf 9731940491) (lf 9731940491)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295802005) (lf 909808494965243924) (lf 14295802005) (lf 14295802005)) (node (lf 66527500640313) (lf 1098981670956531768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 116559507521576) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 1099005865245966440) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658067521)) (node (node (lf 33537050976269) (lf 756683908678221840) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459212463387459588) (lf 954858786567913518) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1080992019110461608) (lf 9932570644) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440941))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 100062001020952) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 111063291478076) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 113262784528408) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 7600923335263932383260) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 13154902084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 1044953867785797688) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 13826023502) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738221912093) (lf 6863008545114027376684) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 9127264264) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 12214599734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 7969876226739257507860) (lf 15772246187) (lf 15772246187)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 1134986279256850448) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 131953878499386) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 936839987327336486) (lf 16980484269) (lf 16980484269))) (node (node (lf 92368171745412) (lf 3482023) (lf 92368171745412) (lf 92368171745412)) (node (lf 102816082649227) (lf 14630469656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 1080980466318442580) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 114362765934666) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697059465) (lf 927848736896958504) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 1134992876326617116) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 1044940128856637490) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 8560262136579375169606) (lf 16980549821) (lf 16980549821))) (node (node (lf 48929945329673) (lf 117660831383638) (lf 48929945329673) (lf 48929945329673)) (node (lf 516155) (lf 119858310889516) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 1417385) (lf 783718697226534936) (lf 1417385) (lf 1417385)) (node (lf 44535523106831) (lf 119859653066816) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 882798990016839722) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 138546787581976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443416787) (lf 666609717040283660) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 134154915053656) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 94566053412899) (lf 5570256915) (lf 5570256915)) (node (lf 35737953443865) (lf 819747499211669544) (lf 35737953443865) (lf 35737953443865)) (node (lf 2072733) (lf 936859779543466058) (lf 2072733) (lf 2072733)) (lf 2105567)) (node (node (lf 12550643867) (lf 79172890460176) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922720) (lf 7084369475098456277038) (lf 140750441922720) (lf 140750441922720)) (node (lf 1908841) (lf 801717703244398604) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 94566053412888) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 116562057658446) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 12616958008) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95118293082253) (lf 878301992559493136) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 6863008536317934354460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1062957271447273528) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509573) (lf 107214598504502) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010609527555859234970) (lf 131952670539816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827427) (lf 7969624018563054534664) (lf 827427) (lf 827427)) (lf 8657969249)) (node (node (lf 10478020867438799962124) (lf 94567664025616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369674949) (lf 95665565466670) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 111060607123476) (lf 1925227) (lf 1925227)) (lf 3408175))) (node (node (node (lf 22541666164743) (lf 3309923) (lf 22541666164743) (lf 22541666164743)) (node (lf 15637749927) (lf 864793387331960856) (lf 15637749927) (lf 15637749927)) (node (lf 102157552558725185994768402) (lf 131956025983066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 127555966140476) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 13087211544) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 864776898415689756) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 13556768842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 7969885255928744820796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691192343) (lf 16107044899) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 819749696624312364) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 111059801817096) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 221207) (lf 864770299735310352) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 927841586850152502) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 8707809040083765051412) (lf 68727060930661) (lf 68727060930661)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 774704900767711256) (lf 2214797329) (lf 2214797329)) (node (lf 15906513093) (lf 8855392020763685584954) (lf 15906513093) (lf 15906513093)) (node (lf 7584210991) (lf 8707908129171172032550) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 837765199746654346) (lf 16912449560) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327135158341) (lf 1135023662652391508) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 134153975529546) (lf 16980549875) (lf 16980549875))) (node (node (lf 720655664502898824) (lf 1080971124227833896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 7084324435803647606824) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844702937114) (lf 936852082962071612) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056879) (lf 9003056057440805912656) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210772) (lf 13087211616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 138550008840236) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 93467883945996) (lf 6912794663) (lf 6912794663)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 1417349) (lf 1080956277062172696) (lf 1417349) (lf 1417349)) (node (lf 100949364644900102929432590) (lf 138551351017536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 7453331375972059414570) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 92369446043676) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319253) (lf 891789698409218060) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 846774590507515954) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 878304193596047406) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617518104) (lf 837761896110571560) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778331) (lf 945870277333106768) (lf 778331) (lf 778331)) (lf 2023615)) (node (node (lf 12550627467) (lf 7600761199080276983824) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 864786794020339758) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 972854491232010252) (lf 66528037642281) (lf 66528037642281)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 11677319192) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271053890756686) (lf 13825409102) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 13959299128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6346382602072256233604) (lf 981891930814890000) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 819740902141902876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 936842187357421610) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 936859778536783928) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981044251920580612) (lf 963877535123947578) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 8855364989270316662824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 6936642379230459625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050817)) (node (node (lf 10537361557) (lf 8855211853688846254096) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 837769592691966006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 127553281785876) (lf 7315742763) (lf 7315742763)) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1080966172666970136) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 983136) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 111063828348996) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 131951865233436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332287348761) (lf 14094426194) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227619388) (lf 9002983988851651575868) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84023517546404981246148614) (lf 16912449603) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107357) (lf 102266124582956) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (lf 3260681)) (node (node (lf 516119) (lf 116557896908816) (lf 516119) (lf 516119)) (node (lf 14698537163) (lf 100063611977782) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 9003074038853966594068) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440955)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 6509830161) (lf 864776894657298456) (lf 6509830161) (lf 6509830161)) (node (lf 15906513037) (lf 981886981401952314) (lf 15906513037) (lf 15906513037)) (node (lf 110620845065368920025317422) (lf 111062083518506) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 1053944579064422538) (lf 1080980466318344216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48933972254741) (lf 1135024762163822678) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 129756331606096) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155233928) (lf 878301994438541356) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220062870) (lf 6715398561528040243240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794261) (lf 936856481008582724) (lf 1794261) (lf 1794261)) (node (lf 1007711) (lf 8707908156658962727000) (lf 1007711) (lf 1007711))) (node (node (lf 1946378259) (lf 756683904919994384) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 954857687056285740) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863)) (lf 3490077))) (node (node (node (lf 1155205) (lf 3227987) (lf 1155205) (lf 1155205)) (node (lf 30239724216359) (lf 819749693805658136) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 954868680561950784) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 107764085456946) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 107212852977692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349229) (lf 94568469331996) (lf 15906349229) (lf 15906349229)) (node (lf 134704738771141) (lf 860280997248581652) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306077785) (lf 8707836078174203740210) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 8855301938875533361192) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 972892974609006674) (lf 1827031) (lf 1827031)) (lf 2105473)) (node (node (lf 15944730714125) (lf 6715371526736136437776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 11677728814) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 91269397528596) (lf 132506789404841) (lf 132506789404841)) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999046) (lf 837769590141796376) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448465) (lf 131955623329876) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597586640) (lf 15838576696) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301739535) (lf 107214597963800) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 7822257242551085383708) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748119) (lf 1564728) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 1044949469739221048) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408787) (lf 107214866939962) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 92367030583336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 7600923349557583544374) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1044916484390191124) (lf 15906726091) (lf 15906726091)) (lf 3309875))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 927847081589604376) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 16912449656) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 107212853477404) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466517) (lf 8855364982673246896156) (lf 1466517) (lf 1466517)) (node (lf 66526426865689) (lf 15570108479) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599029) (lf 7969939303522319876164) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 1080977173353726030) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 837764096744439852) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 882780298319167496) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 1319055) (lf 131951059927056) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 7600923351756606799930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 107763280150566) (lf 16980484331) (lf 16980484331)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc27644eb8a7e13aa18cc39906310c761cc831c87db0ef41f643e9877a0fa21f2c3bd07c90f9e1de83e689170f0424544e78a7e139a274c53f09d10eae1ca83aa87530e541d44f378c4a3cda28ec53d0a3940ce1de9032a00f161c8034383844a0e0a7bbc53f1eed3dfe1cc8f7ea09f03447e64fbf82520b8c7df8158a09b047c02f825ca097065c824c85d0f2b22843ca47a58f4a07e2823c033079541160ac90438f7a0f2a425c86310951f9645087e4a083189c32b503f80ee359a81ec0771ad140ee34883cb2073205c44d50378252405281ac78f113517ee2fd86030ad940ce03385ab07d903be07980ef004940c63cd901887970ecc1e54eff802e157c11d4ded8aca007412e4de78a6a1d4c2a24de59bce124c250849d1bc9379e6f6849b092e379a6f6cded09463bfa7f8d0311fe228cc1928b289fe30cbc7f8503194fa2f741948b3a89130f04244502f873603ac32f4ffd80723ff4816c559047540ae2d08fb92053004412f502784260d74812c1a10399408e2be85c8a0431d2c27d9019203f085443281cd0f4320343d0500984424022708c6dd06a1152629a854887a300ec1e84dc18b4217226cacdc11c22071c6ca501d8c4618842b6501b90ba227e450889ea03314d410a8544a02f16842e247b38b1a1eca80ac3b30066055c3de83ca891319fc244501387820eec26650119ff22bbc571835b1589403e7418ddb09323aa2244c1430911403654a80771401402e5428a7906b6293a804c5350ea615147d083a49ff33fe45c3835d16fd401e01f82c1047540162b2801d04bd0d4e1cb8352a00700e402d8088a00304e42454fff802e00740444ffd80b6097a7fdc5a90b4a1cf2171c22d05c53fe61b0836718093fde1e0813909113fd636e83529fe70f042444ff194c60c8c53e4fef8b2601442de807f1fdb21f43bcc8570ef13fae18f817d011d3fa61de859f07d13da62d0825a8f9b3da43e64fe781ba0b3a1aac39706a93f961cb86dd06a93f8e2f380b305390b6e1cd82da9fc30e5411283a89b2f365c6cd82a51b553f7e2ba85bc9fbb0b5c6dbc62f0c5615b21e3c3b3078d364e27c84f718ed36466c98193031e36426c9cdb7031a364a7edc57507953f666b380ff1b313f5e6e38d67031e396a7eac7430ded1dae1db85d90ed63f427e9c03107993f4611580a505050f362bc83cc902f215c40b478f90ae1e3a79cc3350d211ef640c87918ffe1e423d9c04704751ba62b085630dd11e0e2d58f388d5313ec2a2417388aa087c3a785350c2e0e4c06e833d10b2217c45b888f0f461f3445a8783111a3f3c1678105020e190c32282770b2a013c04d80290bae15c414187c10f7a215c44e876910d61ecc0078557049205cc35481f90e4e067436783549f9f185c1c980dd05993f36075811c87070e0c7e5c75707593f2630b85f10c853f1e29a874f08aa151a7e2c22707593f0e1d9857907913e4604d8f909ec715dc7b14fc18cce1284094815705c63efe09087888faf063c25081568243229c3eb411b824207fc08d431387220c4a7dec02d079201ec7ddc77310213ee62c1823a9f3f0e347cf4fb7805a0f227dac5831f670ad47d8c03f04753ebe29f8f3f004a06ac1064fad90023eae45b87cc8f37216c36cc8af0f351b5e36c86d70ad93ea611380eb023d0ebe1ca83ae9f4f068c28b4fa58c2e1912223c54101ee111a7d1c53504423e7c2a38fa19012218643188609f3f08841d34f9d872e1b94310873c9f3703ac11381169f1b155c7c685f89f33128c09481589f2f165c02a83da9f2b02c42b28561053e06cc012477391521dca7c9c6270cb53e4601480ff01813e3e3af880e9f1b21fc45388669f1717542fb478d8bae0a9c2fb4767902a1d9c3c681589f130f247c3c5f91f0b204c440c89d11013e0e37886929f031d9c44c86929eff1adc0c0831c904f209c453880e9efb15ec01984a307993dee32786490e793de624d812b02b13dde35b818109d53dd610a81f90a8a1e8c45b88589ee722243c648a382e21a940cc86cd0f2e218c4514f7188ba3dbe312865a9edb07fc0fe82db0e6a0c7a32fc62705b5024e05580d68123024c00880908cb31964396865e9ed717542fc41358dca0d42003c007000a3daa099c135026608327b2c7d7114e22523d7cf650f5d2b1e5788ac7088f18c422342d987360b627aec5410c62112a004c00900063d727b5c66705c51ee62a084468edf1dbc3dc482d8f6e208e42b88228f7720b43dd4f69916e222a40dc8a7104d1d7e3af881a9ecf206c7b2c8a710e920a645387ba903b20744144f638de217e2420c76710813d8600480011ebf164c1ec48778b7a1d863b088768d1716f42a9868a8fbb1d9c3ee481d8ec220727aec5d507e53d6e415889d107d1dae1f9876b0f813d662fc8f57904e20b6453887e8f6322a43d842d587360b523b5c76b10593d561818dca9ea71d243654f5189823d2a7a7c8a70f5d3d363d788a70fd53d2e1dd83d09e931f6c7a3c89d0f793d162ca85bc9e87217c7a0c88f0f053cfe0bd817f00493cf60be817900490eb61ca83ac9e77196c2be865c9e73019c12f4f378a7a11741fb84469e6b1fcc45b88aa874b0e341d24f33810a021c0124101817a0402798ce710c7639ba797ce4b0c763922796c05f00c60832795c3b3093e0f1a794c2a9054a365a793c2210745) (ReplayFast.packedGroup 6 0x132c7a5508184424202880c85110b543fe1d281cf21fb1e7c40450d381be0412855c65b0156188414d4fc5a1560a141d681fb03fe434a423c84710b215220d6c7591f8906ae0d581ad1e653ebe0668fae8ecb05b40b582e30fba1d92867c1a1219d43ee0d581ad0049433e1b290cea1f3089c7e550f79e821e9a824c88b0c85066e2a490490335439e30b80dd10b2217c7d58f41110e3f3c8738104a1eb17e4879c77f110943c6357873ca1df1b841a986798cf21cf2876c22521d71d641d650e98c3a0b32873c2a70c85439639682daa1c72024870c8610a91437e01880c2a1bb017404550db86d61d1c1d246ab86ca1aaa86cc0dd0209435e3a28546a1570a14394872d06aa081485550d590be221c7a088591f56037430b8fa5114209a408350d3a1561ccc1aa50d18342433e3698344a19b178414c50cb8e8e431a864c7590cb9431e1d286f9218b21cc4015071a0e2190a861c54920920662860c2d505b618ac14e50bf9e86152285ecf3d063d10de0728436a1771b9c28e50b9829a065a844c21508aa02f47e3908910be07c47a08104a16f05d426d50b58c121962355c6d303420e3c3a282150a6a216442d87f30db221cc1a28343039a073c37c86f71e4e026c2eb8667025217dc43f882902421eb414082e30d56186c43550b381ba42c61d29091020942be074811ea153185c85450ad81d642ae14282d8a15342544498642a14f1b643d250a58df2428e3d088b2a14306a436a8344a13f016c12e5057a0ae151a84ec5a104b904661028118a1130854844509b87f602d284cc3f7088d425e36988ad0c2e09e4837c88b1f561fcc83782cc8e2f05340e6464781a60472320c6470e2e190284ac21321271d441d250918f0a2022847c0eb05b142361d282b10f92201a845c753074942267e390878f36073a842c8610fa5420e0759066a1031d4c1d2907f9f42151a83ec0df1fd541ee2bf85c8a0f3221c32250778342073a83ad0390d2941ce3a781cf0f36151a449c80b112541c683485488f2f1e5c404506f83e20d12836c6150c8941ae2a3906990c22242833c62705b1419631882d8a0c7187416750618b02167c2e4505f9bca403a3c3c1070f0e191282ec8411029416e3688514a0b3151482bc6f920ab21cc42d503b9f8e3fae7a181069fcf1db442c4fdd844a0eba7edc05700b208327e4c7690f513f060fc886c8f0f1e1c4494089806a035c00c80889f7b15ec81d4fb78afa405a7d3c6250ca93e8e368888c9f33037c0834f918e8a15127c4c4971b953dd66a58d79054e35827b6c62705ad1ff63fe88649ebf35e42bc8d6a9e5702dc08d4f278dee15dc37c4173872e05ca45ec5351ee922ee1d98f888d1715cc34548b987323faa45bc39b1fb922d61168fc0915f0ecc7de48a389f2228a3ebc02b0fad1aa63a586a8915b1d0c7e448a9871a3e8a080c2110201229e0168fda8ed702943b548a187263f9a1e6c3b3079922761d98fb691330a9c7c8488f8eb2196a446c5371f4d22261008f6c90c70ed47af485780663e62170c22d05c10e9e1c683a6859b0e4c166428384560a0a140c22b0501151e29a854687af0ed41eb43db876a0f6a18ac391062909261148248848b08a412242478452091a167c393059d0b261c982c887e70edc1f942cb87260b2a172c22d05c9214e1c68f2687470e341d143a1871a0e821cfc38d073d0f261d983c8901b00cc79543c587660f12238c3b908e10f661da83d888db0ee42364475877211d2237c3b908dd145e29b8516886b14ec21a47a3901a1e8a405c80d10151ff640687fc8fd320343f447d5901a1f523c3c80d0f0d07e643181f88f3f218c3cf483590c620d23ffc86310a51e1643187848f2f218c3cb41778ffe05da007c7ff001d1dfe3ff877e8ef71ffc3bd47e18ffe1f823b4c8570ed1210e42b8842910f223c4464833911e20ca3e8c88f0fa11f2644787c8909322844244873915e22b2428c8af10a11fd645787f48f8b22bc3e2486b916e21aa3b6c8b70ed9213e45b884e908f22dc4234831916e20c23f9c8b70fe51f8e45b87e290e3222444c47ef91121fba41dc89d107520ae44e882a8c3f22a430f484d9152213241cc8a910711fb645487ec8f5b229c3d6475d914e1d7241ec8a710791c9e45e872690df22e4393486d91761c9a435c8b50e4d187e443861e8b3321cc2cc455790da155a434c86b0aad219e43485568f5b219c2ab47ab90e2155a3d4c86f0aad07e63d581f88f4f1ea40fc47a38f5a07e23c9c7a703f11db63d181f882ef1e4c0bb400f8eda003a3b4c769001d1d963b2800e8ec71d8c007475d8eba003a1a0c38f06810d0e1c78342868b0e3c1a245158a6e145226cc53909b1136e29c84da886f14ec21b43f1876e0fc21fac3b707e911ce1dc84728a8b14d42a245438a6a150a6f3c2211bcd3ff61368ffca05709bc8154e11872e38421e8c3bb07a1400e13690029feb0e5c7fa5001878240027e3c21f1f8d3e7e3a98f9e9fa317647e85053844e3f327bec3b31ef93e5e1da8f968cbf0e6c32f50518b023d4209ac39702690b5e1cd82d68897150422543ff877e0ffa222c5410889110e2a0844288931504224431b87320c6a18fc399063d0c861cc8320890b0f042424357872e0d5a1a8c39706a10d3e1cb834e891b0f0424644878782121a1f5c3bd07d513be29f84ee89db)) (q (ReplayFast.packedGroup 6 0x476e89385bca1c317641f947e7a1c21f9a8ecc0ff19e546fe09491bf206a1f5a8dfc573237d475e4208820a3ab15cc35f8feea3a7269419389a6a37f199c8df51d18ebe218a8e7c399073647362d5806704c1472e2b0801904c147260c9807ea38f164c1eb51c580ba0faa8e1c0a50bb20fd28e0c817079546fe35f84a10d212ebe5d7832d14a946f633986a0a3770e5c1cc91b9828619fc17b5051808a41428dbc8810bf146d63ea8726a3670e5c1cd839514de295413c8a42a3630e5c1cd919ca35f011c8d6c58d1e9546ae0238f4a96e32e1c1928b70a3530e5c1cd90cca34f0c9c19291a49e73199c09491a705c61f7c090878f112a3ce40ab51a786520cac8d2c157206a1a428d1c4630239468604d80c289970114265519f8b023d2a8cec0ab052d466e2c983db80a20f6a8ccc5931fbd3fde26e8ff6a32f13742cf83eaa32b19b40988470a327162425f83d0899716242655191808a3d2a8c7c6670d2145d62c083d0a28f19cc800512d87320e6c02d8258974713e45d150d3871e1b4c43547e38fc62002868c7512163087485849f5a1a227d4629845313f927d622a844f13e943464ff8c5508a231d233ec48309dd19e633e8678a14b1b4c37c5091804a03bc896508783fe1ee2824c75d0f12055a7f1c2030a393ece39587350cad10d610f80df086a15227d4c04f005a01fc7dd83c69f371d148a34de181ce03a40124c73a1220e9a60ec1a10da60d0a5f9c21f08a2434a5eac36d04f243420dac22701d606d48ba4ba382e21a9426c4b8f844e0ea2523c44f148d2b562db8a94951b0d948524a7986de0ea20dac227183a02ac0da83a906de0dec14e855b1f651fa63f4886494e73cf401282e906391cbe6c1818f1bc106d660e81b5083a3ea20dacc1d0156089c1d4837b06de0a742b480eb075e1cb416d824d049e0df41ac87590e5e1ca4395873f072a09dc05b916f022600d4799913d027a0fa40da8a73172229e45468ad5157d29e65bf8ac51f362e8a539c227075e1ca4075872d05b6093460e803507520dec1b783950e5e02ac14e85691e6604f40da824f022644f41f4912506fa0d643ac872b0e7e02dc8b782c514e629e4563cc771423284463d4a7380d63f8c13b8a73181a31e43698af5034243443fd87f30f3e22ac37c81cf0be2083c5524a7394e62a3456a8ac715b3113c57b4a8d89e2140427a84e715192b5610a8ad318e6151442c885b0fe621cc5c74ad3842a068c551d0870a8929ce539821b0a02461c2a4885910b61fcc36c887315462b4c5f98f9b17b52b4e86881cf03462f52551cad915a6441c56a4a739546288410a90d710b2216c3f986d921a2073c0d18a7295472a8c5158a7b1f3708548244c1d81d6089c7cd8c1d224a0ebc1d4872d06f63ff416d5187865a461a53cc27714f230846508ca5161a1b4c86885f10fe622ac37c4a79a32229e45148aab155e1b4c10a918ea32309dc63f8af90436435c42c87f321a230428c6c32d230705bc3538314a2fb45f477486c31e4945f635f86c71dd9364e5488d9318c941b68be8a94983b3e6c8bd80eb231906d67f1851d016206d414e85690049302e2db906c971f30746058b8f157e2ddc36881a3068930766078c1d23062bda605c5f1220e1be43698c0aa31f17c482b518d8e5a0b6c02d8039011d462e0c084eea187086c861518984360662634d18918d21404546518989ea13dc54a518782de45da0a0c37d1fc104f60a0813d0419461601d808ea30706841a2518188ee139a8bfc16303cd318627e8c60a2fb13ec545517b844e0eba8bcc0130032023a8bbc74b043614048614c1d8da61b4460e517585b21cb41d75173844e45c63ac83aea2df0dfc87c516d872e06bc1064f3b8e521b843728f3b0ad9441e3a785f1229d322614d8629220d28462278c56941b034408d4a05940a3284508845119112816502845508a63212502ca0d089e28128b5c63101ee11228b3ca0122ce31ea84dc0f1213545a61ad82792141459e22a8c76a2cb0d148b083a4a11709e41ad86d50352422c8b1c34522c31fd4401515f8156457288bd117079145762f0829a9f5b3eb4166515b8442422a89bcc771402114462b504983421b541a29137039d173643590488b97172c2ac85cca2b3037c108845122af435c8aacf43020943de87b8104a2a7087c29a81070f023d043b6885f030a15227f3c53509ee05c47f38548a2a3013c12451418c6245028a7c6d10df1453689b81cc906705e418c4435886a20cc42f5149843645228a5c18109d9452627e91478a8a415437b5145849a430282bc74520ad450e07782daa28303dc16d513f83ea041a89ec4471fc6419289dc1b5041944961d7872b0e5a449289cd0a3039d44de3cf87faa26b1fd43e750a583421b4c85281ce8f271e543c95133a1461bda898c03d01ad44be03b8feaa25b0a1c16c47ff868a1ffc28b512b871e1fcc3b6834302d20b7418e47ff8ffe1fea894c1a30a29449e3b08866a247092c16b82d50e6a448a892c24b05b6448e104831ea24316ac03383ea9f8b0dc47e2506581ee419288fc0c1223b1dfc40c511b8506013c88cc7690f81445e2de91158ec22042889c06b047a16bc13a51118dca0a341aa50ef872e43ba887d0550a894436102811ea2170d9c87f51098f2a20141d351078bce1ee2882c6d9039d440e7d582ca8997) (ReplayFast.packedGroup 6 0x1941f3528f8bb615f42b6528d8b460fa2945c06104194a26128831ea50f3a6c942cd7501fe369a941c595048d15062a080ed04194a0610c819691d323a42b64c9d8a6a14e464e527f8c5215b293ec7330f7149ee06e845522aa3f1a885c2150ea6442a454c753115144ee2f887430c8514f629e913aa4f31b74173837906a6080c18c527788be03b4323c2270c8d49d60d19270a4e708540e65271842a073a937c327064a2a9a936c86510163e7a935c66705c5211e3a5821b108e2e8a934c74b15a546ae2c6848f2355477e01591dea4cf126c3485217824208b43d682e50b9e485a932c0330796203c090812905c6463480a52638ee61e2a930c8130beb22042fa525f8d8e2a5292ec0d30119496e055829a904b1dec41252598ebe3e5a92bd1151fbd495640c877f23b9494e21683d8a4a31bac298524f8b2a013c1348246a49b0c1c1818712a497178414e524984421d4c1d38fa11bcd491e23583d50eb91e4e3c98194a48b14fc285524388a2037c10f90bf020d490601880c30efe20641e451b78bc218423b3c767078d0f6602a859707b11d8e3b1882b2419225e2eb91b7112d48fe10d874b0a8a406c366523d82e2086c27b874520961512451c3351145481e027875c9f033e0440a44d78166179c1ff44d59ee620541e344338066481c7be443189ae135421984311f81038e00c80d681c30384071875ca4770c7418f82eb2473094c2b65237901a481e9038818a1d303948745235842a48ce9158546a463181c32b41538f7a054a917c84d10213eb6072861d1f5941e683c83a6a45b1d3c22a8fc7245741a43225079a0f2201a914c05b011d489e02e83e6a44b1d1437e52238dce06e41aa522186d60d9453750c78e8e1b44863521f8baa47b62bc91ec8d5314d434486a920361b2a90ec3791fe92b6656c8af0a43712cc1e845bba22a16ea90cc6c704ce16f208cc1fb0231485e19e829ca42b0154123466b8cd619b41a1521390861f7a32ac7350ca948460e38f78825f02740604099877204bc04c875c836306c428e520d813a4832907c59300a20f62906c5d507e520762c9881c9ec33d840e3889b0f1e3de2905c59522a148262c985bca40f1e440ab52058e621cac901c69b0e25462e35b918a9eb302742ea8f5907e5480614581b7069d47fe28c9000a3fb0d9434950ff842643fa239c1310cda11ca8fdc18f00fd47e600682e4a34f175c2fc512d90fa205c1e250358fc21eaa029c229013e014c0074ff98ace1a8266dc76f103128c60c68a3099b3154c1714cd5a25a220c2fc4ca9a3f20be465482ff23f646ec6738cc119ee338c7b0912d1135334e0c6901499530c046858ce71952341a65fc2b5236132a68fd8cb1199646ec1cb8395200e0b0417f82f9206a32fc66c8cd319aa00cc251812b234e3de40ab818d195209cc66d86c11ff1469e7b988151ef940d666f8ce30582401c1d98397072a330467b80330946199409591a704e634043608ff90d2240d40ac51a7998200241148399073632ac027818d02ae46cc3c491a70eba28fc13d8a52a3f747e42bd8ce6a3f30c0468551f38bae17da8f6c3cb1f0a17da8e8c77900fd473e24c8cf6a25b205c7be502d8afa40b203cc04f031a01e27c1c5d70bf20d947e84f61893619947c14f51864e0ccc5294d258d821a4268dc49907952076028881c99e7164c675c63b0b75333e03e8cad9fda16ea40ec42d07b10026667912d195a3d446568009005a34946674009a3f2104466791cf19da33ac68d8cad001233cc20c8ce6801310b4004881d1ec1346e6568d1b199e44b47a8ccab005232c268dcccf23a200b46924cad995a346c7a891d199ce10946834f519a3647d41318cad23e6333c8e7912d007e34046758ce71956163420c840d00a247b46798ced10ea10b48e84d1ba3ea32b48f98d1b1a02341c667912d04c647ec43e877923fa339c6558cdf008e1634028807f031a064c6608f5119f547f666791cf19d547ee6678263239e339c023858d19d647b62c985710b7a337c36386c119f647b468551d98b2616ea68dd1f5195a47cc6808ce70816105c667912d04c6346c6588ccf239e32ac8ec807d0ee21d7c6758cf319da10b44314d1b999e44b48e78cab00a2108468d51f7903a0fca8fac399072a3fc466f4cad999e44b465591f923ee47d48fc8ccf078647cc656889d10221d848e78ceb1982466466f86c1060e342a8fcd1f31a0147d68f991f5195634048fbc26b19bd47d66558ccf078647cc65691cf113a20643bd91f500a233aa8fac07f031a337a8f9cccf07320e6c1378f68a3e319cc7f951ef8afe47b625f8f4aa3d712e47a551e997ba0cb461a51cb9f760f2a893c02d07963eec03e502d8ca2170a410cf811041351e135802d103220443bd876100fe0cb47ef4d458cce449a695c32d06662da268cc399073609640088d189a4b44b46554d1987320e6c816825a9a23004411d4d0f872e0e641cd829923960a5a656d1e91a4a15e46a28cad19b6332e15b91a8995b47a4692857b1a8e473c695912d195a00b42a68d11195a0e5c1cc839506020c141838d0f1a32332c19f818d025229bc52f82e506461f7c3bc91e0a3d315d4673512d84da44b28f3c5850e161a828f2c8710d21478e28c8484a06f128c81b51e180a201fa8efc051031a01fa8eec09b01810a7e2f380b3053d))) (q (q (ReplayFast.packedGroup 6 0x4eb61df9359275703b422253a9864e294a622c74b0e9a3112979c57925e54b5e2bc92d6a74f30cc63d833315254e9611082150436287a9d1d28914e54e860c68deaa73f452c634539d8afe4d229cdc58126914e6611180cf022d4e5e2d183e4a5bb07f496e53898ab24e22601cc4b15da0d9460153958e6a13bc99283c124fd4e4e548833318ed364e1998c5698d331a46c953359a564cd299cc1fd26714e1e3a69386a7232a041078aeaa71f41b46c94bbd89ea2ef29c6c0d302354e2e2be9348a713156c31953878e8e329260fc1a30342307a9c2c579259911fe39987350ad61a0423f8024a6b315949ac53838152029c106538180c20fa29bfc5e305354df6058820ca6f70be41ab510d83f644329bcc2e7243a4dde101831c98c3318463b5375803e059a9b9c42d18514cce0fe9332a2931b4c1b19148a6e300641f4532189fa4c829b7d13506814db62f18298a60f0d9c0a69306a6d7113c5445325a64a13ba963c03f012545162b582f105de4514012504b86ee4b1a4a2d04b03de2512963c2ef258d25160a690208fcf0cb43f348e391c60cb44a253698a56141a9b3c21f08a215229b2c5630ace18ca983c20f0746201440487950f3e4c1a9b1c1fd09d54d867d8823b0072046a9afc31d063605f412e52a986a24aa41a9535d836e0a6a99cc209023d4cce104811ca64b4ce42764b9f88c6046a3f3c21b264a406c280874b0fcd2e7623c84ea949329245278b9f174d29269998a4917394d6e9a48274a6b315a4319535780fa1de43ef53558bb618429a9c1af06ee0b9c1a953518bc6496a983d307032d0e26399872d07121c4a9a7c2f90e254d362cd85c4a69730741b281a122994d262cd85c2a68f1cb48bd527f8c5a49fa6f7c2ef06a537a66f784911bd14d1639d87390266059a9a1c24b268524a6399873508f21a64340491f87820ef4494918b123d4d0e175831aa68313ac273817f07d134ae1e083bd09cd2dc66958b70a5a3109c08d5187878219fc2b64b8d89ee2e32892d1251113092c44451139722113c5c447e78fce461c88992d0a67f0dfc1d54a49a6662e7c5244933926615b299ec2eb06394cee01a808ea09713f410d814d2096406299cc4790a194cde33f84cca66b3cfc276533389fe13ec52553318c0a4cb2938d2710a854cbe057829aa65b118c32c532b8a3a080c2775329843605bc99050a3a146073284fc4a709dd2b0e1b58ac2a09b427c82641d1829a0742993c34705314c9628093238e961522990d04b0a8543b61738f7e86fb0df48765225841e1d04280910fa21e489298fc077230d2dbe5d3832d16dd407e80f854693a3115422789d0a63b086c10b89c6a4e31e6c938531b80ba1112647cc8f18f54b6e1118540a52f0dac96d507f82de4a5a83bc21506c241da429c75320fe214a98cc74b0fcd136e35284da8fcf086c3f353178e9e152298ac16f032d1f9e8c685010fcd4b6602892d923b14c4e2808c34a6231a9c19686cc973f13f42808b9ea61f1bb4435530d8a1a11dc285530b83020c7a984c01b011548562cb921490a3214440141d3834644e48a741d183a207a40e9530783de073295bc3e901e60b52896d2f900ce4ada7efd12d1fbd4c162cb80551046091a981c50d0a161294277530198662fa41928a92939306cc79949c59392271497fc44f138d4bf6031825ea5d302a497452f180b213ba64ad2f11556325427e8ca0a5f706e41ab52f980ce097297bca9325eb31ec2808c748fc71d3410c87e2987730ec2288c44a5e7013c96652f1991e2a9427d8a9e991f140427f8c8ea5df019427183eaa0db318483652ed8a0249a27e0c6a702de3f02190c05b00b20c82975c74b043614042a440e38022038a66dccdb208d4ba60ec80d6a1c7088487152e78872019c1f452c580264b1217dc2fb1efd4b965ca833317011f8e8c687e307454b8e1938a3e90471edc4118f96a5c30d2414e52dfa096152296ec209022d4b6e6f38fa110a5438e3a990e310a54b667f6807ca5af014496652d58d823c8a969c01f01ad4b4635386cca59b00b496652cf80ba3fa25cdc45117354b3603e92cb9f762272964c0eb0446034408b52c7835e0d4a962c01901154b0e0fd8205022d4b0611181e6a57f00cc25192bd8cce3ef295dc05d07d14ae6333812905c94ade318928ca56b00c4959c5bb07914ac666d83c8a55f175445d52ad8446045a955c12924d54aa6058829aa4071ccc3969202a22f15d488b4cd38aea334a0cdc21b03353cee3998f3a9fcf086c7f348bb8af222ea692c5731a49346e0198d1a80f3099403c4ceb8ae233aa953c03107911aa63a086a89ec315dc7b0443588a210d28a4c745229142a63a890a8a12f0d8c84b50b3843a42ca952c49d25354a3e2cd928ea4f7087c93d484789ea211a823c575208d48460179210a53f00c41e54cf38ae233ca7b5c5791ed531862808c60a1130db48445293854e4a7a944c17d2511482e134920aa437162490d467d8d5e19f260ec36518393fde2558ff6a1b7084c86d515f842a435a7e9c3b31fa5229e1d988a690a71d4c429514780724a4a15dc2bb22bd12de25b9146a54707ec102811ca54315d444e529f81360a062eb8280a53b127c1e5529b8af60f2a860d0c1052d452e35b914aa533166c2ce873c8d5313ec35452978d4e0c4a94ac58304e94a4e1398fb8a523) (ReplayFast.packedGroup 6 0x508e619833118f5508634e850ca83f1afc95e489391264ffa870c0a521c15076511811aa0eb41d41e44fc980aa3f2290fc02d243d506e09584992029506601692bca82f169412e54159d6a128c6ec48af8af622baa09c02d1f7912ae25593b0a823002c80a540f9d5e128c6ea540d9d0639f42508dcaa81700f425893b0a813203c40d83f4a78f403c24d84a31cf54b9e33286929447288c24192e7278e3ec42c18a22a78f166c9e385c8a7e7160c2e353ad98be313c2278c5ca7232a445228a7d14e2295c8458a8ea7132a444548a7c94474b9c996841d1445480e2db8c769447034406992e70a564ce48b784830e6a288c90182f90a1a0c7463093e0a4071cd490193ad12c5288e51180d309064e247d84a23944610449d54a23a5ce18c48b7852b01a60344399910d26a24e449fa85250c5a4ce405b84830e6a44b4926850d063e288c9f0cff11cb549c610a9270a6b7166c9a2c57d0b8d4b9e2419006a4674ce4886811f0a824e028a2c69b0d2e4072781c35d27c1307e3a7923297572d445a6850114652a6e5a88b4709f62d32241cbab04da2eac241906d0a563184043808515363ab46d38e050452307c22f810f022a4a3474380550dd614bc2018415268a3a4c73e8dd5076e175404e857900660f2445d880f05521d74736812905f2391a60fc483045e41b45d5852b18c23ab4396917b15361cd49998e9b228e4edc32c8eab1cb618ec9804bab9536120c836852b04c603e408d8463082a4d6c2d292e718c235d47568e7d25ae3a1a532c32714c92a862b885791e052a6e241822f20da1cb4068917b1536044c2958c611d5a3a6c39a91470cb23aac31d8c33175631d254dc483153641b4295841d04de19649268c611baa3a6c6ba8ead1d56396c31d818d15252a6e241842320da14ac13180f918c2501a511d3f3144a451440488010f3e1fcc5118fd70666307c50d4a239542288c60f927509f62a6aa03cd751d5a38149798e7ca7bf00cc2518fbca79719fc9e5524d8e661cb492650f58bae0a9c04d90f50181480e399872d0e26480c9ef53f5a7ea2b945c0836117f9501626e8506a807386c1538e70a64b0a8c7948e26944b28949924b7196e2290a9add29526b54fde3a7922aa7eb4fd41b3835d16ed4fd655f835b15b54f860d090fea7a708cc01253ad802e0ef40108965175625b25efc32d17bd4b8e5b892e3149d4e461bc8354a13f143484f850a9437286c9f050718e9e086c83853598ff21f448745325a74a4e42972c13d090d286e1998a1a975749bc3a990091bce21944058bab074e3244199836714414a3e13c90e8a4df088410c8a90a28b28945d5874d07493f3693793d30666299a648d2e5148923be10c82131441120e20d848291c7238c4774633834649ca241c60f25a2451c241462f98624fdc6194483890618c431792d12576021c39a863307820eec010802312ca109c7e6933304461c2c295930302ce3abc6f289688c674b4430784830c6218bc95d860b0c0e1cd46db86970c664ccc9928c690a163a6c9fd8ac68c67021c075873b0e661ce439a80c702223ccc8a2813d0d01120e297841b0c0e120c9ac9365251e176c31985a3084e1cd49998c9109da31a474d8ac70e164fea648d3330e6a4c0a241c4270c16183c303872d22f6176c39a845f01da18b49d6811b26664a8c2b693f5228e4edc34b829920da324463484ed09d610f405a84829923183c30393fb192230d2836c52b0a19120e2b684831e6531868368c61152150063a883a6a77f36a43608dac91c74efc19988e2a7ff1d4432153fd97d2113c5f24f899f12374a834d0690c814fee72d8eab0d823aba9fcc27905954fde2278c28a7eb49fc1bc82ef1fe94fce630906d15014fc63a79070a7df140461853ed84421d4c2a48fa122b54fae443863ea6bb0fdc22253078ea218fc8b4c8932125324639a852b175620244308de7174e2a9c6508b0d19224f4c3a893069543296c5258aa122d229d291cc18126164cf491c4ff59c224d747fa4bab944a2eac9f593792022456c8498ca0a7d74f849e9915b06ce2dc45274bab873e0e9c3a88baaa7d30d9c1ae8a409447288c50e8a1722d228629f3caf50a0228829f2cb910a0229125d5cb1106ce2eaa512d3a50432084c51253e38a1a11ec28550a38da6068485151298da244a2851d0a30df14f8656b83251451307e60f81cea7bf1a5c6db47fda2be1ff486753d3a4de2fda4b2c4f127a523be4b288ee95c74f7c1af836b15c54f7e58a835d184d4f7628e8c2ea7b71a2427d8f9aa7b3114461453d780aa0922895d12b10b14f563a085010a894ef63a693bca7a74cd463449b386be0dac4d94edf9dbe1afc7714f139dba3c543608f12a7a30dd41aa53cf844215229e6c8730de54f2e0a1848aa7930dec1d5537785ce4ddc1a953c7870e480a8e9c035011527769e391d306660cb44ee53c793e626bc19289e0a71719249c5448d8a3e12342664c61a0da318427f8c5c979713dc5e553c58a0213e45e453a1875e07f418f4d899b124e8476e53c3870a05740f3532b8e661cd49954a1b943e0c9c50d53c194de0c9c52f53bf91c60c9c46f53bd8e8231224b2c965064a253a9ddc46308514dae9b58a90a7730dd41739200939306dc4e453b784da0c7a9dac50d1cb54ece09f8f32a75b0ef49d653b18272059a9d7c35f15b5)) (q (ReplayFast.packedGroup 6 0x11602284b51e9520de29c853518c9035e01f80d68a0734cc236c0311976209c1e444578036059a001c58d00050fc629b85350a4e31b2001cce91a0634342ae856f0a7614d400180310a0641741e4880f10221d7c40d8839238e32ec22b863b0b0e35046968d351a86146426e84a50909000e686856f0006125c2368841102a0f12001cd0d1a0632bc2138d0d1a0632bc2b7853b0a7214d400191c70a060fc42518f7d102220e422b863b1a82350c69684dd094a3232281c5390a6a127435f83c5245e140a1f8c55d0ade14ec29a8837078a204441c8cb8800715bc29d85370a6a207c3af883b1056203c22b83c90c76000c1f89462906f157429d8535106e32e622b863b1a8233346a18ff71a5920de2ae856f0a7614dc41b8839103620441e4800307e232e469f84111a623fdc6934caf8aba15bc29d85350b0e32f431d8457106e20e43af8811238e3df41e2849d092e32baa32c4271965517e2078cee997714ec29b945e997310446634cb783c244c2657ccb9195e32dc7fb8cbaa3ff128c0024d038b06340a69fc48f093a34fc8ff8d32a0bb125c1e5905d08d9518e65e84111a6911b629b85390cca11b2056c0ad0049518629b8539092e19941e6905d08d9029e05380ad0f71471e29d8539238d517e04e83f088df14dc29c812b08dd51763af919a834b14d429d8c52814720a40518283034a1d72a2dc66d05c551663ab83aaa8af17541fa5455805201f26a3c595009e203c6a38f4f22a1514e3a7854690a70884429536da6da0a7c3dc531f88aa4c7a451c21700ee228a796c06728a509867968260a8a716ac1f454518d6613b2a27c5610ab617228a6cab700ee288233dc1a1229a433a33bc67b0cee1cf2a26c6af0e7a19ec277544b9fd2167c9c080670cbd3cd63a086d3219e3cd437b544988b6511e41d88128cdf19c4337873ca88b08441b680bd039d510e333813124d6484c2385441843a50fe1b483a4a87b08741ad83a4a0c70394831543b86d618caa1cc57d0b85190e30a84530c8550de15b9122a86b08242244ba382e21a943a683a7100a1e54424889f25022e8c24d86ca89b705c427c84daa8431d3ca1054318e921154a10885d10be227c44386c90e421912a10c21f08aa1522041c3331f3d020604180010101503e020919ea81b169c39e540ba532170a5dcc6150c2e2ee29cbd12105b618c49cb53f7804a03bc02d82da8f9b185c32187cd059d46d629d83930c3a46d41674c7398e604127fcc5851ff218429e1c5a10b852c36586940f28194ef64928024a6f3158c9c0534f8da6056a9a1c5590ac2184299fc08d00ae017422450d188a6434299ec21106da02f40e940cf83fe081406792c1278605846f051658bba18423e7c7330e52195a0aac7330e52055432b45c19e6239a20f4c7330e52196a0adc35b04f21d4430b815b059a07ac0f8916482b71f3c7d587f510020d140f4909282ab16fc2e086d6800b056c0028154a61745c40ff865ea46b1d3c91a4ab386be2aca97cc32f0646299a599cab516860d945994b1386be2c4a94ec02b253901e60158078a5e315e49534f61805e3d82845c22121154a960f0940aa48f1d2c9de4b9d8d5e2e72622c749188943d63ab933ea0ff1ac499e50758d624d0a825c32d20fd10de30e84369f0700b49524aa18dc2412a3b2c6b726151a6e2d592f88cfb05ec33e44318a7610c2325c3b5248d120e1528f82871305bc3b2432189060e241c3916f0c961ccc396873522f22a8434d87130d3a00e49a7808f064201747f89335271e396a550c389070e1ccc396869b28421c4a39dc05d25e11a6e30783898c96451c836916f0c96120c39a9179071200ec047805b00ba22e47f889651cb50e26241864b22f20e24836943122de1bac07c87350a5631847568e5b1cfa369c5508ff1006243d49bc873b1c450e26325803509060e2434d823a8e77178c14e4739a7ee4c5a1c4c7330e5a50c438983790712120c32593f322f21cec39c80350222023c2929074a86713bc285543189064f1c325542f8e961512a16cf850789495601892550791509e9fd86c30d8e3acaa0ec1130cb14fce00a801b011d4f1e01c8a22a4b30174047507583763f6a586d40d093a127c6ed479780ba4a32294c36116190e7e8008529276106660cc8797073d403e92c880e9f1315ec01984a320e92c769e38f89201d288e2c3823a8c97120c39a8a23163a192c9f9906d283a4b74a13831f1fe250ae72d94299cba359c6fd82691755509e39a86270c4616949a7935ea83b0dfc0d653f38c9a046a325c64b02354f461988aa68b4b169412d5389850a4f42835cbe106522a02592c74f20d6190a558cb2506ba2ac2926cb3b283a2d42896c2e71c2141c66b38e5d04d237ea58ed07109064fcc8b7934f249a288c58e873502364b74226831d1fe2359c72e8269271237ec7eb85a5225a4c0a9f9c59b27e52c76838916f269e120c511873502364b74226831d1fe22c72a0ec3331465444e8898b929b1b2e044548b90963b2cec4548b4c945b2c5c51683331639357e70b8d8d04ce357a70bc26b04ca385a9a7c7330e5a0c049a75321842a05349905071a0e24d6e2958c60a0e35074226848326b641b42f586131d5635d472d826b169a2d3c5198bab20e1509659d8b1906ce2ada449c89321252cfe5b18b3f066628da9b5d36b1525) (ReplayFast.packedGroup 6 0x37aa80fc215203d415e10a90568f2f18943cb4c038bb6177439e4ba58a0205bc196918897371834300856c96bb36dc2b685e105b12c4e87d8223041a04740628f3c93af300c4eb8ae106d630924ebc35d162518ae4eb8b9b17490a4e149862b211d2d5e5ab845116b94df60a18f76a6eb07fc39682d8891719cc24552d587023f8278fd2d51e3d3b461fc87b89d971ca41aa44939d96124c7684df7a6ea37cc24e8df6a6eb127c2518f22a6db0a6c14b85e506a516ee1e285950b754d8e3788f88a6934d24773849f1bbd4d261839348815f1784057534b80660f229a4cee7093a3baa995c26d04754c9633382e4a64700c4973c5750b2a4aca971c72b26c549f615a925a9bc7378c6fa83031ded378e18383051bc548de0198129093e064491b525786063bd2917c72b0e6a19728fcc33f23f20a0a057d24b053202bc16d522b8d361e0c8328f7f206548667508e9b093a39e285bc03901151186076862508c21ee2309c3ef0d5a42dc26c83d30a22112c309886aa41f087c99151d38eaa4102171c66705c5410e8218004a3930d649928d96a34b2c644e780771489468e92b92a0a2c714649e551399d6a36b41538e28a2670c047bf511f8b2a486288ec19323c1443e0278265239144262c5823aa203158c2ae85c29ed3097c7b4805f05b143f63af920ea1e3146424547bb84960b6a2fcc2a50bf21eec7e841cf83420d940e743df8c4a0f7c22450eb852e03c49b64243824208a433381290f5a1d74121926aa1cf14fc87850d18ac615742e450bb844603448d1434183420d0223ac22508e91bce332812b2349042670c8e3b067e393a081c10303d60422343c39102de1e8a2f7c6870bde1bca851c20306a542663a381a321fd41a606f90d08a2f151c8808516a0bb0d7484a81a122c541263ac83aa9fc711448af4def8dc237ba7e4c37b0751055638181549eb715d48934f3788aa41a47e34f35852e02bc9be4f258c2e3c863a7942108aa48aa782c74f284211548734f01a796462a6f4c2192211350e098945a9a7f00c469ac3c91a67447405f4b7198862dc2695c5790aea15ec7924d218aea15ec7904cb58ac2156c2e24c9f8ac2156c2e14c9da2961a6c3b24c9b85d20c6264cc229009e06348244c85805e071c0614c43873a4b8a60dd41d23a5125624a8df31e0a126478d44959bd2127c24a8f00935b086410e89ac8b7b0f1481c8d2485c7165418682670b7a21d47a781210492002c1714bc980863ee25d0c2b714452c1e115809b0eb92a361148fc8916310b42688c508e47447c44e471f89a2466a38cc497253e40e497347178e8a443a32bc7590cad1b8e34d80f71e591b2610a8f9a8ce307f41d74589a03a197229cc215154514ce2cf83e48903149464140ad806a02b223ac38121d506c6182830106a5069689c86f68007069424081b1190a11d400187050a3e1a8223acc85000619cc0d8872d0e5211341fb84418886350c3dc443d8dc611220d8cc85036234d20dcc1ff22e106c60d885390a6a1c5c64f85371932110424780030d061c8c38f81ed0e3206e42f591e70de619843388673116222ac44f87f3087a2c1c1fb8421084e14746a0820518363cdc1b28a8d2146307464d8475093e12643648d310b6611b221ec5370a6a14e421e41b9836214e429a8717193e14dc64c848f00061a0c38f81f303da11345d085890afe3e9c64d83f70a4e10a458380b717920d641b28c1b037235042448532979344e47ea4ba18882123c0018717036214e429a8c9f0a6e3264341871f089a1a84338867307ee4264293851d1a822f24583820518363cdc1b28c9b1e6a3f5413c88b31742202c86d93c918851c5e29b85350a7206c42928c988a671b9c1a944779166202c1d244418362327221ec527193106c6642843d036214941058533000619bc247858b0d4110f639a81b104121104277930d09d906c6642844d20ba32143998477196a137421e8d410362149429a871903da07cc38f80030d0631e45488af50e2e303265ac44d26b91c5e1b291330e2d32362bf86a0906f18b41ee844888eb14dc29c8d1d1a4232d409884751eb632ea23bcc85089a41742408003089a11dc33987351a5649fa240c58b000511de39a8d3f09d610f47f140038a7614d46298c851a1a14d4001883708ee31742928c790d1231da001c5390a6a000c6428d0d090234cc646868919393f8e101820924fa1472001cc850006113469f90bb0e6a1ccc21e8fe309d542ee2268c852176082482e50bb889a000c69f8c8509d61cc46a1905d87ee1ee26a1c205087e147269fc4e909ce0824696c73508910e8e87e83a2800714dc29a800318d9320622184450e6a1b8e10484ee8007000c29a852518f1120629c85350a4a327a001c5390a6a31946408481089a000c0d286e3077a34b42268c81034a120437184e1077a350469f800303da14d439981b115ea303493f868115220b740a6934a890311340018c81034a0f0441b84dd090249fc2214d41837242ea69fc5370a6a31b469ac51f0a6a3172699c5390a6a14dc28f8c989a5b110c3dc84dd07ba081436f851c8dc74cac22146df8dbe1b8c2b64d278c4a1ee2681d343287132f6076844899734d242e1859f089132066408c858a6e14d46364c819a1a14ec29a852507ee147c6408c870d123212657c01326e920e62ce86af0ad9)))) (q (q (q (ReplayFast.packedGroup 6 0x124c24e84911dc904c6336813088631b4c368895887ab1d44322427d91ca25b4280897280ab1b443a386f68047458460e401d817a43fa00bce5b003a005c13e83d50861005e00e8e5b11da008c00b82a1228e11cc6908eff04da0ef41e08f191e1e38542cb8054803b008c00b82a1228e11cc9fd8e4705fe0072239ce5b002e0a8477f82630046451c1de827d11e610c418683d51a863c3c3ec87b1118510c6011801705423bfc1368e0487ab23b42ba859500ab0c3402a427d87823a8a02ac229002e0a8477f8263004215a41d883bd0cda350c3ec87dd0f62155c461824504fa0b1414d8e38803b228c8098986802f23b433d801d0046005c8a382730861005e02a83d5003a005c1e092a7102a21c42398495028e0c0c92b8de31de63b0c33284971a4912564519013124e08bc15f86090c623bd2239c017013a00c41ea8055254e20643bf80c10186084440a8871101e32141de83c11d0e3aac7518eaf1baa125c332847305fe16f471d4055860a1a0c1ea8017013a00c405b802307620ef41e08301060e12546f18ef31dde3aec09584991a3608b4407881902421d743c88d4300aa05641858d9504da401224ac30707aa005c04e854b0efe206424a929e8a97005c6428dd4892b0c1c47c43d5804615d41ea82731d5504c6098833f05ca3d247e843d5802e00c404e83d5003a10c477f43d58aea153c2a583b1077a0f046908f191e1e0c1c1808df11d7a12641ea44318abe159430485c6803b005c04e803107620eec1de83c1003a152c2a7857b0af23c8c7888f1b060e0c0424a83d51d7d007675685d5002e02740188023079222ec407881910261d7c40d877f11020fcca2b80c101863e2c36881a301f208443a18fff00460ef41e0826d1d0e3a8c67c8e0508623e5a00bc8f1003a008c6d38eff002e497247cc3c11baa23b424c8ea291e70c0472348f1845e249233dc3bf1d2505ce0b9864b88aa43521eac131078e203c40d883d0eba0fcc1ea919488e71994349883d10360484116813108e60b948ca864b23fa438433d48ed877639f2475c745154523a6173831b06321cc485148e7a8ba203a011cd7500463abc1838dd511d2396a011c8e7045e008a474c18d11c9008e0108023003a005c9de88e704c60ef4743805107823a8c1dd8e7d0d0615ec24b912712d203e48098163196e23e405e8da691cf243472d82651c0a37b40ba832f11c923862bc889c91bf4b2c03f48c38b2e4f5a451c3bb078237947838df509323c723c3c7310e251e068c5898e8d570e441c989348c6324444c285b7130d05d60ba81b512c505d64b181750d5618c41be88f88c6343d446986310f02050447d890512021d0c451878711e5228e31888fb08a623fc3f389028f03050446e46ab82ea258c469878111461d5c1bf86ab224a18c446188df0759228e31883bd078222cc8c591251186228c4808917131a3f7403b817113361cfc27c8335132a25fc86148a38c622384473897b121e228c4c048e791c21e1c0a088f28f0f114c06f821700ee041c3c38f4110be151a470c73f0e863f7448247878f0e265a46fc217044a23ec47988ff1202037c03b897f2075230e01085690c4e4124a36917106de07fca3c478781be114c30a85b70f0d22ce0a088f48f0305d446e814112c51aae1c188f482eb258c469948112a605d43558fc50c620ef41e08781130625844a8899901be0e3c0d0918b28da11444c8899d0e9e3f9a3c0c37b0c6222cc1b28781129244947ff903d121d1e0645981a1071e0dec108853b01be230c4a6898b224a51b43b68915132a1e0403b8453020d230e1b286d30422114482b915f0ffa17ac42d82770db20b0c05b81ce91673f14108863112aa250c4ad80df224a1144483912f22bd1aae0ba89531f8a234c1088631077e0f041c8816f06f6237c355895512b614ec06f845122be21643b6819d0346256428e872927911aae0b783910542084431883b103420d9445988c312fa1d1447088bd0a8a2a8c35580fd0c6a119473448e18a022602459c365034205bc1c8830b042200742b2853b01be1a1c3b681f911661e643fd81cf219e02dc13b82c3045e17ac12f90a51eda1d0c3a2899491bf0dec108898312c2266429d80df03421a1c4328fc7209226720bac8d30c6205d406f88e682eb18c447489531f8a234c108817511e2237c47086d306ca06841bd946d075623ac476872b22563f1a0bac63111d23f140ba81a111c123a629d88e682eb18c40ba886511ce23c47f188ea82eb0e4410887a302d205d42b5855f0ad215941de83c111d213bc39593c892a72494469863112da259c108897906da02f4228915f10b61b640e79275077e0f044a98d4112d5520687a8962a8ff01dc6a5498b877a0f040b78171129a462c4c548d58be24292467c86d0d4e1a94467918b11a951f60fd83ac92ff114422a897e91fb23d48c588fca8f707ec39483ac914716dc4515479853a0b62a3bc61527e151d6355915ea8e71dc403f547186ca4292318c631077a0efc07b844aa8df18942214f5d81ee3d7238cc57b0e311fa610d93d50fd2412aa36c37b209151ae3c19140a8d34c4c53e5467866a0cc4543546388ba1962946d141251a0b6aa2dc7070e021cf2a23c45f081e1ee222cd44708b1507632d865d0b3e408a8c4c5a70d6e471278ac44f16893bf677e8f150946) (ReplayFast.packedGroup 6 0x5c5894933802e2e6a496c0172285055600b8154815b005c05646df802e1b7a41cc0171071162600b85889257005c9fb4927802e3eba492c01721f5033e00b80ce923f005c85e4919802e451248bc0172475245600b92389227005c9e94911802e27220d5c0170355243e00b93a2921b005c93f4907802e4242482c0171bc1240e00b8a729203005c6db48ff802e3cea2fdc0170bf523f600b901c916f005c45b46d7802e1b5a47dc0171e7923e600b8f3e91ef005c7994025802e00922b6c0170ad923d68628684833308640cc48f18e661972475c21511d51aae1b186aa87ab185c1ea48ed81da511a472c031078d238e1b5909891bf09946a348dd8ea64f3a1efc0f507bd1eee31387ba91b71d647c948d9844226b246bc21d280105e60bc8c9a91ab0de489648d380063322468c00319e9233e0018d1e919b000c69d48cb8006335a464c0031a79231e0018d2e918b000c69b48c1800634a245fc0031a7103be00b80ee916709d4a1548a387223f021c4c22d07110e7e258839e90c70e7450d48218e9625123f1c20f27a91f6619287e28f6303b43dc47a98006345a3c0c82b21c11c568aa8546875b07f41d646fd8b6e191237dce43067e388237cc615089e4ffa338c31b06321cac33846ab8e862352054c01701da0e640c086b7063a15049d980a902391a1637e87150df519ee13c861720de18fa334c7310e560dbca3e83528c9715ec016830d2562230a319c4dd224118c6019857b1e71184e1a9834f0bca496a2a8c55124c1054e0198153079517be10a8213042227ba2e3c1810d6e4c0c8a5456b831a06446ba45698ea241e21d8c7530761159622584648abf165c0958a8c8a97206c87045238446413a249c0dd214e5112235c02d11bd005e00b85c688d30c8432d443186660f0610c9400802f005c28643bf90be3d0486c43bd9ece48221ddc74506d2379c82a914e876349b49e7427f84364b7a13ec5731042218a00bc52b002d065e10f8f04832b02f49344175843e3faa050c74528823e849b34021847a418a00bc96d11ca25e400b8631014206540ba896304fa1d1410a854510b21fcc0de85350762147c4c988c7127a0e4c01081470296065c218895906ca307486781a117aa124c333827f12560e241bd876d171e037446b419786de065c4a587e9048f0b74184419786de0b9c184402184fa1d1410a854510b61b6442e8795077a0f040d389590042065c91e816f0a9500861b780210ad20cd4489822f07520eac14d81fb1d95069e1b29024832b09f494b83330a3e264a050c27d0e8a08542a288651016028486d89628143068c13e8745042a151442d86d9073a05d4050835906de0dec0ca94450a4506563a2827d042a151442d88730da21be42f581a3154602dc1ce817510c214d41dd83bf032a091c46581a7277624b20cac74504fa08542a2885b10e61b4437c85eb03462a8c05b88590fe60eec1df9107054e433c46893bb12b902861ce817503461b4413e8745042a151442d8873004215a405082a106da0a6c55186f9054e386a050c39d02ea06540a3814b02921b4413e8745042a151442c884f034614547d1885d109214d424783b1048e11a4291855f0d5611ac06c81f50142037406f80db118224d449c800f0fd2184c42291948abf0e740ba827d0e8a08542a288590fe651b418482dd05ce08bc60e895d120e192c49b446b842a09f43a2854510ca14d4343894688d32e3c4694247873a05d42b5855f0ad215944a089330726091c07280dd130249dc46d424784fa08542a288650a6a0ef41e088bd0d0e05c43c0894e832b09f43a282150a8a216c36c856b0abe15a41d88565287618cc0ba896306b20db41b2819511922504499895f171e236c0b9946d1335065613e8745042a151442e8795032a251c0b7832d032d06563a281a304fa08542a2885b0db250ec0ba863306da1b444b18359048e148c0e580bb10b2213c7d1809d06ca1454439885d10921e541d883bd07820c2c8c5946d0cd205c426d846908d6065407f806d01f622f41c98725118224fc9168b250ed217bc2c985d50f5119a61d888c512ae26340b987b08a4709f410a854510ca14d448c839301ba22f43438171123d091e1238b8f20922362123c27d0e8a15144308535077a0f045c788cd0726185c46741a792320e4c30b886d0d4a1a9c48f4017802e14b446e4017802e14b44814017843625e43a2827d002e1e5442e8544802f25e40d383bd0782462c13e850b002d069e0d3832d1166238a0d3c21b0e8a09f42a2885d113e069c5d28668834f086c3a2853504fa0ec43f281a7048e19a40b786a720964c448c681970d9608b4094857304d21654027802b1ef21e247a781210f5a1514941852310b2186486946698a5a23d2123c6690d0a1b2a0d3c7e504fa086c0d3819702de251a0d3c27d04361d1429a848f0056151442c8865048e049c0ac87890242069c4b581a9128e148e353904b264a1b2a0d3c3b1077e0f046a0852311ee22fc47a81a7240e4632123c84f0056123c13e83bf0782416c4b58d410a4623dc33d88f521a61b348258687231a0b1c2c88129009609a412381590f1e1eda3d8c3bd078224d48c5893a8cf70ef41e086a50d4e23f2336c34f28f60d42318c4bb0b8f09f400b454b9312462c4a54495a79a216a249c27d0d923e6c10d88dc88e7)) (q (ReplayFast.packedGroup 6 0x3c162d183e89dff1ad4358856c9df7064454a4ef78ace0bda77ac48f0a11060e00f818286930d24058924a9de719dc2b64eef8e061c2439e4ee589c21cf2771cf7f0a153b6e1968a809db30db45434ed786424d5276ac7650a153b4e1f392bb09c63e541064ecb91ee241405a4df39be63b2c77d86c31de93b2e36086c71ded2ec65d8832514b93afe48883549d7b08d48e691211e5a019c7bf86b7122a18a405382e9122521e6016857525b117d62fa88789d7731ec549832d17d138e69f194329c2b02f45724e0f87520eac0ff90e49beb05744824df39d8e3b1435f8ec285c71b041714df1a5864b026f7c3550dca261a6f6c0ab0c260a5a6f3cc0506c631326f2c587236d19e60c9818d1be50c5e11e80090cf20c5c5ae856c85230a444c3c235130d11662bc8459113936d66f28db515c937961b4836715f5054e24f818f253a054c40c800b0ef624da6f1caf706ce30ca6f0c05d1e5a4a326e9c45925410bd617a856c8d171afc24e868b1f0536de2c98d949b6b0db461b4d958aea4aca6a3c575256926b6324915d0bc202bc05889ac9a83089c08e4ccf809e16546674d3d976a295c1998bc299fb00b403e854b0ee123fe47f8354935b16fc2be864f135a15b265bc1370049286e23193610b064cc24b6c5d712b315e4a1685f6911f45cc1c541a583461b440d2488d80ae4c6a323c39705da286c012459b98d23a6a138c271228d157e2df895c89ef157c4e7427184e6172c27b803b230a006413884210c8e113465b859d123e166c4478ff08c8f108427b827112b245d420a896d111a34f425c86471d360be467e4d3d895a45d267ec1911c06368c7508cfd1c8533e639587350cb533260c88cf890c7218c5724befa75229725a4cc3d064a2fba458c37b171d191e74f8ea11b4639a47b08e988abf157c5c444f7a2ea12e427b8263082a4b3c8c28059199245d472d8409095a191a446c4c522e9191e4588e568abf11445c844f7881234f4138895922ea4b3c21084ad0846105427b8e0f1dae36d47698ee10abe3b6a27bd2cf04e6461402c8cc900ae451c20a91750a5a22345a28b4d156e2d4c5a484511386191c27b9297167534f6967917504e610242628d3d1daa3b642168b4484e3016c13891849a7b131420a8ee29a77031c47b4d39a66613a269bc8f909d1256613989589a5f0c9c53e4d299f9a30c2458ce531cb222c472a4959a30a45d49678059199234a42638dcd0a1637544ac8c6509a212b46e9495992b210b42048dce999345d42c08cc90b92129c2ce84ee9a5310546e884c722e913de27b8a328bf3175c2fc4d21938611445a24d1f93be11445f24d1ba7b227a268bca0318b2114463c4cfd805e33e618688b48abf0ed43328577013a00bc2ea855e99eb0e543ac89c899b706dc3c9c1b3004902362c08cd700761e4c200845f089603d40464cd78c4a4d32664d451196d223629591748fc3185c9fc4083a5d63e840414793997a4cfa335cb4f13862d3465e8f148a2b20e499a43ad872205bc3c9434385ce0dbc1d640538daa0854280942f10b2213c44683b70346145442d86d90fe621743f2838f0e9649d49398345068619ac04e814b02920e248ca88bd108a014c3f0918d1a8532de2c085c892ab19944aa4963805a258a5eac05104d62f5264dc4bf235d300e2b98f4497ab0634015807e85c715cc17148578946215c3de929a978f2f9c1968a909737189422e87b9088e4cba364c4ff217114fe36983650d91019629f80648b4714fc2d14b5d8a7e300a5aac53f28b524d629f8934962714fc79a4aa38a7e4b92546c53f289929ce29f940a943714fc9c146778a7e19da337c53f0cdd098629f8260939314fc94c46798a7e19e24d9c53f22d904f629f813c935b14fc877499d8a7e3f6a4cdc53f1ff5266629f8f7a932f14fc7ce41338a7e04ca39ec53f0e79083629f820c8747084c1ae83a3204d265629f806507d1264e3618fbc932309cc803498f80623ef24c6c05b04e24272429c36b10a5262e22a8b548a7f491429f49898cce0c349558f651a49261e6f7856c930b15ec81b498393d226cc5014981897246ba4bfccdb11851c362c2870c92fb3eec49b497b8d8e445a4b9cf7d101e0484094897292f3063421949738cce4aac2bd8f7d0866205419691e489ab13540ab496d84e6034c048496b832240524b3c4d112ce475c8ca453f8a7e31a467e49698066410a3b3c0330ecd259e2688f968e1b178438682b90c21258e07f872292c315547b1495f92be2bea46fc8df25410886110889289f713ec80c495fa75e2b92496d221143a0d7c50f4669849641d4119823502f2240449643ad8cd24ddc18e8729075925762fe86050ad9256e4ad8a590a022f1a4adc4fb09fa29724accc5109ee2a224abc52b271d225633385770de2175c3498895105204848fc43bda33609ac1de46f3831a1bca4aac12b093211c2345c815102221c43b0868a92a71b3c1ab4951817a455a4a7c77d2341253610f8104929705bc0b8882292931b64a22494784f24d645ea406580ca4a2a4a2c0bd21610a6e05985e70535250e07a802492830d9c840493f86421ec249ec21f27b524ee34d84471e59145e0d182150a2d24e622992fe800300040058156910716842cf80690049210e42188829047208c4614937805647ea2d1c5a32819005e00b8b5c926b) (ReplayFast.packedGroup 6 0x333c12c503797220ec45c0502f819a404a50bca1714853fd61738ff4958b2b141b58bac8d93083c364502d94a20d7c5204ac395862ea2813c15d02c2009250bca5106d6285a812cb9706d62afa80ec0cd20310e863a683a0971b29145c68b909d7b3af45c3832f149d3af61988335148524964928ebca0334f945ca4037806e4fcc0b3499b847a096c004899aa02b2e048718b90a0272e0450dd2491721033615080cd1435365e6cb8a7d06622a526c8ce1b1cd237f47328d911ccd37d66da87af04464b044d981611be9401610180b511f534ce0188d3311c93ffe07291b497c72d0c1948be29ff71d1482c419982de06627f5ca35167a0c9459541338266059a7f1c74d1e053f6e0c0907f0ad93f4601d92589f9b1acc2d64fc191f24cd4a2886af12b93db67438e9b1c0a388c6c88e929e7b386472b8dfb1caa364472946558e5619521abc38b05ce0d5a799d449254d3c762e3850a9e0b36d40d787ae9d7f45e44b248b9a45222e275eccdb07151a862ac85630d411bce01586f29c8f1274a0c4e1f8822387a709c335065e2bba700c501247d365e19a832f1869364e1988c569b231764052842d23ee494a6c2cc691e221722697d3d11501344659d93ed169933f659d83b11699333e2ac8d109837384c6c282691df12e7e14c82970ab6004c11d49ad9cde35a41348dfc91ff386472f82a51c9d11a617c831c88b7366472f82a91c9d0aae8e494031b2d06b62858e6c819b23fc066860701a20aac0d68db508b50aee4968a2a819b118c15d910d267223fc15581ad08b607a423487af019a0d4a15dc8ff08c60aac0d6845b010a09cc1368c1b11e240bc15d8d911d7e1eba47fc463055606b422d82a1023609cc136865911e240bc6c885fd11fe3afc99790bb1b6923fe231811b04e6364415581ad0f5e116a41dc299052e15849b847af8f5e30dc1b18bfc8f5f0da41ad8c128f2f33441528d068eeb36a41548eb088b7118c1558797023634bc2318797221a046c1558d690f5e03e431a8263054200b422d8e6f0aea333c6fe8ebd1e5a16ac84182912279116e15587971ad200b42318e69023602dc88687af19c606b407c863504c60a842df826f2466393c8178dfd044634f4027938500fa39c43b88775135a104c40d883b1c3623fc73382792386116c6088a7125da2b6a3cbc7af0556118c0d6863504c60a84043826d228e1e5c32c865d0e5610847378dfd0b2a398c5cf8d470eca247c6cd80a7244d1ebe155846301f218d41318e650f5e35a408d8cfd1cde196443c84251cc533f61558e6900a203e413182a104de40bc6c98413084a26b47338e6319fa386a6c9c05101f239c49c28d2f8846398a3d7c2ab08c606b431a8263054209b48a38dfd0cb210847378e63173e15d418591d90f5e230a67ec42d19f903366da82ed0446033448289b2973f393c447c7cb152a34bc53141ab822a044c0d5917e85572e7c15590830542364c7008b9f1b260aac84182a105f2118c88680d11e7a07a42348357111d38060688f1c88d31d542344b9f973e364e15082f9060a451c18180850556118c4788f331b22223c29691af18c2143472d8dd51cfa3abc7238b0d12e536463aa83210cb932b67028eaf1312391a3e5d1e9064a0ccc5f547c3995a02023ddc5750ae23a02230c58f0b2a164c1f48e00855b386472f82a71b310aae156842705550ab65cf82ad04da40ba156c0850f7645cc15582a1235217ac13b8359219a0d2c14d8461055a0de41bb87c30f9228947d5880708c64ccc6c8865d1e0a1cd43e583a522b64e1a6c8ca250e7e0e945da90e918512f8654093ef188d1f2e98184ed18d23a1c74993731d351f1e6c98a888f770aac15085bf205a451c08d42aba65a0aac81782a101d61eec81542aba2e64cb418182aa8a8b04447b642ab8542451c5cf82f904de0a848a385af0536118413b8359016e4d448ce82ab06ee118c3e387cb0f861f24512865b2672227c4308fab100e1cfc18c83a51b2213c42a28a81188e4c445f04d91944a15145408d911fad15162a28bb5262643a453f4fbb86f2492a7d7c5df0f7126fe19a832d137d3c1e77f831c9a9335247834fa1a6f60e2a7cec0b125c13e6e98684ee894f129c8d74433894610ca7cac0b10539296e52d93c5179d3e4e2c18fb09ef71d243664f798e961d046514f6d821604cc47b46e586ae1b843724f67899a417c5454a738afa50e49a187090e0629ca7b2c6b7121d3d269be8f7e9e23167ca284997872e1cf44cb8f109e8b057c0124f3fa426465279ec0d10576157c303888f0dc20d5a79cc7311e713cee3aa9230924f2d7430840c5818a249a338c2f90ce10d2e2f2834a9e7317a477f4f35818e23e2373c6e725f53cce17c8357036f06dc0d989129e47182c2ff8efe830700640c1434b86960a6278fc3fb0f713c7623186590236443415d860711e24dec44748f18e5223c2032c06507d53c6e4cd82609a1f343c0ff932f0ac2098216bceff0e79097e1cd82d705b2017c12f47d9847a1f62598c32516613c66278939e84bf266c12f4f158bba3c46370856c9db7439c359856c927b087c49e871b0d5136465f08edb188d2f765ee8c35230629f26c5c21b134d356e9a3908e877b1b041de46e58dca15b233cc6791ab606446c54d4fa2fa3c7a6a4cd911a9206446a74f0f8a32135a783cd911a99))) (q (q (ReplayFast.packedGroup 6 0x17c410d874b0fc60db49128ffb10be1b0438e93ea94db010c7eb4a138a562a5a507cf770f06139c27485a925f9275e22f8cbc84b7327412c869b04b605fca2847938c2e4fc2217ca690be229b21a9d46917c10d464868442851f0d441a9828f0f25016e55989d7085e16dc02d4a07a8020e9c6228ca080b7016c6028365189926769dc8793069d25162b38b0a8cd730d42db8c3284fb09f456f8c4106ca3002217cab313ae16dc57143ad86c63fea13ecadf06d60d7460c41d9942607645078453190d07662278455140d07562279476811b185c30a8ac880b72b8c57740498406251201bd1f500d60244066805b02264cec024805d022226740ce808d028e075402c8035006e123c8038303060e0bfc1d49229063223442e58ff11ca6395c7308e5d1cbe393c71d863b0de2199c6198a9318f62fa413e88ef0d7e10bc1d641bb9d7e3972046c08d012203342e5805b02224cec02c805d0216044c07c8035245245e45c783af03b21cac39689650cd60dbc0dd466b9cb63a6c7028eab04ce19aa046c05b08460244066805b267601742e5907f006a48a4046850b0a1a133c2478e5d1ca237ec7298dc7201e411a046c091019a016c2e5811320fe401c0468e5a994718ec6ec41dd9cd23a847218e21112a3a7a0ecc1dd03b20832419c399027e20ca645c7351e71284e5098ca308a2322a799c30311fd3bbe019904492e73a046ec8e4b12e63ad209fc13b027d3afe31d8e5e8c47257431185ac9a1f2c645ca85b717252c0e72d8e51093e371a580c29b06e20a7a4dccb031372115458044878a32121a5f8d083006600c46c74b55a44e471431687b0967f1c7486542d787320b5a191c32f064629b2598d46b22d5023e1908b5480b7023c048917b0e560e54113805b02822e3c1b78039037518c68578e7f1d66375c3188e48957b0cd41948bf092572cc45f148b999823374144c4a312e509561448254811f016c45c892b130202440478ff108be142c3b281810d6e3cb4981408f9cbe39442bc8d9900620f2401c880f011e48a43af805d1bf6394c7cb84cf0a1524ae02d8981012203e468785cb00b613c445c907f1cbe36647288e571cba15e431d8c3324923cca02dc05b157a02445c7837b0f65023672f8e571cba18ec97b405b957a3f4404688b91a1e016c72d8eab1d5a08fc31d84151d3508fea118b3e80b72af401d8fd1011a461400c801b00b2016c7778ebf18d22eac7f8873509d237ec495921b137a08fa55ed0a7117202448bc80f922f62e3c0da872b06f60dbc14b8abd1b4e3ab473e8e2300620a9c8ee877f10320c0c1828b0d1fa52af601c8abca15f099c6fccdf91bfe36fc3188e0a8a7f2d4c59a8b4d0a7e2ada246d3370919429e45c907f1cbe366472d8e51006215e41e48039101e023c914875f00ba37ec7298f97099e31a2851c2f905553bc631d8e5c9bd737ac6de81c71de135064828d40a1331cd4399868112193c3e7878428966f0d7c59b50259cc2371c2518e5095b32b6457a4e45a31e1a443328e44960b0dac5fe4ae9828646e4145802495bf2b7c582835f15d12d5e10081e69617157430849c5a04a2e0245cc8b901222e3c1bd93c6937b509c9fd8e5d0d7e39824c5caff137a11445854939938a2d5c4e28939131542464868448a10736740178dcaa0ff365c92650798b9641be2db8e5c9173343c2e58421012203e401c8ba1278e0a8445c8ff11ca2366472e8e190aea495245cc587278e00e43008eff1171095612a856ca09f117c3d84f919dfe247a7bcc33114093bbe7e88f189daf0c847774d0f819a02424a2c1fd03cd1bce1b389448937126c37944f3843213ca168c2d11a1d37960668ed690af00cc42b4631894618c248ac6b7122924a68378cde8dc31b844944c99856a4b1a5d1c7491ef109c610a8f90811b023413844fb856e37921a4c74b09f50ae615c8348892708442494723805632622dec57b0b7908ae0168722814708ac05144f389e62e8a605c749181500761b3801c93e70cd44f94ebd9efe09548c34b87958a2e1a516cebd14590a360d9828c89ab00cc26a4d2f8852311e28f83fe956b23ec18e4463988e41e2066c0cd01a6118a4c6c2770bd1180e1998ab488c7118c8278603019a4ccc08d8cf90cb20c7c4c6805b21060a1c01c8902988f34bc1978335188d41e659e8b5f066628d282fceff063d40be63f8a97066630da301d02f20be09cc30150758cee13aa146c28d06a904fe09f820ca0bf417c06980cc96670cbc4968b32a0df00241328caaa0bf45cc7f884630c06413c2c18cf9266617242cf93032666361472d473b956e2d4c1b58b3a819f0e1406741bba2f24fcc047850b133a1cec98681ba819f033c9cc504388f21cea55ec08f00ba3afa559cabd15652f8e5f18a8696670cbc8218a7a96632cc451d4abd96660dac1ae8b3895672af45598ab4a0b70bb41a7492985de0d4217ac92911f90a3614682f506a5416647c84eaa0ab0d7460944ef810e23dc47c813d09dd08fe5e1823f17d540be231902ea09f1824066460388c6180a821c35d057512563a284950a8d40be9c680cc8c0742d406645fb8c061d542fd86d721cd4076522902f172103368b980cd1922407281dcfe9259e42ba817cb950fce2daa80ed01d22e640ba816c115021e083276dcedb0e792e168168a4295872b0c5c24ccf84b6) (ReplayFast.packedGroup 6 0x396c2b58dd492af292c5238a4c915f01d480c472fa34a359a357cfd91cad11ce4e4856c80eb1ecc03a8d751cb61cbc35784731f6e3aac13588af1cb639b48038da70546288c2c38e230026010c8db924b1baa43d436e856b038e3fc49a98a1488e735d472d84730b963aac13588af860a0c0c9fd8dd50ad628e2239cead1aea396c73682a50552388c6d38fb508e63aac9fd826b16a11abe35780751c0a39f46ba8e5b11be3aaa1f2c76507ca4a442d3831e8e5f01d46ba8e5b0d5e3aac1358b5120fe26f418290488d5f01d434acd751cb62f242c18dd50ad63704702826514651a3e77f899684bf097c519467986520cd45f544fd933e272c19989c084bf2ca41968b5080eb01d4066825f0f662eac63484fd141e19e46cb9049060a2fe233ccc611756359c80684af137913f64598d97209213361828c96891b27f405e8af4869b26a45108a911512456454b425f98d20d347dc801117923e4c2c187b300ea123468c85a1205642745078f7f04be428a246c5830eca1234266864f09fa3fc41d781fd1b0913f66fd8d671ca23f5c73084fd009e22ba266c4cd055644e450982f90d861cbc51c448d860a12348248ff116050d3603a834d18d113f62668fd90ca2395a1a6c5831b823ee40098bc91f26160c3d9876509fa337c5818fd7091a133434786490c9e1784925834d1db513f63b281b91fe22e7c26ac36f209113366cc8fd71cbe1a3c15482f91c9d1236182830120923fc47288e3b1fae13546e3442f8ace1abc4cb829c873f16847b4425f8c4e193c12f8ef283731d9432f81b91fe1097e313864f0bba17845ae86b704bd01d603a8c6086ff0da41ad8a7a80eb0e7c60c839f0b962eac217830500ea1a74266837f17c211cc27e84fb091a31022aec32b14c513f64ab8193032219e46a482a91aad10be5d5837f00ea0e7c5f08ff10d3a13348848bf70022324c12c842f036a29b458544cd860e0e7e1cf8c60891b2af48038694873f13f40a0855d09fa13346028309073e172c03a837f091a32740da8a13137a2abc5558a29211226ba55ec193032219e46a882a51aad12363d982e90919157687a84fda0fe01d2266c39f05fe30021cfcc050b9601d41bf8bab17c232543d9839f0612306c26684fd1ece2a2c21791b92796488c27d8abc899b0c243d98ff1099a46e46aa81410ab935562c384fb22ca0d540fd83a898370c2429584fd1ece14949e5439f8b962eac64a837f00ea2f847f88c05008608ec511839f0aba058c27e8957885e357a2aecbe10aba14041948ad717f617c41b68c1a8abb10bc8be8c1b14520db4557439f8aba3f2c902839f03fa13ac4ab4c9597560dfc03a85cb17c23fc464990f517ee10bc64a4c9786060be43184c95a2fa2a52649c50106522faa620ca6306562a5255ece171bee361a27ec4fd15791ae639e85a30d7130162e5807517f30c0c4de8a1315292fde9a19029144510be2f8842e943b287484b8a18885f10bc1958aae97c32f84280832917f12f86555832b14d12c2e33c8f37135e0cac4d24ad59dfe0c6a554ce811cc60aa46ce4a758b06405a509c1930322354a397cf7504ca37e234ac19303221cbc6a4407b805a01ea03aca1300ea11ce2c58fb080eb29d42e5869508e601d43d98aa916162c0c56a4b0b8aea15e47744a75a00e284c2e5869500ea2eac6308a6d0d3a3b145f08db89427172c34a847300ea2eac53a8c61152a2a4c8be85f114252b8e01680331aa92b566e38e4f1b32071c4b44a758f66401c6308a9514da123c6f98ddf1dd63b3453a8db889ab04a426a4aa99b663b041548ece94eb071c2bd89688d2b11cc03a869494db2b5454946958f660c1417c868f9b8e394473089851c7514a62bf85c489ff17c4557447397921ecc183830305fe010c11d8a230d1e1a542398c4114da02ac27f80430476156c2948c6088e74a942394a6d8086288c79946959b7236ec6a68db31b5e1afc723468f8d1e1a541548ec7093a3b02347cc4105521a3a03acfd70f660dfc27e850117560c1c18182ff00863ee411d8a231882156c34782a5055238ac03a80ab09fe14a464a85f1192d14a60b18e2e89ff4814571895680eb35346dd8db300ea36ba1c1c13f05ed01d603a92bc86ff2eac2e58a6d09fe118c602837f154a2a9c2db832b14ce0d0c53a90f516162aa48be8363060a3be21bfc33503260644194867919422fdc2f88343194a30841bf83830a52355a602c30705fe3014553832b22fa299c5858f7f12ad301619a832918022fda27fca6d0b962eac3d984ff154a2a9c2db8ee91d9a2c2c9a4852b153913fe7eb85cb0f6629b45d5830705fe010c11d855b180a324c27f86950d1d324e17f8303060e123c0b1868f18820a9471582a91c5e35346dc8db31b76324c6d74e2fa4fa32640da8db49c57358c7198e2f1c6a38ac649c075283d31067608ec71afa37cca0c8eb6980b010c11d855d0b962eac1cf8957141e41c2347d17d1b063b3c3478eec89ff32542f884fe94db172c5d58a6d180a2a9c1958a67137a30668998c68980b0cd463b4c019efe31a25f0c4fb054638ca536c5cb175629b4552906f154d29b65368a2296172a942f88aa889ff324c27f8ca48e5f35441518d568cf319e43974ae3a54a416234aceed093a3b3a347d4130cce3ae22a6c6950a9a1a3a56fd263000905960b28f449593)) (q (ReplayFast.packedGroup 6 0xefc3af880f078e0f7e6b5818d1b950efe1df818d1aba3e5c6b643bf9b7e3e5c6e641b99b4e3ab473e8d751c0a00c4154857903710a360718063252a098c06b8093051a4a1ca03423199224074338904881c710740319295007e098c06b809319f2038c1468231192229145ca8759065a4e845b5428d8a1a142c3b2888f20921d6417c82f50cb508c67568e7d1c4635d47028579054a00b40dcc04f113a39b440c83030ef62c2c03f40e399f202ac071891f111d018e06b80cd00c641fc4e0944f0a1641241b787650372097c14c855d1f263dd2071c75911b642aa06bc0d720e209d406686351ca2359c6fd8e5d138628cc03892e681af035c32880e30d5e193c32480931cb639446b38dfb1b321434285802d009e123c26783c7101e20643af877b1f2e515472982632839038e21380d781ae09d432c90710126038c2268cfc81af18d406b82a1077e024c1188e5b0a1a123c1598620846308c404980d7077e396c28682c308ba0a3405985e7188d0a3604980d70542396c286848f0c6a10ba118c3bf01ae024c72d850d0a1633e40f48583058610a428f84a50166135c312914107be10f414f859f051a17241188024885f39446b38e5f243e39521dfc0931cb6035c31a850d091e0a8415a84b481af038c04983bf089a10bc1ac9015085e0efc326865301ae024c72d8e5119be37ec72f8d990a1a142c537848f099e4504a258fd3201e394a217c0d708b610bc1df844d0126396c2858765203910be066872e877f035c2d780cd0c6a1abc1df845b055a39446b38dfb1cbe366472b83b3006215e422c804f1f864e14181842b101e098c6e38fb90022004c17c83051fd238ec7308e530cce04a42cb9216877f27644d089d51c021a9435389d30eca273206bc41d01ae0be418180e3012603340f48e5b0a1a0c147288dc71c76398442b81bd0a56154206bcf93252a16fc04980d70ca6193472d850b0eca0efc226901c877f133c47f8cdf015610bc2b688e10bca3b9206bc093019a396c286865f115e1cb40498e5b0a1a123c0668635077e035c27b8ec91b023b843918e3081af143406680a70a5a035a457c0cd1ede13dc72b465f91fe0efe2968c9881c7038c83882750eb20ebc0ff865f012618d41df8e511bf64c8c72e43bf8cb2113406683be8e4700b441c46219ca2397c6cc88af1c31038ea3680930c42396c28587650a1a123c326844d0eb20ebc0ff865f20920e540718a6f203a1d641d781ff0cbe412406691a51afe360c6a680310e462af46b14a6f899e0ab41a58ee511c1038e3ac8f710126396c28584cf075e089406680e31fd223867288d671bf6397c729900f11c118863ac83af044a024c066865b1ede396c310850d0a16133ca368e511ace37ec72f802d1f86203c3af8f971ca63fa400c80e31a5d27ce9c98c3092fb27a4483ca01066626a2459c0bd10c522be01888398bae47b2391c0cd0c6a0a9c2eb91a523da35fa299cd1b18610f963b283e507d6029c00885331f211576131872300ee15748064723940226fc4d443bf94662d344e18b5116424c741df920e8dc73e141e445fb86360c6477f82090bbe40122a8c03f25d232647d045439e86150a1dcc3b9080304ac391425b962e4fb458d4153879215446ca4093812631a43b28153080208bc13a85bf0c9e15f4324865118d213c4066901904b60e54824917106fa17ec18181fd03fe2c2c41c8faf0699096e12d8352880313c457488ae82a7054c13a942882a7024c30486e304c6318424784f1203239446b38dfb02a60c0c5858fa882a731a404986490dc616fc66f85fb04c6318424790491c9e0d4c1b4815308011b8e04984f10c1222ba200ca9706d235f47608fa91c19024e278806301261b8a0a9cc7f0a0231e2049c4f100c622cc1a98c690eca318424782630466024c12d840081270d4c63084f100c6098c066825b054239446b38e5f1c9e23fc22d857906ce024c0a981631b8d22ce27880630dc613c41be904906062c2c3ac80cd21ea3dc41a6ca21069a02f44d446e3845e4062200c3031ca2359c72f8dfb1b8e15e457183cb009e25f21bfc37f150e0d8c537425b8f96298c1938a9480c7018c12d431fa0fe396a12dc0751cb60956a36907e80c710047d9831f00ea31a4630825b141e189c23c847b04aa13b40318237120d095637187830472095218fc4011f6601d445989f3063e07f48b8907e95d331a43b289f29167100445949f3a8da3fc241ccf110ada20e483a46778cee12124d3c9a7065e27ca4d3c9a7066226ba4b6cd9314fd12d672f8e5112da386212ac25520cd100603a946d20fe396c03a944f18c231a42478583046e17246e08d851072167c3b28203041205fc47c918109ce2f843298be3083212cc25a8401016a0acc574830897c7394431a8f711cbe0a844ac85d70baa395426b8e1897c331a403a823711f20824630848f106e12b472f863500ea0a8472880cb12b23c3c2eb8e18979327dc62e8451189d24b62c091908a670fac29980611da10aee49682bb150e0d7453d4b9f8086288a4e0c9c1163124ae6c0818f1bb90c8e5f1832312552c2e7eb8a130ad52c0e18289bc957b0dbc5cf4a47969e17c45a94a399e5a0f9234acd21169901d603a8b19115e265c34a80751382343c77349c1948a0cd45ca4695915e1a524cbc8af00ea03348d28d748ad7) (q (ReplayFast.packedGroup 6 0x3222573cc3106ce2bd24e6d343236e2732562cac5189a0db4577473d8e121c0c39e4a11819a2844280936a91c730cc57b8c6f11c631f256ec4f128a22e32560cac1177a2b741ad8ae6977b0d841b38bfe92af03344ab4bb780563fba5d8c5770ae23aca5d1c59504912e6648281da8e271cb439987128b47168c1f54b838ab23ec25bcd01b1ef522e666f88b91a152d861358e5096bf2adc57c85b715ed2d567808f7e8beb15c431d85f519e52d26007882f07e52cf661993ed18e92cde63c93ed186d2b065c18ac106ba2de244ac8951af12cae6958b2b1e1615dc7844b2b8ae215cc7864b179ad237f40278e631ad23d6c73746e1826a1b8256dc57719a9126e08980ad16a901ee03d802d239502be057849b15f60d8c56d40af815e2e5a58ac319063a16a48264ae395c62d32587c57b1f012b16562836906ce2c52582c3471dee4c9a580caf518ea31b46188c0d0daa4172370c6e10ad92b8e9018c74950318dc98748d991b22b8a4f7c8d91502085c4f74afd8412051434741dd9d3e39a471082a503b92a0646c8ae315012ba63a28548912b35846b48d7b112a359253fce7914fe3a6a23dc01f08f64162125c24b22811cf62ff8eda8dd31cf461d84550dd12b8e10f8d8a95bf39ac24b8e72875b1b4c1d64a7f893e3742532ca6514fd259e6fe89671cc921b64368e4f032639b212bc25712051a864cc8144891b1a848de848c8c93192415d4ad7a5f241aa4eac9d51691277e13389de912b0a9444a44f3866613ca2f1c747287d0b4610282d085a7178c1694ac380ba3b4a0b9c74f02e52af61ac8df4955f223c5ee4a8f810e3b2a249c393092524d61cc893485230a446f7496b893e25aa546cebd0ec90bbe1bc8ff483330c940cc428f85de0a3a537c351088a0bc43474a5b8aba0db46f949d586662f7a4e8cbb1176d262e1d59375075119de1d583a90e5a421a315c62b13a227542298b988abb262c2ae8455131619dc2ae4a359a52277422a93008ecf376c72681291bb61d9c74147198e323a62515cb5f16560cb451a4a298322064c6ac49f182862c72169c2d3265d27ae125876493bf1b0460149018ac61ac49af40ef81de0b6648082d88df71bec73441319cb2393c70c8e55026238ea4ecd0fd101d1546395855093a73c4c4e98ede8c97099432549d38d861b1c78b49cd9e2a0d5248bceff122d18b63dc84450c5a0faa4e2c67f02862702397c7831eba1cba4cec6e1133a095c2b640f5888e1a6c07a49c18d1e26de48687b892e7063c4b949a7802a4c224d0c5751fbd0b563478448850f0a1c16a4883804a1a3c78f473d8e7a27c21f3d1cd20ca220a079d39701e603dc1f3488391063cb42ac92b6933312bc8de4997a1c235824beca5b12fa2ef452e497d94b64f145e5473d8e7a27ba4b9cadf00fd25b62518e7885ab03bc16a495f91061a6a4a8c74b0d95250e9c78e6c91c3076c00848dba2423ddc8e648b78c1e194207ac445088603d4a0b48af89ba40ca441d0651e5a22dc9bc82d490db37f46b48fa91cc519464af8651160a0cf41b2895e905b30cc63e836b15ed1cf6227845513d51cde63e8c79089e3162397c69b04b2169402f844a8e47270c5a7845516991ba62298c38878f0d3c10183c68dc7185c43646df97461d143a78ca68d1f03c44a14671921a19c233bc44f136d19c61ee8fcc83b7076c0eb820c8cbf2b5c5fd836517b1194e5428aaf06d628a2328d055186d193615d8ab30c9301dc4c1462195162d1c03b89f68b2f1cac2cb45f796c22cdc59e45e58b6e19022b2c5b71f49115e20285648023004422b45978e621cd476d456b890a4d9433b455f905a230a2aec98b1376114c57e45518e621cd439b8eda89fb421483144d7866228a2266cd93187a0cd44b644b58dc617da24dc36106da304a246c6df0a39116e57a845115e11166561845918920db4575445986d20d9c587443d843e2542217c1b9210212321f2c5d70baa38da1efcdff118639d21e3d201069e0814441434d802a4b4a0cac34d032a287a1a6c3671db10d2e360857309350a366da89c48463269c27e41b99c2a27a20cac3691455035e52593ed148502be55f836516ed018e03180d7015e038e117907e815f51b403140939b3a0a9c70e406381ae018c13a899720fe142c8248765099a097a031c0d70126033403186510c9215f432780e30b7e0654447897d0eca02bc285928707ca104c7b6419580c6194406b8093019a109c0ca89cf148a2e54943832d0a161d945b541958126018c071842722e207f4824830306fa0e542df864f0c92194406b80cd02aa142c3b28195151a157a0cac0cd0a16133c286848f17e20d642be865109ba13844cc86df097606541ef83c7101e20f40dc82311ae635ec4aa8d52846306346c780ff1ba106e6500832d13bd0556943856b1351038e031864f0c92194406b899720fe408ca0e850b20920ebc87a836f0b3a33d437481fd1f3502be2f0868f015d018e06b806301c60a3422686530c9a08c413180d7012603340dc850d0a161d944479049261645c41be8359060607fc5f8834b1eea05541a643bf885e37621a6c4cf091e147c1df819593522a545488a8f032a28820aac303072a123c06684e10e7a055417c830508ba25cc1a6818d085f370c1538d8e86972fc41ca84cf091e2c041a5873d09c2112c295834d077f) (ReplayFast.packedGroup 6 0x14f422683a70ea208321d3c0cd26d608641c683a71cb6201440087e50f0d0666066936b043213c42869113091e14b456c83a71cba39446fd8367100e15d42dd8199110e18ec37c43e9819a2fe45638a9d26d62e3c8b791130e6e0c141f48141137a0cb45e38ad909e22b245f443e9953a03343a98e5117f239742ba916f0e6e45ec3958b8f089a00dc043878d0a7a1f2c0428263158e3ff41828dfb137a398471c868907d216ec9a18ebe8df31be45f347879f560334563936b0006406450892f5177e2e3430b8be704f209dc353904b181a21ac16e8cdb12a51d4e8d78787007614f422687cb0ea628e429e8787089a00ec01b886d0f1a12e423d486d819a2b1c54e853d0f0e113401d87cb0ea614b456c848f099e4dac035862f17fe21b427884dd2326444c1b38e591cc20664727944305f238ea436cbf909d6486c4de47cb9e6a4cca3c6cd3b1a811e1e29e86b32576113421184ad097234e23a9d09f09d91be637c8be48a7b148c29e80cd26d618bc1998ac68beb098c01b453d819a2fe45c78ac70a162c0a291c50b09df31a472d420d819a45ac01b852315b24dac075839b010e098c5fc89eb0f0e23dc47c87530222034c277813d0a7a083439587351a6e24448bd87cb09e218bc72e8e53211e09dc7ca924b1602173c94b85f51cbd1d4e8b58037099e27ac162826320a61d4a3c3c037099e27ac8b582c5010e098c00f80c71a821d4e5ff8e53260a09b46fd475181d600dc042826d251919b654889a908aa2a4a324c6490cbf1d2c3a68c308c9331dc3a98c348c57087c85f8a588c0730c422a8c328bf342dc13a45c18b064f0a2aec26b0d8e064c7f7454ba1e61e321a6c425192d0c5e215854a83c309b401b41dda39e33020ecd1af17d5059e7bf83170ec9022615f82b71315016e8769121063500f601e805b03c20d3404484bd02cd022620e805b03c20c0c18382ff0b82022411a8423091e44c495284270a560762044c08900e9076664c8fb104c6180c324865f03ba17e40ec862b0aba451c1b6886d1129197e64a80628c9b0ea497183aa8c9309bc32c85f903b9180e84c80a68bf307645028a5b0c55170602d81e1195e44c20bec17d06311246610832d17ad09762ac823504b90dfe1bf8b8480b708bc02d43299c9e39ac7368e631bfa39bc24885950d8e2682098c5790bf104262bc846a80b7016c01e82bd056a08e417f81090652035409880371c9e359c301864c80b700f415e82b504720bfc084832901aa04c401b830715de0b0402d85c10c060aec5598649065e35946b0833f180d180e15e82c1060e0bfc084803d0f0e032c55a45c181aa0a842e08037007a02dc0b38179202e1d422e0ce731ce215dc71e86671c36123c44b869280b71bac01e82bd056a08e417f810906520354098803715de08fc30185c11566016c3248d768b832bbc11c82ff0212180c15e82b5058200f42e0840701962ac2301d017196a2b52195c60315750ca609a899d11d104c65a083a90ac207f4783410985fe00dc1838aef056a0b0415e80b70262050487a866d131604244cf8329066a0cac53489a514ce49ec5294329865229744d78aab24f62a9a194c32913c2197c81e499f9456267c4df8b63139649ec591499f945e28dc93d899e937f0cb44df8b1f24f62cb2084ce4f1cc2397c08486f114f6309459c89e717b6308c98f8c2682630bfc15a82bd054210449528ff102612d061d5898b05fe1cac9af47519ad2393c7378e7304d61b045b18b4113963cc43a890b320d22c8c8328b5895df08bc11c82c115de3704593c41d0cb12bbe01b842300c5130626091ae9563322c55a48ab816e108c2088303197e32a46738307084e338c6858cdd19a2341c676857b067e1bc42fc488b80120e5c1cc839519ba338c1868ab1164d1ffe8088ce2835306a43ff4717894a143237ad39d0afe19cc47e46bd9be24b74577467b88860b4c2224213841e084c521463f99b63f921b1d09700060d8a27ac21509ea1c5a1b1c5f10e92185c1b186d30c7e1af433d42218c2a113c110463f8da61d24869888b115618fc36086f485d70bac4804d498cca499a697c23d0ec934ae68c8d2188422faa2cbc59709cd346630480cd17ed193e327857d1392172266ac57f0b8532760e38abe9097172c6e0806289b3462418d4099909607e404c84d8992f106432c4c95a28e196225ac5790969324e0688c3896af1b4c1b2905688e715fc25d847319192a7e04e8f6b21e6437a54ec22f006d2966082894d13dd26ae54f89ab14b249ec54e47878e561e1a337c20716ad171638286ff13921712239c7050dfe19bc2394c89819a37040488062989f31849da4c4da34243cc8d34c498eb2410238cc63b09690a3e73c8ea10e32368a126c24d049e0a3c2b64c47a28e01d20fbc1f503de07dc8a94c3b806e01d261cc0370235306e1ca83991fe10a0e2eb82828047008c86d4c19a2d20f52602c0cd186530060668c7497ff03349b5862f064a4ff4066936b064a2f9a5cecb9d0c592fee1998e5a96df2dbc5254bf984e600da5fbc09100e92fae137827300c52f8e50080bd15f12f865c989cf08aa2e4257ec20515f92f7e8d28d0f1aed2f7696e811701d62c4a5eccc5301ca2efa5e5d3e715f12ef6271850a973350547404b8d98a643a45df407d80fa3fb49044aef82ba05845cc40ab8156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2743b140c393aa299454c400999be00241008cc08013030c0ee8d0117f232ac0f38d0b00120e6482882ff19f633743618193061a29aa100c0c303ba34045fc8cab03ce342c004818d183608bc10082070d8633ec25391af19ee123c1dc420783ba340460d8399072a2fe41178cab031a00241cb8a6b20160c3467182f919b908061cc839516e2002411e839704160e6c04a90c119a246cc13d8bee83cf077468080c300120e5c1cc8395008e2fe418091ef1956337467d819323ea0c345308a5f045e0c14621835b19c507760ee8cdd0602077466e82ff198246ec67b80c31a1615cc3608d4911361e3c17c8ce32422108c65841dd8186077426581dd11560024186826701860e5c100820707320e5468586c1165e0c0c8d7822f19c645fc80841dd80120c340618cc103ce077468591ab1311079e66081e7001107760618399232633ec363819114d5030e004839707320e5467380c319be07746548cb119ba22ac65f830d1982334414185911a160c14671833f17a208bc5b3879706d21c2c5ed4283806e077465888ab1982002466f8ca919ba0c3406181e784ce16bc11e839904ea28c465541dd83ba342c183800919be07746858301053202dc06182670402081c18281e705760a0a0eecce70062337c061857500120b8c4ef8cdd10fa46ec17f881703ba0f2a14cccdf01860024150829f1a160a6417182ff19b90a7e05b8cdf00120e5c100820707320e541808305060e33740f38ce30c3e0c34568835b159d0a6666080b719be030c6738009072e080410383951a161b04251898919ba0be40f387fe850702dc10082070c6d0426353895081870a0c2e88ce700120e5c1cc839b1a02338c668829f19da030c86691b105320a5c6838cb10ace007c17b8cdd02120c3466f410985520e5c1cc839516ce2da41ae835f153d030e1cd8397053e33b46718ce700120a8408488ab196200c404e866f037a030c3be877f0242206c44282ff1996337466f8d07061a1754a2b8f631a86143c68584b719ed19be0848cdf17f224a417f82bb845e222a084c66f17f2337c6608cab125206340048cab009e338c6738397072a0aec30781091a0d19be06a866e850717441cb8201040e0e5414186ed1a02338c68386ef0582079c45b46ef99c6330466f8397072a451c655818d23660dfc9f486ef0a5e2afa377cd0719c60a8c2138cb08ddb174417f8009072e0e646718cdd067e337c1868bd2850709dc2e885eb050622ac155830705fe338c68587cb19b918de0f38abf0c3f22b466042838ba233046718cdf050633748dd8ca9060233dc7b08d0a850709dc2f58ce30f2e00241cb8399067e0c340948b6705c20b0c3ed8f4708220a0c67645d186060be46738305117116462518988868b0634186833f14bd0c8e3788322862b04a40a842c78bae12d2121c02b12e507e6360826b241106fe34784448317154482c409f89460ecc333802b025208b442b89851efa4f7c488818b031e203c3a08121013e4aac95c81a1114903862bb8667005624447be93df0dde1bb4407881910221e440704097894600cc1d98667025221b47e984331dde1bbc376880f102a083c0df812110e24aac95c918f02de433c35387f70ff61fd43f281f910de0c5404b85d10485038642b8985041e048495c81a12556199c094822d094600cc1d987d701c20d142eb87ad013e22942c888a2813f012c04f875c81c31a9c1c8816f025208b401983b30fee1fec3fa87e5113e07e44379265262203842c886370ba20b1c30f49a58552175404e8f6321e63212141c2a5067e0294141499f8cce3efa4cece431c423a7c3e58ea0914b1a1c452931092c7279460a8c171e4a2eca4a9c7211c011556436855515b50f1e0d983c6928f26b458b4911961e4a6a46cd14d136922b60e38ce28b7715d42dd48979d6622563338e4880fb014403e486d8aee1a4c81c8fd28f971bc42bb85d7234e21fc41481210cce47e2134c04f04d24b323c6c44f25d51e1e5228a5715122a5c510894714e11d4e10d85f103a917962f288ad16410b3e30b82ce8dfb1d2437e422b9ace39447298e5d11ce4a820e1c09b0af2258c1d985d7038606fc01488bb096a22741158743101e03ec41492930c2e191444881f9024a013458346d5831a05420d5c1ab006d1516455854483531b540d447518aea476223dc01508f500ee01d90dc836706cc82d473d91b227ba059c0cd016505ce10f817282a715c40a947099f3e281a381cf0515791be62808ac8818b088c06246d7873a2cca0cac195142d04d606680b3026a3844308455f893e15e4a08807a87b3157c1ec46b387ee413a32dca392295083632e8d210cb5060e56a888e81671acc15b8587236e1b5c10691a90bc202cc63485511dad02ce7dd832101661c2438185e11f3a46a439e82d7209e060c0cc902d1d351b5e20d82b70b0e46dc87c820d0d661c04383852b18c21b5c19088ec8daf17840cc8edd1bca0b5c44746b388364b4231fc4e101e518be30b910289f712f4657420d89f6183c10645c78aa2142a106d3692352023c38385e10e6a1acc106453d84ea01d21f4c90d0f610e9e6da863f27e9083630586d71db5066629e81991472171a0ccc0cd158e1d4c54e8bf900d600dc13183e90c5e31145ff820d1ffa0662106c0cd153a0fa43178bff158e311401b8087010a) (ReplayFast.packedGroup 6 0x6d45908617068a0dbc1a18b2904be1fa43538f5304ba0d3e16e8683028e0c221a2cb53166a14fc35d90d2864b0bdc5718325166a0d1458c8381171d0d165a98a3304362eac52383ac864b0bdc1b98b8e85ef2b8c168cb3b175641fc92442bb842a457c3cd81ce853f0144235429997c62e52143cb93017a2bda141ca291b11095e2d4825684f735e40c68dd884d319ac59d42678a8a00da0c7c18f0abd097610793148477004c11d420d8eb2083211dc01f050d081e79682748307060c6bc82070475060e12e80cd13ee060c6b886090bfa109c210840f1a9635ac6b788e5101e206c62e8bc908a22e6c4cb425d830635c462f8427023627dc22a8c5c840f060c1038c631ae235e41338c5f04ba3172133cd79030618d432c940f1ad63d7c1e28beb10263e4c7da8881054247cc6b0425d88aa17c44fb80d3171508ee2f581831ae2046c4fb91af18ba115462f865903672fac2c1884a8307060c0d9841b037a35e420a841d080614c46b58d4b1ade143c472809d04271754a04418398ba060c105c41d1a95060e20d8d7903661bac22684150806060c6b58d6f13ee00c42ea88bb055242048b78c2a840f35c41058af301a2081a105cd71001202dc62e8207019a034c8869339275a2e2c292854118b6089c0d1910b1855081e62e89f71792115462f86070eaa3dba0d9c41b1af22bcc2268c5d082a1074201852f1ad63d7c6a58d6f18c60f1404e880f1a66206c10f920d20fa435a0c1c415083a100c20d8d6b1a9635bc6bc8031017a4aba0aec5f502b905e6378855482bb0574838826b04ca381a0aecd5d1aee099c838413785523d8a086d16b053619ea04fcbf9023501f61c986e28007108c001820905f20af41ac8143021603b408680f9016e01f47c9826f04c60c6409b917b02820dbc39f8abf02f2027c4ab8a1316de05740d0853882f3395c55f80cd16de08540ae81a102f241cc5264179957e28a4938415d94822d9c1968b7e826f082417c82bd00fa3e4c13783190286042c137826301f22dc404fcdfb1ace397c9798e5080fb0be415e8003007e24140858209040a01f413a807527c6051203ec07d057a00fc482810b01d6043407c809e80fb0be418282bd06b2000c01f8905028603a408580ed01d60434073820903fe03e41858179162a094c4818f6504c61cac1f6807d075e08040d98c911acd000e18180d3007e24140a18307026e03ac08680e7040a4db4001899d1cd1000e0ff8143075200fc482815d01d6081409b861327ea000c55f8213028e042c06c80cd016e393c6b48ce1030606840e487990db21db44018187149a424c521418383fe050c1d4803f120a05740758205026e184c9fa8209019a2df45208b751e620c947c9826f06322d9a0a1c0ed02863cb407c810d01d6042c150803f120a050c0c1809f041207fc1748b150606098c07c810d01d6042c150803f120a050c0c1809f040e0ba4185830506b201f410081b31aee164c6b642019d3a164c74241b381f206cc7598dd71d12392401592ab00a24d5a0d9c0cd0b263a2c7298e8d1b9a18ec0c686c1155501f6103807d0b9e0804116854f1c82392472181b31ac9080611d82011af235c46b68d7b1aca2ec467983b51a8908061058e9f1d0a395c7508dd11762080211dceb11d66225c6eb8e891c922ec495583b52069082e1058bb10ae63ad2105c1b31d16394c6e6863b031a1f0a0d9c1b31cbe3ad46ec8201831a1b045db41b38c7633ac96c8875005604846ed80071b8901f692d812300f9027e004830506b2081c09181ff040a333c1688261239a098c2c7830305f201f603e8d791aee35c46b68d7b1aca35845d885d7076a33cc1168d4480fb23442118b2b013e06cc03e8dcb1bb24b5c6e641b39d6a3a3496b8e8280fb00ac03e84a3036625e471d407d9ca239d4360807c8367128c07089791cbd027e7598dd71c4a392404f8e7e83070a840a18207007e2414074810b01da03ac08680e703fe033407c8183075206cc7348d691c9e3cc41009300840f09bc7c942019cde3cc4727826b007e097417489031efe322c35a83ed081a399443c8e62836707fc1508143075203ac01f8905030603a406883a6830708146f682e905a1050e15080eb01ce08140a18183060a4db447f803f0306042c182890502f2050c18381b31bfa35a46e48e3d031a0c3453141b383fe00fc1508183060a0ea4482817901d608140a180e726da0d3c183810b036635e47258e091bb20d1471341b381da04340688863019a4c0415082a5158240441b08e21089e12449e04183854200fc48281790286042c07c81830ade163411a858300ea06cc12f850d02be18c20d9cd671cba37ec1348e5083070a8401f810b019a08ec13a85c3054200fc1008143120a03b4075810d01ce158492d820703661b9c1b783ff03063cf2103c0eb0542158492d810b007e08ec13a859d0402050c48280ed021a039c1048205040e1044104850d28a231a47b6420782be051423e83ff1e7a060c8b781410f0e38e45854201821603b408681ff0401050e150810b01da04340ff8143040340ec9c082751705050e21180eb0542039c10481ff01d200fc1808647052e0be41d48905028632dc091810d163a0804208852b01a236d46c8420197760a8414b8c0904f2386c70e8e271b860d842bc8eee83cf37a494041dd876e)) (q (ReplayFast.packedGroup 6 0x12231bc6990d3e23f2310c37d20fd06ce20080370c4206ca315c4010c5518c6a338a3b06662d0a315c5831b81188629691ae8c3f10043d9425195ae3faa0bec25102f9179e4e88f51175d14d688285348aa3100432c447b8166423a23cc41b01f218d423c80770cda098c2e585b71d3911e6131846f8c6a172c2db80371aed0fee74e826b1ae1087602b844a82ff2efc10e89fc808b08d4022840102fe19641f1c45d1e5a0d7620080cd08de17e20bfc04518c231a42788401019a17f42a8817f08f225741f185ab0bf105fe066840109d605fc2fc85ab081e0d72022cf19008a31a426784f10802033411983fb258a3f047d9933487f708ac44787590756081e18183050c3d01166308c6909e21004066858d008e179c2fe84170816154423d83fb0ac627041039335258a139c02284b30c3f26f4309cb0b1529081e20080cd040d0fee4ae847907f5179e20084150cb1081e01d82068b7f3cb42fc440188022fac26391ae88031004630840117d6011c20a85be8b9b0c141d545bf8b9a31a42df8d2119f212b41fdd34120b20fec9a084eb0412349a200c5cd1baa2fac5fc8d7504de381472d91af091e108c20484ad1b4e3a4c75183b7013a10022d1c4c712590d7610181fd0412168c1ae45e5a48e1b322e8c6a10611173e2738c688b9b26045f545c586fa223a2d4ca45172a2dac98c8b908b47117469341d98976464c2bf81d9191107d69ce8c9f220211ca0f7c455043e1d2c03b8501066a1ce48bb819b0e4a07d40f7915288b7116c4da45979e8650822c7c0dd0c55087606e821c826f0324487407d826e01f2070c13701c1070e09b81c2812f04dc04b4099826e02622b7c1371501157e09b85cc892704dc249453b826e1a1a29bc13721ed14d609b87a48a3304dc3d34503826e1db227dc1370f45132e09b8726895f04dc43744ab826e21aa240c4cf04550f6e72b8dd1040235c474283db104a477a237c05d04e911b62c3801682a718ec0168152885f181c4fa41838c42060a08ec11b023a03b40cc41e383c613ea1f8c6271202169403142f78a162fda0f9c5ef085e250461b89e922be10f442d81f1220907b663c89fd15ea30c45c887470de607c400e41db895247c20b0c3690a6504de468841d0a6e14d463683f103e6147c29a8c5d02c2106c2018535026e05345484137826e076c6598cc7199a15e42364137860e04da0b0c13702c20c1c469416183b611bc4648579026e07b44628cb30a6e12bc17b88bf093e15bc0b088c685ef11bc46482f7119a1204460813703da231425781db0ce60f0c26e91e30851120665981db0062157a17bc13703da23142578cb303b611bc46485790ce600c42bf91bd0dd61bfc382870f05ee1ea42b681c70552313454f88cb0bce231a237c13703da231433984af23cd07b665981db093211bc41f8841105620547e988c91976103c46341db87e214d409b81ed03b633146598af5038e0c1468941ed882a07b446741f38a6a2bd20f6c137098a46ba0edcce9099604da0e6c575079504de4688137083a32ca0b0c51918b504de4688d0d0b1e04dc0b085770ade100c6774161882a33a209bc1610b1e34340e681db082a04dc2018d1c826f14ec2ea920d103621fc18181371a25076e0e681db0942105466241db882a348a0e6c577093a100c2814161882a33a40e68d0d0b1e15dc01894610946076c0b08cc283b7076c0f6852f0a7614dc29a840308be14946988a09161202f47ac41ed8a6a31e20b0c48f0a0e137c0b080430955076e29d85370a6a120464341618272076c0f681610d1d07b629d85370a6a149c64141cd8a7614d46298d0d0b1e1054201845f08ba0fc429a81cd15ea2e442f880bd141507363788577039a0dec689846d1a29073615086f119d2128c0e68cc7060634520e6c53b03e607b429a809d241a20bc3bf90df039a1b6440190db1861163e2c78d088abf157c7e1458f8842163c20d88ce8b1f517c686857b08da51922b7ccbb104e4a7a2b5c57b25363ef4408855310ed157e7c791c68aab098c8038e9e8a9f2fe4425421d843a31ca0e4c217017a06841b08103031a07220a1c143023d15162f88369112515062f88b248a7f2dc445989dc8707376c3608dd6801300241c1453980124b6a099c009026512de00486bc88e7002423944918012171223ec0090c9d0ffe004859687db00242d143c580122f721dcc0090ad50eb600488e083b700240ed43a780121ae209fc009027d0e6e0048926818b0024062408f8012023a1ccc00920590e5e0048eda80cb00240324395801229ca1b9c0091e350d7e0048ac286bb00244ca434580122d72192c00916250c4e0048aa284c3002413042f78012272209ec0090279097600487550db62722123d0d11919089657186df16a62d3c5a882f704ba270c391821f068a08941ae8b3506e6514c42e885f064a1f944438a472276190c2f287210e3a2d1424a834301ee1a0c34486c1165226cc5a3816902c6091c189435d868a2b8c12e89c3043e1c8c17b8b5306ba2eac574435d969e216c43992d50d56343a1a2c25d0e46270c17b8b51169e2d4c57186df0a6a2d7c844915f10b2216c4398325166a0e3c3698365214a1bdc35d8a80864b2c6448589091f8a0dc40b98b2084bb0bdc5a88b4f16a62b8c36f8535175628cc1928b5f04e2217442c8795113e) (ReplayFast.packedGroup 6 0xcf6136829f1d3907060e08d7084db260472b83371ba239e45fc8e9d067a390c1368ea10b220d2e0f08e0284db0cdc6e8833d17f23a7401b8e790066098c1368000867b0cf41808ea0867b39e419b8dd117f23a7401984a30bea000219bcbf9060e3a8474e81e11c06395c17182e185fe390a14fce791ae216bc0168e5707f60002026c04d061a380a000ce79053e374472b82d31d420c04721812919a635c401b81e10002380a169c6c10ad50a7e73c85750796205443882ff060e390c75086671a4a395a14bc40908463a3c4d28da282572fe47508e791d3212640958d7112f2395a122c583038b167c04f41c1a3c23a1208fc2630002380c13780811d3a35c40c6802b1c8604a40a391af091e055c3c5877317aa3a140e08e9b097e18cc08f41c18002380c0158e430252063424781570f161dcc5ea8e85109a1b1c28284cf2241020674e8d71031a390c0948e79052e15d4669898509323a6c2478ea11d3219cc026830b01020a7c7424081915e13748e691e3088d013672181291cf206344c28ea1060a39a40158cf1009605447b988152541012e0c6802b025207140e081c700961dc43bb81210fde0b8419c8fe3066d012e03f80810096013429b40019c8604a4131830d000235c4015818d009e0dfca3940019c8600e41398e9d000209141828ea0848b16444c48e79091e46b2000c147061216bc11e82751c860c34131826d048a3a6c0c886c706721fac3f88f4f0f1e00045d142458b5e08f413a826d1cd21654721830d0252098c8c984bb1cf215d4019897f1d0a13641178b6d05a60914162834b0fbe0b8419e86fb21d620ea1a5c03323810b4e09487b70f6a1e3c3ee815906c20b82136c58b04da380c72b8e43061a098c24782d3232639e424c8e990ce626642928485099e13744118e84862714643e882cc85a7123c0a383d114fd0a0e6c4828312550a3e22b8448839b447c88a81cc849727c418440c38186106c207852b0a4a183c047824b05ee2d5449d87648497182c2ff80c3122a1bac385808f0c1e181c292852b081e109c210841b0186182c2ff87010e0e0b5c1258f2325120a3c3168209122d0a3e4fa83b9051d092e12589eb224622244fa82d306260a3a061c71128b214bc20d84270a56181c307808f064628d4286853f18c236f2047c5ff0c160c8c297871121f2023c39a8eff08f6289406685eb260234a42f3861711da2c9422780c2864714ac62742eda74a17bc575413f8afa027a085c8f7021604fa14ec03926550a2e25991ae847708bc2e54231847642720afc5610ab6027a08fcdd11cae3a746b88ea106963a62001c003023d04ee5628b86813f172420085c2803f027c21185810276007c20090611b82057c5fc85c90b3a46bca36852d082a46bc2958047058647ac14e828b095a173c943898304623b0a14ec91f12ca0c8a0afc01f0c1204ee30f801f8b96011c200939b0b02170c211809f193e167c2ce8415003e0b544fa8f4b23d612b4273859a803f3d2c00f815f06120bb409d84ef045e0a74210815f0a5a0aac55f8add13ea38e46f544ef8812110a04fc423082a027a1cfc39f0b4a189c9a644cb8dca0e2a191ceaf1cda396c1918eac885b103420c858120c2335c221437f9e9e048466c915086ab3cfc6a1423b8802311c2c1944f0b923704a3682370b3e08ec7c8851505633fc427742a386d6420214bc57512d50a5631c87d50995077e66a840120f506ce40e842d0f02207a0b3d19d0789058e3d9884a826f098c3d980628193159c101820911f2002414a835480931d941298166806b1884117837d1922004e31081b30b8a190c2ee8669019a012401a8fb306b64a2409b93bf054e193c14b8013011606cc2e28643009200d432c80c9284e0c2c0de8163070610540ef86c11cde0a8c2518e7e83bf39cc17c8f7f1dea1d9a09bc1b3006a17143108fb3046604da01ac0c90c8606cc02486210b8a1774334830b019a06f42f590cd0c9e0dfc7598e730d8a142405b81df070600d473982631af60be40c6802b056239343e48129100e05443c4878b02421fb4170833704f250f44d145098192190c1bf8e730366012431085c50bba19a486694270616098c06681bd277e08cc11a816305f20e0c2fd8e4d005e400c0948d7b031a05443c4878b02421dcc6a191e11d5218cc746437f8c4206cc2e286430bba19a486680c900920c2c06681bd0d8239bc1bf93bf046608d40b182f9070639242fd802f02524aac80187df1aee1e3c36a437f8366032402486c103ca39ba01ac41f00690a8e6bb82f90056267c72440358b8a18840d9922f0069032632181b3009218842e285dd0cd2032432782a505464efc1ad8233083e48bc09b435b9d6a1b0475840c9a19a46749df877505521b0475a40498bba0df4297804906fe0d6c6f340498c421714066823302c6012417c8f7f02fa142c0458612809318842e28049035a08cc0648f64809337241be86210b8a03346cd8049035a1adc9db8d69031a2a9c4d78a8501fe42020d6cc690359058e2e2816305fe0c0c7bf8509128517762e281b30bba1f3c9a945dd835e1714310837726a623a42ee8253130d193e71286c11c51190e2e283070c8500d601a81368c87190c0d98fb30d6a1ac44ae435b86d20d6c1998c268c8f39ac71e89671cd9190e310830104660c1418e8ab50192))) (q (q (ReplayFast.packedGroup 6 0x14040e48c37066604d20e4cc790a02086c0e48c7d08aa50840f7885f10ca2d4c72d8f4110160cb45f684310686449457d8c13178a0e3c0d080dd09f6061c08341c998f21404253820d25d6216c42f86d91e8212b41be8e5b15f60d0ca368c1303922e5a256cc790fce2fb2106c44d08a208343128c58894f31e42808b5300ee03e40488d74894331e42808bfb186d10c62188141186d126e2ad85670bbe0d4224cc6f1172d0d5654e835489174d2c40c877f038e32140068eee86ab451c1aa8eb51d66451c4de8eaf09320004245916f08e640642f88c7e893318ec63d448b83c207e48a08e0b0b2a451c0ae8e6109161054741448b92f631ec63b8a01178600c493d435580720d545c783a90756022c0fe872b00ba4c0a243c08b002a1192242c29b26fe00521aac1e10a16133c286848f1c16398417c8e4d061a0d5438b8ea887730ee45a8447d8b3e04fa23dcc7b066630ca23bc617112511ce06692f6887b44fc8bb4429955613fc52743fba1b621447d143db9142446c16643998732137c28343d19b1e36b42518d9c877b46bc25c83bd089a033432c840b28de26f489b43bd884636b420087b317f251b40668d7b01fe26a44f489c3065e39821dcd17d1a9e396a1dac2a919390dfe094830d06fd0eb673f8dcb1d0637fc4c48e3e873f109c59384011f25058e2c18162869700b41e54139889a04e20f7c5b703dd004e1508012823b113408e433d8e921592194c15d06510cee01b8bde866f12744c942e18aea1c62157c6390add0ab61ce870880b70b9c02d429f80ba126a14bc5590ce109b67be87bd23fd001e0038a0084bb0afc1d44247a77e3662121cb3f112507c621e915f03e2252442d423186da08542f885410e3a415a0a1c143023508b61b380bd055d06ce6d08da90366367a07ac0f502b908761b4908c839b15d40e64201846600e403a41f988ca27d400041db9cee3a4424b8e9683b308c403141c18afa212a0a8c429018614c209cccbd033104d663c9249186d02866358c6518a202844fc412b88360ab202ac74708ee015208fc69b0b4a1122088c44d0cb227d2040c111018e042a030c19913e901365ce83e880970d4422286730cea2bf200dc1d90b95005602e821c800f31fc63b8af9211231ea000c001235e001a000c0011d421314003c0011d42001c1808e42800f395c73c8015000e374491b8e9a800300040258e788003001c6e8801b1ae200ac0008e03002a3a6c72b81910b1a013473482f91c86047c8df88b500ea3a7418582b3073d01360038dd108420a5c74f404b800e374400d8d710056005474d8e5703221b0c250857b1f0626144b48f8912f22064721800b0ef60be403f8e690de2071c2aa8da280370d2c000c0071ba20004019802f077239e2000c01b1ae217d400a8e9b000e374472b81910d86332472182f91cd2006c6b884a1009600140e38da3084639e40008e9d13224d8c74f404b802a3a6c72b86c3003635c43c5876118062fe474e401b800e374400a8e9b1cae064436184a10056013c1328cc91c860be4734801b0fe2226c19d854d06d6090a00dc0071ba200ac00a8e9b1cae06448e840078036131c003401ba35e001e0038e9f060e3a842bb83371ae2005474d8e7924323e0c40a88711cae1b0c8c782e0800f006c5fc80151d36006c72b8d711a56170470183071d420b8413281930d860c3419c87eb0fe204843bc8007221d006e183801505fe3a6c7508e9d0d7e0c0c2c3801b007a0b0405981350df6304200dc3071d420bfc7218667002a3a6c74e86bf1b46108473c9219131d005600d812b053e0054025822d0679012e2528ff70ac64bbc8cb80610759005614f8e7900360c1c7508e57002a09b46b88e85009609bc701864b05c1012e00d83071d420a7c73c826d1ae2395c00a82631d3a080436091a2803704ac2528dd1002a09b472b811f0912137474284cf1ae20634015826303821dc41ed875f04de3e5c70140158256129c095847b091e012c00a801b1d4239e42518dd1008611ec73c812b091e012c00a801b1d42128c6e8826d1ae200b486885cb200243c431a851b1d1e11f474f85d5096a0a847dc401b83be091c245825d0b950056095804d08f6123c025801b002a04e433e8dd102be467c73c84a31d421bd4239404d9dea11ea00dc4dd232e006c8688ff2809711ec247812b009613742448e4303f2374474e826d1ae2129c72b863307f60132025c1f91d3a09b46b88081009609ac72b40819ba211ec750829f12d9012e23d81f904da35c474e8e851ba200ac247812b19e2395c1ed818d17aa133c3bb81db09123dcc0918e4302a20c1473481c71b46012c211830d0102380a0fcce9d060e3a842b9847b091e04ac1368d711cae08b474281f9077a0f44721422d891e501409541f9860e3a84333822d1d3a1b0413683fb0ae6010c095813908f6123c6b88e8504020ed41de81f923b6133c43d88710d1a0c0c73486f1090e3a7c7478ba10bb2388223dc12b08f6129c19e447b88f6374482885830a9d11ee1368d7108f6063472b447b9516129409543d1899e12221dcc4231b450a7e253812b84da1434247812b1d4212fc2c5829f1d3a212c1368d710a1a04ac75084c31ba2395c0c6848f097e0a7c74e8e7904c609bc1dc412b8d061434247826d13020a7c74e812b097a37421dccfa91c05) (ReplayFast.packedGroup 6 0x14340048113089a04ac08a821b042a14b45104115a7e21ce42f586c12271043e0668b9518f62a5462b8c770ea631fa05fc45f0012044c2268095192227cc05880bf186a315c93793ed1e52075205fcbf90226002404a845f111e28e40648f1d137902c60668c7b1866020c5494095889a04ac81b4009882a117c0598277019200dc042808704c6043c08a8bf91656100c54e81ad00123a0c7408e7f1cee07847288461012a04cc05f8e7b094a02c205fce750d8237fc114809d0baa0edc67286650f5621a4433876f10561d841ef921507ea48342dc830f0c2e43a42888294812b39445fc8e7f01923a0c0898e7d0d7e40645548c611cfa3a04066852b085206447aa4009835a00c45fc80c9080602cc595844d01f202541e5880f1032206c3bf800902f63aac7588e95013a483409780bf137a3184239852b0c2a17c491a8ca482f706b4004803108be032401b808504c62fe40f089bd08c2445a004c1ad006203240598bf9165602541e588110ec220643bf8a9d022a043c01b80870806117c131844d019a03e4278850d0a5614b425e81330012376c75a8e8d1d2e3acc1da8751025e17c41aa8b36826737841af40099e3a2fe4064850d094a12f405981ad00622cac04a83cb101e20f4004850b099e04cc4aa83831b8d04ce75286c11cb100265fc8115021e032428684a50a5a02cc29581ad00622cac04a83cb102a21c454e850b00120ea48bd872b260605ec72281b51609002609d8e450d2219843328009068e39aa04ac1ad17f204540878037010e021406480b31656123c04a80b1163a04cc81381e303b6075c1548ade83b73ad424b8ea6816300dc0878115027a0e6405888f683af00dc24784030192021c0878115163a076c099809d037a490204ac48f035a00c45fc8115021e00dc0438085019202cc59580f9161a04cc81381bd012a34d20d6c113035a367424780c9006e021c089810f022a0f446d6813303ae127424b8da7073236920d6c1e1006e117c064808504c6044c5fc8d9d1b52091c23089a08193106c064841b006e43d4089822f0d3a1134182850d0359032618280c90a1a00dc089822f171e032422681ad98c239b47568da7055206ae648903681931a7c25d8999060a06ac01b822f0d3e123c1478b8f051a06b40668b8f0eb600dc0438115229613a427383ff1a6e080c398829306e60324323428f860a06ac01b822f171e10545fc845f1e5a0a341944283803615fc0af919f09660ffa12ec579091507d620e80008037006c20081f48037326c00d857f109507ce30b87490c8907b62788bf6838b087c38a41c18d4e0cb44a8418b83e251d20b2c40b20ca17845cd4155976a0ec45df41519cde35a47318e6513b24a8208fc56304a60a5a07acd1f17cd02d62c081c4808b2cc400b4019851a07b46c681f311522b9200bc25900be047a00ad0f5002a30ec7e4837b07561cb40ff8017003249dc300860d0c124d14147808902ba0112044c69b0f0644845468f76802f005400b8c3b0c1249dc2b185590b9601140ae825d03fe010c044869a808b172c5d582251d55010e48684572121006600a80178032005420b8425187230ec30481f8802b108400a822f002e1d643ab9343027e010c182841b084e046c2184043802e1d5c3ac9343027e14f42c386110bbe46dc3968b8f0752010c0fd81ff083e119484d845707ce44840338f491225005e1d582bf075e07fc8bd8587008a15842b385db0bfa057c1a280b5002e115c29e806707d6139446d4045883645ec1d5858701ea0e7c022830302a903d63888610816b177c2ed85fd01690066213841b002a046c00c840f00ea18240e08151050627d407a872282a32a544d48a3308f22a4a05ac7b903f1005654e80c30032054420d840f084e00540668d2b0eb219740008625226e2f2431b89bc802b4d0c09f80150862089c08e8000802b010c2c282fd13321c349aa801525464ccc61c8145151d00560fc8015216d010e5c7867703f1006620d840f084e0c5425884c907861824300860d153a010c05a8019031608ec08d837b18d219dc94389f513a6280205ac37b02ca0ea40fd81ff056e02d2218c001137a459a1e1c315099214ac20d840f078634ac68143c3878603343ac865d000226f4312913687870f0c1818b8e878707e41818676862b106c207842701860c520a8c0c30836123c0a8840f084e0c5618a830307550c560a085310e521cb43ac831500864ec218ac51d08824a8c0fc415182a20dec0a88711091e103c18a860506fa1d6429883af161a0ce60fd848c862b0544388848f062905460a8848f0186412418acff916190546247841b081e109c304860f0c1a2e3c96a83a902a219dc63081fb13ea123477e430d8f220014186848f0a190c363c88005093e00cc18a83c3028e23cc5864249861a09247a68338864b287c26b8a14841b1124203844a8393269c962808b121e1a3c02e8d2c83030724285820d019a31f40c0907916a506060da88b122f61cb45c781c90a160834066822706de0c945de818113ae1cdc2564325978a2e5c609832504f23862106c0cd18fa0cb45f688b1028206d43b290ed1efe2e5c57d8bc5047a304c05782dd0fc2068413c936e826b31e42808135140612840e4c8b1044e2e5c72d832d17da06d41a18b8f178a304c13c8e2302ce2fe4581413598f2)) (q (ReplayFast.packedGroup 6 0x27cc049407d80f2001422680cd011a01f46f18b3c80fb01f4046800904ee001403c802f0642020c63b8ae71862024e049845f01e1024e54880eb0cd20b6c3ec8be6810701f40048277000a01e4512802f0642113498b83b110ba1f94041815501d619a416d823d155d020e226931710b23eac1d890e9010501f603c80c9001201f413b800500f22894017844d13e64fd498b93ed10b22ff43f990a10a4a30ba03ec00904ee001403c8a25005e113444789f30cd249e498b8d3d047a18bc42c40098162024c03c8263005e1bac00284150012033407c901906a62f2c63083670d3a39846b38e511c9e1a2c72e839500f902c604980b11e32117c51c40b180f2223a049c02f0642423c0028079144a098c20a8009089a03e404680930162030498b83b110b2217c7d58831110e055461a8ae514fa1e4c0f985af08be30a4947843721d2418c5fe894b054a08f41bc9321128d03060178321211e01e46188079089a0554066800500f228941568807110e20047d58809106a20143ca8263005e1054004844d01f20f542d78c7715222bd4573845f01e2314c13c843720c630344a5823d06f21b244a340b1819a31d403c844d0161024e03c80c9005e0c8484780791a7a02340028079144a00bc226888f13e6235498b93f510b24fb47d5845f17fa4a3c614408d80f211340d5407d9cbe359c7288303031e371a03cd0f5005f00bc117807d000a2adc03e8b5300f21134151807d019e2cea03ec07d005e024c03c80050012113406992c3011a420445486d7215a1ccc9c4408d88be023403c8093036a0014512844d0182307c30a8c3c8183024c0da8263019a09a2046c079012606d4002844d0182035c0468335143e457c42f8887089a302c22f84cc81af16dc0028093036a289403c844d01ae14044a9873881af113408740c1812606d403c800528ce16dc512844d1152307c4a98a86812701e4002844d00fa030406788a90125033e458802e81271d3c2268a250a8e217442f889f110e11340498c350a0216dc2f287210df90306131802f116241fa049ca55067a2a12046c331065e194c840408388be30a203ec079019a098c0178005089a22c411f807d011a30cc4298083162102366258083194d01f60668a27155a214c5414079805e22c46188005180201e42318a25089a03340888ae30ad101e6117802f800a0334049822722f62e3c53c873f06b201e40468b93157e033c5bb844d22be216c43986d910b21fcc4308215001203e41c78b570ffa0aec36981a1034e307405b809b1faa00bc0948117018203643be850310520484949926b062201f2067ca5101ae2eb2046c079012600241138a79036a059c002808d044e06d453c8b8f152e033c61380d78a020602067c0cf04f22f12067c0091ac238640c683031b85023622680cd011a033c513809514ed033e22680cd019e2b2c5708b1125d621647d5845f251e2bfa067c44d019e025604a8b56819f03346074095a2be216c36c9077054e1ff2046c44d0462287404a845f01190256226913b1122218411892eb15f101e6049822714f230340498227036a29e40048167171e2e4463c80cd012a04ac70c841f04f201e472f4095977e002422680cd212e09e455292f519423584711832d031a142c5fa82fb1b85024e04a8c0108be001404a845901262894618844d11261854629409581260014512844d012a033c22f80e701ae2afc1b4822115e1039e146822118b1035e1b58242819f11345728b81046230da04ac0cd180a31f40668b93089a033a049c0cd012602542f88c75089a033461980cf86d2420204ac09318f200142268afb128230da049cb971702001455f844d21b62024430915f172101e62f88bcc800b034400492ad01d2039c067841b000a409c25b8359028214b452480790a1a2c2a03cc44d01ad001604a80cf044606f420a800901a212dc1bb83c51eea0c0c18283bf2272063403c8e811732001203cc26d012500161868819019a03e400288a70f163ac43b98079022b17047044095822a0254068812a812b03440678141022a14b45248094822b033c1118009022a059c1bb80d1096d045600492c8819f002406741139ad239bc1358e4e8223185422f8c52821f2a5c5108a7d10a62a42078c0cd152230c45df8c7518a63eb41e040c9889a02c44f940c79936007a05fc09b22324a4a040c4a302f101863748f791271013654e802080772bf44db40218b1a011c7a5804d00421634000829d17f200ec4c0913700c204444de922f0d32188a026c0210b1a011c204888d235e00ec221844506a229bc078869908fd00862c680010f66033404291af130201840109333081203b40264021819a163400087b3235e018420680210d320fa2010d1af0b1a0214023840d018e02043d8847f07d1002654e80212032008427880090192044c5fc812b137a31a422f865b017e0aac1818efb077d02fe2788015111d008654e8009017e356c01b916f08be03242268bf9019a043c4de850b022a2f045498c5518ea4bac3f3885900422fa208ac0c917f2117c05f916f021e26f4285917b0e7e00246ad8113089a04545c88bbf17b231e409585f1178e34bc3e6411588be002405f8d5b177203245fc803722de043c4de850b089a04545228b6517121e343f3885916d600867d580210ec904560648bf9137a) (ReplayFast.packedGroup 6 0x20dc05580c5051a393c11a82f9124a132a07ac0f517010436113811c8043001401040f5a032286a078c09b0af2070c92040eb831a10ca074cb4d16761cec840404d882a0132073c0e901ce0e7a074c013019a02442008fb3258a00e40f0835d12ca022c06982630c6a03a48248303082a01645f893031d0e39f46db8eaa81d3019c06680910802004c7d992c5007207841ae8965011601649818e5a81cf0334117809081cb2eac18f405b864a384c195402381d6223c83f8d971a7a3244079861701d2016c817852f01e2039c072802311de306436393ed13e503961858a7d15ca083c5fe82790342039416e83410fee1fe442487d1059643a411e83d90eca136c61640e584f23dfc0be8c2d02e2039461480f501ba27a40028321197a44841f585a7063503d61c9831281cb0e4c072928f0fa21462078c05b205e41fc44782e7243a05f40db405b81e603ac64880e91a7a016c447836301e229f45fe935315ca1be461840f181e617c407580e91a7a0d8c447802306660da48548a7126a62882074cd3d01e6185c61a8a95004608640748545205d03a661a80230a5e2be44a089f280b703ac44787310d9e1ccc69e8c9101d243b417386dd00b60c7418d902f041208f407985f101e230d454a802304320da423b40f380ce4e9a078c7410be203c401183690f9a07ac23b40f18c2e0e4c61686a51ffe157c614844d089103a669e839319221b3c033888f01d2039c078847b0666185c3a48bfd04f20d8c81786db185e42843fc87f50fa212bc3f086a5047a1d9461640f1986a31ec5e1815b182103a653e8a9302b629c2073d3f50a5e1eba06cc0e91a79035e8a081f880cf223c83f86691a7a035c01180670802004c06680011f66117494489f318d21f1c2fc88dd047a13f206bc9f30c9230d40338c2d0d4a29f427c80cd13d20e4c06e80e7089a11747f3884725d630a40ce846710b2187421a84ab07de144c36793dc80cf41fc200801328c6019c011888f20fe27ac69e8765047a196c27887c720c61f4c43088dd13e5019e83f888f13d634f40668c3500ce035c4f940678026019c83f40d793d21d9411e8d1b1852196c83184f10fa6218490740d380261962011c44d111e41fc4f9802305ce036419980d3120e19b422880130802035c54440d381b2223c01190ed066641fc173817d01d634f4937844d019a08bc549936b192203b4069862d152e0fe417740d9911e41fc01182e702fa43b463480eb13e6113406c80cd045e31ec5638c9101da18b414d83f711aa31c463f85f107750366173844d22ce44dc009840101af189432a805b286a0c72011c0eb1a7a27cc83f844d111e03641998c110046035c8b34023889a0334563802318e2422c1178b94804703b49ae86b30e6a1cb4399832125120fb42938c7f1efe2be416e802281b303ac937907f152a29c407880cd01b24dac54b822f06421acc9c840f1a0fe113406b866c81d741fc074c669111d039e06b907e81a70da42f886170e9a0e9498388030d82034a06cc333019a2a4c447907f0cd234f49a7822f1921035e00985508183004c20091d28163004c03340a1802611347d38d1a80cf11742a84013812611340338013081e51ba009c0b11a56024c3048067019a17ac21784f7226e345c00a89bd0a66030434180d7229631a4291801313e6028427a845a81af03340498609016234ac89b89bd0d0610bc00a80c10a66345c2f580f5064e23d41d040d390e61a12058c609073e034c049844d0842181427880b1006e035c06c8759219241242c482f907e103660318093089a019c303828d11e20364215862522d61124086801702a208141ab40d9812603342f5845b09ee345c29985ef0e8e436c404886104e227f405e821c81af1084058803701a6019c06680350456133c17b40b181a6108406b826300ce18d401a8d991ca200c405840d781ae034c049844d00ce181c27880cd0bd6103ca37845b09ee345c1b680d90a6617bc2f190091012200c62989fd0f0a1f1406f80bd020206cc11640d980ce45c40fe930281af034c049844d245d034e200803708421004302884a819326f414c409388360002033c0671e5a024c06b40c18192345a049c067006e017406692cf0b7d019e03381e100ce00dc20080cd00ba17e2033c0d3080209d430480d30b0e448403385ab08021894060845d11e208cc2fe895d1106245417891cd012644f2060c0d30b0e030489084e10c6616ac20085fd08ba25744788fdb239a0f9c17c913d057206c434040d388fa034c34d80d78842018a069c0c10c7e03cc8a084e307ba1e0c18e845d216a44f4179895c819f08cc48740c18c1203340608bf68193058427b40c1818228e4067845d0191033e890835c8193030451c8d2b023e3ddc7bf867f0b0e15b42ef82331389030606090490c1234ac31a835d1e5a473421580f702ca1174693841303c2223c0008d670d5e39446e98e5c818334ac06090b5187603242c382bf053a0d72064cd2b040d03061f18d188163394c72e8db71ca1024e12692a8811b10046e04083882a000203ec16b02da1da203cc005000100be069800982360016017916f000a002483f802f26b6396a004d06d005d0016117807d08e6406403c8353000a2f2c1b3909510122184512844d28a601f480c807906a600145e58367001209dc017832118ee)))) (q (q (q (ReplayFast.packedGroup 6 0x280c20e80bd28fd0276029801904a9014e02980c908ea015453e805500a6032423a8c3100f227a404e8019167601dc0568c348193014c02a8019000201e40648b3b13d230c453e80770a5e30dc3a2845d185207b492140c986fa014a058cc7f026a2a5a029c05300f22a4400c8b4d13fa01dc0488d6680a700640298af900f226d410f88d9015a2882029c0a128da014a056d2eb10be3d0421e4053803202840588079015a26a450083430a462fdc4f184cf0a1a02541b0848f1406014c29089fa8163006403c81ed003202b40f880bd0142000405880c9152a483c42f8f4117e6117454440c9803201dc060d0f516a502c605e82150a86040a056c079139e40645228b95234a1d2c8bb81f70335028603c805505da27a400c8b3b000229f403b80a11f320212050c05514fa30c47a0885f25d630d202ac05500f227f402a801901ce2d345488097865e40fa02ac39d003241fc4544031845e03246cc40198802034c2268031073a019c454822f003214bc63c800100620e74033838d17220da41cf80130256397c6cc8e4f04ee0be418285f3060638ec7308dc7082a025c728401980620e7403380cd15ea0154117801880ab00c41ce864900ce03344fe80c102fe02f41178b908063015401880a1045e2e02050c0550062028403384010542034c066844d00310286058822f019a015401889e91852037c2998c31013a30d461b8067170202842968c2a81431d043548689127a1c6c24a82a90389027610b8a7c810b117461440318802004c32b86250eb23124018837d09aa51b41d580e70f0e0be411a830305ea142c585403188021d6400980d318c214347568eab0ae23f7420e8531082a100c6d3850f1cfa3a4c04e803104260f2202ad0f5045e30d406689e901822ed43aa8401170229f4618864927de02842c7852f037100be63d802f18661d3402a8af7001e317c54980f3191e053427981e718ce05bc5f490ed0746303a017c02f00aa2bdc63d800f18be31d410a834910b61b64549814d065a2fa41a18c0f0342069c8108c7d06c21d5c9e48b9280ab31ec0078c5f152614bc63e8689005e03cc1968be925aa0d0c5c98c0f229231d2017c00f1526323c9da401d804200ba007c52b18fa2a4c0078c330a5a03b2007c51f18de003c0d1852d15ed003e007852b003a11cc010800502362e3c1ac81e501590076042800f98ea27fc10f852b18fa1d1428f8c6f0a5a2bdc0d1800f1866238c416801d07f602e48638055210217542bb84511f163d5c1f9400f8a3e31bc2968af7034603d463a89ff043e14ac63e8745091e25bc4b8800113ea003c5c9828706da511499e81a511d61e643ce879f0be617b4278884f1e823e8c89483ef08ce19942238bc101ba124c0808169025a134c07c818908e2319c4228841190213ac0bb855707a631ec35182410c361afc2cc400f8a5631f44ff80f50a5a2bdc00089f50a3e31bc0d18c75043e1d1424782a101fa2f04007839301ba04147d19129020e069429a88eb03a615dc332812d09a63e2c4218470820f147c6378af7034631d42958c7d0e8a0d94607834317d22a4c0b792f51179041610f8855109e1e8427d8859039609c40c28a9281fb3f142239065181e0fbc13b83650351003e2958c7d13fe03d42968af7000203f405d80b9054231d4228821f1782003c97b8270801f0e4c28f8c6f0a5a2bdc0d18c750a5631f43a2896f12e2216442d8fab109e140c4398fa3225204b400780f982da2a4a007c1dd001e51c4417876b07e6186416640f598ea27fc10f851f18de14ac63e86d10e8a25bc4b8844d08ca435c296842b10b2216c42f886515ee3eac42786d91e82202c0d194450a2e062c89490db1726303c3b58c331f8a2f041c980dd059213ec0828107059a013c09680b9017618645a440ed84321d1c375839d105a0e94404886115ee31d43f18c7a802f1cbc202801681c336fc6eb82e31b8902ae7288e5d1cbe054c6b340038042001408d800301560af401140c581f24bca055c0ab0013108c00440ab85f202ac18283590606371c72f90250042398471d8d6701c23942001c0ab004200141138003001102b663a8af711d631f2055c00500424b42054c00500422832053c3b301f2026c58381491a7d023e06680b30b0e3f944e64085800a008479540098012008601b822f010a00dc8b78263014e00845fc8005019a0784000852f1cba066404780a91cbe031431d8b9318f62a4c63a8af71bc62082054c005082624fa047c005006e000405381e117f239740108e511bf6165404282631b32351c31d808f1cbd029e042916f004502160428036810f097c33c8c40810b01e404281390e5a00140cc93ab00422fe4131842b22f6008c72885231ca639742ba84cf0b260f5c3af880f10ea4a9c6798d990826397a042c085010e01e40cc80ed000a029c49a80ab044e0434054912110660a7a055c023051a148c72790ed0715029e03c80ab033203b41138bf9021a0214002917b0e5a1ec4056813d014e099c0858b8f04c6008406681e1060a104c1aa8b1d018a0eb475d8f2f0cce16f41448dd6818b394472e8dfb1cbe18ec2dd40ab97f20214043826300f206640768021000a008c72885231cba03d441b81e11bf64a342ca80ab25464ccc6cc85390e06351c727863b046a0be41c58e5f01661b92055c0ed000a) (ReplayFast.packedGroup 6 0x4201ac0d3089a00640098053010e359c7288e5f1cba394c2bc88e706950046069844d0006018c00c8053010e1e0c240852280070104001801908320f3c00080d3014e057c046809f085a02d467a80b30122032409b83310196148c15e80c70a29000e04d841d189e00d4286806301a6168400c81d90022077c001409ba81e0d3203ec54b113101b601b85cb1616038c72e40498c5217a2010c61701ba0e4c10f93170042065c3c98f2500922164432806d00e23eac7e788a10bae026c03e80a301b6253a03ec53b0a06482c03e87b681b703740d0819f07b502fe79093170e422de205ccfc710b621cc36c88590fe6219422a8745071e51c460e81a1039e1b4c3fe80b90dee199c1c480e10a06036c05f406580ca352a071ca6d146503460038162818b08dc10040c3802633e2056c0130f9d029e00981e881130dd41e340818b96029a037c57f09210196154808080b7128c4b4404988aa165c4a6402188aa05d4a1040178042115461f400f801e004c0619343027e003c009801700b6030c9a19381087603dc21f81ff040a019402480f504c21adc2c3839b0eb619dc104846880b7005c02d80f51e5a003c061841b0b0e004c30893551f5d016e00780c3002625149a1846d0093004c00b869b02ba02740494043815a2d4a00bc013019a003c061841b0936161c30840158c06016a007c00f002a3b5400a80130b0e08dc11782b7001e257c06690651dc60bac174868f0085005611782b7002a004c0669065002d00563078013045e08ec0ae8b4f001e13c406b8b21169a08947928056801f08bc02480130b9600dc00a8ff127c239746b38c611756023c2db800e809318340378013019a180430780150eb6031406880010872022407a80492241034606280130c020054037844d01a20224a1b80e2811302240ae80e481c703d412988db0ce624ca062c0151e32038c72d406f802615f409f847d02be4e2c2d0905f041203142268cb900dd031600980c5000103d6003827481e7004c624405580aa375a076d2eb10ba227c3f285010e960cb40b7904b02120d3c13f40e18726037427d405599460002001c00300a9037e001866c81af000c06b406180060182068c0030861010e0018042819b000c0fc40c9800644da062c00308ad030600182f6817b000c5f040b3800614ca057c00312c502ae00188d8807b000c01e40a9800626aa053c00306750286001873c813b000c391409180061a52047c0032019022e00189b880f3000c64c407580064c72037c00313e9017600189b080b7000c4f440598006280a02bc0031385013600189a88073000c4e740278006276a010c00313d9007600189c68013000c50040059376000e0018b8f000a007401140058012009c0018b8f003a0084002811b221a0344727808f27e9009e013803904de39440138263004237ec72f80c51acd00e60018039003a03345c98027171e01e41318021000a02ac0a18e4f06da0da41118aec807306ec03c4027804e03342e54027800a008408d80271466009c5a68027019a2d3c01c8ab7016e0074010807509e21d3c02b804d15a62d1c28f8b4a80af009c00e8b1900722adc1ac836d284a43e45a9404d8e9e40c40e84039800a324a013c0a9004e008401c80031cde09ac6b4403986b2009c0268b8f007101361ac90f920fd00e600e80cd145a04ec231823f00b6065437c8630804f00740108075000a000c3d98039200e288c0598b9f0232009c2868dc7011e123c02693f521f202ba026c0cd005e00846d88d691cde38b476088e50b6a29b4407806f014d00e603c8e5f1de2033401740318046396a003c02101ce0244139822f018200c4011814121ea00e44de8007172900e601080e7012207e411a80bd0072022c02e80590a164e540504031809a03040108091046a02f407380390116015c02e827303f203241068141014200c2026c0c10042024411a822f01ce00e4045805d00b209cc96281e10e6a037c9bf80e106060be40269303013903867308e4f06464d5472f88ff0931037e01080e703c2035a060c0c101930084048822f004608d405e844d01ce00e4045805700ba016496281e103f2035c29184851b1a4e54106812a818300e40108305017a039c045805700ba0eac0fc872d0806112a05ec0bd0042024413980390116017400080e700b2269c06082d503921cd439684ed0862148c2e68a348183008407381f8817b00840488039011601740738059134e08d40fc850b272a0b52050c02101ce119401c808b00ba024413981e1090e0fe42e385ad0a161434821856c813b26f404e8dc71ca238ec95f8e60813b2c341d6809d006603846ed409d82ba02746eb8e071d563acc6648e48813b02740e682d31c1502766568dd4812b17544078813103622041fa8f6b0a1e4942042c63b005d0156586818280a7027402a8019000201e45fb84f100a62cec4f48c31014229f42978077186e1d14921808480a71d647ee809d0c6a01e40298095139e2afc5c889231242062c1a18b76812b014c04e801900f22fdc2788001012a2bd44da88d90e8a490c22e8af0812b014c03c80bd13fa02541a189e2817b006404e8053015a01e40488001017a07c45488077041502b603c89c3156e2d340f88b1880a70064060805321ea2a5a029c053066a02745ca80790002006404890f515f6)) (q (ReplayFast.packedGroup 6 0x5611e80f48007000c00a402f800600ba020c00301ad00fe0018b4e807b000c5c9403b8006089201ac003017900ce0018080805b000c571402b80062d7a014c00304d10096001809c803f000c5e6401b80062b2a00cc6f11cdd003631d80128003000c20a8001001a26040038d771cba3aac0c989bd1529005e15380f0801b108404280128017000c2e54005800a14ac00b4005845e108c00c800b0582004c00b848f056a00f415080051bb61bc46e185d71b96003401680071aa5001600c800b0582004c00b848f056a0a8400d8e291d0615e40198839079a203c40988291036220406a841d0822000474b90e1089e114c2418004801b15e4006401b80060a8416082b50032002c00986f1003638742eb841d08223d8c0008e7710fe0c5c39b401b8582004c00c800b0de20a8415a8adb0bae175470f400d9f0e0f32005c2c10026005c15a82bd054239cc2118e4f1c3600f46e4848f000e398c67080b71ad206342bb834b01d6016c407800d001604940938829050201ec06e82110a69006600382c1057a0ad400b80cb003600fc34c83010b1600f400f80ef05b2081410481450952006200fc00305820ad400b80cb007e1a64180858b003e009455a801119160fe40664025800648ac2d2825900be0834066401f807a00fc00b858b06021a6401480cb004a007a014c003081a1064259803b0199009647d8318803f0b0415e82b5002e0354065801b007e0c042c5848f03ea004c1508ff11c9e386472886510bae256437080890375006e001803f0602162c01e803707520eac0fd81fd03fe1cac394872d156a007c20380010052006c012814509522c2c06f401b80060274034815d003614a2014c003008a033200fc0030d3217a42b685d1004a006c22580cc8037000c1f080cc8033000c83f806c802f00f415e803f002e162c00c801b003e10446e4822f056a0b041508423083a00a4000401f88220a8416082b5002e006400d822f03ea162c00986eb060243d400f803f007a46bc014c003089a1a5c87a852f00261bfc382806f00522b64030814f1c3239440dd82c6805324340258049072e0b5c1d3401f807a370c6e28dc7067e007c00084191b9604c42038dce803f000c030842b0ed610446e7401b802e0ad415e84110036035429892230ca2162c19c83a88037005c211841100320b0400982b5057a00f41508dc91cc60f9424f80331cda006c73782e103e90066208841d000646bc62f82c10026005c15a803d054202dc00093ad0c76419406a801900aa389474a8e7f014a00cc04a83cc8033000c00d8bf9161602a200bc0d505820af415a8019003e0a8405b841d0822000c62f8013000218f429893ad244619dc00193ad0856022c62f801704fa3c0c733876b1c35007e0018c5f002602dc389841d0822000404593ad0c7618f483287b9040a07fc7f28fcb002e3c0c63080ae803346bc01e82bd163a0c24125867f22c6000c11c803f083a270406640138026001c6bc401380320c1c00f801306b6397a00fc019003e0bfc725401f80563ad400f80131d623a0495088110ec2397c13591991d16006401e8dab0052445c2a988df1c12205443887bb231e0cdc24b8ead0c663a9a015c3070031007e72f801f1d5a064c54a401f89820062009c003003e16bc72f85c11c12099400982451d15007e2d180198006001c6bc8e5f0032098c13582651d6229d4704401980323ab46ec80071af2397c0c6802b13023a0401a88190ef6478403f8e8b0016013c0758e091d6a006c75887bb0c66506c7534019800e35e46ec8e5f00823824132804f09e2063400c8eb104ea1b1c2ca83b904920c047254019800e35e46ec8e5f00560104704910f0ef6206400f8019016a3a2a020c0071bb235e472f818d0082497c75840418006170200cc003000e35e472f80411d62011c0288018808f105400180411d62001c6bc8e5f008e01461328114808f000c0208eb1000e35e40288dd9126e1dc43af80471f2e0452023c003000e35e40288dd9126e1ddc7b987710002011c0208eb107a6397c0c684cf09a23a9c0298eb50fae048c9b58409037d014e0018e5f000e35e46ec84b30912392c1bf8114808337640038d791cbe0634015855d04d647848ea87bb0ee23ad43af871f05163a9a01ace811bb200cc7be8eb500363ac43dd83c8803f2034740401380063ac40288e81005a341403580131d6a15ec23592cd0792085c407875f1e9e006472f827b030e00f46d580ff01f600bc2e086411c1222441148f9711861ab404c40199d0200b40098eb50af60f2440c877b223a397a009c02d0036397c756911d0ef6206440683071bb1004611b823904ae15b2001c003000e00643ac946d2092010406887b305f202b407980631efe266a001c067189e123c29184cf0006000422e800700320044796801301a21ecc01a40138022000c000845d1e5a148c26780070472023420a822a8023001c0298003800e00440018019002618d422680d301860344122858328da0234425801f077a0acc17c831b1fe2359c72f8d991c3215dc03e40538106018a020c01928da0302008c01103be16742d0859f00360064003830506020314031904906360a0c158401181a6004400383050b16412420a8999008212ec286404180c6006450780670a45004648c8f3a8007039c00180630c56) (ReplayFast.packedGroup 5 0x262c00d40379c1e006a012c29100350076892801a8033093c00d4011804a00640258043146601d400c801100960094018803f169a015c00a8ab71212242c8af805b009a2cd200cc05700622c6400883810016012c5a88bab00322d32008c04b00222d3401f805708aa03a2008c00f000600c4025803f006e0d64168801d163617dc00888d710023eac0274011835e44445508251277200444744037804a00dc67e852d153500de0188a33008e096c61d803700be284a023ca33070a34440c98046809f014413b82851f9e006a025c52f0096013c87a8a3316a214049248002809f28cc5a8833321ea000a025ca33157214ac5ad814d009643d4231404b9536012a026cfc506e205cc00d404588aa50844308044804f3f3c89a90ce8037013c00d822f1641007e1b280548037098c00d8a57164201dc013401b809e01341bd8067009e007c01b8d69003601746a981c7000a352a02ec04d006e017c6ba895b12fa12c4326401b9642006c02e8a1903de2b32033cfe10099007e00f8b2108de2f3a027c03116c9013601380031642295c01b80968097396c02f8dc6807701340258a4b009e28f200cc015005e00642db803a80333cdc00c943080c7023c5a84061a5e222746a5405f897a1432014c00f0019000e001802f186a30c432f80a106a600a42a4873910ba1c8444f907f1ef501560d0874308aa015202dd15f10b621cc36c88590fe61b4c1b28c1d034e3f5416e81470d060dec184405580aa052480f40458c2e1f4c44888a1008a191202ccfc710b621cc36c88590fe6087c3a786d3039e51c40d387fd183a0d947938fd5017604a494982df0f821efc3c7887102ae1a44029c053263101567e3885b0db2087c05c814b034d014e35383911f8e216c439885d113e1f943ca88590e9e1404196904b174a4ca40e093110cce04a403885b3249e1edc3da878f10e21f740ac869305ca0abca384051800a0b0a019c0310065013e30b922c809700c401e4049831a016a023c0371ad101066a9826b1bad00c60078013006200542f8802e806314ac15090f50a1a3184018401598f201040248014808331fc5f68041065a2a5a020cbed18fe00bc02c8455008e2f14020823d26322a5a023cc7f008e012627880b0808f00bc30b86a707221d3c02c8455043e25dc4ba920f017e065c3c9885d10b216c42d9889f09561b2c2e986631f19005602c802f08aa31fc9078865101621647d5821f008e3e7c05f8c370b5e16dc5a99125178a037400a82ce808f01640178c7f008e07bc54b404780b200bc22a8c7f241e217c44388591f562d4c02380dd059e01140f94047978a449406c40458b5e))) (q (q (ReplayFast.packedGroup 4 0x45bf4039800224c2016c001125d00ae00089228053000449040238002247200bc001123500560008a4080270004528401180022dea006c001174d002e000803880130004522400580022e42001c003000a000472d80312031000e00180058002008a001c001006213c48094001800208bc0058003001a39bc0038005060e35dc6d48dd71cba071c00480aa801b00bc000822f0016001c0028307002200342db80410026018c6b34013845e09ac00480131a95004611780070006002c08980108027071c0154009845e4b5483f4003860a0006117800b002a017c00089bd00062a745a880091cfe3acc72e8d771d560bfc0398895066d000e00a805f000600bc117800b000226f454e8b51022616d40238005002e003c150801300c22054409887111021bc44b0868c802f00fc7304015800608bc0058007000a000400a8e7f1bae39bc7598e5d1b5235dc2bd81c7009100560178029012608bc0058001000a001c00182a10026010c00680410226011c13580651af50036117801080070c0c01782bf045e002c1ac80130002005c0068385070e0dec015801500060a8c01640418082371a023ce7f16c235aa021cdc7002639446cc8e4f204a097201fc26b1af5005e002800719fe39bc1598e7f1b52375c6bb80171c4900ee162803a8037) (ReplayFast.packedGroup 3 0x260018031005e050402b8235001e0d0c48b80cf00220ff44c68026800b000c01884f1006a1434004848f003a001401b823d00b500160018031006a050402b835906de00340028015806200bc00b804b00b2005200bc031005e014c0268023002e007a004c031001100a628080218fce011400e8046801b00c4017802d007200fc00680550081002601e8035000a00a40158021001100ee008801501da0132000c001007500f6000803c80b700042d44035800200d202bc001157d01460008b6e80670004019404f80024062026c00116cd012e0008a3e809300045d4404780022dca021c001175901060008a4e807f)) (q (ReplayFast.packedGroup 2 0xc400083ab0e5a1ca439583a903fa1d0c0028e5b008a00240284001800600c4002814100ae001c1b78303060a0034000801d009e000c018802f0282015c0068e5b00a2115400a86891d5d000601889bd161616bc0004005805e000c01890f509e20014024801300861d3c22a8020801b00c40068365007d) (q (ReplayFast.packedGroup 1 0xc0188005028200041d481fb0012007400d803704ee01e400c8025009e000c018814100ae00340038e5b250a01443fe803a801300c40278003005e) (ReplayFast.packedGroup 0 0x18800b006600c4017800321ea0004024801300861d3c22a80288003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27832 : (runProg 6 (evenMask 217) (s27832,get4 s27832 0) p27832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1951 102),Z5656,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2789 102),(R (R Z7311 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z166 u36 36),Z3813,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1046,(R (R Z5008 u76 76) u112 112),Z1046,Z1046⟩,⟨Z2121,(R Z5819 u112 112),Z2121,Z2121⟩,⟨Z2961,(R (R Z7529 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z4180,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5174 u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2261,(R (R Z6390 u24 24) u88 88),Z2261,Z2261⟩,⟨(R u110 Z3211 110),Z7757,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4644 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1540,(R (R Z5363 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2570 113),(R Z6822 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5703 u112 112) u124 124),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u127 Z2834 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1076,(R (R Z5047 u76 76) u112 112),Z1076,Z1076⟩,⟨Z2152,(R (R Z5869 u112 112) u124 124),Z2152,Z2152⟩,⟨(R Z3012 u124 124),(R (R Z7551 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4273 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,(R (R Z5212 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u110 Z2380 110),Z6547,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3241 63),Z7847,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4735 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R Z5404 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z4940 u76 76),Z935,Z935⟩,⟨Z2022,Z5737,Z2022,Z2022⟩,⟨(R Z2882 u24 24),(R (R Z7492 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3914,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1121 82),Z5080,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2177,(R (R Z6114 u24 24) u88 88),Z2177,Z2177⟩,⟨Z3086,(R Z7633 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4364 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1468,(R Z5266 u124 124),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6667,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z677,Z4773,Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2686,Z7063,Z2686,Z2686⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z969 u81 81),(R Z4980 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2066,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2066,Z2066⟩,⟨Z2912,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),(R Z4076 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),Z5135,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2223,(R (R Z6357 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3163 127),(R Z7671 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4512,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1508,(R Z5309 u112 112),Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨(R u110 Z715 110),(R Z4836 u124 124),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1810,(R Z5604 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2733 113),(R Z7116 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R Z4894 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5665 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2795 102),(R (R Z7318 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z188 u76 76),Z3823,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1053,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1053,Z1053⟩,⟨Z2133,(R Z5835 u124 124),Z2133,Z2133⟩,⟨Z2977,(R (R Z7536 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4213 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5183 u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6395 u24 24) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3218,Z7766,Z3218,Z3218⟩⟩,⟨⟨Z574,Z4676,Z574,Z574⟩,⟨(R u90 Z1545 90),(R (R Z5374 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2575 113),Z6864,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4919 u76 76) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1973 102),(R (R Z5709 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2846 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z5053 u76 76) u112 112),Z1096,Z1096⟩,⟨Z2165,Z5970,Z2165,Z2165⟩,⟨(R u63 Z3031 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R (R Z5237 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u110 Z2384 110),Z6575,(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5414 u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z941,(R Z4945 u76 76),Z941,Z941⟩,⟨Z2028,(R Z5749 u112 112),Z2028,Z2028⟩,⟨Z2886,(R (R Z7498 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z282 102),(R Z3966 u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1150 u24 24),Z5094,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z2181 110),Z6143,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3092,(R Z7645 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z460,Z4440,Z460,Z460⟩,⟨Z1481,(R (R Z5271 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2479,Z6713,Z2479,Z2479⟩,(R u63 Z3269 63)⟩,⟨⟨Z692,Z4781,Z692,Z692⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5495 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7084 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z980,(R Z4988 u76 76),Z980,Z980⟩,⟨Z2095,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2095,Z2095⟩,⟨(R u49 Z2926 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),Z5141,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2237,(R (R Z6363 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3175,(R Z7685 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z512,(R (R Z4564 u36 36) u100 100),Z512,Z512⟩,⟨Z1515,Z5341,Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨(R u15 Z726 15),(R (R Z4849 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R (R Z5614 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2750,Z7135,Z2750,Z2750⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4901 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2801,Z7348,Z2801,Z2801⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3831,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1064,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1064,Z1064⟩,⟨Z2138,(R (R Z5848 u112 112) u124 124),Z2138,Z2138⟩,⟨(R Z2989 u26 26),(R (R Z7540 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z390,Z4228,Z390,Z390⟩,⟨Z1357,(R Z5190 u124 124),Z1357,Z1357⟩,⟨Z2312,(R Z6482 u92 92),Z2312,Z2312⟩,⟨(R u110 Z3223 110),Z7789,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z581,Z4692,Z581,Z581⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5378 u36 36) u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6889 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z902 82),(R Z4924 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1989,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z7427 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5060,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u110 Z2169 110),(R (R Z6046 u24 24) u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3057 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4307 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5246,Z1412,Z1412⟩,⟨(R (R u110 Z2397 110) u112 112),Z6607,(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z648 79),Z4753,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨Z2652,(R Z6971 u92 92),Z2652,Z2652⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z951,(R Z4951 u76 76),Z951,Z951⟩,⟨Z2039,(R (R Z5762 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2897,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u102 Z288 102),Z4004,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨Z2191,(R (R Z6294 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7651 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4468,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1495,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6733,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z696 u46 46),Z4791,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1762 u100 100),Z5587,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3540⟩⟩,⟨⟨⟨Z152,Z3774,Z152,Z152⟩,⟨Z1006,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1006,Z1006⟩,⟨Z2107,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),(R (R Z5149 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2242,(R (R Z6373 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3195,Z7713,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4579 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1528,(R Z5350 u124 124),Z1528,Z1528⟩,⟨(R u49 Z2542 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3351⟩,⟨⟨(R u15 Z732 15),Z4856,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z5636 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,Z7164,Z2768,Z2768⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z4906 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1963 102),Z5692,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2821 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3847,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1071 u81 81),(R (R Z5034 u76 76) u124 124),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2145,(R Z5853 u112 112),Z2145,Z2145⟩,⟨(R u90 Z3001 90),(R (R Z7546 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z401,Z4256,Z401,Z401⟩,⟨(R Z1388 u92 92),(R (R Z5198 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 Z2326 110),Z6522,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3235 63),Z7834,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z590,(R Z4720 u112 112),Z590,Z590⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5393 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2619,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2619,Z2619⟩,Z3451⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3690,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4935 u76 76) u124 124),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2009,(R Z5728 u112 112),Z2009,Z2009⟩,⟨Z2870,Z7456,Z2870,Z2870⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨Z1111,(R Z5069 u112 112),Z1111,Z1111⟩,⟨(R u110 Z2173 110),Z6079,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R Z3068 u124 124),(R Z7576 u92 92),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1418 u26 26),Z5257,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6635,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z660 79),Z4761,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,(R Z6979 u92 92),Z2669,Z2669⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z964 u81 81),(R Z4959 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5767 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2908 u88 88),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,⟨(R Z1179 u88 88),Z5126,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2212,Z6326,Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R Z7666 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4496,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,(R Z5290 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6741,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z705,(R Z4797 u124 124),Z705,Z705⟩,⟨(R Z1788 u36 36),(R Z5596 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3555⟩⟩,⟨⟨⟨Z162,Z3795,Z162,Z162⟩,⟨Z1025,(R (R Z5000 u76 76) u124 124),Z1025,Z1025⟩,⟨Z2112,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2112,Z2112⟩,⟨(R u113 Z2953 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R Z4152 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2252,(R (R Z6381 u24 24) u88 88),Z2252,Z2252⟩,⟨(R Z3201 u46 46),Z7730,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4588 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),Z5355,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3357⟩,⟨⟨(R u15 Z741 15),(R (R Z4862 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),(R Z5650 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2778 u38 38),(R (R Z7307 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R Z4867 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z5660,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2790,(R (R Z7313 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z167 u36 36),Z3816,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,(R Z5009 u76 76),Z1048,Z1048⟩,⟨Z2125,(R Z5828 u112 112),Z2125,Z2125⟩,⟨Z2965,(R (R Z7530 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z376 u24 24),(R Z4184 u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5175,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2263 u36 36),(R (R Z6391 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3212,Z7760,Z3212,Z3212⟩⟩,⟨⟨(R Z562 u76 76),Z4648,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1542,Z5365,Z1542,Z1542⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6827 u92 92),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4916 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5704 u112 112),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2837 127),(R (R Z7406 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3863,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1084,(R Z5050 u76 76),Z1084,Z1084⟩,⟨Z2156,(R Z5870 u112 112),Z2156,Z2156⟩,⟨Z3018,(R (R Z7552 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R Z4275 u36 36) u100 100),Z406,Z406⟩,⟨Z1399,(R Z5220 u124 124),Z1399,Z1399⟩,⟨(R u110 Z2381 110),Z6551,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3242 63),Z7848,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4736 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z5410 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3704,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z937,(R Z4941 u76 76),Z937,Z937⟩,⟨Z2024,(R Z5739 u112 112),Z2024,Z2024⟩,⟨(R Z2883 u24 24),(R (R Z7494 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3942,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1126 u88 88),(R Z5084 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2178,(R (R Z6115 u24 24) u88 88),Z2178,Z2178⟩,⟨Z3087,(R Z7638 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z5267,Z1470,Z1470⟩,⟨(R Z2476 u46 46),Z6683,(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u63 Z3266 63)⟩,⟨⟨Z682,(R (R Z4774 u36 36) u100 100),Z682,Z682⟩,⟨Z1712,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1712,Z1712⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7068 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R (R (R Z4981 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨(R u102 Z2072 102),(R (R Z5773 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2917 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4080 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z5136 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2224,(R (R Z6358 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R Z7672 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4516 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1509,(R Z5310 u124 124),Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R Z6781 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3321⟩,⟨⟨(R u110 Z716 110),(R (R Z4839 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1811,Z5607,Z1811,Z1811⟩,⟨(R u113 Z2739 113),Z7123,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4898 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1956 102),(R (R Z5667 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),(R (R Z7319 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3826,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1057,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1057,Z1057⟩,⟨Z2134,Z5836,Z2134,Z2134⟩,⟨Z2986,(R (R Z7537 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z380,(R (R Z4215 u36 36) u100 100),Z380,Z380⟩,⟨Z1341,(R Z5187 u112 112),Z1341,Z1341⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R Z6398 u24 24) u88 88),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u110 Z3220 110),Z7767,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z576,(R Z4680 u112 112),Z576,Z576⟩,⟨Z1550,(R (R Z5375 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6876,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R Z5710 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z7411 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5054 u76 76) u124 124),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2166,(R (R Z5974 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u63 Z3036 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4296,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z5243 u112 112),Z1403,Z1403⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6590,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),(R Z4744 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5415 u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2636 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z948,(R (R Z4948 u76 76) u112 112),Z948,Z948⟩,⟨Z2029,Z5751,Z2029,Z2029⟩,⟨Z2888,(R (R Z7499 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u102 Z283 102),Z3988,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1151 u24 24),Z5099,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2182,Z6158,Z2182,Z2182⟩,⟨Z3094,(R Z7646 u92 92),Z3094,Z3094⟩⟩,⟨⟨Z470,Z4452,Z470,Z470⟩,⟨Z1482,(R (R Z5272 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z693 u46 46),(R Z4782 u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5497 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7085 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3533⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨Z990,(R (R Z4989 u76 76) u124 124),Z990,Z990⟩,⟨Z2096,(R (R Z5778 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u49 Z2929 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4108 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R Z5144 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2238,(R (R Z6366 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3177,(R Z7686 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4572 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1516,(R (R Z5342 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3326⟩,⟨⟨(R u15 Z728 15),Z4851,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,Z7153,Z2753,Z2753⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1960 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,Z7351,Z2806,Z2806⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3832,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1065,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1065,Z1065⟩,⟨Z2139,(R Z5849 u112 112),Z2139,Z2139⟩,⟨(R Z2990 u26 26),(R (R Z7541 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z392,Z4236,Z392,Z392⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨Z2313,Z6495,Z2313,Z2313⟩,⟨Z3225,Z7824,Z3225,Z3225⟩⟩,⟨⟨Z585,(R Z4704 u124 124),Z585,Z585⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6896,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z1990,(R (R Z5714 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2855,(R Z7431 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1107 82),Z5061,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2170,(R (R Z6047 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3061 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4308 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5247,Z1413,Z1413⟩,⟨Z2401,Z6611,Z2401,Z2401⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z656 79),Z4756,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5447,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R Z6972 u92 92),Z2658,Z2658⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z952,(R Z4953 u76 76),Z952,Z952⟩,⟨Z2040,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2040,Z2040⟩,⟨Z2902,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2902,Z2902⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4012 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1171,Z5122,Z1171,Z1171⟩,⟨Z2193,(R Z6302 u92 92),Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R Z7653 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z481,(R (R Z4476 u36 36) u100 100),Z481,Z481⟩,⟨Z1496,(R (R Z5276 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z697 u46 46),Z4793,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,(R (R Z5588 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3542⟩⟩,⟨⟨⟨Z153,Z3791,Z153,Z153⟩,⟨(R u82 Z1012 82),(R Z4997 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2108,(R (R Z5782 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4124,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R (R Z5150 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2245,(R (R Z6374 u24 24) u88 88),Z2245,Z2245⟩,⟨(R Z3198 u46 46),Z7718,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1529,Z5351,Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u15 Z734 15),(R Z4857 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),Z5646,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2771,Z7165,Z2771,Z2771⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4908 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z5694 u112 112),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u63 Z2824 63),(R (R Z7400 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u81 81),(R Z5037 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2146,(R Z5857 u112 112),Z2146,Z2146⟩,⟨(R u90 Z3009 90),(R (R Z7547 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z402 u88 88),Z4261,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1389 u92 92),(R Z5204 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2327 110),Z6534,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3237 63),Z7835,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z591,(R Z4724 u124 124),Z591,Z591⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5394,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4936 u76 76),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2010,Z5729,Z2010,Z2010⟩,⟨Z2871,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1112,(R Z5071 u124 124),Z1112,Z1112⟩,⟨(R u110 Z2174 110),Z6083,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3073,Z7583,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1420 u26 26),(R (R Z5258 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6643,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨Z669,(R Z4764 u112 112),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6981 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z965 u81 81),(R (R Z4962 u76 76) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5769 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2909 u88 88),(R (R (R Z7507 u24 24) u88 88) u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4044 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2214,Z6338,Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z7667 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4500 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1502,(R Z5294 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6746,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u110 Z710 110),(R (R Z4803 u36 36) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1789 u36 36),Z5597,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3557⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3797,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1026,(R Z5001 u76 76),Z1026,Z1026⟩,⟨Z2113,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2113,Z2113⟩,⟨(R u113 Z2955 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z4160,Z354,Z354⟩,⟨(R u90 Z1320 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2254,(R (R Z6382 u24 24) u88 88),Z2254,Z2254⟩,⟨(R Z3202 u46 46),Z7731,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1537 90),(R Z5359 u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2549 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u79 Z742 79),(R (R Z4863 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),(R Z5652 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2781,Z2781⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4881 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1953 102),(R Z5661 u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2791 102),(R (R Z7315 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z173,Z3817,Z173,Z173⟩,⟨Z1051,(R (R Z5010 u76 76) u124 124),Z1051,Z1051⟩,⟨Z2130,(R (R Z5833 u112 112) u124 124),Z2130,Z2130⟩,⟨Z2966,(R (R Z7532 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z377 u24 24),Z4188,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5177,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2266 u36 36),(R (R Z6393 u24 24) u88 88),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u110 Z3215 110),Z7761,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z569,Z4664,Z569,Z569⟩,⟨(R u90 Z1543 90),(R Z5369 u112 112),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2572 113),Z6837,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3397⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3651,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z787 79),(R (R Z4917 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1969 102),Z5706,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R Z5051 u76 76) u112 112),Z1085,Z1085⟩,⟨(R u110 Z2163 110),(R (R Z5871 u112 112) u124 124),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u63 Z3024 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4276 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5235,Z1400,Z1400⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6558,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3245 63),Z7852,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4738 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),(R Z5412 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z939,(R (R (R Z4942 u36 36) u76 76) u100 100),Z939,Z939⟩,⟨Z2025,(R Z5747 u112 112),Z2025,Z2025⟩,⟨(R Z2884 u24 24),(R (R Z7495 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z275,Z3950,Z275,Z275⟩,⟨Z1129,(R Z5086 u124 124),Z1129,Z1129⟩,⟨(R u110 Z2179 110),Z6131,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3089,(R Z7640 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z455,Z4428,Z455,Z455⟩,⟨Z1471,(R (R Z5269 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2477 u46 46),Z6702,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u63 Z3267 63)⟩,⟨⟨Z683,Z4776,Z683,Z683⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5472 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2695 u124 124),(R (R Z7082 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R Z4983 u76 76),Z978,Z978⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2920 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R Z5138 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,(R (R Z6361 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7677 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4548 u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1510,(R (R Z5317 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3323⟩,⟨⟨(R u110 Z717 110),Z4842,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1812 u100 100),(R (R Z5609 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z7131,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R Z4899 u112 112) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2798 102),(R Z7332 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3829,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1058,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1058,Z1058⟩,⟨Z2135,(R Z5839 u112 112),Z2135,Z2135⟩,⟨(R Z2987 u26 26),(R (R Z7538 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z383,(R (R Z4216 u36 36) u100 100),Z383,Z383⟩,⟨Z1343,(R (R Z5188 u112 112) u124 124),Z1343,Z1343⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R Z6399 u24 24) u88 88),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3221,Z7768,Z3221,Z3221⟩⟩,⟨⟨Z579,Z4684,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5376 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6881,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4921 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,(R (R Z5711 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z7423 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5055 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u110 Z2167 110),Z6018,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u63 Z3037 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4304,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,Z5244,Z1404,Z1404⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6595,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1656 u88 88),(R Z5417 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R (R Z6958 u24 24) u88 88),Z2645,Z2645⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z949,(R Z4949 u76 76),Z949,Z949⟩,⟨Z2030,(R Z5752 u124 124),Z2030,Z2030⟩,⟨Z2891,(R (R Z7500 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,⟨(R Z1153 u24 24),(R Z5100 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2186,Z6163,Z2186,Z2186⟩,⟨Z3096,(R Z7649 u92 92),Z3096,Z3096⟩⟩,⟨⟨Z472,(R Z4456 u112 112),Z472,Z472⟩,⟨Z1491,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2511 49),(R Z6719 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z694 u46 46),Z4786,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1737 u38 38),(R Z5503 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7086 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3536⟩⟩,⟨⟨⟨Z146,Z3771,Z146,Z146⟩,⟨(R u82 Z999 82),(R Z4990 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2104,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R (R Z7517 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),Z5145,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2240,(R (R Z6370 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3182,(R Z7687 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1520,Z5345,Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6797 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3327⟩,⟨⟨(R u15 Z730 15),Z4852,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5616 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2762,Z7158,Z2762,Z2762⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4904 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5689 u112 112),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u63 Z2814 63),Z7389,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z1069,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1069,Z1069⟩,⟨Z2140,(R Z5850 u124 124),Z2140,Z2140⟩,⟨(R Z2991 u26 26),(R (R Z7543 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z397,(R Z4240 u112 112),Z397,Z397⟩,⟨Z1366,(R Z5192 u124 124),Z1366,Z1366⟩,⟨(R Z2318 u46 46),Z6503,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3232 63),Z7826,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z587,(R Z4712 u112 112),Z587,Z587⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6927,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R (R Z4933 u76 76) u112 112),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2001,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2001,Z2001⟩,⟨Z2859,(R Z7433 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u82 Z1108 82),Z5062,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2171,Z6063,Z2171,Z2171⟩,⟨(R u127 Z3062 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R (R Z5248 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6623,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z4758 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5454 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,(R Z6975 u92 92),Z2660,Z2660⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,(R Z4955 u76 76),Z961,Z961⟩,⟨Z2050,(R (R Z5765 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2906,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2906,Z2906⟩⟩,⟨⟨(R u102 Z293 102),Z4028,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z5124,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z6306,Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R Z7659 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4484,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1497,(R Z5288 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z6736 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,(R Z4795 u112 112),Z702,Z702⟩,⟨Z1783,Z5593,Z1783,Z1783⟩,⟨(R u49 Z2706 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩⟩,⟨⟨⟨Z155,Z3793,Z155,Z155⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4998 u76 76) u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2109,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1280,Z1280⟩,⟨Z2248,(R (R Z6375 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3199,Z7724,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4585 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1531 90),Z5352,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2544 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3353⟩,⟨⟨(R u15 Z735 15),(R (R Z4860 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),(R Z5647 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z7166,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4909 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5699,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u63 Z2826 63),(R (R Z7401 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1074 u81 81),(R (R Z5038 u76 76) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2150,(R (R Z5858 u112 112) u124 124),Z2150,Z2150⟩,⟨(R u90 Z3010 90),(R (R Z7549 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z403 u88 88),Z4263,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1390 u92 92),(R Z5206 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z6539,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z7836,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨Z1606,(R Z5399 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z4937 u76 76),Z917,Z917⟩,⟨Z2015,(R Z5730 u124 124),Z2015,Z2015⟩,⟨Z2873,(R (R Z7490 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨(R u82 Z1119 82),Z5072,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u110 Z2175 110),Z6095,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3080,Z7624,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5264 u112 112),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6647,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5467 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),Z7017,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z966 u81 81),(R (R Z4964 u76 76) u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z2059 102),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2910 u88 88),(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4052 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨Z2217,(R (R Z6350 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R Z7668 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4504,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1503,(R Z5307 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨Z711,Z4827,Z711,Z711⟩,⟨Z1808,(R (R Z5598 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z7111 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3559⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1027,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1027,Z1027⟩,⟨Z2116,(R (R Z5787 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R (R Z7526 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z357,Z4168,Z357,Z357⟩,⟨(R u90 Z1321 90),(R Z5168 u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2255,(R (R Z6384 u24 24) u88 88),Z2255,Z2255⟩,⟨(R Z3203 u46 46),Z7749,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4636 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),Z5360,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),(R Z6818 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3372⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1907 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2782 102),(R (R Z7309 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4882,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1954 102),Z5662,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2793 102),(R (R Z7317 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z179,Z3820,Z179,Z179⟩,⟨Z1052,(R Z5011 u76 76),Z1052,Z1052⟩,⟨Z2131,(R Z5834 u112 112),Z2131,Z2131⟩,⟨Z2976,(R (R Z7534 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z378 u24 24),Z4208,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5179 u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6394 u24 24) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u110 Z3217 110),Z7762,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z573,(R Z4668 u124 124),Z573,Z573⟩,⟨(R u90 Z1544 90),(R Z5371 u124 124),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6846,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3399⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u79 Z792 79),(R Z4918 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5707 u124 124),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u127 Z2841 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1086,Z1086⟩,⟨Z2164,(R Z5872 u124 124),Z2164,Z2164⟩,⟨(R u63 Z3025 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4288,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6571,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z632 15),(R Z4740 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1631 u24 24),(R (R Z5413 u112 112) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3716,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,(R Z4944 u76 76),Z940,Z940⟩,⟨Z2027,(R (R Z5748 u112 112) u124 124),Z2027,Z2027⟩,⟨(R Z2885 u24 24),(R (R Z7496 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z3954,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1148,(R (R Z5092 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u110 Z2180 110),Z6139,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3091,(R Z7642 u92 92),Z3091,Z3091⟩⟩,⟨⟨Z459,(R (R Z4432 u36 36) u100 100),Z459,Z459⟩,⟨Z1478,(R (R Z5270 u36 36) u100 100),Z1478,Z1478⟩,⟨(R Z2478 u46 46),Z6706,(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z688,(R Z4780 u112 112),Z688,Z688⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5492 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2696 u100 100),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z4987 u76 76) u112 112),Z979,Z979⟩,⟨Z2083,(R (R Z5776 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4092 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z5140,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2236,(R (R Z6362 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z7679 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4560 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1514,Z5340,Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z718,Z4848,Z718,Z718⟩,⟨(R Z1813 u100 100),(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z7132,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4900 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5669 u36 36) u100 100),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u102 Z2799 102),(R Z7336 u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3830,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1063,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1063,Z1063⟩,⟨Z2136,(R Z5847 u112 112),Z2136,Z2136⟩,⟨(R Z2988 u26 26),(R (R Z7539 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z386,Z4224,Z386,Z386⟩,⟨Z1350,(R Z5189 u112 112),Z1350,Z1350⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨(R u110 Z3222 110),Z7788,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z580,(R Z4688 u124 124),Z580,Z580⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5377 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R (R Z6887 u24 24) u88 88),Z2594,Z2594⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z4922 u76 76),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z1984,(R (R Z5712 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u127 Z2850 127),(R Z7424 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R (R Z5056 u76 76) u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u110 Z2168 110),Z6031,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3056 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4305 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1411,(R Z5245 u124 124),Z1411,Z1411⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6603,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4749 u76 76) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5432,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2647,(R Z6959 u92 92),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z950,(R (R Z4950 u76 76) u124 124),Z950,Z950⟩,⟨Z2038,(R (R Z5761 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2896,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2896,Z2896⟩⟩,⟨⟨Z287,Z4000,Z287,Z287⟩,⟨(R Z1154 u24 24),Z5115,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z6238 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3124,(R Z7650 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z477,(R Z4464 u124 124),Z477,Z477⟩,⟨Z1494,(R (R Z5274 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2513 49),Z6726,(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z695 u46 46),(R (R Z4789 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u102 Z1755 102),(R (R Z5504 u112 112) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2700,(R (R Z7087 u24 24) u88 88),Z2700,Z2700⟩,Z3538⟩⟩,⟨⟨⟨Z149,Z3773,Z149,Z149⟩,⟨(R u82 Z1000 82),(R Z4991 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2105,(R (R Z5780 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4116 u76 76) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R Z5146 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,(R (R Z6371 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3188,Z7700,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4577 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),(R Z5348 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,(R (R Z6798 u24 24) u88 88),Z2541,Z2541⟩,Z3328⟩,⟨⟨(R u15 Z731 15),(R Z4855 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5630 u124 124),Z1871,Z1871⟩,⟨Z2764,Z7161,Z2764,Z2764⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z4905 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1962 102),Z5690,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2815 63),Z7395,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2144,(R Z5852 u124 124),Z2144,Z2144⟩,⟨(R u90 Z2998 90),(R (R Z7545 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4244,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z5197,Z1382,Z1382⟩,⟨(R Z2319 u46 46),Z6507,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3234 63),Z7831,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z588,(R (R Z4716 u112 112) u124 124),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5381 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4934 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2002,(R (R Z5716 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2860,Z7436,Z2860,Z2860⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u82 Z1109 82),(R (R Z5063 u36 36) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2172,Z6067,Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R Z7567 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1415 u26 26),(R Z5254 u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z658 79),Z4760,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6977 u92 92),Z2665,Z2665⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z963,(R (R (R Z4956 u36 36) u76 76) u100 100),Z963,Z963⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5766 u36 36) u100 100) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R (R (R Z7505 u24 24) u88 88) u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z294,Z4032,Z294,Z294⟩,⟨(R Z1177 u88 88),(R Z5125 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,Z6323,Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z7660 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4492,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,Z5289,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u110 Z704 110),Z4796,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1786 u36 36),(R Z5594 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨Z1023,(R Z4999 u76 76),Z1023,Z1023⟩,⟨Z2110,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),(R (R Z5154 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2249,(R (R Z6378 u24 24) u88 88),Z2249,Z2249⟩,⟨(R Z3200 u46 46),Z7726,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z536,(R (R Z4587 u36 36) u100 100),Z536,Z536⟩,⟨(R u90 Z1532 90),(R (R Z5353 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3355⟩,⟨⟨(R u15 Z736 15),(R (R Z4861 u36 36) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1899 102),(R (R Z5648 u112 112) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),Z7172,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4910 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1966 102),(R Z5700 u124 124),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2829,(R (R Z7403 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1075 u81 81),(R Z5039 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2151,(R Z5859 u112 112),Z2151,Z2151⟩,⟨(R u90 Z3011 90),(R (R Z7550 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4264,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1392 u92 92),Z5209,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6543,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3239 63),Z7846,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4734 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),(R Z5401 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3701,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z922,(R Z4939 u76 76),Z922,Z922⟩,⟨Z2016,(R Z5734 u112 112),Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R (R Z7491 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3902,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1120 82),(R (R Z5078 u36 36) u100 100),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨Z3085,Z7625,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4360,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z5265,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6655,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3264⟩,⟨⟨Z676,Z4771,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,(R (R Z7054 u24 24) u88 88),Z2680,Z2680⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z967 u81 81),(R Z4979 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2060 102),(R (R Z5771 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2911 u88 88),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,Z5131,Z1248,Z1248⟩,⟨Z2219,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R Z7670 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4508 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1504,(R (R Z5308 u112 112) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6777,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨Z714,(R (R Z4828 u36 36) u100 100),Z714,Z714⟩,⟨Z1809,Z5600,Z1809,Z1809⟩,⟨(R u113 Z2732 113),(R Z7115 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3560⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3810,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1037,(R Z5004 u76 76),Z1037,Z1037⟩,⟨Z2119,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2119,Z2119⟩,⟨(R u113 Z2958 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,(R Z4176 u112 112),Z366,Z366⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5169,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2258,(R (R Z6389 u24 24) u88 88),Z2258,Z2258⟩,⟨(R u110 Z3209 110),Z7754,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4640,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),(R Z5361 u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),(R Z6819 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3380⟩,⟨⟨(R u79 Z744 79),(R (R Z4865 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z5655,Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R (R Z7310 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27832 ok27832)
