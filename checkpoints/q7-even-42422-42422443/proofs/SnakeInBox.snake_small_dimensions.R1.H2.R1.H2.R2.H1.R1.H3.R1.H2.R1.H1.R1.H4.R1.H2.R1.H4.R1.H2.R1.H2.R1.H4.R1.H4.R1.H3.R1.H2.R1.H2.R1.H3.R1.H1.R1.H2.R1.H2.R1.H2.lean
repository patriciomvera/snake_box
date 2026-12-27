import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 891802892078989348) (lf 57349)) (node (lf 121508719763613) (lf 105562780467216) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 8265123242996786741326) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645))) (node (node (lf 9731907719) (lf 3506491) (lf 990885383489945642) (lf 9731907719)) (node (lf 1400995) (lf 864774696976515096) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 1004393985764278284) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 129755190755432) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3375457) (lf 1098981670956761148) (lf 13892706439)) (node (lf 10994736874783047434250) (lf 100066832859176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 1004403882979688484) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 74773770731528) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 11677319203) (lf 1099008059235991656) (lf 12282159239)) (node (lf 31339772796951) (lf 136351656640566) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900407449987498068) (lf 1098983324385181746) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 114852675792889672121417788) (lf 7748461254658811691028) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335443) (lf 3326221) (lf 1098968476817227812) (lf 1335443)) (node (lf 516123) (lf 9298023783451228373008) (lf 516123) (lf 516123)) (node (lf 16980091037) (lf 9150593984532266614870) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 122609103339594) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3293509) (lf 846777890384609336) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 7600815248872875294748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 945860934504169484) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 6051198663690790535176) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3309929) (lf 107759119564868) (lf 720655664502898824)) (node (lf 12684927117) (lf 864783493069537320) (lf 12684927117) (lf 12684927117)) (node (lf 48933972369477) (lf 990896932388569124) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 9002749775282748817420) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 1008919577168183374) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 117661569302606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1062972119954849848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 945837291111841812) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 846767996390572070) (lf 10000375941)) (node (lf 1826967) (lf 9298167898639304491024) (lf 1826967) (lf 1826967)) (node (lf 869299194305118368) (lf 765686709819359240) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 129755190755408) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3457359) (lf 9002920936257845018680) (lf 13624500363)) (node (lf 31338833174565) (lf 119857237147676) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832672909) (lf 860285395295158292) (lf 14832672909) (lf 14832672909)) (node (lf 7852679251) (lf 6789149491433807593480) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3506553) (lf 990902974870650954) (lf 14161240211)) (node (lf 855780147877691534) (lf 8265123222106065813544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 91266445205542) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955257345633878072) (lf 990868890010124300) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107389979) (lf 6420169578360718196752) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719513) (lf 136354475212896) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 891820491177246788) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 1062930883168501780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 91266445148198) (lf 13355786375)) (node (lf 10805813393) (lf 95667712540696) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 105012487979016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 122610311200856) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537279629) (lf 3539287) (lf 7748515319844572790844) (lf 10537279629)) (node (lf 7046897705) (lf 1008892084881096732) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 122605479329812) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 846751502105542664) (lf 2007157) (lf 2007157))) (node (node (lf 702645114753925252) (lf 9663963152) (lf 134148204068944) (lf 702645114753925252)) (node (lf 32439284424723) (lf 7600923345159537033262) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 1062954526829281322) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 7748371182666264117268) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 7600815242275805528080) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064487979) (lf 1008911876090396736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 1004423676336767044) (lf 1843423) (lf 1843423)) (node (lf 1056889) (lf 828752496758816804) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 945846087204864036) (lf 90119)) (node (lf 121508719730829) (lf 119856431841296) (lf 121508719730829) (lf 121508719730829)) (node (lf 1423205656265465914) (lf 9298167932724164952142) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106994141370981130044981282) (lf 1062958376529264710) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3326269) (lf 828760193340211250) (lf 84122371432581)) (node (lf 1315106069458231330) (lf 7896134288639582126104) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13289160840) (lf 860288693293219852) (lf 13289160840) (lf 13289160840)) (node (lf 8389501029) (lf 134148204068959) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 3490145) (lf 1062952873401057340) (lf 1140973581)) (node (lf 15772016811) (lf 11274977320) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 891817740586237988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 8707854069482969071624) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301653) (lf 12885426211) (lf 31337759301653) (lf 31337759301653)) (node (lf 30239992635415) (lf 117660227125306) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1004410481391730744) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 7231970434992514236436) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 1098968476817358884) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 9150512881256066826256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 107764958093380) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 115461539381328) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3227975) (lf 9002857885863061717048) (lf 5033287691)) (node (lf 127005338443943) (lf 9150341751067296202780) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 1004423672578670604) (lf 14698504331) (lf 14698504331)) (node (lf 7449976937) (lf 7748299118475156291592) (lf 7449976937) (lf 7449976937))) (node (node (lf 87970662154376) (lf 3309933) (lf 1062957271447568452) (lf 87970662154376)) (node (lf 103365502861452) (lf 9298023796645367906344) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327672045651) (lf 122606553202724) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440295513) (lf 801717704855011340) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101715094446217) (lf 5756068777307456864272) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023607) (lf 138552290541646) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 1004410481660166204) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 1062930883168305172) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 882796793409601574) (lf 13221798021)) (node (lf 1318945) (lf 7084252369413516525592) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 1004403881100640264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 134155384815696) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559941) (lf 3162451) (lf 101162049732664) (lf 15944059559941)) (node (lf 2751782921) (lf 9150404801462079504412) (lf 2751782921) (lf 2751782921)) (node (lf 120959836651660) (lf 882810540257738772) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255332403) (lf 747672310840082440) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3375485) (lf 990907372917112912) (lf 15944596496403)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 882810541734133802) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410315284664) (lf 945832893468000268) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127515) (lf 7600761199080276983824) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297241) (lf 8265006136212335362102) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853149) (lf 1004413780731969604) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 7231871364596804927524) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 1062940778773151782) (lf 13355901063)) (node (lf 12953329817) (lf 100065759117336) (lf 12953329817) (lf 12953329817)) (node (lf 1613957) (lf 74773770788872) (lf 1613957) (lf 1613957)) (node (lf 8255283307) (lf 129755190755416) (lf 8255283307) (lf 8255283307))) (node (node (lf 1286285) (lf 3342681) (lf 891816086218522684) (lf 1286285)) (node (lf 92919941079177) (lf 8265123215508996046876) (lf 92919941079177) (lf 92919941079177)) (node (lf 999912930287337614) (lf 105013293416468) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 7748515291257270468616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 1062964968028831826) (lf 85771907383428)) (node (lf 11289920815357025861650) (lf 9150449847353957941294) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 882810542271004722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 9002749779680795328532) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 8264898028930557345808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399648939) (lf 8265105220901695832128) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 1062957277017636932) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056833) (lf 828752498369429540) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1062939679261327396) (lf 1106053)) (node (lf 8117414157133615939724) (lf 7084369458605781860368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 1008926169741606996) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 111057050402890) (lf 1876163) (lf 1876163))) (node (node (lf 10268778629) (lf 3440961) (lf 990889780731052082) (lf 10268778629)) (node (lf 11342749829) (lf 1116976278525345816) (lf 11342749829) (lf 11342749829)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 5460866824533992112136) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957193) (lf 3195235) (lf 107759119499332) (lf 1140957193)) (node (lf 102816082649227) (lf 138549740404776) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 105014366961700) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 666609716033650700) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846089) (lf 688195) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669491) (lf 113262583201856) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 101161445752888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 8707709960891962720276) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 801731999043043366) (lf 4630618117)) (node (lf 1564833) (lf 1116971880478834704) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1004379691844468744) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 6376063056) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3162443) (lf 8117450199120411656248) (lf 9597722763)) (node (lf 127005875364007) (lf 7084333436405832597532) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1062954524816015372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909417) (lf 8707529810309797806088) (lf 909417) (lf 909417))) (node (node (lf 5570453523) (lf 3178869) (lf 108858631127110) (lf 5570453523)) (node (lf 1062952877562298508) (lf 9298086847040151207976) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 64327135158293) (lf 1004410480183771174) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621024345) (lf 9002839847275296391180) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 828750302635278484) (lf 6715299469142098378768) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953443865) (lf 16643981396) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 122608163618876) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 9002956945263654748180) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 909818391173873702) (lf 2617368583)) (node (lf 6509830173) (lf 92369177608216) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 891817738707189768) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094371930122) (lf 3375445) (lf 990893079266000952) (lf 1206980094371930122)) (node (lf 57727112241161) (lf 9298023790048298139676) (lf 57727112241161) (lf 57727112241161)) (node (lf 129757137633420) (lf 105013293219860) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 9002758780282980319240) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 120952453791824) (lf 10182728842672787832836)) (node (lf 4362461201) (lf 11677630510) (lf 4362461201) (lf 4362461201)) (node (lf 48934106587207) (lf 1004413778987139114) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200461496) (lf 1062926485121859596) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14698111115) (lf 8264843985735028801552) (lf 14698111115) (lf 14698111115)) (node (lf 136901614182553) (lf 9150593966940080570422) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103322218653) (lf 945863686705791044) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 747687704002871332) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 8707773023381373927466) (lf 13745036271623)) (node (lf 15101075617) (lf 10201235480) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 1062924286098661384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 134155384815704) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239499) (lf 3490139) (lf 103359999246396) (lf 3154239499)) (node (lf 101166412513444) (lf 6862972514117985091624) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510223439) (lf 1062972117538930708) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 8707773004689676255240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 783718705078321192) (lf 1098993765584797778) (lf 5838675991)) (node (lf 133603213598867) (lf 1135002771931168814) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603545) (lf 105015306485810) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 8707610881700160389140) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 6715398548333900709904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 981897974504915022) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 1099000917779185732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 846766895805202468) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 945846088681275428) (lf 1138823)) (node (lf 270359) (lf 7896071233846752313360) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 1135030259721961556) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 122609103208522) (lf 1892547) (lf 1892547))) (node (node (lf 11342585993) (lf 3178821) (lf 945853784188928050) (lf 11342585993)) (node (lf 30239724216359) (lf 9150593950447406153752) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 1004413776973873164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909415) (lf 630578720528236552) (lf 909415) (lf 909415))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 8117513256112264724548) (lf 82209907356971112272592904)) (node (lf 15906201765) (lf 9150404808059149271080) (lf 15906201765) (lf 15906201765)) (node (lf 1089988771729391762) (lf 945846088077295652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 6125057699778824273932) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252196339615170568) (lf 16643981379) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 122607895248952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 882786896731209748) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 828753597881057318) (lf 9463472261)) (node (lf 1564827) (lf 9150548910053085855760) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 1004392885984198664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 122610311200848) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3293515) (lf 891813886658396216) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 105563585773596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611403) (lf 860277698713649172) (lf 15906611403) (lf 15906611403)) (node (lf 893009) (lf 738665111048454152) (lf 893009) (lf 893009))) (node (node (lf 14161191059) (lf 3252619) (lf 111056580640842) (lf 14161191059)) (node (lf 25841409253391) (lf 1116985074618368040) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 1004418176765280294) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943288) (lf 882782498684698636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617518104) (lf 138552827412566) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12839492374438441861204) (lf 105015977771068) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 1098959680724205588) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 945847187119161382) (lf 4765048839)) (node (lf 4362346513) (lf 756688305919426584) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 105012487913480) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 1098993770618060882) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940491) (lf 3359063) (lf 1062950674377801784) (lf 9731940491)) (node (lf 31338833158153) (lf 8265069172313467502620) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 1004418175557320724) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 8707664918298619166728) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 3408255) (lf 120953259130960) (lf 10182981046450943836164)) (node (lf 335889) (lf 6863008546213539004462) (lf 335889) (lf 335889)) (node (lf 103366625961301253300994070) (lf 105014769680426) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255266875) (lf 1062926485121990668) (lf 8255266875) (lf 8255266875))) (node (node (lf 15944730714125) (lf 92368640737296) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424628641944) (lf 7896134310629814681664) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 794719) (lf 107758515585092) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 9002758795676143108132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740061028098481635332) (lf 3178809) (lf 1062942977796210730) (lf 9740061028098481635332)) (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 860268902083624972) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 1062970471157170268) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3277149) (lf 1098981670956695612) (lf 13892722831)) (node (lf 101166412497032) (lf 7895990182247599030312) (lf 101166412497032) (lf 101166412497032)) (node (lf 1513262256791076880) (lf 860280998322323492) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138555110105330) (lf 1062924286098538504) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282175639) (lf 837761900606865448) (lf 129749620686936) (lf 12282175639)) (node (lf 1089973376418857106) (lf 105565330604086) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769429) (lf 105015306551346) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329235005) (lf 8707628896098669903892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730843) (lf 9150368766067990708240) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 8043744299713359953998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 122608834707526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157563659344150720) (lf 882795692824231972) (lf 1157563659344150720) (lf 1157563659344150720)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 909817290051633188) (lf 90117)) (node (lf 103914386137229) (lf 113259361976336) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 9150566958536455831630) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 108864469794886) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3522875) (lf 8707854088174666743850) (lf 92919001325703)) (node (lf 1466531) (lf 7896071238244798824472) (lf 1466531) (lf 1466531)) (node (lf 1622212) (lf 860280996711710732) (lf 1622212) (lf 1622212)) (node (lf 9224444023324234301610) (lf 129749620686943) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3408225) (lf 990895279094595644) (lf 13892968591)) (node (lf 10994736881380117200906) (lf 102265856147496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 860290893927120932) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 1062924286098604040) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 11678277678) (lf 14429642887) (lf 14429642887)) (node (lf 65424767508531) (lf 138550679928886) (lf 65424767508531) (lf 65424767508531)) (node (lf 12691792317210438565912) (lf 1099000916571226162) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 114852565098911132447113276) (lf 828743701202665492) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 990882084955062308) (lf 7158066364012550996100)) (node (lf 778267) (lf 927820693713305616) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 9298167937122211463254) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1062960575552520266) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3342661) (lf 846777890921480248) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 756690504942682140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 1004418175020449804) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 6124985639985762959368) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 3342697) (lf 1098986069003272260) (lf 79724123619464)) (node (lf 15906349221) (lf 7896071247040891846696) (lf 15906349221) (lf 15906349221)) (node (lf 64327403610195) (lf 1004423674189283364) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 747674510937079820) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 123156241842260) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 119860592590926) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1098983324787834936) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 81369766690836) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 882796791798988838) (lf 11074117765)) (node (lf 1564815) (lf 6198808653873847435288) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 1004396184519131144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 129749620613200) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 945857082321141816) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906414733) (lf 1004403881905946644) (lf 15906414733) (lf 15906414733)) (node (lf 7852679219) (lf 6936723444023752441864) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3539321) (lf 111057654448202) (lf 14161436819)) (node (lf 1071961176664260774) (lf 9150593959243499175976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 122606687420454) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 76972793921548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 85771570872336) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 138553498501216) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218715) (lf 1004411581708681284) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 1098959680724336660) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 1062940778773020710) (lf 11208351879)) (node (lf 12953329821) (lf 7084333434206809341976) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 122604674023432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 12818645080) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537279629) (lf 3178841) (lf 882808886963765308) (lf 10537279629)) (node (lf 7046766601) (lf 1116978477548601372) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717199) (lf 990896931314827284) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867109) (lf 8117414143935113560072) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 702645114753925252) (lf 10939924496) (lf 1099008059235991632) (lf 702645114753925252)) (node (lf 63225878470707) (lf 864786791604420654) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 1062972119015325738) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 738671708655091732) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 756683907872915472) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 1116998268757901376) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 107764958167108) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7748461263454904713252) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 90165859713060) (lf 155655)) (node (lf 6936696433977169445004) (lf 123154966773776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1423205656064114716) (lf 981902372551442516) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3350935) (lf 846774592386596914) (lf 92918464454789)) (node (lf 10773348921001831055364) (lf 8043708241229526974488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1622152) (lf 1004403881369075724) (lf 1622152) (lf 1622152)) (node (lf 1639378441399517284) (lf 134155384815720) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 44531361898509) (lf 3514795) (lf 1098981670956892220) (lf 44531361898509)) (node (lf 12550758539) (lf 117659019165736) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 1004411579561197604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896951) (lf 1062924286098735112) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 1004411580903374904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245757) (lf 846758099175309332) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 9003074047650059616292) (lf 4630585349)) (node (lf 1319067) (lf 963849490866536464) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 14966128703) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 115455096930384) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885902347) (lf 3260743) (lf 882806687403638840) (lf 2885902347)) (node (lf 100616656707719) (lf 9297915703657241051164) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 105012756545548) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 666607517547266056) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 3342701) (lf 1098986069003403332) (lf 1204243)) (node (lf 129754989936804) (lf 927833887852838952) (lf 129754989936804) (lf 129754989936804)) (node (lf 51132995624981) (lf 1062954526426628132) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077785) (lf 8707664920497642422284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101715631349897) (lf 6198790635077291409424) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772715033) (lf 14362001492) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605909) (lf 909832140706365500) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 1098959680724140052) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8707745999584586399782) (lf 1105927)) (node (lf 2214830105) (lf 7600761203478323494936) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 860290892048072712) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 115461539430482) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 3195219) (lf 1062950674377605176) (lf 9887580933094851559428)) (node (lf 7046766631) (lf 7600923335263932383260) (lf 7046766631) (lf 7046766631)) (node (lf 129755929673868) (lf 1004410478975811604) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 8117315064743311228936) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496389) (lf 3391869) (lf 115455700910160) (lf 15944596496389)) (node (lf 4362461225) (lf 102266258800686) (lf 4362461225) (lf 4362461225)) (node (lf 102762974726248130400632852) (lf 882798991828877354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 8707809035685718540300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 702640712344371216) (lf 12550627475) (lf 12550627475)) (node (lf 106115288604825) (lf 9150449851752004452406) (lf 106115288604825) (lf 106115288604825)) (node (lf 139103053766813) (lf 107764957970500) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 7453232293481722200100) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 1098969576328986662) (lf 13356032135)) (node (lf 15100813465) (lf 102264782405656) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 122604674154504) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 129757338239064) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 3359067) (lf 909830484191166524) (lf 1140973575)) (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 81370840555540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316500) (lf 882780299661443080) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85772108734596) (lf 10939990040) (lf 1098993765584666706) (lf 85772108734596)) (node (lf 102816619585683) (lf 9298023799943902789678) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 882803389875388466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 7231871355800711905300) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 9298140903429819285568) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537232) (lf 1062972120760156228) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 8707691955289546227748) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1098968476817162276) (lf 1138821)) (node (lf 8117414155484147122316) (lf 819734302656217104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 1117012562409111636) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 122609103142986) (lf 1876131) (lf 1876131))) (node (node (lf 11342520453) (lf 3506497) (lf 97863514849330) (lf 11342520453)) (node (lf 15369314469) (lf 8265105198911463276568) (lf 15369314469) (lf 15369314469)) (node (lf 58829174300683) (lf 891817738975625228) (lf 58829174300683) (lf 58829174300683)) (node (lf 1941733) (lf 6124949611188743929864) (lf 1941733) (lf 1941733))) (node (node (lf 44531361882121) (lf 3228003) (lf 1062957271447371844) (lf 44531361882121)) (node (lf 8633913991695749628042) (lf 7084369471799921393704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 90166329475108) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 666609717644263436) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 15033720928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107859607) (lf 12885590080) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 122607895183416) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653501) (lf 9002857866071852417044) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 1826977) (lf 1134986279256752144) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 1004384089891045384) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 14965997648) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3195211) (lf 882806689014251576) (lf 10403029131)) (node (lf 6715398561535624495238) (lf 9297942725255005323292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722117) (lf 1062972117002059788) (lf 14832722117) (lf 14832722117)) (node (lf 8657936489) (lf 6125057697579801018376) (lf 8657936489) (lf 8657936489))) (node (node (lf 10134659219) (lf 3277173) (lf 1062958370958999622) (lf 10134659219)) (node (lf 129754989887628) (lf 963862685006069800) (lf 129754989887628) (lf 129754989887628)) (node (lf 51133264076869) (lf 1004411579695415334) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621024313) (lf 846753701128798220) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 828746454143238280) (lf 7084234350616960499728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023593) (lf 16912449620) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 945860937725395004) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007679) (lf 990873288056700948) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 91265371340838) (lf 4764852231)) (node (lf 2214797329) (lf 6715371531134182948888) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 115455701016658) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094170578948) (lf 3391829) (lf 101162049798200) (lf 1206980094170578948)) (node (lf 3825541157) (lf 927827290783072284) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 81370236452884) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 765686710423339016) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 3539325) (lf 6980042832) (lf 83418980732527781374738436)) (node (lf 532527) (lf 123156980039726) (lf 532527) (lf 532527)) (node (lf 65426781003847) (lf 105014769614890) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 1098955282677694476) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 9150287701274697891856) (lf 14698373275) (lf 14698373275)) (node (lf 864792845495894168) (lf 864793388674187322) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353181) (lf 945863680263340100) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 8117315080136474017828) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 93464394596394) (lf 13745036271621)) (node (lf 8265006124671490523280) (lf 117657945423896) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736550504384708614) (lf 1062972116733624328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 120959097700444) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3539291) (lf 990895278289190972) (lf 9731956875)) (node (lf 92919873962120) (lf 7084333443002902364200) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412305) (lf 1098983322371915796) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028069) (lf 74772696924168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 11274616867) (lf 120953259130968) (lf 5838921751)) (node (lf 837769598262853778) (lf 8265123225404600696878) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 97862910869554) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 9002758786880050085908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 1008919572671791182) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471083827036192) (lf 1004413780866187334) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018081) (lf 8117414159328276348964) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 990882084149723172) (lf 1204359)) (node (lf 778273) (lf 8043645186436697161744) (lf 778273) (lf 778273)) (node (lf 12953559197) (lf 8265123247394833252438) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891))) (node (node (lf 11342651529) (lf 3195205) (lf 990889780731117618) (lf 11342651529)) (node (lf 30239724199943) (lf 6420223628153316507676) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 105012756348940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 909391) (lf 8117197971152999383048) (lf 909391) (lf 909391))) (node (node (lf 79724190736521) (lf 3178857) (lf 945863680867319876) (lf 79724190736521)) (node (lf 12684976269) (lf 7084387486198430908456) (lf 12684976269) (lf 12684976269)) (node (lf 1089990970752647314) (lf 1004418176631062564) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 6789140486433576091660) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210760) (lf 16644595832) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 101162049855544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 8117450179329202356244) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 1826971) (lf 8265123208911926280208) (lf 1826971) (lf 1826971)) (node (lf 106115557171361) (lf 747672311309844488) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 12818645072) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3342667) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 113260167282716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722061) (lf 1004392886789505044) (lf 14832722061) (lf 14832722061)) (node (lf 860241) (lf 738665111585325064) (lf 860241) (lf 860241))) (node (node (lf 12013723795) (lf 3375481) (lf 990902974870585418) (lf 12013723795)) (node (lf 61026049810471) (lf 1134999473396285480) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 122606687289382) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 9002893890470824935436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378251) (lf 8264825971336519286800) (lf 1946378251) (lf 1946378251)) (node (lf 11511308765289750265880) (lf 123159932829786) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839366271999406669852) (lf 122608163815484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105591) (lf 990873288862040084) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 945847188192903206) (lf 9597689991)) (node (lf 6509830161) (lf 7895963151853741735960) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 74773166686216) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 1099000918718709842) (lf 8121032807) (lf 8121032807))) (node (node (lf 10537246859) (lf 3408215) (lf 1098979471933636664) (lf 10537246859)) (node (lf 57728185999397) (lf 9150512887853136592924) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 81369766551572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 828737103596027912) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187332) (lf 3441023) (lf 1062970465587003472) (lf 10182981046451145187332)) (node (lf 532497) (lf 7084369475098456277038) (lf 532497) (lf 532497)) (node (lf 103367511432038939215151126) (lf 990896932791222314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 9003074034455920082956) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 6715371526736136437776) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150449853405433495704) (lf 8043708263219759530048) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 778331) (lf 122608700555332) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 765702103586127908) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740061028098951421958) (lf 3277113) (lf 8707809052178392956970) (lf 9740061028098951421958)) (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 1004384090159480844) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3293533) (lf 990895278289256508) (lf 11745222795)) (node (lf 1400875) (lf 8264925063722461151272) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 860285396368900132) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 945830694444744712) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429659287) (lf 864783498371137576) (lf 134148204068952) (lf 14429659287)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332377) (lf 990896933328093234) (lf 53332287332377) (lf 53332287332377)) (node (lf 68726792364093) (lf 6936804515414115024916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 9297942718657935556624) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 8265105228598277226574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 8117450188125295378468) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 909817290588504100) (lf 155653)) (node (lf 121506572181645) (lf 9664364560) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 9298140911126400680014) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 108858631249990) (lf 942183) (lf 942183))) (node (node (lf 10268778631) (lf 3178813) (lf 1062942977796407338) (lf 10268778631)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 13289160840) (lf 1004396184787566604) (lf 13289160840) (lf 13289160840)) (node (lf 1941613) (lf 129757338239080) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 8707854098070271393852) (lf 7600842263877932630150)) (node (lf 12550791339) (lf 105564391079976) (lf 12550791339) (lf 12550791339)) (node (lf 102157552558725185994768402) (lf 882810541331480612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 1098953083654438920) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 11677491246) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 105565599039546) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 860290895269298232) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 828743702276407316) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3195157) (lf 9003001990056021557284) (lf 872488965)) (node (lf 188431) (lf 7896134284241535614992) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1062972121162809418) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3162439) (lf 8117414170323392626744) (lf 5033271307)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197963) (lf 105012756414476) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 6936642379230459625480) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 3178861) (lf 990899677141106756) (lf 87970662170764)) (node (lf 15906152589) (lf 8265006128515753967656) (lf 15906152589) (lf 15906152589)) (node (lf 48933972369429) (lf 105014367158308) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 8707610877302113878028) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1008923975214694486) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558569) (lf 123159127523406) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 1099000916973879352) (lf 53332555817045) (lf 53332555817045)) (node (lf 9335178535360133824700) (lf 990873288056635412) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 7748515307749944885286) (lf 11074183301)) (node (lf 1826959) (lf 85772107743256) (lf 1826959) (lf 1826959)) (node (lf 9445602264933595545760) (lf 1004400582565707784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369543845) (lf 129757338239056) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3539279) (lf 101160975990840) (lf 1155085)) (node (lf 57727112241189) (lf 136349911810076) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611341) (lf 860290892853379092) (lf 15906611341) (lf 15906611341)) (node (lf 7986896947) (lf 7231871349203642138632) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 1062960569982451786) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 9298167911833444024360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1099000915765919782) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 1062926485121794060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 6862891436130552741904) (lf 10537361547) (lf 10537361547)) (node (lf 101717107875993) (lf 138555109113976) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709890977949) (lf 909834889686761540) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 6789149506826970382372) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 1098969576328855590) (lf 13355835527)) (node (lf 15100813469) (lf 783709903683698712) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 1004423672310235144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 6980100184) (lf 1925227) (lf 1925227))) (node (node (lf 1187981) (lf 3211609) (lf 8117450201319434911804) (lf 1187981)) (node (lf 57728185999369) (lf 1134992876326518812) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 990873288258060308) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 846751503716155400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85772108734610) (lf 9664225296) (lf 990907372917162066) (lf 85772108734610)) (node (lf 11289668611578869858322) (lf 7896071250339426730030) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999917328870719638) (lf 1098983323848310826) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 8117306064141126238228) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 7895963147455695224848) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 1135012667535818816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 107759119622212) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 828752497295687716) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 990882084149657636) (lf 155659)) (node (lf 8117288054694580748428) (lf 136349106503696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1423205656265465884) (lf 1008923970718318676) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349))) (node (node (lf 9731907717) (lf 3375425) (lf 882803388868755506) (lf 9731907717)) (node (lf 10773348921001831055364) (lf 981868287690965016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1605768) (lf 860290892316508172) (lf 1605768) (lf 1605768)) (node (lf 16980484331) (lf 1099008064269221996) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973577) (lf 3539297) (lf 9003074060844199149628) (lf 1140973577)) (node (lf 15772115115) (lf 123156577386536) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 909832139095752740) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 1098953083654569992) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 12885450816) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407757334) (lf 136351925076026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 1004413779926663224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180221) (lf 846758099712180244) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 765703203097755686) (lf 1409392645)) (node (lf 1319063) (lf 981863889644453904) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 12818645087) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 122609640030288) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033385995) (lf 3293511) (lf 7748515317645549535288) (lf 5033385995)) (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 76972794044428) (lf 129207314800843) (lf 129207314800843)) (node (lf 909421) (lf 8117233999950018412552) (lf 909421) (lf 909421))) (node (node (lf 3422724115) (lf 3285391) (lf 9003074065242245660740) (lf 3422724115)) (node (lf 129753781928076) (lf 8265069178910537269288) (lf 129753781928076) (lf 129753781928076)) (node (lf 64327135158341) (lf 1098983323445657636) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 7231952416195958210572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 6420151563962208682000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136297) (lf 14630469716) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 105015977574460) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 945837291514511380) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 882810539452432392) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 115455096979538) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 1098979471933440056) (lf 9887580933094851559428)) (node (lf 31338833174537) (lf 864776895999770652) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137682572) (lf 909832138022010900) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 747672311913824264) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 3416479) (lf 1062964968028782672) (lf 46731190542357)) (node (lf 3154452497) (lf 105564793733166) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400518164) (lf 1004410480452206634) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708437688) (lf 990868890010189836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698111123) (lf 7895909104260166680592) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184553) (lf 963870381587464246) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980386013) (lf 107758515519556) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 747687703466000420) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 828755796904312874) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 105563317338136) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504854511682) (lf 1062924286098399240) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 134148203937855) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3391835) (lf 909830484728037436) (lf 3154255887)) (node (lf 101716168319113) (lf 9298167905236374257692) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998018190) (lf 122605479460884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798484) (lf 882780300735184904) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237015) (lf 756694358065217564) (lf 9003002015344788996178) (lf 1237015)) (node (lf 133603213631667) (lf 1008901980485746734) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348821) (lf 1004410480989077554) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846119099) (lf 747678907909849108) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 9150593972437638709312) (lf 138001394393267) (lf 138001394393267)) (node (lf 106389051217826615441096736) (lf 1098986069003108415) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050873) (lf 9002839860469435924516) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 945846087607533604) (lf 1204357)) (node (lf 8117414157133615890572) (lf 9150404794865009737744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 1135026961187029076) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3522881) (lf 1062947375842721842) (lf 92919001391241)) (node (lf 1026913085091496068) (lf 9150548914451132366872) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 58829979607051) (lf 1004411577950584844) (lf 58829979607051) (lf 58829979607051)) (node (lf 2072813) (lf 6789032397843495747592) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 3260771) (lf 1098986069003206724) (lf 5435957261)) (node (lf 12684976293) (lf 7600878305864728363048) (lf 12684976293) (lf 12684976293)) (node (lf 1089990970954113218) (lf 122606553006116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 8707529812508821061644) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054144109948558278664) (lf 16643981347) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1004418177973239864) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 882786896194338836) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 828753596270444582) (lf 4630683653)) (node (lf 1269911) (lf 8043744265628499492880) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 860277697908342792) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 120959097602128) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3244363) (lf 8707746009480191049784) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 100066027552796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463941) (lf 1098983321835044876) (lf 15906463941) (lf 15906463941)) (node (lf 7315726417) (lf 6789140484234552836104) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403094675) (lf 3309941) (lf 990900775847395398) (lf 10403094675)) (node (lf 1433647) (lf 981877083783987240) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 105014501179430) (lf 64327672078421) (lf 64327672078421)) (node (lf 66527500640313) (lf 8117414146134136815628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 828750302635278472) (lf 7600743184681767469072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524816023577) (lf 119861129461846) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 105015977639996) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 81370840498196) (lf 974943) (lf 974943)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 91266445082662) (lf 2617434119)) (node (lf 4362346521) (lf 7084306412609045069848) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 909832137216704520) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 122609640210514) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094371930116) (lf 3424597) (lf 1062950674377670712) (lf 1206980094371930116)) (node (lf 2751766537) (lf 7896134290838605381660) (lf 2751766537) (lf 2751766537)) (node (lf 44535523139655) (lf 122605479264276) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 8707628889501600137224) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046451145187346) (lf 3359103) (lf 129749620555856) (lf 10182981046451145187346)) (node (lf 385041) (lf 136351119769646) (lf 385041) (lf 385041)) (node (lf 47834326425623) (lf 93464864358442) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 990868890815528972) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 9297861653864642740240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 1008908577555513402) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232520860) (lf 1004418178778546244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 747687705076613156) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 990885382684540970) (lf 9739988966106397196292)) (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 1098983321566609416) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 120953259155548) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3178845) (lf 103361072988220) (lf 9731956871)) (node (lf 828755251310133384) (lf 7600842277067709333544) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465169) (lf 1099000914557960212) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863588) (lf 990866690986868744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893331) (lf 11275624488) (lf 1062970465587003480) (lf 10268893331)) (node (lf 1089973376620322978) (lf 9298140893534214635566) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348761) (lf 122607492530226) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 765693305882492948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186389) (lf 783705505637187600) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 1117005965339295822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668572) (lf 108864469598278) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018049) (lf 846766896878944292) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 90166933520420) (lf 1597575)) (node (lf 221207) (lf 8265006115321614434320) (lf 221207) (lf 221207)) (node (lf 16980123837) (lf 9150566962934502342742) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 111063493050442) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 97863514914866) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 92369446043676) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 76972189941772) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 630578721601978376) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3211625) (lf 9002956971651933814852) (lf 88520417976457)) (node (lf 15906349227) (lf 9297996775047603634216) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056095482002) (lf 105014367027236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 738667310608580620) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107194376) (lf 16912449603) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 122607895380024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 882786897804951572) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 9002839861568947552294) (lf 11074084997)) (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 1004393985495842824) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 6980100176) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3359055) (lf 909828285167910968) (lf 11476885643)) (node (lf 1384489) (lf 10469670940) (lf 1384489) (lf 1384489)) (node (lf 15906463885) (lf 860280997248581652) (lf 15906463885) (lf 15906463885)) (node (lf 1990771) (lf 8117306057544056471560) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 3424633) (lf 111057654382666) (lf 14161207443)) (node (lf 96218744414351) (lf 8265105207707556298792) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 1004423674323501094) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643491687329514818043960) (lf 8707754992490189996044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 11511308769138242289688) (lf 136354072559706) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 105181121531399715726983196) (lf 1062954528037240892) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105583) (lf 8707854076080038838292) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 9002956955159259398182) (lf 10134560903)) (node (lf 6510092321) (lf 8264898033328603856920) (lf 6510092321) (lf 6510092321)) (node (lf 1459221260487139394) (lf 122604673957896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274537) (lf 120959097602136) (lf 7047274537) (lf 7047274537))) (node (node (lf 10537246859) (lf 3424599) (lf 9003074058645175894072) (lf 10537246859)) (node (lf 57727112224777) (lf 963856087936303132) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 105013293285396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 828737105206640648) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 3506559) (lf 1098999263142838352) (lf 86321931657363)) (node (lf 1369129474180055056) (lf 7084387489496965791790) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 103367511432038939215052822) (lf 105014769811498) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 6936714443421567451156) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 6862945479326081286160) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116998273120665752) (lf 963875879145603136) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 778327) (lf 990899682979577924) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 801730898994544676) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061028098951421956) (lf 3326265) (lf 990885382684606506) (lf 9740061028098951421956)) (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 860277698176778252) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 1098999263142838335) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3342685) (lf 103361073053756) (lf 13892706443)) (node (lf 10994520702000933650442) (lf 9150368779262130241576) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618231379) (lf 1004400584444756004) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754148) (lf 8707809033486695284744) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159251) (lf 1008898686447255592) (lf 1099008059235991640) (lf 12282159251)) (node (lf 1499191) (lf 12214501430) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 105015306682418) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419804) (lf 7231952420594004721684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914654638229) (lf 100065222246416) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 9150548944137946316878) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 108864469663814) (lf 140752589668512) (lf 140752589668512)) (node (lf 3187075) (lf 882795693897973796) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 909817291662245924) (lf 548869)) (node (lf 121508719730837) (lf 117657408552976) (lf 121508719730837) (lf 121508719730837)) (node (lf 1423172670715281436) (lf 9150593980134220103758) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942187) (lf 122608834904134) (lf 942187) (lf 942187))) (node (node (lf 11342520455) (lf 3277117) (lf 9003074050948594499626) (lf 11342520455)) (node (lf 1315073083908046852) (lf 9150449835259330035736) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13289160840) (lf 1004400582834143244) (lf 13289160840) (lf 13289160840)) (node (lf 8389501035) (lf 134153237332072) (lf 8389501035) (lf 8389501035))) (node (node (lf 1187857) (lf 3473761) (lf 9003002003250161090620) (lf 1187857)) (node (lf 11745452171) (lf 113260972589096) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 1004410480049553444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 990866691792273416) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 12482936890) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278219) (lf 882810542673657912) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 9002839851673342902292) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1062939679261524004) (lf 1409359877)) (node (lf 778263) (lf 8043708236831480463376) (lf 778263) (lf 778263)) (node (lf 532543) (lf 9298167939321234718810) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1099000918181838922) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3211591) (lf 846777891995222072) (lf 2885804043)) (node (lf 96218610196615) (lf 8264898035527627112476) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 122604942458892) (lf 15772377291) (lf 15772377291)) (node (lf 1076488969238724782) (lf 7231790284410349322248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87970662170760) (lf 3244397) (lf 9003002007648207601732) (lf 87970662170760)) (node (lf 15906349197) (lf 9150449844055423057960) (lf 15906349197) (lf 15906349197)) (node (lf 51132995625029) (lf 90166933577764) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 8707628891700623392780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715631349909) (lf 1008926174237950042) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558553) (lf 136353267253326) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 882810542942093372) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872510601273245884) (lf 81370840432660) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 882796792335859750) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 6715317487938654404632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 828737104602660872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 134148203995216) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 3244369) (lf 990893079265935416) (lf 15944059559947)) (node (lf 3825541159) (lf 138548935098396) (lf 3825541159) (lf 3825541159)) (node (lf 129757137682628) (lf 1004406080929234964) (lf 129757137682628) (lf 129757137682628)) (node (lf 8255332435) (lf 747672310303211528) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 3219847) (lf 115454627168336) (lf 1220629)) (node (lf 1071961176664227982) (lf 9298275998224501112872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 860290894329774122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200477940) (lf 1098955282677628940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12550643867) (lf 7084252365015470014480) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297257) (lf 7896071254737473241142) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353243) (lf 909834883244310596) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 6936723459416915230756) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 990883184466690086) (lf 11208417415)) (node (lf 10805780625) (lf 9150368770466037219352) (lf 10805780625) (lf 10805780625)) (node (lf 1876165) (lf 105012488110088) (lf 1876165) (lf 1876165)) (node (lf 7449976939) (lf 14966128728) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 3277145) (lf 9002893916859104002108) (lf 10537246853)) (node (lf 101716168335525) (lf 8265105201110486532124) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998051014) (lf 1004423673115541524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 8707709954294892953608) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83572884127876) (lf 927831143100301328) (lf 115455700959314) (lf 83572884127876)) (node (lf 11289920813158002606098) (lf 8265006131814288850990) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951382) (lf 1004403883919212594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 738671709728833556) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 8043537100045640073232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 8043744292016778559552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 122608700686404) (lf 1827023) (lf 1827023)) (node (lf 1056865) (lf 8117396144929766834212) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 90166933454884) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 138548129792016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 1117010363385823316) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 111063492853834) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3408193) (lf 945853783786258482) (lf 92919001325701)) (node (lf 1315106069256880132) (lf 1008889885857841176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 1099008066416705644) (lf 1941739) (lf 1941739))) (node (node (lf 44531361898505) (lf 3162467) (lf 107758045757508) (lf 44531361898505)) (node (lf 15771984011) (lf 136350717116456) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 1004413778584485924) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9003074032256896827400) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 13087801408) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 138550948364346) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 101160438980664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 846758100785922068) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 8707628905994274553894) (lf 2483134469)) (node (lf 1319055) (lf 1008885487811330064) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 860264503768612872) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 12818514000) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3342663) (lf 882806687940509752) (lf 5033517067)) (node (lf 100617059360903) (lf 6862972507520915324956) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 122604942589964) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449944145) (lf 666607518621007880) (lf 7449944145) (lf 7449944145))) (node (node (lf 5570207763) (lf 3482023) (lf 108857557385286) (lf 5570207763)) (node (lf 129754989936780) (lf 9150512894450206359592) (lf 129754989936780) (lf 129754989936780)) (node (lf 46734814781461) (lf 1004403883113906214) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305946681) (lf 828739302619283468) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 720660063086346376) (lf 83572547584016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279136281) (lf 15033172052) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 103360469008444) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 891803991053746214) (lf 4764803079)) (node (lf 4362346525) (lf 6420223625954293252120) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 1004410478170505224) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 122609640079442) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206973497100812292) (lf 3277139) (lf 9002956965054864048184) (lf 1206973497100812292)) (node (lf 57728185999399) (lf 8043645193033766928412) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970471896088716) (lf 1004413777510744084) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 8707610875103090622472) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509573) (lf 3441021) (lf 1098993765584617552) (lf 46731190509573)) (node (lf 385065) (lf 113261375242286) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 891817740988891178) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 76972793987084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550627467) (lf 8043483056850111528976) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184537) (lf 8265123229802647207990) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 122608700489796) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 7748380198661611896868) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122313) (lf 3277107) (lf 8117477213021594533930) (lf 1122313)) (node (lf 15100813457) (lf 113259898847256) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 1062954524547579912) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 134153237332056) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3440987) (lf 8117477222917199183932) (lf 5301739535)) (node (lf 828755251310133384) (lf 95668786282536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 1062954525352886292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566740) (lf 8707754990291166740488) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3691192343) (lf 1008895937198424092) (lf 1062964968028962898) (lf 3691192343)) (node (lf 133602945163411) (lf 1116988373153251374) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882133) (lf 1004411580500721714) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 747678908983590932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 963883575726997582) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 1098986074036666436) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 846766895268331556) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8117513238520078680100) (lf 1335429)) (node (lf 270363) (lf 864770298930003984) (lf 270363) (lf 270363)) (node (lf 16980091067) (lf 1117015860944044116) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 111063492919370) (lf 1990887) (lf 1990887))) (node (node (lf 10268844169) (lf 3547567) (lf 1098976173398556722) (lf 10268844169)) (node (lf 1368103) (lf 8265123213309972791320) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 909832137485139980) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 3309923) (lf 945863679793578052) (lf 5435957257)) (node (lf 11476967565) (lf 8264961092519480180776) (lf 11476967565) (lf 11476967565)) (node (lf 981902380672499858) (lf 945860936114782244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 9002677717688710758412) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210772) (lf 16644333688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968418983) (lf 119859653066816) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 105015709204536) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 7748515297854340235284) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 828753596807315494) (lf 4630814725)) (node (lf 1269903) (lf 8265105194513416765456) (lf 1269903) (lf 1269903)) (node (lf 4362575929) (lf 738665112055087112) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 120952655151184) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3260747) (lf 9002893914660080746552) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 102265050841116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713357) (lf 1099000914021089292) (lf 13624713357) (lf 13624713357)) (node (lf 893033) (lf 6936714436824497684488) (lf 893033) (lf 893033))) (node (node (lf 12013707411) (lf 3342709) (lf 108858631192646) (lf 12013707411)) (node (lf 3154468903) (lf 1008898681950863400) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 122606687223846) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943320) (lf 8707709956493916209164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 828750302635262088) (lf 684626313834856464) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 990896933999181884) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 1062930883168370708) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 1062940778772955174) (lf 4764917767)) (node (lf 6509830169) (lf 7600815246673852039192) (lf 6509830169) (lf 6509830169)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1062972121699680338) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3490133) (lf 1098979471933505592) (lf 86321394720907)) (node (lf 7046766629) (lf 8043708243428550230044) (lf 7046766629) (lf 7046766629)) (node (lf 61028197556295) (lf 945860935041040404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 801715506368626696) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981044251920580612) (lf 3383707) (lf 134148203937872) (lf 10182981044251920580612)) (node (lf 532521) (lf 138550143057966) (lf 532521) (lf 532521)) (node (lf 103367511432038939215151174) (lf 945860936517435434) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255266907) (lf 8707854071681992327180) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286173) (lf 6420223621556246741008) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780440) (lf 8265105217603160948794) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 107764958036036) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8707610890496253411364) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061023700435124228) (lf 3506487) (lf 93465468338218) (lf 9740061023700435124228)) (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 1099000913752653832) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 122610311299164) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3244381) (lf 1062952873400860732) (lf 11745239183)) (node (lf 101166412513416) (lf 783718699776720936) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223377) (lf 1004393987374891044) (lf 6510223377) (lf 6510223377)) (node (lf 1135043461982863588) (lf 74773770665992) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893319) (lf 11274838056) (lf 1098999263142838360) (lf 10268893319)) (node (lf 1089971177395601554) (lf 102266795671606) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 1004418177570586674) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 765693307493105684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 7895990169053459496976) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1135020364117213262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 108858027147334) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248821441) (lf 7748515306650433257508) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 1062939679261392932) (lf 1204363)) (node (lf 221199) (lf 9150449830861283524624) (lf 221199) (lf 221199)) (node (lf 139101174472861) (lf 9298140915524447191126) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 111057654505546) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3260741) (lf 1098976173398753330) (lf 1138699)) (node (lf 88859811120685952419553314) (lf 7084306414808068325404) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 122604942393356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 3260777) (lf 990899676335767620) (lf 720655664502898824)) (node (lf 15906201741) (lf 7600923341861002149928) (lf 15906201741) (lf 15906201741)) (node (lf 51133264076883) (lf 122606553071652) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 738667311682322444) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 113260637093966) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 13825114190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1062954527768805432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 846767994779959334) (lf 13221568645)) (node (lf 1564823) (lf 9150593946049359642640) (lf 1564823) (lf 1564823)) (node (lf 141300197695649) (lf 860280996443275272) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676901) (lf 14966128720) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624369291) (lf 3408207) (lf 909828286778523704) (lf 13624369291)) (node (lf 2751782949) (lf 117658213859356) (lf 2751782949) (lf 2751782949)) (node (lf 15906611397) (lf 1004396185324437524) (lf 15906611397) (lf 15906611397)) (node (lf 8255348851) (lf 738665112659066888) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 3449251) (lf 1062960569982255178) (lf 12013756563)) (node (lf 131403384971431) (lf 9150548923247225389096) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 105014501376038) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 76971720179724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 6198808649475800924176) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719529) (lf 138553095848026) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861148) (lf 1098983325056270396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 990883183661350950) (lf 11208302727)) (node (lf 10805813401) (lf 9150341748868272947224) (lf 10805813401) (lf 10805813401)) (node (lf 1459212463387459588) (lf 1004418174752014344) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121032805) (lf 120952655151192) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155211) (lf 3490135) (lf 882808886426894396) (lf 1155211)) (node (lf 3825541129) (lf 981870486714220572) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 81370236518420) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 3539327) (lf 129749620686928) (lf 86321931657349)) (node (lf 1466419) (lf 9297996778346138517550) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 122606955855914) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 7231862348601457147924) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 7084306408210998558736) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 981890277923520576) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 990899676537126980) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 801730899531415588) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 92918464454791) (lf 3359035) (lf 1062942977796276266) (lf 92918464454791)) (node (lf 1368227) (lf 9150404799263056248856) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1004392886252634124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3318163) (lf 1062952873400926268) (lf 11745222791)) (node (lf 10994736881380318601250) (lf 9297942731852075089960) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 860288694903832612) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105316) (lf 990866690986934280) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 1062970465587101788) (lf 14429642899)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769369) (lf 122607492726834) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658288700) (lf 828743700665794580) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 102264245534736) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 9298122896727891165262) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 122608834773062) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 891802891542118436) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176412885b30bdd294e53d8b1314aa0ea45294b13876a0ebc5894a7b876e0eb41d98a7a9d4b3b9474e81df1d5d3a467528ead03c607947484ead9d5a077c74d4ea59d4a3a5c0f08ee2a593017c01d809ca58f3e7c891852522394b167df91270a5e45b258cc44b006a055c93184628a331b7428c4a7f963229fa961c1c501b6082a960c5e50e3a11ec2b452bf8bca46a4954871d0ad14af613581b08a33050c28c52bb837e13f42c652b988ae1a0431145f98bc209ac3f785f887ef10bc1fb52b7845608d40d652b5807a4ace02f809ca56309ac2fc4bcb8cda028c304830112322196445886496332f2c1d883a716312f2e59383ab179529fe53f8a5f074a2a1a612d1a1184a13f461052af8272146a956c01b01394aae3de86710f454aa602f82b8a54f178c2f28514a54b195432887d4a5470c141fa436784f60d9a775c5250a5e3baa5b4c35516d14a8622c81390a314a7e3b183f6a02f405c7b085271ec9405e2a0852f202d4a7622c8518a5372484409c8ff10250fe621783f8a53310bc3b183f8a52f071c108529584c20384092434788660d1a949c42d04c61102948c62b0cc50bf613c80a305f94a3e4eb835313bd4a361a1928b8d461a7c311445f8896117a944c27901460c0a224c7f708914a1e31584629d2b045408b8e94a50b4a149438b79076a2e02943c3a7075e2e6a942ca7714d20ea45365283808a0582940c7c30f721d3a93fc2e305923c8a93ececf05963c2a93dc7db0efd49e60bd8566a4ef10bc36786d307f549d60188464a4e708ac11a81aea4e310bc36786d307e949be13c80af060511963188464914323fc450526d845608d40da526b8c8a012414a52698c861bda8efc12f006614c48f391df02ad20a647f8828a4cf1e6437c5265889607848f6921324c7228c415c88b1055498630a86170edd46a632b91a8a4bf15e42f7525d885a1fdc1388444a4b71fdc2fd52598fe21e8a92bc7f704e2111a92ac0f70249107e20f92538fe2111a928c7df0871493e2ec87e709ee17c2926c26d088d492e225863108c1470e31791c2a49347144215247a4561fb43ea524588aa179c2f2847e8bfb1fdc2fe4869815e0c02094c94510d1048e094822f0245490e13e8045052949061a7835713e517f62f082710bf906de07c8120836706cc11681b6a47f050c28e438b88560e2a91ec02b08c201d491dc80d113548e60158460a46f1154032810308fd48d61c791a8a467008c8d7836f073948c62878bf0a45f240c41bc94d106d48b60bd81b4a4571d7c3ae8622a45319e435342b784fe0ada8d4c27f2351489e21687f507861122912c42d0891488e3b085cb0f4548860df8590a39b179c08191cc89d711541a384eb00d611fa90fc8931213242c484521d883a1e7a90dc75b03820f9290cc5e3085e1db43ea52178dba050c1bb521581ee09b408f42158d9a188c38986fa8427084c1158214924b1824492868aa42715140968158851b18b414652118c9a0164239520f851601dc906c845101b251c40650d5a1aa434a905c111019d1d4613a884305191d363a887bb0e9948264938846a40f075c0c38160a40b23644ab882ca4070b7414552018eea1a2a8ffc0250226033a8fec7fd113124964928945121d0a2613a8288a3f70b5c7f251f184ea47c2147c275051d47e6230868b113a249e49c8926a1ab1adc34990d4a3e71ddc376485ba3e6216a8fbc2d7051547d63908185073922c645891f3928a22628f8c02f051d47be0d2819f048d47b631a80350a8a11928f5c6db0eda0de28f4c531025e05628f3c637051d479639081850acd478e12882290bde20f44ab8900a3c305648efc849104f24b441351dd9162251440b51db9066242c4a051d9845e08b41a387cb073d21ce215816f0e120e3439f887312ae24ea0b5c7610b3905960b5801502c9475e2f085fca3ab473c12381a102c1474e335868aa3a3188c35386cf0fa9473e09a8133048d471e43489451261213e33191c7109d473635284eaa39710cc3528346a37f10cc1a247a78bce1a9427747a58f4a1ee43d3519b8506466a003c007000646fa8e4c5e709d52166321912a9013202442c48ad91fe22b2452c94511611ff63fe88a4a38f251448d51c5928a216a459c8a71165470e3bb868a919f05ec123487d901221f2400c801119d47060038001123b192423847ff8ffe2472437c80110dd229e3ff88a6a37f19ac24d51bd916a24e44664805900a218a45cc68b116225144924851928e21421a0c4330681201640288b8a37721444a3885ca3732514427486d90da217e49c885ea36f192c33151b5827205a28d9c907104724bc41151b182fe060c01151af830205f401151ad82ee05d40114447885a111a8d5c761039216728d4c06b0571469e2f184a109d546962088263088d468e43f895712911bfe09b837680ff01fc04580228df31bfc30786f8a34315ec2bc856d1529467e5188a2f0ae628aa8cec6bb0d7243628cdc1370da60dda8ccc22d046a084230cc25f02f206d200ec27f003a186415d5197845e08dc108428b84ea0a2a8cac7c10f72071c1fb5193826e008c30f8378a3231ae48c7c6bb221127e61a9835b13f146361738332984b30942bc856f18353096612856d1839462e0208168a31314842998faea30f112c29d845ea30b188430f80870126008a8c1c25d0871) (ReplayFast.packedGroup 6 0x5340f5533788ea13b499ac7cb0ad14cce0ca883511e54cc61ac8357069e28345cd8b55265f09b407b932d81ca0492995c0f902494ca607b91bea64f00f414a5325a49e4c8e91781eca643487c2f8531f81de136a974d2e90ddd4c762e685faa63706fc3a9931989fa163a98bc6a5237d4c56400889ea6271d4c2c75311847a06d2987c781261b24cc481530ba4d61232224c42d08914c2613591d6a5ef09948eb483f914220fa979c86510814bb648a8900a5bf07245de52cf80c2120a963c05b00ba091a95fc22912314aee00c809ca54718d49764609925a1822946c4750ad14a1e3a9893ea4cb1f7492fc5b50bdd496e441890ca4a3050c36e8378a483004400d8168a47b1dfc3178780a47310cc97b44eb886613aa3a8c6350ea12f2e13c8bcaa46710c491951e38bb2478a8fcc44b23f10d1613f8344a4431c1c9674c259dc63092909c43325194806225923ca3cf09fc96f51df84fe4afa8eccf6d258d464e2ed92baa30f1f8c92f4873875e21ca8c1c62f2401405e141919294ff10bc9794a538bb6405a4afc02b250d257621992a292b7294c53f495986b249024abc5e124b525362139250929709d48ef4465889611924a3c44b2471251601a926490d319bc434493f8bb6488249cc23123b12476226891c925f00cc8f3490b8c6e0a3a146c275051923fe01a921286cb09ec1b2428784ea0a1a17fc27905fd0c0e13c8302860309e4180449f889e127a2f8c5d90be111b6226846c88e71134239438d88560e32151c27705450a7e13b829e854309dc150449b889e126a1f1c42907c50da613d836891e3109c8c14439884e10e2230c44b08c1225e01a918688bb112c22e450788a2141a237c44d08dd11c622684708a071144281450b88a2142a282c4510a0916362ed858c8b23176c2c844db8bbe136a2c5c5db0b1520f644b883c912b225c44a4883912e220a41ac897106908a6485822891af242c46b4839921620e2461c90b1185222e48588f09067242c419400f9116003a444c88b11112136445884c9043222c410481591162052401c8ff100523ee47f88fa903f23fc40f48c1925e230246ac93f11a9237649f88dc926725344a548ed929a23b2469c94d11a524564ab8914900f255c40348eb92ae23aa46cc95711b122f64ab88bc90ff255c43f492d925a24ca47cc92d11f1239e49688e6910f24b4443487b925a21ea47bc93911ed231e49c88c6916b24e445a48679272219a40dc939103523964a388e4921f251448747fb928a1fea464c94511911ede4af87b692ab25643db491992ba1eda48bc95b0f6d24564aa87b68c132454304491392261822488c9110c11243e487860890832464304483f922e1822114c83f045120f64208228900f20f4114400f900e003a401c803001d1fee3fd800e87cb10a41f243e788520f9a2c7c5db0b1d155e2ee85568ab717742ad45598bba15622aec5dd0ab913762ef84dc8933113c24c449d889e127224bc44f092d142622885088bdf17642f745eb8bb217aa2f6c5d90bd9462629d9188a5ab097496a416b8bc605aa95ac2e9256911261388448a563178495852ab8f8a4aaa954c27f255149e62f29278a5730a0495c529f885e4a7a957c459255d48d632b9234a49f096c927526f8cde49ba983c26d24a948fe36e923ea3db112c8f653058c6647c28f5c28323d5486e214921aa423113490851ab8b9646aa42cc64510b10d0e2198342869310cc1a4429584fa0a52277c5e709dd16662f185988963115c25846ff85061bfa274c5e709d1139e2f384e689db179c276439b88620e6a1cfc431073d0e8621883a08a2b116428a43fb885e0fea1fac42f07e90fce21783f2857309fc15c42b584fe0ad215dc27f05750dce141837286ef0a0c1bb451d88b2147228bc4590a2d0ace13f82b28ad717942b545698bca15a22b3c5e50acd0e662188398873b10c41ce51a5885e46921bdc28306f50dd6141837486f30a0c1bc431385020c4a23fc45508fd146e22c851a8ac717942b145658bca1592221c42d088511162168444888310b422045a18bc616822cec5e30b39166e2f1859a8b3f178c2cf45f78bc217da2fac5e10be917ee2f085faa5b7115496d52d787924b5a953c459254d4c0e3219242a4d709f4935441f84c6107a8f2c5e523c9485e1419216a3eb10c48fa5301832e4bfe4828831927e20c21a2c2b3057219441a252fda352122297dd1a909154be61a080ff01ee027297bc139239e49e491b52f5806a118a931d26308c5237e48588de90eb24fc43a51c7a38e0d9a979c30507e54bc60e3820aa5df0acc15a80110c160a52976c6eb25d7118c974c8a112694b9e0968b18a5cb098c22352e384d2111a970c82912694b7e03192d9056d4b7613581b4a5b701ac32b847ea5b303fc07d802288c7112c23152d788621c5c0bc839ca5ab17643f585ee9edb3db4291853d0a723e5a7b6cf6d0a6214b47cc4f6d9f5a151488b451988b214627b5cf6b208e15147b64f6b8a7a14e47b552d3837a07aa968c53122314b3e3f185dd202e13f447588ed12ae253448088db24be08642ad52cd8fc615e42d98a7b2597094448681eb1077225c41d501783821d6c27e858e9ff7405c7fb8f5f0a563fea2f9c5d90be545ce2bc856f16793b8e2be85790ade2a4a756d1211f6a15048b94b13920a24f649f893c94f7)) (q (ReplayFast.packedGroup 6 0x82a9f0c13706e54f7e0c28568a61b49ec986924ea7bb05ec2b453db8bde4c343bf535d8fba4d72157c347054e0abc1ec53d9a5b20d1a9ebc103068d4f5625481d10b3d4f4600d8160a79712849e553cd839a091a9e5c7b90f7a167c11b91c8a7930efc91287bb0f7a4df29e1c95303d94ee63158460a757254c3bf53a9860e46fa9d2c17b25194e6e11b859e92231ffc48853978af628c29bdc2a506860d043e5937aa6fb0a941a3937b847a0e7a9bcc2a507354c5e20793a497830c145d3c103262d2e6e41088a2961f228c2304a0d9006218a43cc06f012b0a5c17b408981122e6c1ab8b0f26f221e2044d379141a022404a826d24ae2f042788ba701f24cb29bcc089012a0d6c27b93a8836f038c0db536388ea13b27c6c42f27712ec601d92c700452b1623a84e694ef44047c6854521c5266e963809c932f4c342f74127846e049a0c9c47909d1022e128857b029a4f0c53d40898326022c070808b01122e6c0c9826126f124260bc81b081130254045819301c2098494a82370416266c4cb80f501e6048c5d8808914ee051c8cb85a300de495c926844117821f5c1d1825726c64f0c2f8408b832603940c98123012a24249298b9b158a1a54199835701162c3c9e482ed21952f16306861b0df524264848bc496ab0c2c9e64909958a242404a8251049e4ea2484c19301ca4df45cd808b080a064c9bd894d1782224c48493a281172e6c4cd899706ae0d4c587808b16a94df60c98123260e2d541a78099161d4b7e46e8904977b46b48d783d8971b3bdc75c82c51d8d2e0612f8210883f23b448143e7a70e118a0c9c19326f906e624791cc832728341f3809504c6107c94983a324ae2f049d5835906aa2c3c5aa83bf07964e945c08a77171a10ac0b780e9178a176404a92df249e2414480883111d6064c0dc493f80de121a0dccf41178a1d542e48bbd17621be40e0858f0af63d1c2988196832704240888807032606e40a3820a87cf28345628359161e4e5c062809524ae2f049cd809506aa2d549d28b8d24ae2f049d5924f127e0f9a9d2d39d060a111c115822f27310f9e9278901012a43cc99283e7037206fc0de93a517794e5e04a925717824e6c04a835516aa0d6458793cb171a495c5e093ab249e4e5c49fc90127a223ac077893f174d4f2e9ce93cb27a708bc22353d1812a495c5e085d9085206f42018807178a4e7c3f88a77088605bc1df8b80a7974e74182844306520b9c1a05397812a495c5e0924f12020d64587835516aa3ccc87981111dc20f9c19493cb05da08bc22043e790fe0bec1828b8d037a4e5c1f38bc50eb6171c5de539b8b6a2f1434a939a927f47343528103091e12849ba8bbd171a1d6c49f539b8fe24e6a9e7c8d9120217ca044c2610112008c0e1815d04154f361b58022a74b4e945c653cb86820ba419453c986a62d5404a86850d6e0cbc199830505da2e341ff90a6a72706f49c953c783860714011408b81ee022a9c9c4032725494e1369252a78b072410853c3a5fe06729e0c6410df54efe23584dca77b1eec3e187a28ebf03a434a8213252e08443d187a5038a1d7c981831306614eee38c87d4a7731d9c1fb86d78dae1f529dbc263252d4ed633193b38ffe21129d8c7bd068d4ebe48485f2a75b00c406953ab812a096412d93a99736495c5e053a78ed60fe296fc0950b46169c96f8210a74b1db41fc53a38b6a4e863ee85f0a73f1fc4971539d860a1ee43de83f9046e4dd29cdc0950b4616a43d1876117794e669ba87c507f14e5e2da81bd0eaa4c9498780c50d0a025419782fb06aa2d541828b8d272b06f49c9c75507cd233e2f288ce911f24cc447537182be057401145d18fde17429b7c5cf04ca255a9a4c8211081031e0e49348812b4dbc063408b812a022a063ca0d26e2106c06353918be64bfc0cd530f8fce4c3c927538f8c724e3601b938b88ba4e261459387909a228a9c2c23d03594d6e3f7935a811703dc1d19285270a0a94045829105dd4e161d19285054a0d041a383070f964e068d7839e818f4dbc063841d26fb4df45cd537f8eda16829b9c26907964892998c14d032d26668d78398932b1c3c133c1730ab9031e5628bc526e62f0499880c717360d6c43c4095812a099c08f40c7a662031c43cd36d1419031e2078b8d0eaa06f421484350b6a1f7412885d926620af41fe8999132a13dc992924f018e03244808903121a21fc41b893307ce0f940f5878124f648f433686c3025a4e049bf887912621bac0a6853d077a43129c1c17907394e06094890f06ce1c3434c8914a6ff09442ec8999132a0f2c1df8a77170205340b786eb107a24c407587faa6fb0d6c506531f8d364c7a9bdc26f01ca4de609280f706a62d529bbc76703960dc41fd5375860a46fa9b9d36f141a17f49b8c35b17354dbe998936d81ca4db24a9c83b12a54db604c8122a6d707042c853638af64d8a9b4c0f725294d9e117823d035d4d960bc839ea6c7025c53b536180be0ada9afc125097a47229aed30f0be14d6e137931c8ba309942e885faa6b307242cf53578d0a13429aac5cf26a709942fb5351846e04829a7c1bf0b5e4d363a98590a697222c4a853498942167a9a3c633268b4c149a1d2090d154c961289324a6634cc4587532b81c609849955341894a030a99fc4a123994cf60e9876d0b3d4cee23a84e8a673) (q (ReplayFast.packedGroup 6 0x1804a834e1d99564704740891d18ce00a4a7786652a1235743378e1d096a378c147938723fd542648e8029085e10cc189809f05aa0444a4c828aaa0f34d4a5b8e03009e247414285ff29da12d471d8e1d09aa0294a878470a9df47047408cab123a319c014828f1a6a52dc70188431096229445091ff1bc612d471d8e1d09aa029424d51ff923a00a423051c19956319c8e08e1d014a53bc425881f23fe38eaa7cc4611bc553be982891ca3832474655863318ce00a4a648d5d23820b5414551c18146212c40f920a9a1319b43358d5d2992387248ed4f91239001e26a80071166470248ec91d1a12541c69a94ef2a1234346335509804a52e2a83c0031a6a52dca8384b7098639047118e811c1213548e088a9116a126c33783171ac1541e69a94ef2a0d2476a84891d29f25444a899515864a37a2a89c4c31c821aec74055119a0a130c69554f98d6e543248ec91d29f23a04a86c6b91c75206640c880d00ed53e635b94e78d76390248ec91d1a120c646ae8d118d76354a48ec91d2a1234d4a5b8d0929de34446f18e0318ce32ac25a8111014638ec70e94cd09aa19bc947c817114a126a688cd3529de0af4688928f297352e464d528f9a1a044403b880f10365332688cd3529de52dc686804f0d7637d2686c6bb18b13426a738d24923b10bc2198d3508620ad430a82b300320c4ca84950d19f2012c69294b71a123414a2a891d186a3494121823129f2047c947491d896e130c6888d0d1a5619ac26a80af123a543e459849aa5df09fc977550d9a6a09fc219843125dd542e35b8de8a51f10cc21682e3251d542669a950929de3494a7794e6aa1334d422d9507a96e121aa82c35506b6298aa81c6d1253952c63bd94b0aa0310bc21994f6a9ff00dc0158c34a9fb1b4431154fb814602946a494c91b8953e60888c7ca9ef0ccc19494f58cee0c4a979c66f25e649ba948c2e50056228c44d88150ffe01e41d79290a9e7205403c54f190b61182a77c2e928a953b6a76862d0c563412a76cde30c723492a75d1db032d53a61ad835516c5539e35d8d10a9cb08140b154e38c761e5437a54e18b261452a2ed45d16014b9e2a292e6a9bf1cb404454dd8da24a82a6dc0110036059aa6cc2eb28a9535e3cb86fca8b710c4216945aa9ab10bc218843306ea0dcc30b801b0575534e21784311bde52546b454d182d2108437e54cf816a0c4aa66c0a3019d532ea5b84310866191c32482bb00be3142a64c42f0866531e34080c106255316014828c9223244433154c390520562a60c2e724854ebe9d78876a97f135471a85871c51334671a81e119a152ee31494baa97b200445553b58c5a4ed414649b193620ea44d954bb8d865292a5cc6bb195552de2188433296b195c03582baa967080c3d054b18c660a3c90491d2a95f210c42588a5103e126c27a80cea94718e401b94a2a95b0294a5043e787ce0a3aa55c64908d952a6057866f0939529e05280d2a94b1cac29e86eaa947521414754a19096207c069549f84161304107549d8da21bd21bdc42f0862050c36e837aa9370a1ca4cd48d019d525e1d483a702ae4b8437554958da60dd2a49c3ff171d524605180d2a91f1dc437e528987c219b4944548d9036211aa45d1c908fd5226a42828aa90f0a34a42c84b11421182a41c205231552063ca86f8a8ff1b443ca86fca8fb082ca3dc1df28f32ae455b8401158d51de39580889a7f1e6c2114d359a7e1aec69a54758e4a0f5aa39c649252151c63978088a8df026c0da546d8d9604c4283546b8272059aa34c113135d519e14786eb28cb24b44245463885e10c41ba83730c1e005414a545ba8b60f52a30c6c30dd5517e36892aea8bb51741d283ab14d9517652883a71609516e3e087cf0e8d516601e94578c860a52a2ac4310866514e02f82b2a84715dca11545188521d5448a53e3845e08dc9f1544f850209fc1a1544d8a2215aa36bc6db0dad512e3aa8780a753008c96c93a8a89346fc1a383090552188aa23c22f239151160bd81aea88700f40115441817602c426553e784b603bc9f385f2a87f038c1308210a87b09a4220543b80f250e6906828aa86f013401580792476117aa1ac1d30eda16729edc7dd27b503d607980f5004550ce3f99428a86309ac98ec7ef263950be0de875507c94a6620b9298a85b09c44ab542b8e3e0e82a14c2650bf5241e13791d6904709344808907100e208c0ec8118a84f106c223438d8e1e05cc1c65425879a5072a11c1710e0e156a3a8c90f0ea150862da8b3aa83f18e4231541d8fea4892a0dd41b05c60b547f4541b9dba0b5c75a54198b5e16b460c541784a206fc2d49323a64617baa03c3af280d50561d7816f0e120e3286ed0dd21b21cbc8c050dd8e561cd486e54138aee15f460648738cc221caa08c1850ad54e4612b9390a81f095c0cd540d8e0e1ceaa03c16f280d502e0e1820aa813050409e8246a80f1f8c12b857f2721501621781c7048d500e0e383f8980f2fd42798a30945328a427b84f5180d28a651f84f114515006352810309d94ffe0e2934181fa4d029fec48105e54fee24082f8a7f307f48e753f78eb64daa9fac1c7253d4fce36986faa7e30c141fc53ef863e0fe29f6c04d05454f5e35293d6a7d70d0411e83a0a7d31d4c3c0530d8b624c329f3c4db1183230448353e581d2105494b53e381d2) (ReplayFast.packedGroup 6 0x3a42114c35806a31f41938d2b0c621dc461a8d2d18ea1bb261accab11423282457c3271a5618c4633820302ca001c0c381a9186a53fc02682c9115d24d663e893518fa319c6448cab925210bc2168327063634ac67c86310cda03a421187710d15322601a8c7d11420c9c6444ca18f2e32262328d2a98eb00d497540a784ee029c028800e98cf31d468b842f085a319c690820908461e6469685451972320e09c918a98eb148468e4c6f98fa33ec6378d03000e0dfc218842d086e2de2637ccfb000e0dfc218843306362d2419b8cf898cf150449accb9008224d2625c6650d1524d610191b4915f118c91d80788dd322bc374893497a700d4217842d08c6228c44e882b124e0564345840508062f4a49ac37b085e10c41b993e106ea007c49a4c2f9a1a24a43454935885e186c219831319f2345c6828cb90a5e001c19b843316a11ba6688837b000e09dc2178431086631646688c6f06e60dd4a31801f0d7a186c18986e918ce33cc65a8e591aca112c190852f0cda36fc19b89351b460bb463a8ca11d0d24d6219842d1ae11ba6217843106e60dd430d8433003e0c4c35e812b18de334462c8d11000e30bc62586e90642323c6448c828dd331646688c6f086210bc1ba861b08660dcc00f8313185e312c35e812b0d0a34441bd87c90f821e7c3748d491aae24d46a346e9800e19b437487771b4e322619b8545006a10c4219842d1692525c5a646e9800e09dc2188433085a2d5c5ce8b83133a0a741d4890f12621ba2625c685000e1f243e0843318f232f4190879f19123312617cc6f18b230bc35b8ce8985f10bc218837306ea186c219801f06261af4095946318de1a146688d1106f6001c3e487c1185e323c6a483210f3e32246d34c2f8d0a001c3e487c10866151461783210f3e312c6d98d5719130cdc3bb8b56985f112c00382771912320c176866d185e32846554c4b8a8a112c342800704ee1f243e0879f126a36146a382ed0cda312c6dc8ca192be192c41f49358a8a00d4217842d0eee324c5c78b9d126a0ffca614c6f99a222bc66b8c591aa632846778cb10a8a31bc6cf8007085e10c4219842d06ea186c61f83211ac235f46de4c6f8896001c217843106ea518c30d82bd05da30fc6378e811b963582650c44b06f6001c18c83251942320c2968dad1912518c15e82ed185e32ac6e5c04d12be192c19b88991b8346e41504dad86460c646418007086610b46468d7d866e35c621b8b4c9abb209c44f91ec9a2322bc68886350c5e34146a9d515191d3446457842f0862319c318949519af34b465a83251d1922be1af88af0c7218dca6948af915e31646888cd69a9f353c1454d1186f63444297854519a239626a7c2bf000d34d602682c32875335e1bd8cd719a233cc2968d11806e001c15f938a9a1b22848f64cd1885e10c4a4a4c9b82562c62457c8af1bc5325e35c8dca992714c436091f298cf0d7ca694c59885e10c49f04c3f885e10cca6748af915e00dc00382c5290d22be1bd8dd108a2323c003864b058a09dc217843108660dcc9f08375003e332435e861b00660c4c1468d491086243c336866f1bd212f46e2401d885e10cc33b94ce800f001c69a88af003924764268288915f1aec633401da9aa35c2003c91d18ce18b413a8d35296e08fc3e482390f9e001c457801d096e13042cf8c59089a192461f828b1086324c35a8e0f0cd6243c35e86cb1c5215a428a4c9398ce22bc00e84c329cd3166457801d0986319c69a94b71c121ad46fa4c3f98ce0b5c48e401d98ce1adc00e94e718cd0076a5c8243115e12d425f8007123a319c3168d35296e10c4219801d04fe08e461f945500be00fc15e82bb05161854421884b114a207c62c80c30046324c05194cd292204546fa8e0f19a219bc09c849d297e126a649cd1118cd316645784bf000e10bc219831d0626027c06780d3022a316261fc007123a319c316842f0866343416e81110516212c40f94cd019e30fc04f94f498b338d40f28dac987f001c48e8c670c5a34d4a5b8c831a9e30fc6a9804f05ba044c9074c55819e314608a8dca915f319c45786bb1b9522be003891d18ce18b48fb891d18ce18b4a424007923a00a4017803718ce18b469a800718a222bc4268289057a0b6ca2a8e0309863132628cd3518ce247401494cb005e00dc00094b718a2370464784bd1b8a35746e54c519a6a319c48e8029299600bc00094b7098612d46498c9b1aba325a003cd3518ce2474316800728aa0af46be8288800f2474014802f006e319c69a94b7189a30bc6288c6f096e31640038c549c0730bca6c8c889afb2474017803718ce380c6be86b71961380ea858c669afb210c3fe8c67096e1adc69a8c67123a00a4a658001296e38247208e231abb13542384d09831e055a633cd5d1d02342448e86331a6a319ca2a82bd0512211c493868b0ee210c4219805f0576191c13a94b71c061134421890f0c2e182ca6a8d7d0d861bf47434d5d9aba247401b802f1bc6130c6554d5d9a6a319ca2a82bd123a0a1c4258d5d114232ac70e84c329f135768ff8d5d0146247401791c0a3ff34d4218843318ce017c15d861528aa0af448e842f06260c7c04f8cab005e0a1c8e0c84b103e033c08a8e3a98cf34d4a5b8c672a1a3a0426184869c3b247414294ed0c66130c7404c6798ce32ac8e08e811c3a)))) (q (q (ReplayFast.packedGroup 6 0x227c22f451d8a3a00b4097814708a22a5c63d82410466399c0d785510a4a381c0a988270902227c93a8de68a3b17842f181d703c2077c73b8dbb0a3a309674585558f32175228ec1e11cee075c298855503c239dc259851d1bcd15562f085e309b31dc42ea44d78aaa154c26c84d7257d2a5e7338c251a4a31ec6db8a8d8bc2178c54b856d151936de27e8a70984b1efc3e68db70e8e33b46128db99a8e39526d9c4810241309663d85e10bca178c7338c251b6536de7458c7b0f7e17843e68e670e8e14f46d9ca910ae62a3a28ec5e50bc600d431a91ed1146227c415892d02ae1bb4095812f0d7a147472a4dad8d3603bc95f4dab822226a26d1c5e50bc634b26cfc3a107ad361602381669b0304dc0b34d7da5c21bb26bdc5511c0d321631a8b1898f731ec6b88e3e98f738fc2f085e50bce320463d8bfb09ea039451b4c81990232126b8c5e10bca179c54484f1152535962c1889b91ca226a515c5e50bce2fbc2798a2a9ac3381c16192db1a85356e2a2852f1d1634966a98e549a2f206c4074c81848a179411985e709e213dc6408a24990b09142f085e50466179c5fd84f5146e320604b812098f738fc2f285e718f639dc26284c11d0a379c31884f109ee289404b848725b631ac6a1804d240131ee63d85a50bca179c2788bee98f717842f285e30bce306c2788bf8986b0094088943900f91026657862b194e102463d8d251ab630d439a8c8b1a2e118c44c88a323722134640828b18fd320631d930329820bb418c8c8118623214325804d066e0a8268bc037005631fc61882ed260530d665384091ab631ec6928caf0c5630d468b4d5b8a42351c6514d25995e0af49818d2498f7329c65787bf0f9a31ea643c63f248531ee65b874728ed102663d8caf194e14ec6438725006a18ac231889b0ffe345c451884d1ab6102463f4d5b857a34ac1718c30990f022463d80350c56329c29d8463114620ac6538c7b190e17842f281571aaf15fca094c878bca178c095812f025a328c64386dd0a39351e2f285e31a8d354e36892a69a8f04e428b4d2d88b248fa695c63f264d349616b8c7e98cf319c03b4d21992a4b6c6404d178c5617942f39473192a4b6c8db8c809a232b942d38ade9a1b1db40e983f88d931b243aa83689a0709a41e79224959f168c2d3859d159d33ee2ec85b10dca461c589873a99f30f141cf4cf38c5633be39a82cf0cc533a6115935099c718a4a524cd7822a033a666c0a50cd652ba662c8271039219633780a3093a22ec4328821109a0c040678cc1869a0a2a65ec1df23d132e60ef91e1051d32d69d9828a9963044c06a4cab814a033a650c1c90b4132260528c88991b19240278470991319ac24d4c7d871e0ae263cc7630f3d31d632593ec98df19243314c4b871e0dda61fc721282130a623f8061091922e6052866b1172126a3f4c13106d21fa414748af857e0a2a446c037283d0a7e20186ec84131f9421c89250e75007600e829f0412375a420c6370d860a2c1b387e98252210a104cc8f086608245a8831b0d8b352419b80068413332429e85371bde08246ee429f803a22bc374829f18f20f9c29d8ca485ff201c446429f87ce0a7c66085410a8a35ec1048d80853f0f9c362829f05fe150467442ff87ce1b1414f8ce91ce615141048e86853f001c162864b053e0bfc67187e9041233ca3f4c639006e112c00382770d860a2c421890f0cde12ec66642ff8a66337214fc5410a8a001c1628639006e0a2c42191b9238a213422580070c9609dc19387e91d1a19b419b884105fe0d8c14f47e984121adc73c46c5863632f42a085451ab608246b240ab826202aa212c639081300dc14743e78c720a7601b83e6841310bc21682090f32108a055c6cb0a11007645780ab1b4e323401b86391a9e212c450801d1b7a119400e8dbd006e18e46628d4f108e249c29785451b6636fc368829d1a8e532461f8dab0c1a523c8e9429d998a00dc31c8d4f108647140038277053a36ac1c4c33710d10d963ca833b8c761bf200ec0370c72353c421801d1a8e47140038277066e21a425e8daa853b150425d8db6815722bc05594a3191d0a6e0038277085e10cc14e829b10821fec332809f062502ae45794a319921ba46b48007085e10cc0558bd31a9102ae09680332992007461f8dc51bd21994306861b089e18cc6a78843109a04a419d877101550cee003827708661bf46f786c30eee21041b3829d16ad02ae0198c290c66353c4218849108e47140948887124e02ac6a48c4b187d0ce60c68078815704b4003842507c219b417f830306d21024205836506760ce405586c50d921fa40ee8389257d319e1aa82a0928718e401b8460926b18eca3f4925912a250a457c6e919f6341463e88af124a32e449a853b1a3924d66818d05000e10bc219893519f22f4e1f08bd2926b340c0968934986b2484450845c924b10bc4578d030dd233ec6828c7d124a33e41f0800708662f4e19b8b4a924b0104681844b000e09dc00e8c3f1a561994306861b0c6230d45e98d2d0dfa1dc4492864b1a4930d63e086c30d9634b468b8139255e1bf4911816897a7001c13b87c90f8210c421986e10eee1e7c5ab8925053a2e0a442c3690252221249ac01d187e34ac332863117a522be3748d0519f631bc67f89351a2e1b2c63e8c67085e10b44578cb9186a) (ReplayFast.packedGroup 6 0x39541b281870bc208cc11d85e30a3a39dc694851f0bd233b460885871c42059425b82108a3b0d9473380a716ea379c6a98e55030e17942f384c1195e12cc7108c7b02ca075c65e8e0725b612046a18c6b0a3a01340128113103232c265ec55109aa32f25f2cd250bc217945f28c0e9a4b17842f28d5698f732bc7338c851b76029c6a98e5506ca17842f28233047633b410581df0a4a31ea65ec5e10bca179c5fd857b17dd32167338c851cee32f46358d2919da0d940c380a702ca080c6578d531caa09142f082330a3e34942ba8e3f0242356e0898a2e9a4b029c6a98e550a3e17842f28d24997b2dd46f380a71aa639542f085e50902399c7038e3f0a3e154465e4d29814e2dd46f38d531caa0d942f085e50a56399c0c68c6b0902381c2a88d259c7e32f62f48c0c990b2dd46f380a71aa639541b285e10bca178c2f387990baa081c2598ced1c7e38847338525031a31ac2408e0717eb154426a8bee96eb029c6a98e5516ea2fd263dcadd0aea2b82612c0590c9a11c25facbf50bc22eba5face6706ca15d45b8c5e517551b263608d7d23d1029e0538de716e2130473b86c91d161f1c3df85e10bce38fc2618e850f3a1dd460c84f117ed2dc636483650f7e17843e68e670e8e2dc42bb8be58aea305a5b8ce8b014e379c3648b711cce1f343df874717ca38843e385e10bca12cc25a8e771c7e3a143ce85e90eea308a5f2c4811c0e0d942f285e71c7e13545fa857717dd2dc65b88c6b195e1b2412282331c7e048408985e109e228ba5b8c6c918d632bc12282330bce38fc090811314451b2674586c919da14f47334a97916a3222364ce8b1a8e2a5c72a40a79d162dc473380a71d161efc3e687470d9251c46ce46c9805631ac01b8d29006232bc1b281870f7e08cc1768321088e0f72053ce8b0c6a118c44f892d014e1b0437583651d16029c360863508c6226446486c9025e2f9428346c986ca17842f286c91aae399a029c0530ff523fe09b804502cd1b266768e8b014e1b04612863508c6227c49688a310420d940c386e70d9239dc47f8e850eee36ec615c20702c923fe6768e7706ca061c47f8ae583ae059247fc4c5097232bc71f8e21014a045406646c98bc6179c2c385af0eea388474284bd0cea12c4657809f01a5029e6128e8b0c6a118c44f892d113204a44518365185617942eb85e31caa116491f8d7f15ca1b0c4158635089623fc09686ed0dd6092c0df86c906d20d9c2d7858f080605bc47788f310ea220c41e9415014e4e52612c5e50bc632f46054be58aee399a1b2ce3f0d720d925bac5211ccd2dc62a2852d1b7233b254bc5231ccd147615e82c3260634a21b2c365195e3a142f285e30a3a39546a385171aa633b40958e8b098a39dc2a184c3190a379a28ec365195e3a1428e8e210bc2178c2628e770b0e399c28f8c110bd238fa1b2ce8516e20d9473b851d1aa639545ba851f1ccd0d965f2836519da1e5401685e10bc617546ad81d71a4a056a1b2cc7b097e351c72a83650c2e2a5a5b8ce851d162dc473b8c251a8e3954360851d1c4202942f085e3097e379c01886350a5a118c451889f104224b437687710baa35760eb80d2997b17842f18c110f7e1f3473387470ae6304a612ce8b19da00b46ae8e55197a209c44f8c24997b04bc6af802d0bc2178c0a98cbd03ae36ec3cd85d49abb357c2f285e30a2e04ac25f81571aba379a6afc54517c930968f68be5897e379a5b8ce8b0a3a38840528c2517ca33b40f080d3103a209c5b84c25805a2f946764beb818a13225f2c51d1d16351c72a852916eb38842c385e10bc6304471f85e91ccd2dc601681e10a86056a572cd4719d914762f285e30a3a39542f38ae50962007c28b4ae58a3a395430d92a68a3b31ec2f385e30a3a32bc25b80b70962185454bc5e50bce399c6148d7a925717842f18ae5182a16a460c451d9ba22a5c63d87d1048a1efc119823b0f9a178c062851d19da36f4742892b184a39dc6b08ddd0422106c8df8b710eea3a2c9818d5f0df12dc65b884fd17d60d4c5ba4b7197ca0d4c5b84ddd952e374428e8ced1b7a3a144958c251cee35840228c7b0f8e1efc11d85e30bce37746dd8169003e04dc25883fb0c1a108c9b982949bbb1dec0f28ae509fa2baa6b0ca970a3a33b46de8c2512561f1c3df87a30f3a10846b04dd78c6247e26b0d3030c8601143df87cd0bc6179c0b4801f0962186c37d8d5f87a21d3a612c51d19da36f47428dd11abe19b42288c25040e35843b887991d1618bc259868b1bce24a429688a124e935862f085e30ba930966e880c5065d24ae6e88dbd018a34a4198802f152e14746768dbd1d0a18cc6e88d5f014619b463d85e50bce30940eb820701a639dc410881f1256212c345918305161dc474586f91bae06a47338c6b0aa235826ebc7bf0f9a1d3a612c02f1b7a3a143198dd11abe028c3368c25102e207c8e2884b06020d3c1454dd18bc6179c660c0c10d0212c2612c02f1b7a3a14a668c251bce330463581131c7d330663d8e670aa212047034c2588a217842f18cc10a4e14b46128e769983028c336802f0c6649d444c88a3238a213466083009b9704dc6dfc6d306f136f62f185e70cea12d425c8e3f0962379c73b809f0062149c22f8db79146208466b451d825e00b428e8e85096a12e46f38e770a5e07840a98d25904e)) (q (ReplayFast.packedGroup 6 0x1424e86070a12147c6ed4d7d8bc6179c5d14d5197e216c46024c959ab632546a888c31a8e0a7c0538d7d097e12d42618ca91932328c546cca70a3e2a326bec62d1a8e09043e68c651baa34c46be839f1b12466c6b686cb02620dfc1b3886b10de214442482a300020a2a6bec0891bb635ec0c381a9189e00a4026943a9af717842f28d619abe504c53a4d5f8ae615fc5394c958bce179496d8d5b053e357c64a8c909abf130c2414d5b9aa2029c3168d57806e5222204c40919213256461829f0bc6179c6a384bf096a130c6518ca9193e326464a858709aa2e8a6a8c2d7014d35161c783749a7b121c96d82f69a770c843cf4d299852120a685c409097e3242659c6b7196533de074816494570ddc1fd450194561402678c6b71cf5331e71285871cad28ae14f8865064a327a14fc29f1456140425a8cf1014e00c46634cf18bc6179c33a84b1013e12d425c80a710ca345471c8dcf06464ee46d888a3104233b60f280d299cf0454a664cbf8b6a3042280c501197d338635a8e2c99b31dd43734cd78136122a667c2bd24d532ee0d48166945700bc053862d053e178c2f38b751096207c4508a2b0cea12d42588461013e335c6e74a2b853e374414280c50659132635b8dea853f029c264829f005e28ac5ba884b103e140471280a5019e04547224c25840e2fae0d48164945712fc01780a70c5a2dd442588a108c2331a14fc4c911860a7c0188a2b097e2c3e66380a69457029c0128031018a1adc6a38e251cae37ac6398e6b090239147058beb0aa2320214fc0a70a0232ec26488c3097e029c51586291a8e03143e3824504760a7c6e48dd51a0e319422786c1008a0c8c31f8da90632030c1fc8d4d04f219bc979891307c2217c6b68869026e405c1b98337052a0aac698429f853e029c3148d471a36343c29680a508c636dc68a429f814e18a43e887c7048a1efc119823b06460c6422391bf07f22c3c6128463053e228c41080cf022a36c2612cd470a5a14e47274b5d89aa309214fc0a70c52351c23188a3113e208449680cf053e04543608e2c961f02940518d50853f033c069829f0dda10141aa8b5c945713242808cbf097e029c5158e27161e37c2515c4bf1456331e35d8dce961f0294053862b145639246db8460945718ac5158b0e997f029c65dc6bb1c8932c635a8e4889b3075c26c4c1380764ab40b34bf58c96013416882a097d7351c72b85e50bce12047058e6b197a13542a88a88961f17842f187950baa075c0699491014a354418c8d0e95c7192c3248cf725b6342a461ccd510cb1aec05345018d6e029a264c0c5046608ec43284c919ce083467a80a70f7e17843e68ce10e8e1cac29a8bf5182e16a457144c990ca13245f588c3161e351c3df87cd0bc61d1c2808cb10b0e147c6094cb18bc2396c29a8c170bd238b2657cc5f090237ea280c5e31ce2393c2948500961f13244328beb1186351c2f085e50bc632bc7388e5b0a3e2c3a657c0c5014e1cac7278529151931ee63d872d0e56366263dce710e6a3692461cd4718f5136e46184da990b20b446c855c98cb17942f3864b0c9234c496d8dc297f7351c6ea4bf58bc6304a5f9c2c505192cd62f285e71a764b6c6ff4b0f8b0e30442b98c0a95bf17942f38d4525b63832280c587182513264328e7f014e351c7288e1b0992378473085230a011326062845b099126e62f285e70c96192469e92db1c012196053886513722faa515c821161d26e66a980c5014e17842f285e7099a31ec56f8e611ca238e428089b914561204700855109aa2fea515ce39018a09142f085e50466178c0908c65022628ec27e8a36937338e473080c5014e091412085e50466179c2bd856d0af228ac70092db090234f40908c6505a2044c4f289b914720f440da4a2b8f7e17943e685e708d613542458a8917fa06a43a745019c72029422785e50bce2cd42808bf51c01140671c80c5048a179411985e30bce4b6c2408d3d0242319413b804d05a228ac012811300ee28b440585010ff52cd671c80c5048a17842f28233181a154470084810242356c6324adf9aa6031405382450bc208cc2f38b351c9e38b42f48adf17e613546fd84810242356c62f4adf9c5a029406282450bca08cc2f38c8509aa37ec96d84811a72048462f804d05a20094089807715be203c2d6881b019932162f082330476178c2f38c010b5a16ac56c8c090f2e084259ac0c50bc2178c2f38587151a147c7198b350226318c2408dff09aa13dc6004b359c66029406282450bc208cc2f185e715be048404c8481260637fc68f84d5005e300424c85b3117620840664adf8bc2178c56f85b314752a362c382450bc208cc2f185e717e2304454685e909aa13cc6ff8db314592a362f085e31822179460580a70f7e1f342f38e330aa215cc2ba8df918262a3496d84810e9e34dc62e83d105a22cd263dc0c5048a17842f282331c2a386470d8e130a3e17a460685511be612040908d5b18ad31ae2d88bbe95bf1784119823b0bc6273c51d82110b621e5c51e48659aa60314119823b19ce333c1068cd90b0e219435b8cf090cb2b7c0f28cc7064632ec316886495bf17842f18adf15d216c434a8aea90cb00bc18e8865197d2dd631691f08157161c0554819826e0de228ec2ed264d0d9639b893d122d029e71f8e67190a2dd46f380a71aa6) (q (ReplayFast.packedGroup 6 0x30825b8c57316e13a36017828a9d1700cc1454e878c564bd2679c64b19e53a1601884629cff18c48e94e7b8b52506273cc5ad263539de2d691929ce717648c34de18302378263ac2d118e933e60bc8cf89ce31c64a264e67880650ba730c25127453966135922c818f17240634e55889649d24afc44b12bd255e136895690d309e4434492f84ea24ba478c7eb11e139460a385009a87178c8d54a95952a350a720d077066e415271fc22b046e049271ac6490c96413a714c62b128d389631c85410539388ea0d82d305c23afa710c0a30cda0c0270ec6210c3e46c4011847d0ad1386e8e781689c1f129407e84e89c171c849ef4e098b6a4c3a703c263284d33ee2bc8cfa87171c241c54e03882a38061828d0c9bff02d405891be89bb17c446084dc9bf71fb43a74df58986048a6f9c1c90b3937be11a822d041937ae33c84b09bcf01941234de185560e7a6eec2df2835373e6e78117022a3a626e7cef302223cfa6e4c12d1a65370e32582a09b7b4c0ca2d4dbb8bce03e41234db984fe115432b922a9b6f16a42f74db3849e096412a89a898a715cc6294db18af616cc7d94da995722e4c6cec14d14d9362e1ff8ac2957f0ffc55f4c21a3422a648d08571184135fe20e92529ae31a743114d398b8212849e585fb045608bc2cf87c52391340e07784f50d361372678c7ed0e8d33862f193cc998f1fd46814cbd84de0492654c0f904da4cb20dbc261036d327e13184449933149429e853b1a7237c2512c4f1144932362b68a53083e17b2640c25103d531f61d483a71531314e3f1940c96e31f8c12b93cf28452b86119823b191a331c5b88ca7053e051c2498c53041a0a7c73081e10bc2179c5708ad309e238ca629c4bf18792dc66468d5318fa2dc472884bf18a52dc663e89b9198e32342a88b71028e0a7c65484b31932327c65e8c811ae12dc64dc85511186124c5b84c7d9372331c63e851f0aa2168c2f085e5046608ec6708add041a051c14f8c0d0bd2327a670c51f0aa217842f28d8b0b52303263ec5a3198e354c2f082330476328c14f81e1028e124c1068c7d1c59331e6468d53137213046bf84b7098633c46ce8cc719c2161c35a8e129b3b314c6c5c5e50bc6154428f8c0a9aff32342618c3c9adf0f040d84d6d966615cc59b4d5b8da6312a69ccd531ba934de36986f69a6700cc8f0828a96572cac2788b369a2334445704d31862a46fa690c64305ce0a52687c7e3282d3426102816499631dc439286f6991b26e4235848298fb17a45704c17825a1b0c8e394ba980f09d4497924910d1210618292988927124c6a988410a7614bc72748418926354c6038dd50a4a376a249cc170066301c4dc80e30bca178c2f38c7d1a6237c42988dd508b248fc28b92a71ada04ac00f86170d7a186c2588dc90926313c6468d0f06fa0b5c4204c8d9be21efc3e6874929be3622249c62d04ea1134027920310861ff43fd890f0926323260bcc07182e31f46f8853d1bb531f62a2853b1ce1305e60b8c071aa6375429d8e4e982f301c4dc852f0a62341c6988df110e211ac2434c07980e12fc61e853d0a4a314c6a98c1698a738b435a8e56987b38cc35a8e6a982f32c47474c07980e354c60b8e7f0a7a398260bc5430a6e39c2603cc070a6e14ac7274c079ca214947304be5826e05a256fce0b0d6a37e24dcc9b90bca179c96d8a958d7634da548c5e10bce2f9460b8a91012e301a546c12f0a4a34224dcc6bb1bf121c6174945881c7192432580e316691b260f187790d911976173926a81c7192432580e31ab62b7a071c6490c96038c6a98d3881c726e42f085e501c62ebc2ba8baa81c7197432089b9152a1924325864701c630f44388a8d0a02012414a82e7025e009c15e8d3302ae314c412c80d104921c63258649187a17fc323802905ba0a2c425881318a6122a071ca950c92192c3028647090234cc68782eb00be31f41be926b1ade2a34098836710e220a4632829f118634840d492c901c60592632c03302ad197663289b90bfe35fc2808a8d0cba4e326bfc5ff0c0a178409780351632118c44c88c90a0e15d45d749b98c92192c6bf8adf1aa626e469c852118c935fe324864b0a4614f46bf8d38937319243258d531a72149428f829f137213046904a958c92192c59a8a95053e34846c58d391b3a147c29089b9098231926cec64b0c9234bc54a8501151a0b6c59a87350f9a1efc3a7824104662f94548946f1671362e54a8d7f9a8e230a54ac2410466051c0d886490c962cd4697818f0f9a1efc3a787350bc22a642f28a950ada2a4269cc5e50bce34e496d8dfa9afb179c5cf4c53a48a012c03c4c3d8bca179c62992db1879356e37086490c96356a697c5e50bce362c96d8d2e9ab71efc3e6874728ee2cd2691c2dd298934862f285e71a41343e17592a89a1746e44054cfd858a0b7461e4751806e1d42571c04102cd2a362f285e715c50e2613c83888157230c280829f014e351c5468d1b18fe12f426184c51a1e341c691862b0a4e117444c88c9015633f446186d31b960a7c2808c7f0f8e08ec9f78c958c76535a546c8c31a8e0a7c0538c951ab635f46858c91194632a425a8a8d193135f63928d47097a130c2628dc91baa37842c38d7d097a37242c38c650c5a17942f38dcf09aa370c96d8d31058a198c48d8923114a2324426828b0006) (ReplayFast.packedGroup 6 0x2d961aa835b16c927d64fa8353142d28661a98a1893f356044fc8b68aa0b299c1aa89bc935b54144d9835313592876aae8a1d06aa2d9aac0c9f9143d01b623c806ca9eb402ca7a907322723e8c6039156aaff07944ea4a4794920ea452349978b6a265aabec2ed05d20e7aabdc39d05d60e82ab3c0bd2acd1f963f28438a3e710a48f9557982ca0512abbc64f08fd55d687b86b721e955ceab986bb0d6e3be2ab9cef70d723c2aab8c6d306ed55be07c84e8924b1f94492556d87ee559aab5c1430acd55a691d86bb0d7245e2ab3c67b06251a9e30586a69bc3378430f5513aa3a544aab2c0e50245558e19783f706251a9e30686a6aac34a6455a55578fa61f143e887bd2aad557e1fd8422aabb0d4c5a952698da649a2aadc0b30162091aaacc01100260412aabd2a505755556297895e824f08ac093555382720582aa8c18527920e82aa7c01f02c555363728abcaa9715fc2be8be0aa930ebca6753a3829a16dc3ee857b274554d61169534832f0ed40cb51a3a346512a0cbc57d032d551e5ab8b49155a533c5a851f38bb247cc6db54eb875e2d225b0c4f116c11cfea75873ea99f1f64125857d029a1b94a675545953a05345844a818af22a02966c14d2599550e9808a30a7d70a0413f828327d5550622a8453090554fe261848caa7b0b54764553b8c2e186c35355398b8216720cbc14d04aa10142db894d1122224c4188839032d533e0b78709299d54de116856683030e741cd8181056d54d611e812487cb22041f248798fc621e2a99c22b088d53b62db94ecaa6305bc98052ffa5fe17baa97c25719f554b613f828307352c4e589873ca747092c2f78905120620c441b8197a746065aa95c9490efd54a62ee8e790ea6255647689549ae31a846b845ed8b6605342f692ff0329549e7db86b71f6954960208162aa470f44a8d5521854a0f1c17b551f897e1232a8ec45908aa158a9e4c28308b21b743114939877e4f241528938aa371ef43e5874e90f34ebc43c9406aa331ef43e5817b0e8e1b442b353018af6095c0a6930114f547ee8fd90d2aa2f1d6c0e0858eaa2b3dbc15f8f66a43f0a0413f91c09c47388c90f5513a36215a2711c2d7057e41823d5c6d10df51d068bd82d720411cf63a087ab0e7937766ee8e22aa23072428d550d83920832a85c6e50efd542604d82f8aa0f041412354ff84a2271aa7cc5c70b3d51262b494490ac553d6829833720e54816902940ea9df053455654c384ae05bca6154ed8efe254e4a981eaa9b3536404454e78dca2c22a6cc6e516a10f8e3aa83e2932f265ca2554d785ae0afc76654d5a9aa403c15f9054a9ab0b5c1658fcca9a70b8c16482d51fa906760a6819ca6b3172c9ac54cfa9d61ceaa65c57f0fc617caa62d22f0bd9530e98085eca97f06141d054b985aa3d9aa57c1730ab552963de87cb0e8d523e03782f2a5974b2c2f8548987861d22a43c25704a627a2a42cab5029a2df2a3fc06109d150e63f39438906705bc3f09407281e1aec419894101a151de3ee85b10bdd51ce2e085f4a8c713f42ad545ba40a066aa26c5b5080a47daa24c17f0a3550e60b79390a6434c8417182d71d710e2e0b7838aa53b167c2cc81cd25394c8680782d51ded1fae3f5932111e150be3f193aea84f1c1c2ae53af84ae4ebaa0fc7e70be517ae3f385eaa75f50542bf93aea8370fbc12354198e120ebc39f541788ea1a9aa09c13f048d504672086b920d20cdc842540d89e2501a3b9c77312294fbe0e981cb0a35476e0cd91db0e754f9e48e8922a7bf0cdc82b53cf830a0e7a9e6c037051546ce49e87369b8337044214119a36604629dcc22d0ad149d609f92749a17342c5fa53b3849e10144a653a9805e07c4a66421984c204920f8d48d051507be87f8ee7031a3e420cec1ef042e07c20ccc19d043206629d1c21d03d5152e27d854a900706ec4015397a5b648dc1a0539585c20b1c7ea538b811226bc1d789fca70f27849a8c4f113d14c6e8ce90cb0d6e4322987c06705714bd697a8edd05963b0297ac2e3059240e2979d25107412f8e2e3879c950f2a1c5f6857b17c54bb60e983faa5d701ac15b52e19d660b2c75f439380ce0e4a96acebb05923f42492c439124a1cfa94cc70919f549d61f58378936f49d494c89bb0af226da94cc57f0afa28ba93ac9bd272e28fa924d1610d6e458a91fc6b7222548ce0b29223a466488a91dd1530d6e4552919c6bb0d723f02911cfa90d6e3e9a910c1151e39487e80e82cb1fa1483e02f805d0741480e3f182570afe17ca900d1bb054122b642b88ad24210e4e1c982b89baf00ac6eb51aba3561ae490051aba356409a900c6b7201d38263aa8e08a3ff1ff423951f9a60217ca8fbd2d5243e23c28bec72d22f947ce3ad92eca3e30b8c93e4cf9854a33e206ac3cd0df10346384873e8007035400180d0a3db2c4c2f951e18d724582786d06b05923c328e3d0f50eee45828e0c0f7068146ae35d9010a3430cfc353519382760dda8c3c261041538a67148c67809a226445191b9102a319a275d23709d51fa636587e8a307513c9d4504fa5165122157c0ff055d187e30f92329c3b1c6470e4c8d8b4a3232364c52b0d9133b60518cec99b318bc66c50178c564e3261ac2d518693bce0188460997300bc65c4cfb8fb233ea771c4f327cd3a662b992209b6f09446db4c219dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x57963f385f0abc713dc27a8ba48fd709743f555e18de21bcc6b855df88621c5c3ea55dd84d617daaedc22f09d9576638e8568abaf1b5c1ba54678c6e519aaead1bf01fe0ae2ae9c6e501111b5636c86d50fa9574638c87d50db215aa7b2c53f0a8a3d92463c8c71139573e36786cd0fa9573632186fc9b331d4c2d5877c974317942f185e717422e8c27e8b9e9b2f36646cb8246ab971c4c3888622ab431a34ad055c9854a4dec18c82f0ab8f0ff492b536587924d92ae2c7152b8711d494695c1847a13b28eeccab23ba322267cc71719f1509e0b88577284d1d763b0875d0f8633c4379944908f648aaaddc7e72b7556fe3f6879cab7b11d4a0055bb84b613dc2f955b98de233c2adbc7150ad101f628985a080f701f4000807aa9d31fcc2fa49f5a9d227d2adac675096156ce32987d4ab630bb49354af3a4e608324ebcaf306b60d4c4eb4af395e60d544ef55af82be057421992d9048e07149b855ada89e008c96c805f068d2c9e593835b13d540e615f82d320710d2613f8348a9230f1430c548da91a5242ad5c6d10a2956a621095a78d2a1e92ad2c41b24994bce0c28e0b23ca4bac97955a381d2084aacdcae1014d056e13581558fe6475a002c15b000a0552a6bcb9329370d6c5024a9f95360d4c54f503385c20b2c819522988aa535a58dca9f1652100c58d4b61867e534a5a2c34f16c12a9e5a08b450b5e2a9a552c5b315492b46a4d9228959f2b3c56685b315a156661838340ab2f0b1c1709054ab232bf41a98b26992718bc6494e998b4a3a627d7c67b1f5d34ee1298d3a87170ebc1c555898c663a32aa8c7f3120d4d663b09358a79f1c849e752eb8cae4baa738c17f1ce14fd620c93f489af177c26b4acf8b6a2b3a3afc5d30ebd535e3278622a8cb55448f253a9a016414c79f907322a618b416293a8a02f47647b6853b0a423ec25efc2c5202d2b365f08acd0b522f7a377c28928ca1bbaa69c05f2b054ba62dc92e191ee227292ad2552b05033600680cc9d7b18d401a854525d12a661d98a9885bb3af497082dd0586419a328c6510569526e1ab949aa45348a459251a194aa0d4c5274b3d8ae22cf2610cc2114b22ce42bf8b369f5f19448d04f078a4a14dc8b64ecb8a7a14d42918fae9d7b3b2c75e82c51e0d2a962d28aa4a5d34ba423052e1a0460b447e9520da9a6535c9704f8195ee0d4c5904ec1a41a0a1a75fcf7d1f0e14b47c04eb5825e14bc58c4eb38f8a1ef4172c4c10f390b0617282c11d7e3acc1678eb485833b0416d82c11d993b067608edc85cb562417282cd05b23f52ac4d5891f8a0b447f4558985ba0b0c81c55878c5a18cc31c9128ab07194415b4ec1858a3b02ab3c64b2abb0b149da50cf8ac21682856d0ad0a8a14bc86750ada16e14c4856554b8d861bb2aa3c6c10dd93adeaa38ee51d6e0b147615547aa8e3fd41688fc6aa8f0b0c16e9040a9370d3c5b3522986a62bea5c6cb8d24520b4416e8fcca453403c161905489bf137c9144c7da35a06d25e8c0350a8a4a8a543c6dd2b2d2936051949a948f291c5264a81950e552c5404a47876a291a53ecc7d17a20ed453e55439f5e14b47cd4a8195022a126d8c14d1b61155e3838556aa0b0c140e3841507f12b263a981bf0b5e163a4a9c9530f01293656483a71499505e09c86dea4b7398492d939297a331f45e851ed8c9e505a629c7e30ae647b462954cf81360bdaa65c235047a030c8d653af8fa61f4433d83132ace02e412340718f7a01c49b99586a6db0d6cac853498e761c244f8533981360bba92fc6e50af216c49ed435186a22ab25b4cf2f02223b6a5adc059054501c63de80711c0e560c5ad470588421f143de85d32b391c0e381870526912d6e038936d0f7a381c5b44071a6da1ef43e580712b0e0efc22192250892103c20e8249045a0e741af925f2b122d6c1aa8aac96b702241aa8b5714322d6c5a5525f935e270c04489ff141e282c5adce6724b62d6a8d1c5b726712d6e3ec857f24bd2886acc89c680e34db40389587083a2d6c044958914420d545a44a21875e28825adc9af01124e2ca674a15a3464e4a038c07124ae560c9b6925716d101c63de80710746110c9424071942a286450a958900e228569b68a0b142a4db49c58b5b16d128569b6938b14292d6ead189ae942b541451f8a1513a61f9caa149f196b627c28fcc82b124534ee12a824b138d28861aa9546930b432439590cc93034314419d1570e5a454a401d55d144104363e287bd064a34ea038c08909ee01c2068c41d2b3501c612d94cb120a24f443a89010afe1f8c2ec8355130a26045568b49085605bc41993af071603448fc810d00e201cc5fa812d100e200c42b55a38f7a381c3f189c313fa05bc9808a04ab431a44311559f92661df25adc35b16b5567634a87a2ab371a5492c554382de550a08cc1190be156661a989c0ab2f050c28d5595811228041da89aeab27280404483a913f94ee69dc91d6ab230d545b54a118c72355a4f8c9f1142126c6ac889b1076a0ebc5085591943e26f41d38a1496b70d545ad558f8fba1372ac6c41d24b1562e5078405138556261aa8a60ab0f4db4ac2d58316d127c61a989f096d32da44f7558386b60d545a654cf93fa270c50294cf141d56063e287bd243955761a989fa96cb0414a044a1986aa2d4a4fbcb65143227da5b4c3531401) (ReplayFast.packedGroup 6 0x191c60f8bd7111e114c3de87b9027a1b843d8822304361eb42ee85d916e64f2c25080c70f1e47240c18ae70dea308c606822f047a53743fa874503622fa44cf8a9296e7307c5eb8453027a1ec4111821b0bba1764320863b0dc24f2c3c78b731845307e69c8bd6983b09b42204bd78bb617645dd86b9027a307431d8bd6983b114c3f78c1d0e4a223c37a813c983b114c60f85db0bba176460d87f31839307e3238452976b09bc2fb488f993e307c5da47e58efe223c3f24bb58bba176c5da4c1f88a604f436887bd0f7611d460f4c9f827a1b4422987bd0f7212840c1c4e70306472260fd60109d93046ae7862297fb11dc9cd44598786327a229c45308b2176c2ee8d3917692f5e35d8e82979f1b3c3688df296e7168c25085c909962b9c0628b7307fa100c5eb8ac583a64dfc28c8ac496e74f0c93d4b4183a62b163b683f693470f3c134844488b3114c22c499f880a12ba33ac7152519114e33a92af08a6229e11791d68ceb19d42508ac48ceb114c11e87cb09ca15a2257c5b72756468a229c13d08a64d8c25786d10b0311d451a44af8f9611d4a24445788ae581a236c4570c7619d2229c453234d1176ae786d10d9a08fc2b344538f8a114c11a84a1219e13a2229c7cb251904f609e845328e611b4229813d0d76117474485df0f761ee4a8e8581114e57749a985f7045608b42cf859d258215a4286847d133e2dcc2578e1f19c9267e4cf8bce914f04f42e084528c8f1ef43dd95c288db114c09e85df0bba11b432387f31a722ff2323c45328e604f2236c453027a3a242ef85dd08da191c37288a70bea475c2e1822f234e2ffa453ce890c8e1b94229813d0bbe17743f7954e8c8f177c2ee8bef0b03114c69c813c88db114c09e87bd28e511662ee85d9176d114e2ee85d92bf2114c23a8bb688a757e4744813d08a611645b985dd0bb2139c27487cb047a4a345db4459abf217742ec858108b257e42ee85d9114d1166afc813d08ba17742ec84590c8e57e42ee85d90b01114eafc813d08ba17742ec8c1108da160422985dd0bb2191e606850d13462d02236d5f90d763044744846d0c8d229e51a8c0c8c8f17742ec848b0b0311d4606446d8bbe17742ec8481280239947028e5309f2232c45388e508da48442c086471a821cbc9b082eb1b3530466088e8908ba04f4afc8c1f0d7632b4672ce650a7a33aa656c4a108a617742ec8047027232b49cd847508f22694011954727a932b609c80470b9205a2616c475274a1f2c2734c119d121aec60886bb1cc9307eafc813d08ee1a8425084e69823148c7294be7839a008a5e7c4a70c4512be287850d0b26188c2578023008e30b46564b7396e614e429a85231bbe164c6e94b739bb214b429f8e4d0b26397a5a0cd7109ce13b4256823d2bb2188a0c1c23709c2168209ec5df0bb617742ec813d0306306c60088c7146b15942b1823d0f9613b20c1c5db0bba1cfc0c18a35183d269e0aa87152a6d04f62ed85dd027a269c5a0873f183d2d0609e85dd0bb6269c51ace89146a1fcc60e86e5181528d62fe85dd0bb62f9c483835b1469269e09e81838d763a242ef85db030611d45d1473f8fde17342fa41838bfa177c2ed8183045a08bc13582650ad256dc3e584ed17e22f6c6018a8b15ae05342be873e830705548eb87bb0f7a1fbc2b495c10bbe176c6728bf0827b17642ed8c1108ba3a242ec85db0bbe3004463940116e6177460d8e0b179e269c22c8e0f2c1208f409e91b1030613b428d84692aae12148c2803b16820a647b55609abb24a343e5871909ce581e2518622ac0b139c27487cb2c0308f42b5539b89ce13a43e2939a999b3334982537f83a64dfaafcc5d90bbe2e92aa7cd3917fd33962ef85db19c9551e3b287690c454c5631b85290ef2551a39fc3b50f6a086c11387ad0e7d4abe2ed85d9177539d607c84ec9c3f005c01081629bcb004caa74ce598061b946024cdf91f216ea656cce50a7a397a616c5350a86337a33ac6750c4524be018846f1162118224fc5df0bb602bc337849e918f177c2ed85dd0bb2306c23a8c008433035c10c45d78fde17d224cc84d1a451176233845d0d76379222ec6bb08b911be2ef85db2bf11176744846f0c4a31a424c8e750a7e045c22e44998c4a00ac4638e530c1e12649578ceb0a8a175a24cc5df0bb6164c70f894711322294afd84991d0602942628cac88df3a2435c846e8baf177c2ed85dd17e2302c23a848288df4c544a188990ffa228c42685df0bba24bc67585d70096018423745d78c4a00dc4638e53027200ec6168943113e23e444c88a50c2618442ef85db0bae1764b0080231cea027c24c8e1f017e02ec29f85bb23de580e0eb9552ac03184c308860f0bbe176c01d8139255e008c2c9809f0932387a463c52d118d4c56741863f1a4d11be2378e04918f118c98a84f98bb61774360850288bb177c2ec84f9118e1172affc0b7004557f62ee85d9031a14942c195f51192238aafdc5df0bb619ac24b54ab8bbe1774a5555f9814a1262afbc1e10b7557d62ed85dd025e1412af9c139004557c6027846e9d131aec74455ef8d96142aaf6c02302ba02721b3c6cb06cd56a62e995a8abd71fc422155e987c20cdc17e55e78a4e0f9a9f6c66b093922be31c88ae80ef009403b52918c96013444c929123724fb22aed41f25be1572958c7f32561)) (q (ReplayFast.packedGroup 6 0x2e3c5ce8bb317720ffc27e8303158e2efca638ca0853318dc1fe85a30ef24c543d08b8316ae24dc14c891c86070a1400e835d097e1304198428f800e0c743d68d588253130472e401d851e337409480c5003a3324734845b046208e41918db504160c0c0ef8d7919a20dec7378f6d15790c0e6648e69003a0c8c6da83191ab20f841478cdd025203142178231047236d410586e8851f3324734801d06323564003842f08660c8c62c8db517a635e2094ccc91cd200741928ca4803b3324734801d02520c9c6524129999239a400e831d1ab2211c3cb8d1d006e001c217842d0846075ca4688ae803b211c68e83731af200dc31c8cc91cd210bc2198db5003a32e4147884b103e04a46ac86770626027c06781151c5d04a614788430252471405183e106061fa493786071c96385c1b486d10b2604ac28d401d803a34741b98d791b6a332473488470c7600dc31c8ca5063e35641f087e91c96102e36886fc803b34741b98d791b6a211c01b8639199239a422d87710f2a32e4652801d063e353c6ac884907c2221c3f4840b1c96075c6414cb99cba347442380370c721f2411c828f2bce38944258e4b19ba207ca2f8ced0b3e53246ac4847908e39ba4a2c53f1d09211e68e83731af233247348007085e10cc4238945194a0c7c6ac832717a636d24a2ccc91cd210bc21683e70a7e397465c89451b6932e61f3852d1c9604e41b98d79006e3324734842f0866242c421884b238a207c65c8d590cee0c4c009809f1aba05a265cd5e9000d25161038d3e908f34741b98d790c723324734845b000e10bc2168cdd003a15140968945197239746da879b0846075c15f8d3286e70dec7258cd11cde1b0429680370c7208fc2178243046208e4218842d27c20dcc66e812b16fa2e4ca4b88471b2d352619b8bf49a0b164ca2f4ceba5124714421930499cb0cdc7104ccd814a19ac98293451086212c452881f093a034c2c2840328be1fa47254cc98d6e398a64fc41d088d325eacd95ce991f17949dd4c55830a1c848fa83a1054a0f72628d3f507ee1d9c37e4c4d807657ca602c01f00320de41b992510c2e47948e6847e980710ac0b7883c97ff2ffc2a1853720412ffe812853d20351b8e37186890ef915362f7854d11a7234c4814bf98e360f741cf45918be2107c2c84bf18ec649625f7c41d2bd52f9e30586170df911663fa8458963b2ca4555835307fe2bfc1828b1c97b70f0c3abc7170e9d126e2c7858d0eae126a5ecd0ad1d7d2e6ea738b1086cf04c41b34b598c5a0a2256dc52d07cd2b5e103833295ab2e6c0014acb8c6218ac31a91808ac301849e38561048d2a2e0178ccc951343a487884d521d90d261408348949747948d44a479c164bac9e74a278e2e0e724a5d3c70415219e04d81b2908f252c298818728ea519a374c1df156d1b1601681df01a50d761ae8c971bd10d7651383fd046208e4219835d06320c946a486c5191e1ba46b48c591992082c0ef8aac8dd3323c1fe8007085e08c411c843108660f84af48b5910ba0dfc4288d870dd236f4664820b03be2aba374c00705da31345fa8de286bb0d74362831f191e001c68282bf005e0a1c425881f085e10cc36294c71b8a029462a435d9a0a289c21784330dd23524a63831f1b8a323c0528c8f085e10cc5a58007057e00bc1438c51108e219c425881f06ba0ffc06546e987fa10bc21982fb065203143748d6907c22d2a513cda71bc60c9c1918c8f1a0a00bc5ba884b103e1a5464794fb085e10b46ae8422934f473c01d8e1b02ce07dc8f7499f90ca38e23dac27901461fea3d8ccc502ad1eb619b8603814617fe30186010bfe4804180460385161bd44218603238a0c0237acdc1051518462da825127b5170e1169224844f1c542b1422391da236a10dc4330d461f5209ec2512645031e5f3813d044e031c2e085c30c8217dc2fa822b0fe6527464f40c7827a089c3208be7018e1ec42ef85db0446086c3d685dd17f218445f885fd17b61b842e685cf180a2b5c3da899f23ae055454587bb0dea1b4493c422797ce17f4063813d0dc21ec42ef85db0446086c3d685dd044e2fe45ed86110b46269c60287b502aa300c5f885cf15ae10144cf94ed0fca2a2c0a383a302f64af24d3c5cd17cd1ed61358a8b04ca2b5c4cf8bf08c23177c06385db17ce17f45ed85f704de0d6c513422797ce04f467286110c2618ec11387b5045608b413589a70bea327c3dd87b90b3e2a24287856909a2123423e8b72934f17045f347b58f6a2f9a113cbe7044e1ed62e085f6844f04f406385df17ce3764246806f0bfa2b2c2ee8ad50dc21ed410d82270f5a08ac1358a4b17b247944d38a4715b6476c2be8ad297b317745f38dd9018e177c56a850f0b8204f46728be709061234030863b0c2618442fa87b90b3e2dcc2684a8997ce170c2fe80c7027a1b843d885df0446086c3d685dd17b22ffc544899f17dd33965f38dd90b8617f4063813d0f62177c111821b0f5a17746728ceb17b2366c56a4dd98b8a4d4a6cdcbff17de1b844cf8a8902b61be2675c13d0d9a1b443678be70ace08d4a9c4ce597ce33942e1c7ef0b8617d2672c13d17ce1bd4656c7f328e5327e2ce87b90be9307e01d816897cf17642ef80c717492f5e25985a083a307445f34b73807257fa447c25f035d114e97085ba83074f0c3bf40c788a6) (q (ReplayFast.packedGroup 6 0x267601880a3019e205c41091c511460c04300846092ef4bac8d48ba723ea4b6a3acc91d05a61d624b9d0c50d76434a48ed00b0d7640723acc6bf0ea31aec50891208d7f284488746b185c20b4c80e455da3524bac2ae86bf0d62276433091530ae615fc98b8a07135e47941e08727a4a247d2358c0610cae49148d492eb04fe10b422a808d04da4c1c07b872725b61ac4374472788ea1c9c5d346bfa3524bac27886bf13b204a458393070afe473425e95688d7f13c4235806f0d7e11d45d38727140e24742b989af2ad20f0418e943c8e4f025c9838d5f063e55a235fd32f14051ac60c294092ab6008a2aec4f704b6195c8d492eb090201842358359053a1b8498b86b108fe2c2c5d387070ae61574629956902e20e8c18e943d14a11ac623584750e4247940c28b0724a2340c1ce88bd078224049018a508cb7402c16b9152853b1f8c2ec835906aa25cc4bb8aef262e2c0c4ce84290cbe196c35886b7053a56ec88791572ad224043938d2b122a402c3ac86bf0ea10a762bc872b222a458c14e8d2b202526768a9898f8af22c22494c57702e2516ca13491d8ae60edc0b89205284d221e4438929123a2e4a494c887013228044949569022a0c9435d8f4e92532e4c443809b05da0ba448e90c520a655a418c9073066e2d341a1937b2a364a12443c8871609247604d82ed14da15ec2be8571173202245ca88b98fe622be38a874e910f0d641a78a0100fe2d32439c0f7068d08960bd80d98e2a159a03fc099160a03641708099160a036433080892aa22e643f381b7012e29b4037807f07a6221c4398b9109e20892439c0f7239501fe04c8b0501b219840449551173210cc4c7898b115e43142788b910bce1a948e69401094601fc23b87ed0e9a435460840d9836e03dc06c91cb172103660db809714da0264582808d131e262c4398b9909e222e448e83a307562de438b9381073e0364a9a491d8fce025c536809900de43241e98887044b08940b693909173025c5368099160a02241ee83b70afe4312439c09714da0264582955126b602241ee8b9d17261be41db857d108f1b9486b41b7812e29b404c8b05036e02241ee8661076e211c86941b790e60ac404b8a6d0866263c4c595510e2e2e6444381b71171242e2e984d09173025c53695511732221c45c83a301322c143a6915310e20b6c80548b9aaa22e6443987170562025c536809900de10cc4c7898b11720e4c0db822584ae1f9c2f99391120208940b888bd172a19d45c88e0b0d364efa45cd551173210cc4c7898b218a06de2788b910bce473403f81b719e121ce14b809714da0264582806f16f24aa48d483ab02de1a8c43980892aa22e643f388af272213c473a8b90915f55445cc809714da221e2bd8b9290e7025c5368099160a1f8443988478afa2e4a10bc3ad16f106deaf086f3248d01fe07c85e7173a263c4c5848f094212945cb87530b4e211c4828901106223ac2c59287269a4dac55c821d042e2e1413081b7280a01bc5c984fd172a05ec0bf818514da01fc5bc819b07562c12423cb9d09422e5c07c87dd1b6e4a5455c435d8bee09bc2fa87bd0f7608bc1168725108e0d741ee484794020e7c152881386b22c123e9c179261d1f2693180048f5b1c84a5f47a18612484a374ca4b25b516562ca81d486f74a6c33143738c821bf21b0c6d10b26146a1aec2a5068d0cc61358179078a51ba181c71726c90a6e1e5943c853306f420181ec851f1fd44d1423f8c1a186c37e4129825208e604d809713b104a64d7809914a1007600e8cc91cd100760948db5003a0c8c68e401d803a0d740948db5000e0c9c15f8ca5005e0a3c02c804d1bfa12046304129803a0d74118823907fa08fc66e949f0532077c0f1812919490a6614c83fd0f921f04ace801d06ba0a643e98243046212cc98e8e2f23922b0c2788aba853308fc66e83fd003a0d742178231047210b414d84c105310a6e11f8cdd07fa10bc1188239085a397410781e328f10a66a3e8ca4847f0ff400e835d0f921f04118823f1cde0a6425f84c1096639a43cf8ca51c2e475c71787770c5e22e42788bc2853310bc21893e11af208fc73782991a3a0ff43e487c1046208e42168e5d0f421de45c78b9d07c20ffc6ac8ac7062e084211fc01d06ba0a6468e926b07fa08fc3e487c104620a6c1818165013606d41e8959d0df10c0e118823906050a6e00e835d097e39a414d86271cc50a6e00e835d097e39a414c8d1d0966385c335844f1c5e1304652926b057a0a6c3b885d323a622e40b2892909ea061c04d881300f6318214dc01d06ba49ac15e800704ee573437c86bd0e4a398c3258910853310bc21893e11af200741ae82990536397425f84c1096639a46528e170c6600bc666429b803a0d7414c864107fa1f243e082310472168c2fd83310dfa0a6c368877b1c96167473484c3096a32941088e1703ca161c560433187fa1f243e0959c8537168c37e8bb317861b442d2859d177d0a6600e835d008e0ff411882390532392c09c816905360c0e0748210853700741ae82991c9604e47378637085e10c49f08d790d860ff43e487c1086612fca418e690f3e32943bb8b8f005e242c675899d17062d5c1b08843109a0a6c6ac42999cde10bc21883fd003a0d74003823f0f921f043e78433085a13ec2b382991cba12fc734879f0eee) (ReplayFast.packedGroup 6 0x10b404b80610c16491417692eb0712007c673803d04fa120422a89a319c21eec3fa843d177a0f6419783a10236504a670cd7f04da182c70384470642103c67086a708fe1c5439083d899c33574092826104da108c1974ca5813a275c66383c10e451a9e2fe842d0042007c00a84550e8e2ef43538d5d19c23292353c60b248a183c306847f0d4e159c3ea850f0edd268e17693270c1a182c1c4801f00c20c5c18a89a32a6a38fc926930704da049407c87bb0f7211fcab59562934717f42168061248a0e24010801f002a120422a809d235a06a40d5939f25c6268c3dd87bd1ab20c4c0e58247020a357627084ca9ab30d1c91b856719df143c652c5d509a103863128389194a0bb4993860d0c16339c010801f002a018422a80e119de0c5418989a326d257b2677c62500c233bc3dd87bd0686275c04b932b07a64bcc23f4cef80c2337404b932b07ba0f4c23f87210e8d33761c48021003e0054312806108aa02744eb91ad06862e9c3e58cdc81c30bb4993860b19ce0e24010801f002a18940308455062e038404e89d7235a0d0c5d387cb0f7a337623f87470ace0f540a187ac994b01840108455002a4f1c17693270c16105466e92e5194a0c5c07083f913ae1f141a14ca5882a10bc030802108aa00549e3801f065e268c1828139026604dc9b88ca513ad337601080150f724654a018137062e268a63cc7f118f12666010801f002a2662490cf9f0a6a3e6a450c7992b99184e981809b19ed0e2630986bb2ad20e243098cdd0c56189435b901120ae00dc32588a119de4c6c9c4862b1aba118c01c853b0a663ea48ad81a929c9228680880370c5632d21c4c6130d6e1154030827d007a008c3098cdd0c5618946ac905722aa192c6af8663123624848e288a1071235726afc7350e564c6c67391629abb18ac7798f4487132dcc05a913f071241e26acc6bb0c2533762408cdd0c261aec8894301866e19b46e180090601339e176945899bb1adc3094c9384065492309c4810c26189468e95871aad184e2408c9319ce184c06f8cdc8c27018422a861304fa510a66ec0a7002655a467584cb018202fca088d59222238ec66e853b23de488a6acc6b9022a44a44ce908499bb444429d8cdc99d73d6435c8f4299cf324c2408ce72882184a673c48100c2115413e803d2882008a309c48100c211547fe901d0a4214ec29c90191ece40a4368803b189a0a0430994d10655324e64991aa997710749cf4c93aad21154030827d007a008c3128481192632eca088af701360bb4532931b031e33760b392229977030405a84ca99274b64acc485b88fe185425846258c4a535442d8bd38d7224d25b6c03b197524d649a82cb05ae3f5a49ad027057e41a2312c85b0c4a0b2c49a86b720ad24d635d862590b618943e4d0690d724152312cceb057a4c9c3218625090224d413e885b00c211541638bd322be45848648b6d030e06a47d3803508c6226444f889d238a24b44938ce721ea1ddc6498e7f229633743e4913d0286077c5b98f4296db2f4c71d82c721920af4993864322c2216c8af8ceb0c1e18943058481126a00f4030809d16da3e9c01a84631132227c8e2892d19ce43d43bb8c931d7a452c37687250d860f748498d7f249a0d3c0a18379273a2d5a673c321062a3d0c672907696db11545b64bd3858e339c35c82bd264e182c01e885b00c211545e98e81035202745b6cb6d027204d40998137194b32941ec83dd0f5a09b46dd847e99cf0af4993862519d6120449a885b00c21ae47e0803508c6228c410882b1132471413e845519ce442469f8f59062e421419b8869228a2dcc095815903c612ec8bf4ce786420c547ac8ce7210934fe08a81df000533ae240885b19d60b2c68ed1110d7244a2675c48110b6410c35c904a994b036423f8dbb04da0f4c38b83a096db09f494180f5252924d601e82bd264e190c49a8b6d194a411c8248f6b0a4640cc0d4946b2089329616382cb21664484291853d223634747ce4b6d8c862164165904c926b24d45b6906b20ca0b84290853b207a417468e8f7296db0b1c1658ca516da45ec0d4852102ce04e48b849358a7214b449a82c70596435467591671a3b06a4a3549359ed6418482c82e1027232ec81b485b8902216c69f8e231a3a148429985391ab20b2c15f9019204624d48144d599ab20b5c82d9067126a41aa6accfd91f9e24d47e94d3f857a34aa675c5390a8a3ed25b6cfc30a7645ea42dc2bd1a56216a5b1c45506862e9c1a087a10f9655dc65092d8912f0d5c1a78b6290b7357469f82cb057a388ca6a82c71906356418f8fdb066e00e42408d1d16da4be40d484bd1ece33ac44b885b07112db626290230bd203944ac85fd16d935666ae82cb1a7e120468e94d51e3e00c422f88a31042357c7fa8d59063a3f6a6afc1150062033c00180a503ca33ac25c90229abb34fca6a86bb1fa935660188ce69a9f4dfc2ea4d3f89020f9c68ecd1d1f920b2c7fe4d1d85ae0afc8244ceb99d60b5c15f905099d7401c1658fca99bb45847d3909319a318d497347a18c361e82666c2cb1e3d33261178346997300d42304ca188aa11ec0bf8ca0994b434c29c90da9943159c2888622990731847e282cb1fd1318616b903898230b2c81a4bd3a1b20b2c81d4abb8da211b2525c0db1bc9268e0308455278e461c4a5825f0139)))) (q (q (ReplayFast.packedGroup 6 0x4a240ec35906ae2ffc50b45938e3603ec18880c1017a301412381ab270512a694586230cee46fa1c4c0610cae49148d492eb04fe1154216809104d21f4c1e081b110b248943dd838901f6386a0b1c5791ad101fe0308657248a52dc13f80e1090211540838097011a026497591a901ee035c07293071c7e54d4092826f00fe008c8c183070f961f1435280c302c61a54374859304fe195c55d91a909520e8c1ce93d5150d12a637491a906fa4bac19a8593163a12a440e90c722a245748ac9235182e424240ec6bb21023d544ce912489531ba42c9809f103a1aec25485371d5912a6595835709522b3240ecd9b03c200b4065881d104224b44518da70a82117a6d3d0ab221e444488a9235297642326cdd1a906fa3cbc7a18f471e7e48d460b8f28963b2c747888f95133a3dd258ec6bb1e263ddc4ce8f9c95b73e9435d8fba80ff026497580e52a6a4c1c030827f296e195c92291a901c2025c6d3807f0dd2473456d846d0e361b4cae7839d0e8a0f7256dc09900fe46a48f280e125d6369c994808d063203dc072812504de54d471f930708aa018413f94b70cae491406b809709021d043a692352af11d463dc86de8e831d04610891d0ea2451c8ab8adb221d1d061ab8a81123a1d0416b916715b6448203fc0e101324bac6d39329063a023407b9375003e0394983845500c209fca5b8657248a46a406b8481189a366c8e68abb0d2a36d453b8b1d06ae01fa6dac09900fe0d5c5844d9b84fe038404c92eb235235e496d87211b35369e04c92eb04fe03846bc87cb0d4a4b6c6cdc6931941361e8ab8fa32272402c603907281af4f1c1308247024a035c8d74bff9d5a0b5c5ff8f628b27164c2ea4d798ce219dc9944d6994b215fc59c4a158fba16d450a4219a39a1ba20b1c0230432058a6afc307065935761ac83571401099e387817128b6099a6acc7ad028647926abc22f0f7a46fa68ec35b160933be4ad931a99bb1fcc97b40e18902038466e4ceb9ff240542978f6299c3007c0b34cdda356528c5914ca582fe03625e3c74f0fda1bf25dec6d10a352d8e37886f30c452cfe20d9292964f46acac38d571647347435d923e95f345f48bc49998fea2f6a1c4c0610cae49148d492eb04fe115404e8023235e09a491c81b081c303841c488878e9a2be21c4c389013251621c4c0e1007a09f403084551646026c1748389164e55a498d8999250a1d343218887167e063c4f8922316c61e840998139062a572c06c8b650e9e10dc3f98bc70aea2f22443c03d01c24c6c5938b230136018413e82e9071255a44cc92850e9a190c4d68b63062a2d9421b888693334c6c00f8455279e26649c081370ca6488c23f818f27ae26b259fc3a7110d2c9e070806104fa1154593874d25021fd432184430e9e0c543e586530e2a572c23f84a30d052be657c8088964f2fbc04486f915f12c8e070803d00c20274993860b0c861d34591943d04d20c5491287bd164e18941a18af915ed2c9e22a92eb0fa625dc8c1813703612c8e07093270c861d3408e8af9aad24c6c39a90dd0e5e478208ec11d164d216612f95af036104761ac8357143d038617680e1246a018401e811d013a46a499383c106fa06a4673885915f129de53b8b231f1214e47c94b238a7614f48734859aad2488c1ac83571646216450b4af9aad2488c591885913472ef44f148598a7614f442c40e193460c8418b8061007a0bb408e809d01c2339c13e8b630686182c3de92e319b9268e030803d05da047404e81ab03520384673827d0902115457c831506120c1c182894b0046268c59f84cb27ae1154030803d04fa008c0d181a905da120425884d10b264c9c305860f194a08dc91b814523ca0dd2652c34723961f2c93c9576967f0c142198657235248d419e924506fa0f24a0491e52ad22cfc80b9431233e32161ac8bbd86b62c824d1c061007a0bb408e809d078246a44d14af980c200f4176811d013a068c0d480e109022e9c19793270c16183c23f8af90bfa0f0498b841b083a46a41ba8389068208dc677814495f301840708ba705da4c9c305847f248a183401e811d013a068c0d58ce704fa120457c83430f7a337257ccba708aa1ba42658af90046143c2584af9886603ec05f8246823b038467382ed012e2be48d48395177a047499487bd0e8e0f7208ec03d01c2018457c82ed16c211548c192350cae0e4c08e8e3f062a29fc07b812504c246a45de837d072a025c673957902720f746788b3e823b018432b924501ee10cc01e827d08aa0474aad8247004605043748317174d2ef69838321249a0c5c3de9328963b2c74a3c840516352d968c89574967f55a49118b2319d651ec8c890f496471aec35b9163182e425257cc0e101ee025c67382ed23820d1c18a87cb0f7a1d1c92683dc81c30bb40709326833705bc12b85750e1e32140cd46a795f20d4c59140e185da4bac1c4801f0c4a339c01e827d0902018422a860b0c1e4914070809d13ae46b40d481ab198e2cfc70384470642103c20e86a7194a55a42af901702352cfe4eb842d003e1eec59f847516ca159a59fc9d70bfa55a457b8afd0ae62c3257ecaf906aa279257bcafd06aa27aa3ebc5790ada2cfa08dcaf706aa278a070c2ed25d6189467383a300de025c08d91a107a60f7407095510e2e2a7c56887470fae022c584411b84da) (ReplayFast.packedGroup 6 0x443c8ab85451f450e4e12885a925950a76200944a830b31849ca8c828237046c15f8ccc82373c8c16b8f1881c325c41a9897a80ff038434a818500fe0a7408d835d01c203dc6bc834707261f2c3de863b0e8d0a7608d807f0c4a099e582835315dd046e0c2807f00c2331c3fa8bdb053a02740098015007200f408d8447045608bc13387c30f961c441a38377087f0fdca7b426781c201fc0c2842d0fea0a742c98061198e027401e803902360ca433b8447045e08b4115824908860e8c00b801317b617f4312806f08d61d1c31d843b087e193c23b83470d222bf40b884550fce15d4133939113b613d458a445593d20d5457d443f88aa188c23f86d32b9e1b3c9eb956c8877115423d94fd01b1046e2c98061030a331c14e809d002e1fd4216807f0c4a038422a840f0eb2046c11792250876204c3a3443b847a11543a1876f09ca144406c95768237103c18e83fd0fea10b41a0811b08761d343a7951b2b9e1c54236948a82371fd47038cc70bfa1a1491283a30d2210fc08d89ed13d24e8c4df48138e22263a3b7c7470ce61f5431d95cf2a8e1dba3acc7f50c16185c32986fd0e8d164e0c2829d0fea17f403f862501c21a1411982450fa2111c1a383fd1c0e103c2c9429d830a1fd4070826d088e0a74122832702490a7603080e104da0a743ac87cb0ca611fc07c935e8eb30a740708185085a1fd403087470c7632a4abb95cf0df90a76070807f0c4a061421685fd0fea09b422383fd1a561a1424084550bca11ec23a87150e8e18ec33995a5081e0e4c8e8897d12e225fc4b6829d12f119ce33886730fa91d062bf816f075e503a374ca111e711a36a2689be8abb556ca83418580fe03842ae81850d1a470418f93068d1b15740c2826d0d1a111c3dc8c1d011a025c07080e508aa34ac1948281063e38fc09280b901ea53dc1fb836b07b11a360c280970aba01fc31280e109020ff413685fd085a1a146bf8323064e0c74207841b1c7e54d46dd8b111606041c5868aef053a2aa45218aa10afe13c49d4429d8eaa16d41288a1526ba0cdc35d904914223f520c2c55d0bfa01fc31280e10d0a0a74346818507fa103c20d859393b210fe1aa8aff15f62bc47048a9a830b0a7403f8625030a08e61aa8aee830b0a742ae842d0bfa01fc3128af7087e111c3df8441074608e403f862500c201bc235809d002600e401e832929ee1a44a43859308ea55643a086e90f5a0614a0d474186aa2bd457d84f51a0623049014691949e0d544d5443f853a01fc3128af70aba17f4070848100c201bc2358249045608b41198269013a004c00b8039007a0ca4a7b86770d221d043dd87b9087e0fdc1cf92170ace30843ac85928e8311ac22a84431f1a0e8c2c9847b131d164e2c98afc8d2311ac3de91ed08862bf41d185939252164c1aa8a4e8d1b1a54070429d8aba01fc070829d0fe24f5c0308bef0d221a3465d841d088e08bc1a387cb0c9e55dca3283d8853b01fc3128741053a2d1a3a0c07f27ae15742fe862508d60a744f58a29165e2d0c34d80ef04b6563c2d88b388dd327844ed89e9281a26aa353ccc9088d0a76240807f0c4a15749eb86f90bfa2c1c4ec8b0d09ea0a722aec35d00fe15740708d790d260e4a2aec07f0c4a275cac880970aba0f7403f862513ae025c8d080e10902291c3538d2b0aee1d644b9455d80fe18944eb809723425644070848112b60f6c4b9857d1a56157435d90b3271e3fa22aecfe121564324316938d0a661cac863948121990e4e9eb806108aa023490f91c101ee0c1c1a380230f963284abb411d88f61c84a32407f823a46a403f835d0bfa1fc45ed83930111047603f811d06b9144631d840a823b047496d86e923524bac98b925123ea0f0c04485fd00fe0e4e2ae8a0b07130d64586435d86ba204c500411d81c24bac5d3831d02061a949ba91cd08ea018403f8511013a00e400a92c90712195ca5b829704fe115499f84b9131e084c28b81d5023a1be464b86cf29d21fd41ae8da917322b3c56d435d86ae0d6c4ec411d80c201fc288809d002a4bac99f8389259200e407091cd0972084c0ea84750a2e040c8d48393023a1d341e194e904e50476030807f0a22027400a84812592145c01c821301c234ac8d492eb023a17f40448d61123a1574a5191d9175d0476139811d07ba0d74a4d835b2b2a2f621c9c51100c203846958657248a52dc24082470bee0e4c3a684410e8114460708d2b0712018432b924523524bac03f94b704fe120422a81870122008c42c83c1035206ac1e48511067a502437491cd0d2a12e408e95dd0df22072288c45500c20e2413f80910046195c97580e1174e1ba496d8511131f1a4c347862290b3195c3e991a904fe038422a885912ee0e7433b871b0d26188a42cc45500c209fc32b92eb0fa60e2404880232352038409b836f036208bc34984a88f3748848054593935624a44f244eb8f7648921c4c65700c201fc009809d0fa64bac07d801f248a46a4a5b8389237e0c4406080bd0b260de42758247035647d21c4c45501c209fc97583890d264a2a2b0c357142d0e2697586a525b61ba422a80e104fe195c3e5833f0f7a01848d4801300fe027469587d3030e03ec92294b709021b4436e951927060e240d481ab023a475c2b082472ab6073c19484230f36207640e8d5d131e2c3240ec81d1a3a)) (q (ReplayFast.packedGroup 6 0x13ce2d58bba815702ac21084f317ee16ac5df85e117852fde60b8bbf89e602ac2f185b10b4a10845df44f38bc62eb42798bb3084202aa279c5e10b4e2eba055c0ab09e62fdc2d885a50bc62efa5fbc0ab09e62fdc2d38bb297ef178c5d644f3815613cc5fb85e1182e16ac5d744f389e6168c119823b041e351c71644f38156168c11d943f0bc213cc60b8c09175d305e2f085e3177530262f085e70b56302427a8a4097ef17842f285e31846309c27e8c1889e7179c60b85a50b4e2fdc2798a32982f178c2f3840909e63542204ca2d0b6228f2055c5a3046608ec10782110f8e1efc3d184c30f8e1efc0a3829f015652cc2044b6f809a013c4dc4a678af229ea532c9511116253c46e8c168e1f1c3ca574a5f94be29942bf8b6e94bf15e42bd8a6682c73dd40b18b390af6297a7baca5d168615f459b4f73a7e604dc8cd830302cd324e09b8c928a0f04bc29785069de73bcc0bf85649edb2b0c2d78bba97c71d845f14f6b8e2a1d2a7b3cfb323123e6a7aace2b035d379e3b285131be501a60348de69e8f074c3b694350a320fda79cce6904193ca612f92b704153c7e08080229e33039c06d8e249e271e6436893ef253d16460df82510b213c1e27a93509de7158c705871906ed142609785089d7f1f2c3de8748915b011ca35464d915a193275ec6d30c8636fc1ba8015054a0a5219cc02706713ab632795b29b8337045ed4e898da60512254d5410951035eaa080d696c755045b1498faa82263a741d5412b413a06aa093d88f4355043d04c4daa8231325b9d54116e539feaa0954683a355040e8494baa82252a737d5412b5939a6aa093c68ebb55043ae4e65aa82572a731d5412b5d397eaa093809cbb5504af04c7daa8231f2729d54129952d56aa08b549ae355046b84e4daa82460a07ad54101e9392eaa0904e9c8f55049b84e43aa824a2a5d8d541176138f6aa091e69c7755049094e39aa82491a10ad541042938deaa0922a9c6355048e84e2faa8246ba715d54123593896aa091b0804755040114623aa82188a70bcd610111384671f80c29ad31b0ca3349578b82255a4cbc251132d17b62bd85ec955314d46b4429d8fbe0a72409c4351025038655480e0992f001c64b42cd859a4a4222ec5e508b9370e3108dc28c3f188430f4db7839636da4cec7f5133938263b094f8928b18d44a2407d839a01f2669c7112b71031e0638cd29b9b031c6e64c5b818e316a702c0c71c7937f60638e369ae7031c6b94d91818e36426aac0c71aa9344e0638d12993b031c64e4df7818e390a6f4c0c71c2137960638e2a9bc7031c7234de1818e37da6efc0c71c613766aa0833506924b6208cc25b0231265e3ee89968bdb092c2f6475f88421d7a526c02f1499371612591a29b871c6c6f0461f8e36187a6dec53d1e0d01b6080806c9b5f2e9c9cb4aa9869e0d224d0c0c71b5d264e554896392c60d541a4498b81d253da4c3c3cd15b5260e13193c492eb1ef49e9496b82f656da4b4c34112cf1ef411792248693260c4b3921f0691259e4c18967243e258a4b3c96712ea260ca2787cb27d6261c4c1896906b6262ca27828104fe0d0411787bd04fa4dcca12896b0112523ca0349699b7a264a4b3c983243e0d644b143499b7a260c0818967069225a24b3cdbd1306040c27b84f513410d2627889668207040c35283489b83088c5294dbd9306513c13f8281068208bc3de91d68b870e6c1cc87bb0b852aa613e828115512a6e1f9822b15360fd23d4c3cf0df11e1612b857b0be51e0e3c287a90f0536de1b583fa9adb45cc6b64db58c9618b416286629b4f2ebc27b8a049b371c4c32c4acd9eda476480b8acc9ad314e429191189a3b14d4299851f223933362d685b70b66309a664c4031739275e79990f303c23e2a4acc95913ad32a6aa0823d01fa04040da8c4d036132165d9840515792cee59b8aa31642513459d4561990a15844f14c9f879a2fba5edc70f17b5320e3f9874e98c31c5c1cf45ef8fba17ba610c26907821fc42098444982f13f42ad821d2625301638483af2a5d2ffe07484ca8eb31d5412e875892ab1c1c4aa8a5297b713f4a574bd98c563a1c324883e96b701c42734b4784d21fc420e8444965f100c9694b2bab3e240a58ec7f1193d2bfe292911895fb147c7cb40a98d9602a244dc2350361117e44d845e95f70f444334af786660cb4207831295eb093c0df81ea95e3131480f486d8c724f321f0c71707350d9e1bf83e106cd21ae3a6808887c321ac428864c815304c41f0836910da49ba029c0a900a5142e2ee85db0a15207621584270771204e40e88128c0700bc3014adb8fea110a4a3c631128d2b3e96a82bf2a7919363268b5a959b3ee4297916a95771f0c3cf441f8b6a09443ee856d1cf2107c2f74aa981ca0ca2553c31b2651278620889e0954b0e5415c44eb84d20f040bc84eb07392a863e5834295371ee42234a4f8fe2104ca99929e948f1fec4058078948705ec2b24a298806512a50ad165223e14b48bb47a782061e9a4f0d19525c9276e6df9251027e05aa4cec3c3088525ee1e18717073a08b491349718ea639e43ec86e511d654aa4adc6d90a2924261e4890890b346a49eb481d880a51e2409d49328f11dbe12f950c8eb3100492f4691954a2a9a312cff505963f1a2c9c41525e111b681482bf20d504f62d9813c88ab) (q (ReplayFast.packedGroup 6 0x376c665812f193200cc63288271092047a089c5e50bc2027c01b82331bb6339c68380ab133e044c6488d091996029cacd80e3037508ce04f8ddb0f7e1f346bd874f011106ee6b08c08823f029c5f9959a82270a7c0a3809f1bb600dc12085e10bca08cc053959b0226385c0d8809b19ce308c1628d068227027c05380e32b3600dc3df87cd0e4a1d3c6048ce71a0d027e055899f1aa6130425f84b3014e566c6598113013e30f2089c03700de32bc70a8e2d1cae2d7426a8a971151027e01b80ab133e120425f80a715be02ac4cf84c1097e029c659829f0a4a17942a88baa806f02ac4cf81bb006e313c04f84c1186100de0dd8c63006e0e8c1208233036a1efc2f085e50f9a1d2c0dd803718c60e8c1208233036a354c62f8521023d027e0dd809f0156044c4cf41bb806e027c16c80ab133e06ec5088ddb098212fc2598e6b1c32329c5458e32837700dc0c883a3048208cc0da81ba813f00dc1d1809f048208cc61c81b5059a347a089c4b318ae31146398a8b18b9013e75a8e2d1aa6368c7248cd11ae900de01b804f1bb638cc04f8d1f0156267c0898ca7048a12cc70c42458156267c54584bf1cd5044e02782451bb5013e631809f1a3e116c242846b166a0b0c5084037809e112c63b84c9013e30e439280a72b36044c0718db5276a248c01b884d0a0e313a225c09f187209042f085e50466112c61981af0a7a00cc6b084ff0d861b0424a44ff813e519c61c444b813e30e431b86e11a8e317c360852308961bac49b884d09fe141e04f8c390156267c26084bf18624c1463944ff813e30e462780370cc9112e6a38c5f0a46112a089c09f014e1e74acd404f809e044c264c0890992112a1c9c1bf072513262f085e5092315e42b78bb6889717842f28385975e15cc5d54245815613044cf423b993208ec6f88cf50a42351c72d423b993214e42918bfb1995047e2f085e5175e2eac2ba81ba82271c9404f82410f7e08cc3e680a70e8e038c5708d530f3a044c68d8c7f028e06340d7811e822700a49da404f846609041c28c49013e3404122823b009e309c6cb404f88963624027880d108a348c053404f805202ac4cf8a0d1a5e013c03a8d9302263e9a225c6391d6a36546a98da31b4a33446b34385848a0904119823b19860e146cb4445805234d21c2cd471b2a027c68083851b1214841f343858156267c25984bf098236346d08c8b1516364a1bdca0501e30d64584409f81e2027c3df87cd014e1d2463d40f181e2029a166c191037717842f28a7114ea04862b68a72823f149453840f1813e1404728811f0156267c0788d89097e364c35a8da081e308cc120809f1ca206b4280811f059a02ac4cf8d53048a062c0788dd50982328c09094691c5903c657082d10a02062c5b7802700f2204441380ab133e17842f1812f151a054407881d70c4e17543ca8e6a81e304bc228818b15c20b445b7802704ee038c055899f0f7e178411985e300f2202c408881523721fec413887b124631d45fa80f102a2207433183850752075c0dd87330baa478c3cc844515090b3604f85011ca2047c055899f189e12fc62e86b518e5047e5708d53023e18ac168837b048a0904119823b1b2e393c1669554823f00d46248c5f18c633cc8fc8a8c813f027c6a9930b057a14041738a95023e029c3158035089609dc07182450fa20d1c2f285e30992317c2978ba1175a2eac5a884ff066e310c6e88c57092220fc23144c9806a038c714409fa6160af428082e7152a047c053803501c638a415e83a318ee151404f8c770c56125436192e717a23494631409f8d8204bc315803501c61424231809f16322f4444c88a3119220ac28391e9049624a208fc4c90bce319c98582450fa20b9c1a387bf04660c5c18a811f1aed179e055899f097e4c2c3e882e7152a0cdc1228347014e17842f38b4f16a61adc2788e4498cf029c62286b71ac513260538c67064a1322633d30b189e09143e882e7068e2a54119811f1922319c08889ef066e0c646a64c678992029a622c0ab097e267a5ecc6170df5257e20d83dc8ccb313c9518c768a130b2c4af44958bca178c6228d2d18bd027e02c8277025e038c22685e30bce3a1c5ec889918ce199446487fb0a12027c24a84b118ad3ea636995cc86f7029c5b780e3048217842f28233118606bc19c8d6106f52836014804d058601e24afcc6712bd09e60518279009a28327d3c4c1191531fe055899f1aa6029c28088c3053e566c68d8c7f1a3e13041028d0702ca14840c381a918721e74a1b4f9b85ee49aa506ca0d19c93e4e00893d0984717842f28c231ada1f5e3eb8b4298f731ec0444f6d9eda16d42d38ac09eef15447bb94bd28d93e361e784229f1718549b0482580f220940a94f778aa248427bac02f28cd35de22395849aa318dcaa54cfd8dda181c8e14c27831a063c6244c238bc217946b68b388f3b0a5c67e82d1187102ae613879d0a3e02ac61e80a68f3b1e746a980ab1c5a24ae72b87c78d6a029a055c69501551e763df87c70b4602ac34a879c815702ac6a88c23125535462f085e3199a35442d285ab15d935462f185e1199a2bac2d88ae8984f02ac2f085e3175e2eb42d48abc984717845d785e3182f169c5d64c098066557228bc5e50bc604ac09785171cb52fde0428022977f1af436086c3254e35da3a5c74b1c2d) (ReplayFast.packedGroup 6 0x34be71285669a5b0c5c93895cc817b02f41894ca180423282632d2c518ca4b443ce4b1b90262c6a692c7151bf5348e17c91a89a3f42bc5088fe48e3b1c741204127852e001c02f8126932f100c4cb4d1b8da205123c3ce6519661e1c1204cff857e33fa16aceff05aa406a68ac7c50f451d2e125874a9a131b4c1d04c39a86a14643b642cf800e0b3a1b5c2b306d6008a23ec9930422084c01d8e6888f711ec23e8c389a0f07442cd4a89951243ec7b68ba8954750845514d01846a030c7174cf58a322b3224ac3f9039612541fa4cf38972379cada4b6796d62ac45b393a314c52c5e52e8b25074e2c5a555c5b30b622aaa2f0c5e12bb2188a5aec089076e0ecc53645138a2605aa575c42f04752a662d28aea8cdf19bc05784d52a1e2d72542ce2b004609140d8421795322a12034c06901120ecc10b46c98c521b22671d5d90575335612989d099a330f41ce4ccb8b823302661c0890afe2eba4bfcc3d074125f67058e1692f338746508e7092db25e44bf897d132e25b2530cb5129de298265bcc431f7d32be3e18cae996739943a34caf8d0630f23b6c76d25d932ae3fa88ae894b12948e447278e4e4792653c3cd0e911cce3fa87329947007c08247238a0e1bec3058722846735b41194c9980ce0aca093c12700cd324694e8514991f10cc1a191bf00c631ea645c063057132261e9951a98ff1fb42804c7b859e0ae21cac395048131de90b8ef298e715042a2902498cf15043ce4c658f3a1514962471d991e1c743114c0994ea0ebc5bf4b8397060ebc53c4be9940226bc1d389fc97bb013c518ca7117ba15d45f04a13945e15c451b404f809e15ec2b88be88753285c51883a914252f265e48c0917d9318e0448b7d285e2eba62fc90510ea022453c94151705102620485a50b4e28ca62ed37707f61dac3114c57a6ee0fec3b68514989f10cc30492369897044403d4af9a1ba2be2624c7ed17c531162a28543223d310e29d853d0a6e449a61ec71f0e36188a61cce7f186707442cf4c318a0e1bea613cb631d65308e3a187450481303e7fc8f630a82406a3c9c1451bb11e363c68793048130261d78a8497bf02e4082472d97be1cb4885872f21f91cb6396873522012fee12f820a8e9339943a44bf38882110c11793b097bf42a4853872b21452f46799811502223b82552c65515492efe192812297631f0c3dc8748974304dc24a437186e2188a5c0ce6505992dbe3f886a68a2f141c31141ab8356068c28b412584da04925a7ce6904752cf609b8022966b15b473992df0aad2cce02d947e881719042054b2d940a26bc0a689c296330224a758a60961f07442ce4ae18462090c0924adf81be1334060c0c106592a5e1868682952b39fc2cc4287a9420a1a548c77b0ef2458a546ca0f06b62e72545d0bb1fda3cc4541c4d503e2180454541f1822a00bc0f88a8295170454052928f150700bc6554a5b817e02ec2644495892a0dda33ec67d0961129e2538682937339fc2cf49a7a4a24cf469647b1805a1ec4655499f824a38fc0a280f49337073c49bc1cb004524ae012920a925305f40a249238e4a574c2bc88c38b6245da43dc22f270921962188179047520fe1e3937a903b0f2438b8dfa901b4fa49a593128faf0c440e7939881c716dc07147838dca16dc3c1406780ce018c11d47d589e226ea36ec1430dba312a3e8c629236d1f3616b938e8f8f13fc0f9823a8f7f159c93c817f02cd1e763ce87bf1f6214fc7cb47bf8a4e14a47cf479daa863efa3a5c57d26611cf605e823a8e671c5ca4446d78cc20edc39e46118eaa100c30846d584c6071c208820a8ce70f440d946659732104c5c54069960202241d48b04801f003c0344639801e266a304c00f1d59179e00795d68abb003c2ae45e5801e19ca06bc00f01ad086e007821a8bc7003c4d345e1801e57422e5c00f1cc5145e007955a8a13003c36a4507801e573a280c00f2bbd13fe0078e1a8993003c8f74495801e1b5a249c00f27f112160078bb08897003c96342cf801e4a92166c00f1c710a7e0078e30848f003c8ea4245801e473a120c00f0fa908ee007824684671f5c59c4183884207242e58b8081c71f64a8540ab837a1d540c140a784be37bc0d8404f950a15b45414037806e013c59b85751665013e2bd8b3c806f296452d856d14b9003e4328e33015637e405389b9001e18ac01b80e304663454280804f031e01fc1768d9284672f7c00741bb880a1faa071c00f08b608ec2908d531c5902ae007846b08b6120a04fc57b176d003e055899f161e12fc071800f0f8e39aa007c00f0376148c071809f006e1efc3e680a70e8e1cac54841bb81c6027c3e38e8e801f038c58780ab133e12cc26080370902027c0dd8e0d1d1e32dc7138e5b089a13540528d471b4632246be8cf51b06145c45d802d04f6029c0078059092506ee071809f006e1efc3e681bb1a8e029c46187470e5614f454841bb9256038e58780ab133e12cc04f8e491c8a384c719862f0cd606ec0718e2c8377027c5878e49006e12046fc85510a46029c04f8e490f7e17943e6872b0e8e303a071c037090237e42268d471b4633545df8d751c6609ec05380e30c12338a08fd49916e9044e27b8b2c813f027c089811f1b12029cacd82cf1bb600dc3df87cd0e9e026c611411f8226061c6a9809f1baa00dc67381a91a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403a0ccc19904ae4bfa137cdb50c5a32d20dbcb0d09e22c1a083cb5d14a22c141da808880b31f545708e3f2a6a01641378cbd120e4d54aa885fd089603cc07b87bb0fde06dc03f83dd090649ac01f83330846041c1cf8cee836f1f5402c807f176a12fc241410784fe514c1b5839c80b3041c3ea8aaf24d6016424095352b6e06dc983899928a60ac41a2c0372ad10ac65e994d4836f01643ea9535020e2abc24095b70117013cab440598faa041c5578481007e0164983899928a635fc3fa826d088e0ff434295352b6e49ac207841b0d1e059404581b71c4625b20dbc349069e00da045c7f50c7a54d471f80f51966102c744833a80b31a543ea8107155e120431e80e12a6a56dc9358e3f011606dc5688059097e50fc54f804f1c46468444b81651b610166a9a863d01c206dc568956f24d60c741588e2300b212fc33788970b6213c45984059a0a6402c79f912f20e6016419b8602856354d410b41b781ee35e44398b6b1cca0e9a045c7d5020e2abc24095352b6e00fc9358e3f00de017c25f804f056206dc5689361112e185c19d8b150e9a167c1d1838f0a2a0d14a1f83f701150d163f380e12ade38fc1fe831d164a24a40a3891d068a46840cc825710622244482843928ee2ca21a2c2d7168a454a0dbc107155e120401f863d0faa0ac4a9a95b7009e12fc070926b26d20d141948b61036d0ac695483d30c2e0cec3a641b780be3934194830526d255bc158807d036e204c544434581ee017c18e8423237e0d1459287c51b6d1c7e3c58b148d6309fc02f8467059e19fc9b0869f0c4519fe2808c7a89ab0c1421143a7a94a34246444217ab6e013a08fc3a709e22c5a083c7d5020e01fc557926b042e1354711811e89ab085c557926b0cfd085e3ea807f155e284c9358467042e4c1c092936129a6514c07986150c2e1c7c37d8af7260e49acab78ae1020e1ac426a811f8f1a454c8058f3f22720294017811e8f1b247435d913722862a0c7a744d58cb60d3c35d917b226e450ca6c84d517511ac63c69252842f49ac1ee89730d62085c52c95690d2a12fc37c8b112ba6230a531ce0b23bd28c66a38fe0942725f451849b585061eb23eaca130fa90fa61f48a628fab2abc01f809d1666017c0258a5500fe258c6098da1144a2c6c01b94d5023626d408a87d49b43388c089915320a63e8c8058f3f1c6a00b431686f5066a08e26b6c7f51c0d289601f809d00be295433f4a138bfa0d7211cca1304722762509c359069e27ba4dac359144a284a3eac7d5136928962ba8a24813f15c404f4bf989d2139ca00822f047a4eba52ac03d24d62c7a33fc97d1ad919ee33f867b18450fa61f48dbe944752943f9874d162a14041e943ad875a29a2312c4f71445178699a85e087b7027402f805d12c60f6c5fc8a54857f189416b82bf2081365e8798f4103be3e926c4ccd31d05216642c9400953f36241ab8a9e85630c241584d958e3e4d826c1ccb72a2528c601f805f1b060272027c04f14612d9e2518d28963f4b3c04e404f963e013a59dd1211f6a15148bd4a3194622c7e1ab8036912f225c7c04b1b8e2a56dca899535196d2c563e187b90e8d2ac67a881df21fd298e531895881eb03d40924a639afa32dc04e8e6f0f96483a52bc52722d50e9e52b8b15074e2c7a070cd5301c129564ac8e43069732dc6be8e6f12b1022e5688b3b0fce022c54f8b1b14a9022e56887e716762ac41a5834f1b12022c5314a558b66022c8fb8a5495632cec5688ab123ee0d3c5b34d93a1c6528c7f84b3b912e2cea639c92129463d946398f688f0f1fb43c34d8da23e528c80d46b18d6247ea089d3871e0e044a6c5cd7109d92dae721834695630d3c1ab8ab1112e0d3c2db8b6a9b132a7c1a78ab09b0754d4a2991df01ee32f470b4345a8aa017ca2980f706890ac6158862299ff30f467f4d7d802a4ab26bdc6230d4619626bbd2eb0cae36ba4bec48112f920164348805295135d682382cb224135b61ec818502c532a6116820a8b2316a42c84a658b562992226c22f1951014e22680528953354c254494b9326252a2e5c25f0b95311629e8c449acf513c74047a18c1a1e826b1cd531c9530466a98e3a800f001c6084d6184a249923ebc0fb0fad299e3f18a668ecb13d498f407d8eca01f26a9d21f12c5346e04980870132258c01142cf852e0b3a21dc43b2b6d12be12584ae98a3071c6284b4586ae2d124b8c5ad12e1047608e8e0a8dc71f843714af384be2bca5aac28316a919be83e913520be45443379140943f0edc50f4cd1a3ea0ac49e44cb780264aea1b8c1cb06e1310e2998cb692433344621892099a3447c89185431f3132de29c8cb698cf1b4c68d4bed97862e642028ac294bb0e74a968e2e842f085c52e4b4399a209fc1cc4b39a1fa1aec8784b25804603d47084b218a56319c88e43e9865a0fa41994a5996722c841da8a58842f085c1d883b717d929765928b43076a29726a6cfe1271e42aa6a3c2d721911f963ec87e499ff54b472f4bc9862a557a53eca7d179130665cc8a75074e2dfa1b8c99306e20fe2003c2c7000d304667f80069457007c0e78a2a955f01fc241434b86962aba5afcc1121912ace5cc8d8b17150d2e1a5840507fe2d7a557c34b155e10045594be1879a108a5eacc1917aa10045f04371861a0dc41fb4cc999922e1269ad4b505e5) (ReplayFast.packedGroup 6 0x1f2c3e7871c810302041bb4a838a52445a04fcda7071e027c27b8a7494c729dc86f83e71fdd19be24185e50e8e18ec21d866f17ce34a252cd1a9090529565818a9d07fe2c124f3ce7f0b4127965cd808892e327ac4f689bf13ca278c4b889e6947f04448ee4a398fc61cda51bce370f3d02e6007823b0172008a513cbd1022a045c74b473d81721cf24d3c4d1134e132a512c9cb145a16bc51949379e42528c79d43b1876224da511c7dd165617ba1c9c7dd0725287e76783371da9284e19b89ee93bb27a44df89ed132e2772346c9df13d21a344f64a03ab1628024ded3d7198126ee11e8d00936b09344dd49a984b609444d4493b92761cda284d0b114223f9a1d9c5090a290ec61d983b1143d0ece4d983b3137912468cf8491146e15bc51f43a5874a51724d3c4a10ba912462bc856d14710e1604484910709267e04485790afa29d24c1c0471ca525f602384fe92db15b4585496782f6382caec82b8900b08bc9884385870a02222c3c5871009255e74a8b68920f241c7be853d216d254e61e839e926f26ac4f583b513bd24a69d38622873730f41cd491d8c5618c486c49078a7214ec7c342198432122a32ac1bf12a50eae25b84e6874b0eac53683a514d10eae1d883ab16f115968f291a90ac6159432a930e918735c4273431187ea0fdc1888936912f33342d88a9891232e2c2008bc290e732145c947ada3121eb429b8afc8f5b462457f8f668a4f3e647d685271f650166a1a80588f3b310c49047878a56445a3afd12507ce408a326c5510c991d5e7fd94a321ca3e2429590e08c4b18945ea4721805e559a35fc16f17991ac629b85351f5519f630592a88a5b528c804852d202502a68a49075227602a48484679a0ea201489d462589e21892337cd890c9e1e1a32dd0e70a72148c870461d8d4a55da22bcb410ba910c623b845687df08d465443eba39a4b6a100d1cd1a5107e610081f904750fa6887938f20150f6e3de85f4869707442d0405d9326080c70f404f809e039402e41d58e9a1c541138dfb081504fe0e58c5c81ef369c09f405d809e00e404e80f703aa1fd47038f93009e00e404e81d501ee1fd470385fd07b6018402e95b707d6130c935956907d200da0eac04f007203dc0ea951b06950fae0278039163d07561e9804f00720274030848301ee0174adb805b1afa32dc1ed84310e2e0e8452a80e9096e130c26089a729d209cc11d83eb06560fbc6df81d5162a16621f5c3eb24ea334c21143db809e00e402f80e50139086610c92ea81ef03dc072804e81ef2abc1ed85fd009e130c07b81632ad10f6e0278039013a016c02f895906820c7c1ed861d19dd0f6e0278039155e119c1ed46398f9632ba1d6c089075a022458083af14a118760278039013a017c02e839f0f960d2a2cbcc650f3a150c59045958fe61fbc37c44d58fe61d5a1dbcb030cde2c321d6c3b707590fa613889350d6e54521c7ca0b135e15d45034345865a1354199421799820cba0dbc24502cd04fe5388baf28722df209dd5710da6020609f813b15d60dd202ccdf30845013e02c8aaf24d60e3c0608345071e2abc9358059009e4c1c0db404f81022abc93583452a6a01642598bb5009e0e3c2409569042e058a027c48129aa298c027865a868b0e3c557803f24d6020402c8963196e35f404e805f00b65354233835d0bfa06dc5b58e1d06890e3e55784b500b10b4e18a8bf284e30d64596411f8d7e402a079c2d314210206557926b010201642ca8271023e4c1c60e80f30249047e0408aaf04e22b841c7953509020fa408f4271955e1204935808100b232dc1388449074e12d4a0081b68b2b2abc0408059096a46721f4ce752a36041a1c7c4492aa2041a08fd26b020e047c02f84672a361d34940867f0fda1bf430b86d3144e4aa2138caaf24d6020401f809d00be061402e810718c25172133c7970a21047e08f810684c34c9c321874c823f0614630811e836f0cb43408af681c350044ac408d81ae1bf2040c059010202343fa80e104da01fc983844701e6120c9358125896a0cb2079c40f298d035ea9d8506811b0204216805907b201fc0708e3f2a6a023413681251b7603cc06b81b7285a495c3fb8c2512ae19f42588deb0482186c30e839129c2267a0dbc07f00b2120c4be84b52ad1050e20d898281c303840408a5500fe500465b8059090600fc04e805b09da19e425a8af681c3020402c83a7285a495c3fb82711996038425c832c81ef01fc52a8483144a00fc9598e2281eb276427b8b0c81c335f465b842d007a18e4703840f0b29035e09280f3260e54d4390856b01ae03d413f89b481af143c0a184b11f161eb2040c08107ba0f4c02c807f01ae0384a00826681c30f74aa881b681af01fc65b89592802035a06cc50f01b1035e08987f30bea17043ea408b86de0e82040c0e100fe0f4c21883dd00b2022c67387450906382c01f8641096a0fa471f95350102554402784b31c460e3c56f859702ca098406b925501ee141c3af86fc8b2f00fc0118597028a1284ad54597807e10c401187d5028a1b442cb86b087d335f41f4408b80fe0f741e98059155e288c70584b501151f5633e8deb0a011e36acb8b5e8cdf2c444cb8a9c8c07445450890128237045408d459f89d2259c273443989ce0e9eaf18a0309e2282a1b5ca0509ea2e7a158c2e105a6)) (q (ReplayFast.packedGroup 6 0x2cee6e7840922ee406c7d9907d180e4502585cc6513ad2afe13581ae8a6327d48a485311f4929de89d900d20ea45746038fa494c72e2455f8b94945f2e145cb8b791b822e524facfab229e14ac8ae49f19f6645dc2989164924702f4194468d9b9e1a322e5c5cb06b919be4fa89f91246200a2e5c66f063a0c8c34780f7096a258c31e8a2f03520bcc0d0804709162da403585cb236a27c2517c0f7008e059c00d866f0c7a22b418e868f096a258cac289f1a39a2cac17582a90916188c4d6847e8cdf1a3c07b84c3096a011c25f863d13e20ca433788ad027206a4ac282f3054e32d24f8c0f70c7a0c645ae95849247248c50e466f92c60ca433781a905e6011c24589f1067a2da2337ca2f05e605948cb95851ac619bc1a34a4d854e3932517c04712c605948cb89f08813102451749f185d6122c32b8623135a4b6c8e691c9179a01c24d6c7190f7d262e72682ba8d4f45448ab8529228d112e68e881283fb07f40fa844a8ce343949c78ff28cdf1f143e5866e81ef03dc241466f835200ec5b6946b026e1b7a32dcc3d1641129607e84ec83373d048068a4d20e903de2468099091a066c07b86710f96123402782eb0d2612948f68ca1090d129607b848d00c2187425286950df212340278653879a5612296c1d113cd129607b848d00c21874246804f294a01c2243c0931a3611761838cbc81ef123404c80f6887f008c07e84a481ef123407b819b813601fa07bc0f712c610fc3a2874303360554a74822d045e08c425c91c90cdd066e34a80f7087e121c246804f0e8a0f1c1e6846b00de0e8c19d845d135a27c450e819b13ed121e246804f0d1e1d0c31d809305d62f9c329443f891a013c07b83cd05d60bb415e89630d2a1a4c3478487087e56149eb8343068e0c1418e93e3102629dc1d38b0a887f03dc4b18b15091a013c04983cd05d60bb415e80610d2a14b44fa804f05da0594a358b1716da39a450a8137087d14b634989630d1e121c9eb83431ace0c1418e8139194a535c1d3811f0a5a2c7c32d443f984a081421f40f78d2a1be407b46539ace328462140f7891a013c35383bf0bfa194c03783a3131603dc4cf84550d762cea07bca71198603da4c5c48d009e0bb40b28b1716da106c7038137232a262a353d5850ca7123402782eb06860c744b187a10126359c9eb82ed057a1a5432985fd0d4e1eec3498ca11c2e0e9c08f4653891a013c1758347047a0d0c18e80931ace4f5c176896307ae3564621865328562c849f18cf514c5178e36c91508417178c10540998132025e04b804e95470d4c5a846918d222a8a401d36d10052f565ea82129af330449bb8cbc8117022cac24d47868632f46d787cb194134d61a195849a3b0c14ac24bed868625622f4c5e917d925d61a089750685265e5058a0f1386265c4ff42d58db20b52686c385159d34269eb83a69a03531c5fc4cef95a21b944fa4c6583c60794788401d803a28744fc857913e9317e4d789fd1386283caa48a0496ef058c6644a4181122a0c3f08b77085206f4632824d148229d45bf8bc3174a1c240b787550bbe36b2520ca41132e317a670d4450709332e56184f71385332611c9317076d2aae5558aa295072ad4522942f15851b6636c8a82997b37641a04cb5867e3932657c263129528ee08992db241928be51d8a2e9953330c5384ca3854e008a644c2cb05c63b42520c2510be528ee52085ab14752dde5bb8a6b285e2e2a631cc6314e132161df8d3498d73d040888ef48e771f8c39d4c6593fa26bca178a0a98c3490427f8ca302d131764fc89f70ade27d2621d237068d305e13285cf0179304e0b28a76890f1fcc65940bd84224a5c05e43eb87d6121a5eac167026a0842550c31915412f4620489e8979b0bcc1e394b49773282c5dac35b173104761e9811d006d2e6e4d7835b14d92dae06d80e704be391c7aa40d781ae1bea5b4c2f3078a52d25b0c4e909ce0404ac14b5fa41a03d25a2cd7716892d7602294c116552cde59b83a6968b304430b8dae966f2e9cac2459790e6204c1fa859687430f4c6bb83a0966712849304b3185760f1c15b4793868208dc11e879295430f741eb829105ce022e550808a96570d0c60883410f961f146ec8137282d2ca6ae98a8c964b37648df47cf8f7e1f3c57e4b21962e059c71781370741022e6088341047a022c6ec44efa5d60acc328806309dd204e4098cc928f127262d389ce81fb03f478f44f189e2272258fc8910ada2e545c4840117712c6e0d0823a824315ec09041ff83fe07dc11d4b178026338237fca17146610144e546f58c961bd236dd3e10dfe1b6ca014b0ba1be4e3c7f74a579c5e0e824adc76112b5285652b8a14960f3fcca5190e49603305c5d94a83975e2af42da86951765295e68e8a570a7e2a0a52bcd1d14ae448a57fc5a518d52a8e5518b369033097c40c43d5844a47941ea4afd82f6159c38ec7bb0e392bde8f28e16955329ac53c840114d922464488b9887eb343454383f4942b285455491270a4245b236cc6d90b6616c434a8ac68db32b0c2db869517850fd61fa83f30db24fba576caed0b562ba238ec7c30f961c721bbc6ff06ee05d40d74aeb95d62a1a40cc213252e2062575cd0d24a12b865438e0124a1298e1b58b93190a298a568d0212946448a54fc9d109ea2b6254ccbc31586100c5c54a898f86) (q (ReplayFast.packedGroup 6 0xa3c0b2804f16be1d5a2f1c29715423ebc64b45698fb21df223ecca317310ede77282c92081022e34a808a85ab045468d41f19afe31aa045caff01162d0c25f95dd096a130c58581f125c609a43dd87bd05aa120404281a308fa15a427383a7070a178a16acaff01162c2c0f892e30f7a1ee413483c10ce22d0c93584bf2bba11a426186930d1e1a1497d8923076e338416a43b792c605a409a8139026e0fdc3e78d0d04660eda491d197068e248a5a2d43d06b92d0e07b8b0b95fe022ca1e835d0ce32bfc349868f0116258c14d809b0b962c2c1488319064a2d0c25a84bf2bba06cc402926d0ce2030c920816912a604e41f987cf0b36204c5138491081243ea5a1caff01162cf604d848c96172bfc045829b0b965422580c2d705c63a8257fcaff0e9a03dc2e5863d09861fd493583290cee258c6594aff8e9a0f342e549e7968a25623afc33d17bd1d5e1098b8d16162a72054c2ad074e02a232dc3030cb51b6625c89e70ba919c612f815f2332365c04281b485b71b643ab875f0ce20b6c8524af996062c442008b0495db04bc2958d3294ef1b6487946638c5a4f9c33144f382ca49049c19556855b0ab457f84f3178520ce05180a520dd165e734814486030b2c1804513984a20ca09fc021027d064e28c8596820304040c940dd81ba4ffa0e6c1cd0a2526c620893b682ff104c63c40d982fe03623d0cd530f4125e604c956492a70a0c59e48978c2e309a391c7bb0e45211e307897890070c8469647c78fea329a3d3c0410f8d09e601282788e5b33449e7466f803e33ca31fc3a315f1165e0a08c56815302a487943b19a22225c576408b8116013ca9f83b0894b278c4df89e91b6226aa1d8c08b0d2a165c18c83b1094a17f4027951f0e360b5634282d5199112961d886950116013c2e581651b410ec625284690b2e0c64045804f2a3e1a549aa866f0b9637740b18dcf0762278c4f6884713d5165e045832924d6129604583e9809e1232156cb01175d022e2cb84b508d2130c25283e91006022c2fe82ad05da1c6c0b28dcf165a3ed435d8fa2855b0c6431f896308822a7c115822d045e030c396868f12a6370c156898e811712940458b688b2f165c2fe84a507d2200c18c80f70882110c54f822d0f7633bc396cb190e361b64868459790060fa42528695063205942cb8c1329ad12969aa83e910060c942528213008a19be2168263036d12961f48803064a084c18c868f0d2a01148cc91970c7e258c04584a5096a059c00d8137168619bc3d38d62894b0fa4401832504260114a358a1529ad0fa61f484a509861a5419489b10bfa022c39649b187d212940b284c310061b6438d90fb14ee4542252c96307d211a426188030426059c00d8d9704c64d4c25a808b2b0a1c6c65a91cd074e43121f4c803057a12944d885fd02ca31cc38d83e893631294401816518e6535a252c0f710064d4c949871b0d2a12920dbd197036e084a23cc6a5087f11e421f43e99b4e0fa2401c4bf097203dc4d885fd14fa200c0444cefaafa12324d8c4bf01ee26c49aa8b69811236245b449b1897e03dc25c80892b0a4734401c3a71301129604582bd094a57244fc8cef10051cb63968088894b047c4d88d1e88f311e42524a9f8886355c2204a7d888611043de944689e32a7c27b84f1153d0a1e0178286936329f427b89b09b47044420442c18582044a6cbce6904212c2e5858d969b43041c6c34d89996a56126c3c957165a280c7bd4d7f822e045474d4ae595ca034a6bdd29302c91e9e8cb86db0f4e46fc01187cb0f8a505a132c26512952c6658c8355271535664dd839c9353095c4d44d1b9e5a4e3c78d4ca9854a4f3a38dc99f1951060630b871b0301342672191be94233fb450890b6998702445fb4cb5820e57249424a898f762a22651c25b140131960448981930226164c28c258e5e1cd48b042db85b63fca603c25b29fd2ee61838ca28e5b112c3964b89a57a06cc0488e5296db011427f4b699736535c2be81651f062d866d4835b16592cee65d83d8966f11dc35084e694ef3d347d981df19951e9e0e280c28b9707c459d85cb0f4e0c8c18e869501ee12d425f8b372b0a0cd45b08a7693eb27d42a185291f412d8654694d70b622ee23d3c1f10f4e2cee27794e88f4f172c27795a301ee1a5431e84690f4e197418c9585174e304465e93770d63204c35847a78d2a03dc26183290b9613bcad1844b096a56148e686b18db20e9c87944ef897e03da254cd870d6212a20f8c1f106b912a68ae872b22b1121e8d487a709dd07c65b081f1090e0c8c04d82f2890f03dc0f88b610b9612fcaee84871a125612243d5a30d2a1b64a6b8b2922b907c61758b610b96258c07b81f1064e0c7425a868f08d20f6c24582e705d618f45b4865725b64d9c93984a90e32030c4bc41f181ee130c0f843db85ce0bac1e291cd16d20f6a0f8c2e706520bac5b082bd0b9603dc25a84bf0d2a568caee844b144e121c36c81f086df0cd45a28b3b19420dba5b0c08b07b92a868e692eb16c1275e6b891c8890f275c4e141f19fe63cd488390ef0c6e07c21edc4e709d2018caab436f87b63932045c0f70c7a022c550958481172db407b863d06de0c74234808b07ad0dbe07b84c316da11a4347863d06524ff44b182f307ae561461e8307090e38bcabd836f1af52db61eb82a52b09) (ReplayFast.packedGroup 6 0x1ac00382bd01160c9c1918685023e06646c4841b081e11240d78ad1126e04544db41af81121cbc4cb81150dd21e6a0ccc11f00d6001c15e808b063a0c8c508811b00d6022c1918007057a347c1938449133e0b544db411f80d6001c15e808b0646047c0cc94710c0506665088d4d0a7242aa08dd58516522e9c1b5406b8df203dc25a808b000e0c7419185cb08360f2c2fe816500d64ff438d94f5074e2e9c5ad406b8b9617f4045841b000e0f2c1df840f063a0c8c14b82eb091632145d3871b0d0a0e9c52040078d2a022c08d804f00d60c740038cc70e9a546c5f38c950da64b5c9548bec800f022c08d804f012201ac193831d12c6001c22495dd261209ac3e0868f0d264d5425c84bf08462e2424181991af231840b48be508ee04fa003c007023601ac045831d035e120425a81cf02262e9c2cf8958839f1be463241af955e046a003c08b0236013c035831d0646258c0038185035e577498487bb0f7a073c3058615097e06620e7c04f012202149b082b90fa62c949c18137257906be045832300d6058c0c2800702360c744b1868f0d26066425a8aa1074d0666027848314b24bac6bb872d15f9058e1588a308267167c1d3411b86ba046c035808b064e0c744b18269036606d424684b51305046e08d808b08360d7208dc69500d6022c1918ddd064e258c08d813308461a3c3498e6519061d34246840b097e50d40b281628267046c035808b06463774193868512c6103c22487f5244a22bc115868f0d261d245f38511006e1b644ee81f115562c3208dc06b01160c8c6ee83270236041c4ab89bf13da26ac4f589df032e278a08dc08b00d61a1422483231bba2dda035c08b026601ac193831d12c6046c20d80f70b9618f4205819903520f544f3848a8333097c25f846915e6021479c411b80d6022c18e896301ee046c23487a9192a108c93b93770456073c0b48023030302147aa411b81ee18f425a806b01160c9c18e832307fa258c2e5842d079e0f04134843d0d1e12fc23495dd1ca6046c0d4816925f604d409c920d0f9e166c1198dcf12e1046e4b181af090217840c083a7154203d4711811b09210606044823906f60cd4254406b81ee022c09984b5009e0c9c18e896300d6106c4af85cb07a61d0c20591e508d2122c64a89bb0da60e82035c0f7011604cc25a863d009e0c9c1918963097e059403586f908161d145f38a95043217d49068163894a1a440f8406b811603dc347863d12c6172c21e8cb301ee022c09984bf0b9650b40b284690d1e12d431e804f064e0c74191896307b230f4245806b241a058c6e784a480d7013c4b18d7725d601ac23d871b06dd04ce20e87970b95022e34a808a823b2d8c732821a81530b3c15d408b811604740c080a9013604cc37c9523100a0be418c91be8267026c0d986f905ee4a0493682f906320fe46e592d7296a122a054c181023a022c31d86e112c60e9421995c907d22b6c099845b096a102c054833f05f20bc4940951b239a021c04984810696262c25f822706e253a42618329067a06640a382490489066610986b08153022c099840b096a0fa408e8963074a18ec18c8ba7097e08fc19d8be7042a1b4c54a8c83015104ce0c083e9023a2b6c4b183a52b920af4045863b02660cfc17c82f100de021c049868f131e399436886cf0da6320c188843b06520c1c5dc8d2f04022c3c16d81470332364c5ee8b0706b610220ccc44b033210dc5ee4199855a0662225c2ad0a110b6e16d83ef0b2d10ee26280e902ca0b6e40982da826706041f4811d12c60e94045863b06320a445d3868f0676112c0b28167026619bc21d85e32a360d0a0ccc89129ae1f9c5cd8199086e28ba2f1c2e907d5112e045811d03020e941f4831905220cec3698be70a222e9cae4879305d20a9ca8d8d3d194a262a1f4c6f901150e9604586f9023a2b6cac242b78e2e35620c0c11d168a0602100c4b90401060615b8181023a022c31d8963009e08fc28886f906762f9c10a8adb0da60fa425a84bf098611a454a91cd06520c1c52e83a512ae112c0b2816719ba006c20482b905ba044c863444bab46361a1d6c01f06e20c4a15bc11d01161be456d895883030c64045833b0da60474a2c863b248649ac0d981810df21224a8d897706850606045863b052a0044a2c811d0d0a258c5f382b7131e1b4c0c0895915b62cfc92e83ad25ea2dda19fc2a905e10bbe2908f60857f0bc432b8482836f024c177411d811618ec370896301ee116c25a840b098608fc37c833b17ce085425f84690d9e2a54a74811d07a20f3415f8329067e4ff42b1844b028e059c58b816506e254040db8bf9049309242f18625055a43cc35d91028c4b2c7ca6b45e39672224415687e722a21534312444b8652568c2f1844b013e29da2f1c32908962ce219fc745052e0bac64b848b067e2f3215fc08b01ee1be408e83cd0c762f9c234823f0632339c173848b1a8e561208ec0f70116258c25f86f929d212d431d8be708162a5419d86d30e8a11a411f8215098649ac19485e30ce20afc3df865b07a606a40d3848b241a04746cb8c51020228ec57c8a2717a243ca15fc08b01ee130c25f86f90e8a0cec36984b524d60ca42f1867129d21b3cad1895912ba4f5c4098a77057e044a08ec3a3241a1a44346811d134607c41ea896d13d119c637c94e91ada)))) (q (q (ReplayFast.packedGroup 6 0x1cb604c831f02451c8e12f8f388e3b281c4ca89fc8e0b07242508bfd13711ba66de89f08813064416c84088db73eac35d8fc2841b08dc117820c8db33cbc0f08f7e8d6308f41ce8c8a8d3f27244ea42499c4a0922349c7c51be637aa348d4b519c50fae0328488836b1a3419081b5053633da0dad5850d1a06d417682e705260c5c192832116ba0d0c1f584c109190fae25486f907a233da1a0c8b1128d06d606f81b512c61a34ac28cf7062e0a4c1928321008208bc0d28341237e358c15387cb0f8a1a7ca8d802312a604e43e786df0df20fac25441b592c61a3467b80411c561a4417481b487d7130425d83ea8d231a34a678cf68d1f4a4c6b683d88d1b33dc346806b26151a361908b4487bb0f5c1ee82e71641090e9de84a9059908c633c824304624cb233fc979143a27dc2b989f88cf310cc21695848b7b14dc2de467185a2213c63a463b885e08ac11b81c716d918660228dcb0c8636045f2806727e5164e2c28a86899302645df4485826614621b6c6cf06e507e612f897912c6024404281a303f23ce2177d2c301d2083e12f897912c62feca058cc324e5070e12f897912c6083c10992730166070c01c8bf681cf0bbc67540db95f61d340d9945912f2258c12f81b1012238ac6638959000e036c6af406784be019c1b681b104be25e44b184150b264b0c0738e2a86db10541b643f38966180a1b6c25f00ce071c1e8836d293e2aba1b6c067111e05dc12f897912c62dac2c94067838e10bc12f897912c605740af8067035206841b680b909150db603383c9082a0fca033c15f02ba071c217825f00ce121430c84c914b602c433892d70e2e0db416a874d0c8218ec2674671885e071c12f815d02be121433886788c3319c412f842f038e05740af84850c3219e63a6928124ee28aa338c25f085e071c0ae815f061612164bc8963090a31f2033c1c7040e019c94083f723361d321f9c1c70db60fca033c15f02ba071c217825f12f2258c181886500ce376407e8bdf2502500a049c135012519be4cd83f68cb73fa435a8fe08c9f10a43274653885216b4327c75b0bb6255226cc171049616b42cb814d26651276940951b0cfd034e982884b103e210c452802f0cd6029424e934701a6161426c45638e3a158a323c22f047a06c231ec633088918de29b81e3000918a684f86bb212d18964bc8006835706ac65b456799123c32210c03500623c5a1dac0e90d2a04144854215978a1bec10a86d11a5d085e5388089076a2e4a082c69501d204140c1c5d301d2133421080470e0a264c2b3818302ba10fc10b4567ab52174c07484cd0842465c8cc93bd0c821c144568d430ace1894240832f09da3302312cb1729b6174c07484cd0842264c2e8848b10b610c4669861f9c2e55a2301c4e7239212049b345e78f762aea2f1c007066517865cc8b8508fa2e5c6468b94820b108408245178562190c28b45cb8f4a1e8c15886431c6d1426178804e843f00bca568e8c8217087c08581ec85df142429d82ee8a133fdc2928f5e80430084284459f9c8e385a2ccc2692839165e0df93188a631c5c9be45118df21e2c15b450988ea191c45384ec89bf13f47d042218e0e1d4c27e942311b62374476891704424c4a010c4750f7a1f2c9dc4017802e00840b342898c6e0a24424892d0dd65184360908e89531ef468a44a5883a2dba225c2eb00d510f62e2942888771b945899476872309041c885e6881300a4a1d41058ba6084a02dc05b02090e569eb86a5072908068f88200876f0edc17182cb1d850fa63dd875087ab106c19942e589860b921e9c64f09bd0e964fa853087431c5467843938f8a2a9a1b8cac3029a29d21b7c3f70f862c546cf436b814a028c83842a38c960a8a1a5c1f516350cfe3de87c50f3d0c9e28f8535229d0c461cc8d9527050b6e09c948285ab2f1c3a642bf8cda07c215dcaa317250ade39182408563182c5ec4249951215aa10dccc502a508665658219225618bc89442198c4e18a489642019e160b2483441f18c5e30ba0e7c62d0c52189c81541af885a33a490a8c9880f7342c03d419b8d521dca0ccc24b1369058602182948267382c63b411f854a4f5a05fc4751185024e0fa81608117313c1a3406b8352013a003c695000e0af40458327063a0c8c1fe896300d602fc08f82f927f6021c049874d2502546c25f94e9096a30cc2738133066a46fc117823d284a56dcad581988267022c1918007017e047c03584b512c61d3417c8093010e0bc4193831d0265047e05f800700d60af40458327063a0c8c1fe83cd096a172c3a2840b192a1b3c08f84bf0b320cd45d385f503330e9c156819b201a3d048a48a8d22a219e45da94d710660a1c2928392823f001c329806a817f001c035808b063a0c8c4b1868f0d2603dc73282f9012602fc19f8ba72a36120c6948ca1164902fe003808b064601ac07b82f90126021c1788327063a258c08f81990e9a120c30b86d1296a479430f8c29017e4d0208fc08b064e001c191806b01ee0be4049808712c61a4c34782f1063a047c099cc9517ce1b4c15b82ba823f258c3e39584823736cc524406b8df2022c191800700d654240458323000e01ac08f93fb096a0af4193831d035e046c0998d888237046c54590c08237046c099c449026506be0358c6483330afc4c7411f80d6001c04583232a12) (ReplayFast.packedGroup 6 0x16541eb8603074d01b64bc80cb0da21b3c366801d0c8a1474935804903de1be41e8806d02ca1efc6f9943301ba0ab41c781231e1103768ba8f031b463d4206ac4e3099901b693580cb0df21d141e880d503de1b4436686d30c36185c00e80270c8a147432e804904fa076c18a8be10f2619e46f7829f00da03747348c670045076e10981da81ab035493541efa4d60c840f789870df107be190802701d2204c8c790f683b7204c2118ee703de3cdc0668daa8197191437e897901960074322851d0cba1bec24587450f460c8418a84cd182219e41e98c2283b328744fc87c10fc617cc629890513ee24f48f29348819725e432e864501961d843c5801d004e49ac37d83cd03b20c5c608958483b30cbc2668183937a531a065c6450df9007600e878906d900764bc926b0982191428e801d11421bec197848b079a032c219958481971bec33d80ca827f312c68b892a803b1b44369804912f249ac260865d003a0cbc93383cd07a230ac3c99584803b191428e848b009225e493580270cba0c540c186f9027e173421684330039060e4bc926b0982009c322851d079a0f4437881830b9e204c0b28a27165a3e420c1d57311ca55a45b28aa9112215ec502413f8d9a185c4bc84c10df204143c785cd0b8e0904038830727ae1e6c23f9241027e060c1c28dce830712445588884827f3ac478a8fb702221242065c27d0df648a461140558ece1d8c1b9405181fa13a2013c05112f20c14ac2868d24d601241e580270daa36044f040278c8a009c028831524d6261c02a817f24ae0efc06584b31a9d032e90b845680ab1be49f98a4e805b2a2469740278d1a49ac013802d079626c40b2402d8d1a01440138305061a00b418a8c172bba0592016c051062a009c34686450cba49ac024802d07a205940e391991b0231441b7402d80a20c54013802d061a191413e87f900aa1f0c3e58c3d0f9e01d631d83f680ab009c02880550d1a0c141868315085e191428e804904fa18ec1ee81a7017a091c63084cd09c2122a016c04903062f9431d929e804f0154028830506160c54346842f24d60af4322851d0cba012413e802d0ec6104c9de84a90f461e9461187ef0f56009c697867f1e05009e06682131a5e01d40138111144101d633f8fb6805b1a340288315019a015432e926b005a032c205943500e903364618f911e2a07947de4075842601d47c88f151f7a044434f80cd140501d610982bd00ea009a066d25713a1009e7928f4b1eae3d44026812f0a56009c0c688248197033446180ca819b3c54088884e8197084c0658f37220a443408885431395032e06580cd1386048e0888f5681973d6c03ac111138500b63468051062a084c02a86450a3a3b9c7588f091d2200b477e840b019a3c3a016c6450a3a1a3474f802d00a20c547738f0b025e14ac03a86c91e1d01d6322851d00a20c54773830507be49ac03a83cd10e501d693486f71db21af4203835113850156322851d0d1a048a028c68d0c8a1474091868d0cba01243228d790a3a014450f8e9f019627ba028c68d065e014403a8417082a103c32e80490c8a35e402a882720d1015602a8f27066e23944f740558e5e04444f78337210601541a989c680eb105432e80490c8a35e421781650966069c5f2816918c22cdc09f40558b4650d441985af06a6286a028c68d0cba01243228d7907be147440880511d623de47b88f15066e35248dd82fc80a31a341978417082a103c32e80490c8a35e41ef926b057a14741d1807518e231b476a8ecf143e3a7c32582fd10ba2144150805100aa032c4e089f313f6076c0ec82ff276501d6346832f082e49ac15e865d004e206c793902f022209dc026885320f61144097907f0a4a063419c8075101607843fd908309660daa429c11124d60af4205908700ee41fa40dc68d0cba0f7c40d88278d76415a40dc3371a92214c42f82fd0d763d12408cf0b20d242147ac811114251a3632e8645062e0c84935804904fa039425b868d077e2a6c92b921701be130440783a7166e0404011899b26ee24a2407d079227e4f7c8ad858722991a366bc9584802b515c00a8dbe85a30584197421b92f21a320a9c0e5036901de026872b00ee4a6c16840cd8ef22b1a065c1151df101d606680750012002c10d80ca819b20444078827103603340a948e58222045c7a248db8222032a168c2d10fa1230e46181e303be3d5a461cf3703c24412442c9cb138a273c4e989d11d32273235fc1710d7d101e44284068dd31ba46de85430a5645aa453c921188a1e742a091768c5f1ddc3178cfc911f23942c1409d81320272427cf151f221b6c7de87a504261de4abf41ab812e06aa423c2ed009d20ce51289d50b5a28f2000c64918de4ed448d800123fd17963118e370bca1e8a3cdc61b0f351e9e11887a68f9f31645d045978b5a165a2f7c5b10bdd1f1e1e3804e8827104c5f8419984a206623afc0630ebd0ae615c861704fe182c68482b28f8309744bc8c068417082c10847a9990a0be2140cbcd05f102e614080b8892b10bc24a479f8c8230c23cdc621108d169e4c98a368a4f1eb4293458b8ea6169c2c541438b9203a40a147738b9a569a111c58f0446508a396c3330e5a0ca23abc5c5082a3d1a2f7c2570af617ba3a8c99304be365a3a4c3d10e991cbe02391b48497092c126824f1365)) (q (ReplayFast.packedGroup 6 0x4ba222ec46f11623a12206c4370819115e8fe94aa887f378c18f85db0bb212f426284c31aaa37a46e68dfd093e14fc45b88a511f222642dc888d0ef2344c19189a08867344c0da80c6885f12f46f4442d8bbe1774af844098eea14d46a8418197262e1c2008bb28033004400c8180880f25e44b18dd9060e101a107cbfb038a083a0cfc97912c6057c0cf82b6880f38ac11d43dd92f215821e9c3a3167d0ece1d98c4c851718cc9a1828a876f4ef432c83b6846308c43748ecb0db508c637489f10db614a47d641ab846206aa1dbc2310bc907e611881f8848708c412143b38462296a0fec23103f90ec61188516875b08c42b143a9846212721c8c23107210e561188394869708c41a5438f846225f2105c231041507fe11881fe86df08c4630436d84620eca05cc23101710dae118879e86a708c45424351846231ea1a6c23118450d1e1188b80801f08c400743398462182219bc2310ab90ca61188506861708c427f43018462233a17fc23109250b3611882cc848308c4120423b846208ea17ec3b11cf6333465f8c1485c316d41288e61245e0a620d6c54103590aae118873d0625004e00982aa859718b437a42c9882a0c1419582bf85ce0a4c14881ee856f08c412f8b4e8557007c22e429f949a359a10dc46b0aad06ee2da81ba811b08c40464219a9723aba0c2c43113ad03de10082bd01ee061415b8d75043601ac14f8219055644aa15bc2bd01ee0614ad88e23043601ac100829f043211b4155c53d054325e41bd423992f208e214fc2bd1f3a49aca8a42478a7214ec36d420188b6080210cc18501ee339ca6a8979000e2f4a0c2c2bd030a49ac07b818504360af4695821921b20b1c8344219857a061407b8d2b28b20864123821b009e0a7c16390491e4600c423088991146471441082a1062a40b4710834d29990a864bc8b44853f0af40c280f71a564c6a123c0f7030a086c15e804f12f2258c0c38325036a0a7c16390b31f0a436448e8035062e41b419b8085048e516485f90db16e6151464d429f8436061419290690d721e3210dc21b05ae0b2c7e68979000e1ad449a4201857a080210dc2bd24d6080655780f683e3097c4a540f7a41a0afc07b8323054103de15f82cb043618ac15b82ab03e2483415e83b701ee080472a88a3113e2274410892d124e0a7c2b393031d4634fc76340f7857e0b8497a80f704350afe15b82ab03e2086c9068ecd058e4bd415f82c924fa03de22d80f685930edc01880c5057a3954451882b10420b242b393031d5e3a94362800d02b10b7e1be95708593395444e8927113e24b431742bfa41a0adc76682ab03e2086c19182011caa22648e28ce5062a3b4a15bc2ab043607c4018920d05be0b8c08882c925ea0afc17182c902220adc7b7845b076e077c07b906915aa395215fc32320d239544518821299a0c5481642b7857a321c3e442ab8436483415e82ab05c60b2415b8f6f2606159c29c9060856f14ec83042ab8436483415582b71d5e14ec78042b7857a4c0c2b385391e010aae10d920d057a0b2c1558ea32606159c29c8ec8855714ec76441f183e2086e90682bd04360b8c164926b2091086e90682bd04360b2c9358ec48437483415e926b1dd907c690682bd03e20adc1db82ab057e3a7410d8eae857f483415e82cb1d26086c75142b7a41a0adc16583211d250ade90683211d390aae0f8920d057a0aac74e832500860804a2b8567062e1ddc15f8ed2855707c490682cb1d260c94150c6b7040107c690682bd24fe0b8c164832500860c84820906928ae0c5c2b3902d0eee19b410d81f11edd0a7e3bb91c30c0e1984373426fa96a479496d41d996aa0aac0ec424b97ca20646c042478c6253c44344245a38a46e418041ad8a7e1b6a079c0f31f221adc7c740f381e6001c04c8df481e7001c7c480f71ef603cc2648f5c8107020c0d641ef860a35e20f6c5fd03da0d6c5c941eda8624d544bc8187139628cc1098a2d0bfa285c37f81ed12f228cc4e586ff03dd084e2e095dc83df25e450b824f02b625342b08331075107b62d78753037e093c449883911162bd40f6934d0b1e04bc3d841db8b2a17ea0ecc30d061633fa0e6c64b0ce1072e4c983050fae0fe419481cb0522008c091c2a71979046e01482c304dd0376319840881af092c69d811a81ab1cb42f140cb8e121cea03dc9792b0901b64bc9592804f04b40a8401da4d60af4322851d0cba012400e80cb0c2e186c36986cd0d9e1b4403681050de225e406e802702ca05a492087bf034e061c1e285f9039a035418a83ad09520cd4621807b0922048c0888ecf1e123bf476c80cd1ddd035600f832f0cf21e44288824501aa035cabb84b1066a01ec091836b027e3b547848efd0b0e3bc2091cf251e963d5c7958f3d019b147c7bb407ba2f23c0c8318f51022201ea013c0cb00da25e4378801d0d9e563436686d30c361974322804904fa009c1eb8a5712fe08f4acc9584804f037493580cb00da25e437881050da21b3c36686d3003a009c32e804904fa0f1493c80cd062a1e443c9867900e20ada066c6d10d9a49e42fc86f10d9e563437083a309520cbc0668123003e0c1c21f84f118ba0762091c61b1c560c4c6b38347046e319a06ec0cb00da25e4378801d0d9e563436886cd0da61974024827d06420c5c0da84b701be1e8c254880f14ae) (q (ReplayFast.packedGroup 6 0x1b4c1bc841d06360dd40be801b064249d414181fb0c8212dc39f863900ba35c40f0833704e608141e29508840b19040f0958306061bea0fdc321063610743cc84c70da60de400f879913b607ec1028deb174e2562102c6d306ea01741cb8bec83f70a0c36983750f32276c1bc801f04021e443c581fb00e201741c8839705e108063c8878b0a0239743ea41fba6f60e546f58390838307043ad81da83c30cd41a48e4281530bc417c805f015100ae0158220833700ac0cd41db80564afa0d6c02b1805063e0158364831b00ac41140dd80565142063c02b045102de0158806816b00ac41e40b380561eda058c02b12310196015891480bb1e443c5824080831e7449088a7035a3eca018cf430d6e3d12015cddf006210fc2ee85d90056010401a853b0162019402e80b318d2349c0c680431a4208042c18d4111d20134a7940b38056051c05881b3008214ec0598c47031e29c2059c02b008214ec01a85dd0bb2117a032c0b10056010429d8035098a019444c818d031e311c05987cd186d02ce018843f0086348418b8325187631041228c70816300ac21f805d1a2638146738065031e3642032c02b008214ec01a85dd0bb23594262405d8056010429d87cd1c0901061258de11b9a00ac01885dd0bb213046fe85370902316c0c6858311c6130c25b88a51bee57ec6f4402b818e00ac018805d03f6010400f918b0061010601881fb02ca00c41158065008225e40d2826b034e258c05980b1004604e46e684b704cd02c601881b5009637342618c5b1bee344c06e8d9080bb00ac032803100ba25e44b180b1016a07cc0078e46816b00ac0598dcd09f237f2059c4bd006102c6018843f016202dc05988650602466ca6e81db098202d46e981e11ad5076e2ed85dd0bb2166c2fb8c1a80bb0194018804103b6554c6e684c1096e17dc463805d1f26341a0edc065006201040f9820528d63734018843f096e076c133c59b118d01961258de0805700ac06380310272019413381fb23150196018897912c604e4020824b0162008c0328de084cf00c413382350f4d099e018843f0da24a844bc8963008208ec1808a4b1c4900ae0638e050056099c68980310c2610fa133cde50a421f32015cc5b0c5600c42ee85d90056099c2318899113e23244738583030e1f340a980310bb6177468c850502562b8a133c5211bc9092e1258dcd0062099c04c8e050c5652ac3fe8899128632e421942678496373462d802b085a22a43fe88b5113200c42ef85db08c218043188497085e37da125c0311c0a52ac26184b7115237dc24f8de883c346f426440679b961b4c5f2824b1b02106403386f880630fcc18c8df70c62099c0f080c7193a00c421f924b125e22646f488c908a635cc264833a88a7381418c8df7193a0fcc018924b114621340f080c7087e1864249433b9a0a379218cc26708f63812133c3f3087e176c2ee84531bee115c18c89a10f2e0c8c1338d131bca223444c88c90a061af419d431988ae114c6fb8dfd07e6327401885db0bb207942dd88fd11f2208444f8ced111a355418c8d1288af37f41f985331bbd114e1f9845b26ad078664e83f30062176c2ec81e11bee114c6fe8541093a1192229c3f303c237dc318843f08de37943688c9d0bbe176c70284531bc2377c29d845d1bd20d84a7084752461114e64e83f30062115a0f0ce0507e632742ed85d90c5611ec6fe854103c2114c742447b87e618ac64e84b9125e37a2237cc9d07e614bcafa88cd100222d447b889f1caa37dc2ed85d908de37a425c95f71bf911b601288da87e711b464e8dcd018e12641f98dfd03c210fc32085df0bb617742ec846909e22b644b78ae915ce128423d939a89e337f421f86410bbe1774a74873f293a37942958ad300422b721f9c0c70bbe17642788ba5096610fc32083f3267611d407c84e72c0a258c3688d7087e712cc0808b3708d210fc32080c70bb617742ec8c0d18362b9c4d2852d029a1b445498d7107e513c621f85db0bba17042788021181656ac6f285251bbd13c62ef85db174512666ef80c7087e12646fe84f118b657f46f285d3081513c621f85df0bb617742ec848126aa17242e98c011836102c51a449983ae126462d8e0509fe23d427844ff8ffa52ac2408de08933168c9a980c70a6e1764037818d15e62a3a236cc9d09fe37342408c5b1c0a377c2368dfd0a0e344c27c81d709e2126447e44f98bba176427c45079bfa377c2ee85d90a0e13e639784f902ca379446581870a3e223a283c43f26a604144638bcf2b9911b601284bf096637dc6f495fb117622dc410880108da13e227fcde11b9a3814a5588ab1152200447c88b508de37a42598dfd09f2075c2788dde89f3011c2ed85dd0e5e2f940b48de51ae604acaf744f1887e176c2ec85bb0b7e147c3b8840b1bc9132636581310a1513163158462893f22d4afd445f831a117c2c140b5816e02d424f44bd8982373221fc43f1bee1adc702446d83ae529a22bc457249510fe6f1843f097a373431a8c9d125e37a425c8dfd08da381225ec43f1bc6176c2ee85d9193a377c25a84bf08d237a46fe846f0a6a22dc40088e711f213e42c184bd0b7637940c39603018d127e6a5849f1b8d12f62ed85d92bed127644f81e119bd11b64a2846d11461de442689a10646124e5ba8d1288db176c2ec89450a7e) (ReplayFast.packedGroup 6 0x36e00380da85df55cc0888030856f11aca0042b58e221b7a155d3dd0f764c22136c69b0fce3b8a122c48d04772f940038d80844338dc3f8921c841f001c10742118622514a0fec03b013a07f47c941db837a1d540ed41ff9432282a0fac1f50d6e47820fbd37b060e09120fad1810d76458a0f9cf430c4a0cea0cec00702d106160c28d8a822f4aac9144115822a044408b94c5033904560a685ed032a045441788370339071e2088458838b302404441a18b6616dc5e1418384fa1e64933823f0c860606732874e82f349b4402822082bf35f465b803f00be008a0aec5970f5e05da0a0d57d009d03e61e2862281ab09b487c40bd81f211fa040c2b50d4d00664bc8963003101a6003825f08360bba003c08100d225e400380bb8656080c196408180d205740af825f0102101c0f981f501a9020605d80bd04060c7404094c7099902f6074825f017602f40348332817b0c7c33b80bc817725e4003806902ba520c56b40b9963e0602034c081017605740af935504be25e414a81b5190e4c0c305860d01722cfc0a081c702f21f4c0bd874d01ee08cc03489728283057c05d82950c1e18346438979036a49ac040815d0342060c0fa81c502820cbc1898d6727ae1a4c267418392f206d412f821102ba02ec0af80b9167e068418a8cbd0305068605c815f01760a54305897902ba097c4b187d31c7a08ec15b81c500be31f205cc0b9017625e40fb85608173097c0af815d010225e40da80bb190e0a5430681a1038e06a420d80b90ea107de12f815f02ba02044bc81b50176321c14a860d0342071c307930324d628540a0851b098a050c6ec8958838f081c0ff832f1bb20aaa05cc0bb24d60fac0d080bb190e25e40da926b0979020605d815d02be097c4bc81c7082a02040d481a103ee49ac0da8c8701720cba0fbc1c70102105412f80e9042213bc199408181022cfc0fb4081882a071c0ae815f04be3764a828a7f10ca1d9c04041f78176060e4bc8958817302e4244410381ee044a05dc15d02be040c0d0818303ee520c05d81a904be13bc19780b90915060e05d810304be18949f280e9042213348c681c903060cba1a5c5350a46452205dc0bb12f2258c0ae815f02060d2c07e820303520bcc3af8625065902ee4bc896302060d2c0fa81a904be150c05d8e47001e122a2a1c20704060c8c26642f7aba616c467d87af1445040e66b809b04be48b404d949105ee05740af92db020652d229fd0dd0c7e25ca153c023054e359a08ec7ed0239140e66e8502878b1dac54b41778ae20f12091c025147d020e0bb80828023004409143db87b62a8229cc7190f3503960728d368a6709f42e544f38f9613ca295c74d18c914a631088968a2f106c34744d98b921c12015c5ab00550ec613e83b083371acc0cd44798ae21362085c24d02150b2e16282ca862305e4188434b834e0d2a081c10308f1144632d8fea843b0874936450b83c2560a283c9730a7606ba12cc24f04b2270a281c15b02c9123601d804709190476379811c89ff25e41ae44f985f22562278c3b502c913b6aac836e89932e5c5ce8ac915710b366f98f93161d03e607c84e512c60ca416686fc898b06840d3823a80a355bc4b18050897b07fc26844b982ca0ed411f449f8c16185c38982d4893b4bac32884ec80cf0c6403344998132001c5b244978c4a2d92249d51b1b35121e1e487c688f700f402281b288df4c0ca2c81b288cb1b4c07286fc88c7009452387fb030e205c572446185da01aa22fc68b24122d6219bc1390da20cda22ec64302c1115e32193f288a7026495a444782f2464a21fc9c3141e27fcae98610843b0214048899a831308740c48c8088771be4ae986da8867307456d8bf31631016e4b18e4300b510be94283d7035d10b645993ec872709a4a124141828254421a8c0b511e50c9e01994b0859f237c05842b5864e4524291915c84e35004680426da1ee1dd487941f1998e013a0cfc19f03e10866319821e835f3e1435d8f7e824f15e421d408d8e86017437886f31c85005615e8cc7009e023439983c312f626746ee840f0029023604682bd01ee121c09381af083a1fd4167840f166506be04680f7057a46a409386a10fea576c2234127857a03dc0468859056902363fa808d04da111c13883c3057a331c02780f7035e049c1a8408d811a0af4663804f0fea381c0b2821884e30af4663804f1bba023615e926b198e013c07b808d04e21ccc97e4271a4d6331c02793171d7a25ec97e408d8fea4bbc399897b133a190c072808c843309c4580821886a30d441c982b288330ed437c43f3a2b61ddc8ae43c582e2518a1cbc7890f1e09021cac5732b750e46115889a86e714649e7921686cb0d947758ee90a763bea1b2cea71d561484754434984d205e46b7433b8d761ae47ac4337808a57341da816882d716740b58be71cfd0c6602386d317ca174c1b94273a64e19f407b4267844e1b44a24424baa8a2942122c7a119fd08a687b8fef1e66034c875422184d62192102c6f30de2390c63f4201950e3c4a0bec3fd02fa357452a417d92b20c14195405b9ae2016a072c7990f2e1b4c141841706f20dd44ed801f02fa190410286fb01ca08020bec7990f2e1344072817c840b05f43cc86d30506190420b837906ea276c00f86fb0403080426641fb8db2431a0bec417076a))))) (q (q (q (ReplayFast.packedGroup 6 0xacc066848105e90ace312834d099a138c6f542b18c4a085682b86b720a9003e37c82b10df608543c8800f06510a8e8a58367212509f6312923a84e33304270841504e109be023800717c9058e02a8f9a819b40d44b990c3218e422406690b881ef001c7c6407f8306333c99086252356058c07b82bd00fe013c02f896712f20b5c8a98d5d0bfa0f3c1ac849083ab12344a941838c4a2c8a078c7651182493a04cc62526350156322851d00aa18944434095902607bcac240558c8a147402a809b08dd015632280990a3a09f42298055012a1be411f951b001634d204ac645030601542298099090214745f780952a3634d204ac51d17de4c9c13e80f11c2e02520c1c0550e7e4d542fe86450a3a16540a886fd0bea060c9384055809209f418a804f0932021c0ea85fd26aa1cfc4098fa900aa19ba0eac645009e021c18a84990c4a120428e82a3130e4a040ea82b31f5209bc62880b92ad109be024827d1026266c13742b38c8a147424082a308a6124c0278315130e546c04c827d068e1e84ac242a3809e0c5428e827d01e21be470b95eb012909be0a88bc907ed02565e2829327e60bb41498453012a25ca0a8c42302a1067e246946a831b0c143b6414185361d3492e899f25260a8c14d8165028224e40c6925d08861104af587bb0f7208ac116839d033e12141188bd70ba9067e24087a8828324e414d818d0c8a012422184410f7608b40a0839f033e08c424584b314fa09ba151c29b12e630743a6925d27162fbc0448c09170613dc0f3d5d322ad06366bd818c83b32cfca1e8164833f264c1ce8aeb03b249420c6cb3f24ba010460e8bef0baa110c22087bd045e04ac8d383a68257115409591150a7a3e520c5c2d10655052e4b4834281e31bec5e286d1075903b60148ec1141902fe30d84a3017d03ae9c584f7038902561cd9284811f35b455e8cc70bfa35b4538808f140a03ac5d780f1175615d4add890510ea0dec1e6814b290a03b4037818b012a0e32076ccc70bfa35b4538808f140a03ac5d780f1175615d4add890511ba0dec0a59485132a11ac215817109ee063407680ef16a250045cf414b927205261aa8b5081e303c4538835516a2261c49c86bf175615d4add8905120620c441b819507fa04440f381bd262e2e1a075c5fd175e03ac4c3819f161103ae50285fd198e29c46b6808f081e2af453883fd01d610745d940eb89ee1f9c39285b51cc22404481890d10fe20dc49982a3170e06f43aa8b2f24b60b84733923d24f626445be814b029251840d6893101d61ed2151c3c30e4d0a0e38483af0e75091e0bd867484230f34655419f802a0f7202ec05d084506667f78ee1207e43d4014804d0595060645680070e5d054640984988257091c22a41178ee210ea04ec6ab2a51025e0878350811f06644d48cd48107001c12f80831e52023c4a5409182ca2cb40d7407981360c42031c00715e501860428091033d00d61359444804f216415980630939003631280df0999002e3fa8180800b00d4415884d000a009c0a885450a7614bc09582a3001a18a400590990da201e402f84251fbe190c2298ce7007a018203cc82b000a151401a8027001a18a4297853b0626002c444884d10fa40c403c8fdf10da0b1484e4079a06242646738973058e0dca030c2110a163932005c82b000a00d40a88027001a14ec40a800b006a3b5c84e82e300f10036030831d054600d4415815102560034002852f0a762134410814708b6025c1b2809d202a21b416c82c312e6356c82c409d88ba4eb47a4409780c20c743698283054600d4415815102560034002853b062621344108147177a0b7c04b809d0c863ea423286fb090a55c48f5811718fd025e36980970c863ea44508ae10df61214ab883b525d60c0c52242df977a161429d814708ba02741b084251d76401416f8af0813b116c77f8c0f10da0b6416189730dba417a030c31d054600d441581510256002c00680050a762134410814708b6516418f8061084a303a030d45900c2025e21293ad1e390186a81803900c2017c04e807f12cd0186a81803906c22ef42c294590da60a0c19d90051fa2407432583b9012e0184011957103564f3a1dcc54f0e2a157ca719001203e10b42394341916a4fb219dc0f710d9025e04b803927ba360a18fc31d0546516441580050a5e14ec426842520290c764158005109a0c7429d8545084a408218ec2a3006a20ac0a8800d000a20840a3831d08b62b3403f8484863b051c29d85451e0a116c566846d1ea60c5c1908aea85bf0d049f642a3863a213415e886d006a20ac0a8812b00160014297853b0a8a0c4c013888910fa20240a3845b06760b7c80e90151fbe0c7cab886dd06fa0a8c7e8431f909a0af4436882b000a14ec01a802708b6051c404887d11120c4c2978151001604ac18e854506760b7c7ef9015203625cc90b837d07760ee4392843724ce3fc216fc2bd05da0ba418f83732132416416f82a286e725cc32186d106e6426c450908b086e103465883bc867718a4566902105da0ba41b9431d909a0af4436803510560544095800b000a14bc29d8545004e205418e80791e090c7615e80791d763b5c77d864306390c7e321909d22ce0c767d486d32a061becab883c71a490c4e2a080048623001c339400f801e139423f4307800e307a053c007014d) (ReplayFast.packedGroup 6 0x8dc0a281931922017458a4093807e0d0c0f787a1182214a40a84085801a0f449358625005e25e44b1846915be3d52006c093010a06cc01f8019005e25e44b18647001a0d4a049c085036600fc00c897912c6191c1a98055096e12d4060408581b600bc4bc8963008e024c3a692810c82028c042848101360ecc58780af12c61a04660800b01c102be06d8047012612dc05180550249028e402830a8127024c02380db0615024e24f88050902546c273874d0c82026c02d92d7005e4ac422d897912c6322c04984c3020601fc000801704862c42049c02f0c4a133202dc26f12f2242404986410da6028c31283d12ae204eca4a8377003e016c1a683ed07e2062a051c0930da6111c0d840938e9a242401783d1079e485c11883dc805f00bc1e883cf09fd00be3a6951b0126001c259802f0136335c40291c92a120cdc24f9241044a11fa017c74d0c82024c05c84bf09661304017800702b64a0422d89792606028c000807f12b208a44ae8a5481471d340499303098200bc96b951b0966056c05180ae81731d344bc8963051e002c3cc823e815f25e4402848b239246a416040a3aa3612cc0ad8979090210e2049c74d0126171c25992810722102c2d040938e9a036c433815b12f21554147835c81030d04489407785220a4c15281f680d72e5ca8b8b8480cf0c1441f405f8846204c079404d82ca06bc025c371175d00de38a8266805f011c033401d92f22a3200bc01703060004312801d092e1dec012c6b722b1007687b9155005a19048ad877103021be437e914d29d2147c5d782ad0b6a2f3c55e40178ee200040c1807f097e00940259155002e13042598f45227e029400e802f22c5007625f915521ee011c18c801d2b9a0cdc0ec86cf135a1be403a8503017100be7a280551df21914472813f00ee064482b94c12195005e25f8037004a12fc808862d22aa43dc2608f45005e029400b91630632425410f84030fd206048a640178c5a3a3442287ff1096207c01780470e5631bc9da91330c0a12047ba8ef9002e30d42368139240d012e0c1807f00021adc012c4bf22be471c012805f09023bda012c06f097e457c3b8804709820c64259848b21ea3d0c849913d004a09ec22780a5009a403cae683370c2e26b48a5813108c6012c23f84d302450136319804c80bf017c02a848a80bf12cc18c84c121ea44f47a19093201e18cc017804d843e034c20185c10fd2517c8a54037896644fa016ca9107e500a63129568800318940c1807f000248ec01680290e4a011c01b804d278206044d6404d82f6011c0038be5030205a492087bf0aca479409a86910f761f0c4c086250cba13141e5833d07f60cb41728422806f011c016800717ca00a43928169026a00dc96d804d00be260426284e107b5017e37c879106d5013696d80072482187427284c509e500de01680290e4a00dc93395dd19ae08ca01bc48b08962602016c0290e4a09fc023802d24ce1be49e0816529b651ac58b85d7135a167a016c029130a011c22580368053011c014802d0302017c00381a702d249041c78089009a122a02fc047005200b401bc18102ca536c0b3803705fe122c0268af708360f5a026c657194a48dc5984037840e4d4a016c0290c4a022413f874d0c8211940c0848b250200dc11292d7005a4b6c18a8ba7296900de0c0804702ca30ac25c8d85059a2c5c10184cd05fe1384258402d88ca4b5c69140298c4a017c2258029011207f43a683a9000e069432084650f760e3c24f86b080530604225805504fe011c0149281013605940b38c2b059a080c17f84cd04e20cb2014c52b0df2026c27840178a460d2c25f914c801f21143ff8c6f090242e2000c07f030609f41588017001e000431281cf0c9609dc0c080290e5600b4804901108a2148c36087d11222247c335892d20063364259900c805b005c014872b03020004312811b0a5655cc0d48c2b01021adc1448c930e423d12014c6250002492200bc62522be00048b0800f201e005c18d8f43005e56244218849119224b429581812296148c0148245212651b4204857722b203b41038beb1ded00a66b482452125005e807832d20ee02ec72080170a5601ac77b804d005217fc05784b72279005e1788beb05e5003e000805506460c541908215001e3bdc0f9915f20ee33940518863103e24aa007c0550d6e458c77c88e500ee3d12000c0470c823dcc0c08001001e005c82a8fcd206a0c8c01b4017802e122c02386411ee60604000800f019a00b4849908901263f7200bc0470c823dcc0c08001001e01547f081a9002d03360c090c322964024049c625006f1adc00e402d890200042288131005a18948d5402d86460c541908163003a1adc77b81f304f241da007c3a302c6403c7e68fdd20121cd41bf864d1ffe120475c8625039a189c8084001830219040238f73056200040078481005a0a8c898400f801e00b632587350cc5003e77b819101d9000615882850c82011c00b818712f2001c4b18169003e04d400086250352069c262848b001e1c940168ef70c7a457a016c625023655ca000c285002e061c15890c90c5a000424084451db50006864862d0302430c32080471ee6033485c92670aa21c940004017830219040238f730126059461584b91b0a005c58b820326a605ac01682ff006e385c1da86fd0d9e)) (q (ReplayFast.packedGroup 6 0x13dc0da86250b66493c0788901091e04740448579016e05b409d85c7099904ee5cc80e30b66493c48088eb170a1f9c27b8b97038601ac8f984fb0e0215aa09cc4170ec6072a08ec625007e009c3f6841717c60e840e140e781c62e643f384f7036a11ac084811d01ce2e4208ec07b1732038c27b847517824cfc0e1819881cf1a6c26e85b3172502a65cc862501c600fc1fe8417170a06f499285a9172e009c624408d829a4b4a02cc165015101265d78b7f17762f6c5db403f804e18942f38cf080730f3400a4027802a1bcc01f802700720bcc6dc848a807f009c01c803f002a0a04245403f8272009c31287ed0f4600e437981f7011a0be41144039876a00fc02c86f30072012420b878b0c4a0a5464f86f10fda01ec0fb808d023a078414f87a1115e0512024c6250de600e414a8c9f076a012457d80a98406488a01fc6f300720a5464f81390fda00fc31284a90f464a04690807b04560c5c1a140498de600e414a8139076a1fb40b283d10c4a4a043d1403f86421e5c09c84d08073189409c804900861342013c0272a36009c37886f303c201ec1e681f0804f189409c86f10de60ed43f68039069a121c3c587630152116c24c84810e7e07cc175802702be0a3c01f40a980720d341da8beb19ce04e4103813b12b61eb407385271b1a528c3c34039802a04e431286f10de60b549de87171a4a4a041da87ed04de0c8401c80a905e237fc04d821f02ca105c0a2426f8272189437886f3093e09bc26792b9193e0cb44388c1100f509be3128055099a4ae4196413982721e543cc8b6484d300bc59e426786aa02e209cc6f30de204e40f08241802a327c03d41398f321e241a681390fda110a09cc7890fda1e6412086f3027109062e68789069a1fb41208715076a298c28085a3040e2acc2b68973086e171c517425f813611ec14a41398a02090424a830d0271081e047819883f308bc103406183f2018212ccbb501a5092e1e38530808f100c0234249878e135210ac6250429091631283d4848718948c642378d2a05fa00dc6412939004600d801084671894ac0407180e208e2110c625134d02ae20180aa83f306a40fc41b3857a09ca0c4c625059105d6034851680571f64015416981364b744338175091a05a2006c3a300ee00340368625013606cc0a982ee801b026c0d9800d167904562d98189022905161548375017a358c1108237047a051428a8769094d08c698b89751a8a2a7a049c7d9012508ae3a1862519a61bcc0f0839709a1005627f8015198e35b4312824b246508a6a8d874f191e0c2409c41b78026304429c8291036d008e0a2802284430cf46b141f3895207ca051c75901ed00fe4bc803e80ef028c03b40bf814602fa04ac979012903ae4bc80ea8017028c005421d81460872048c9790121023e4bc808e83ff25e40ff421f81460a9a10ac0a30441057e4bc80a302bd08264bc8258840f25e4276420592f210fa101c97916c10236051808c83fb25e468e41f7814608120f9c0a3076d035e4bc80d683df028c4cd41d192f21c720e7c0a309b107360518248838725e42f041b592f211f208ec0a3023906c6051839a835725e458c41a792f2332a0d2c97918bd068e051852c81fb028c07e409f92f2027a0cec0a3151106664bc94d6832725e4501419192f20e9a07ac97901e9062e05189b8830b25e45f4417d92f22cb20b5c0a31e31059e4bc8da682c7028c2264151814639fa09fc0a303a104ee051875c8273028c732413792f2565209ac97913f104c60518d70824b25e49c54123814638ba08dc0a31c55044e4bc8964820725e44b040f992f2281207bc97913fd03b64bc8a0e81c725e450040e192f227f206ac979140d034e4bc8a0a819b25e44d740238146008a060c97913b102f60518622817725e44f740b992f2270a057c9791411028e4bc896281271b942574085891e162a01dc13900760c1ca3540758dca1c1c2b7820880bb01743428b6480bb18948844045808a04dc0ce88fe805b00b406a405b978a0ec202cc00d02c900c63128030808f1d54071401f8d322f2a00cc0070edd003600681a5034e011c12f8269045e08ac01792b112f2258c00c864117ca0604112816b003e016494083fb060a13e202cd2410c82258ca8d848b093e11fc8e48185096a1bc417e842300b1007e023825f02d2007c0178641045625e44b1818102d608949208be5034e09a411792b1036a49ac31284cd19ae4a0442d81850de20bf45e4807500b3204c87991050d6a440a00cc00d034e1d32006c00d0032060411281a9000e011c1e8926b079e016c96b802f2562116c4bc848b2352016432087430e8a0c2c9208237017a11dc19c8be706de210438f8335074e017202cc00d07a2016c96b80190352122c8d48181000e49ac1e78625005e4ac422d897912c62c54a5295bf056a021404980f700b20bf416e811308ce10c459b80f8812703d475b82dd0bd22b3a042c01700fe2c4202ec07f14aa066200cc00d07a249ac1e78625005e25e40428019038605f424c403f94aa0e9c03f40198032021401f897912c600bc02e8723001a0f4493583cf08ce18942668963065a1a0473289590c4a0d140468cf080bb25e40068085090225ac0d1803f00320f441e7862500b64b5c017896303560c6c0118467096e03a44ac809325522a9415c86170d46) (q (ReplayFast.packedGroup 6 0x2647d88290a6e078c31b8aed1b9215fc86190890b2616f2000c4b3218e123c7f08d8f219201fc4b980010902005c85090b9096e19240188b590cc64d1c0f288430e521cc43338669050e1ff405880090142136c2384097a192189c7f0807f12e61cac25990c70eea14d437740818c4a432c35d90d880d73b6c3128edf0d6a3b72033c69d0d05018e013874c80571f643838177005629946cc88d90d5224ea01ac7d90ea616bc3bf894f129224f403286a90e71008601081d3013609ac9aa8035060207e407d80ff03aa0632030c625007e1c7cadf4037804a019c044402580c6038c035846b1a0622fc4768061173200945c980370e7e15f42b78a6d172a0204264930909f61eec93c4081972601845cc80250afa084c536406780c6038c035846b1a0623140308b99004a2e4c01b8ab9049a03bc3f9806714da36a40b2857106b22e54582871504922de43a381ad004e08fc0df805f172e486406c91ed2ae20632035c06b00c22e640128b93011215f42b78a6d05562e52035c061173200945c9806714da15c45ca95b7045a0552033c06102b62e62030c0251726038c01b8ab9049a018c34d84f501de1f9c2bc85b309ba15ec2b6808908d629b44b58b94804b019c5ce803715722e4c0358b990b66018c34d80e309ea093407787e709ba11ac312802522b6039c08c8061127d00960338b9d00c6038c01b8ab9172601ac5cc85b301e2123c27a87e701de189433580810306039c03080248103116c26580c51bae0462033c06301c600dc55c8b9300d62e642d980f1091e13d412687e70be2240434d80ef09ba02045ca841f172e025c0538066812f2e4c01b8ab9172a107c5cb85b301c6018c27a824d0fce17c4480887f01e2123c1af85191cce4dfc5c24067806e2ae45c9806b173216cc071806309ea09343f385f1120a23740408b950e1e2de420f8b9700ce240c49992d70112011c5c2818d00f50206033806b1732038c03184f5006e2ae43b88b930b6609343f3869b01de1374235896b010101ae5c9806301c613d4035873f173a020637c81e680d71fcc9848067806e018c07184f51b5205947d14061898200c201bcb9301c60d640338b9501c60184536806309ea4d545cc87e70af61e141368901091e22f4681846b006e4d645ce806b011230145bc8c3f00f614342878e0306f23152035d3551732038c0308a6d04a6018c34d857b04da123c01b9359173a16c427a81c90b0a1f9c3c28901117a340c2358903126624340338b9501de26244c68e0b2b6e04cc1138b79045a08f40b581ad015a01ac5c2875501ba1c2c386808107fa0fbc1058181091102063f38781247a1a1c040406b882a2d0201bc06114da4d545cc806301c61f9c27a8785120222f4681846b11d6019c5ca8b970b4a025c38a80370266089c3a384fb00d610548ca4097960a4d545cc806300c229b407187e709ea1e1448088bd1a0611ac0338b950112025c2e98b9d180a2de408f8c3f00f606249288c54812f106408e8b99172e169403180e309ea574c8ae4067812e17445ce8067172e153c3ab8b850eaa10a43ed806114da15c40b880630d3602a427d80d7059e156a06bc067172e025c2e2870728660222054c5c51be61ee421e409780ce2e5c0308a6d0ae2038c031869b09ea2e643f3826d0f0a123c482890126b2237445e8b9d1a060d6404b80a789f6154c9bf80dd1709025e582806301c62e6453684f516e21c3c0448b7900f60f1c152952100ee1422033c06114da15c42a780e300c613d42c284fd012e02240538b9903861f9c3c2890511ba1c3c1ac8b79160a0d540338b4c814f025c66e8088812f13f40308a6d00c61a6c07184f516e200ac5cc85d11739018e071806309ee2e649aa8b9315722e4403180e309ee2e640108b95012e022438387e11a722e5c2b785ad09fa029c98494310b2a2e7426487532ba62994445877d1cda1aac05840a79722018c07184f7173200845ca8d39172e13f42d68097011215bc0df824d0e0e29b46ce817102ee088c47087b3106a02d40878194812f038c03184f717322e4469c8b9700422e540ad8cdd0e7e140c5368ab901ae2e745c98da902e206fc3a985711cf2336c04b847880c72e44031807b0d4a029c0108b9519ba056c3f98d390a062e5c1b68b931b52137a053c07b036a2e6435280a71572018453695c5267e50045ca8b9708d605c42ba941f120a23742ac84fd1725029e05380e70151029e5cc933f173a1f9c5cb875303721642031c0631722029c08381092509047e654807a814f0e8c0538b9508ea05ec5218163266d029e044807b01c601841d180a717320e542b9890511ba13fc08f8b79056e2652053c16909fd018e0448b91014e00845ca84ff00f6047c9eb940116f20a5c235838d10ee237c0318994814f2e440448b99014e01ec9eb8b93052e018455c8b9914ce241443a84ff054a2de41c695bd1729029e5c8808901c629b41ac8b05014e2de4084c11f00f5029e1be83d710f1018e0108b950ade2e4a030d35501d22e6408481b5041e01842d185d3173a1f749d089031266029c0318b92814f168c1fe877f0ea617245cb406380c2174c5ce80072ba62bec00a4061800e029c106806100c504761da8b9c821313dc07140e781ce038c06284ff00f60424a008b9102722e4c5c281bd08521a6c07180c51732) (ReplayFast.packedGroup 6 0x13dc0198bb7177618943f08725175e13f401e86e12ba62f0c3f883b502fe069c01685ad0c9e1a5c35586af06da45ba01ec03309ee2ebc3928385006e2edc5dd803d076a2f0c015806900ad00f601984f7175e1c941c28037176e1c1c5dd87e1034e16b401e8bc300820114529864f11de1abc8d9404589ee00cc5db8bbb175e13f43928385006e18945c58413046e08048b44041806613dc5dd8bb70e4a0e145d781a7007a2f0c27e87070fc21ad435587370ca625045c588df284601246108056807b16b438387e10e4a1dc453286f90baa366473e809c807717f401b40338bfa0d6c01240238e0e1e0cae9856f0d6a1cda00dc41d007d0046535814d156d002e011832e80131894000886b0a7e1ae4289400180de000400883e700160022008c06f006600044b98521001600eca518fe28017006c6738099009e002c392800d0036190c673803d10e2097c0088041250900461cc81b1002208d411e86150c360c3c02280c2809f002c39284570035002e00580890036339c0318fa88017006c01e800b28ad011625580bc80270b4c0a5400b85d2026c00d8ce70016004c2e18041886606ac18a814a802704d403b928480170ba404d801b0c86339c02a951b25020f84020800b0bfa1fcc45c808b00f5002e312800d09a2168c265848f0026011400582110c2a12b4694404580f6061460c93d706b603c45c84013808a01ec3d093d7002612c2022c00b042218545b3404180aa120a00dc01b0082017200dc04100360154229804f108e0a4c03d8ba7182206dc30b8d2880830034312801b065e011402a81f5083a106c0208453108e052c3a6844900c2170c9e78cf51c2e2d44a93835502f901860ff81ab012225cc1aa8a5e8083026c6638060803701143128315003607d4020809b19760a3c030c34900c1010600d831508a6013c4238bf30e9a2cfc0a0844108862d4411687bb06aa55f4020401b862a01140068055007a01740278847010e1d3403d8077085e006c9428203120e099407c835b1501017604d84fe808b01740d4809b008a189413084ff17de13ac0fa80618366279202ec05d08a6003402a803d0c4a0cbc230804f18560a4c0cf8165142a2cac59f82ba80bb114c022803d0c4a0c542308b170e9a076400892852635016e00a808880af29d427b80cc80a70f242cc4043876a03b2020c1250121008e006832a803b0d6c076401182460e62006c0e9003a190c18b80430642054c06f800d01e6014c01f80570df61b4436980111a421e4c0204011abd601ec10180110236008a02bc45d0039014e00e804328ae00747d4832102a6003407980df062e010cae686f90da2261c03d82030022046c1e8802381364adc011400d803a010c190800d28ae1be440189871025003600e804328ae0c8400e803f001a0106038807b0fe2016a006c3250642010400e803f0c861bec36986d1062e010c0a98ba700ae1e4c17392232636080c0c8800c808300fc2e687ef0a6500b607b84f71715007618b80430642054c074804100a6019c00e8987040601ec02f8011057e07bc5d883f8803b019c0a9832506420c5c074804100a6017400e8043005a004402b806104061f1402f81ef27e100b603d925702a604ac260802d074a0fd40ff8b57133e0d54102406782a60c94190831701d20104029805d003a1e94260812a80c3015c1a1820305ce0a9494281ae80bb017401f805d067e018402b83430406085c17381ae80bb017402b806196a20d5407c405d840621cc079405792ea0b9c54f40538542054c935801d025501060208239062e0c840b0860b0c1e13fc4ba823125c613ac3de95d4808303a418b804306420c94149829b00820b9c03d8343021a02545b2404181360c8414d804102a64adc43d807b01d2007418b8321237e1f1408683f91026017487c94df214101063a48014803b03a4190801d24ae015c4c38317008201c45d3819080830c8400e925700ae0a6c4c38293062e010c19280610322019c02083ab08ea187a020c04100a5019e2ea84bb234e2cdc07e815100fa019c05e40618642007492b805705260c943d2821509762cdc0c8401d803a01ec18b8ba700c2064200ec05700a60c5c021815301d201ec5d380df003a064403f82030136046c55f407f80be045c15f874c80af0c8418b805709fd0186190877280af08e45d392570321014e190819924ae059a020c153008100d607680d30172496c07b40338a0e000200dc3d7250a25ca00bc02700c1003e12a87530fbe10140a686548003000400786252169003e35b90b2800301ac02a806b0102000435c808080131894288400180fe000485e866b0012005c7f090c90c4e117a004d0bd0cd6113c7f082752192189c6c78973035e00cc004828d1086003c392872b0e521cc44c0801b2186149424090b90c92243c35480348037006c3b8828a806b23243fe80330cd609d409785510d8e014c2828473051602c42c48057006a077406340098012003e7f081af2192189c0078e8a80133f8410c8031035e432431389730e4a260432084c1218e0c9c29b849901ca37248444001a192189c7f0807f12e6025c86684b3218e00040d780a1014e003c39280090ee2006c57690c2814f562425b8030801f003c8644009835e3f84392853700661904864828d1b92212c844800901ca1262050c4b703f5)))) (q (q (ReplayFast.packedGroup 6 0x224481883706b600dc00a81d7130e331c2078a61165e2d2a015c305001500a609386b705ed009600085790051008e00683ff01ed005e4c38014801b105c006400f83fa4dea006c1fd001500160138be28003096400083a3001a2d1c5e180251586008c0028ba501a6331ca1e8089081e2e2c1aa8b53174e0bec9c9887f1292011c5d7400d804600145d2800114ea005c007800d0389003e00083a317de2f0c0128ac301a6261c2078b8b06aa2d4c5d382fb2726220441c800f175d00961e980008047034c1268253158601a453a400581a603bc34d8001074600ac5c58017167e2b0c5f78bc315321f6c0028b7f001b24e40ff40058eaa06f42148005070e0e0c06383e4800b1d5421480b3000a220c1c08e668003000406280230006034c31282ee8003005c15e80030c4a00045d2803103fe00348e684b7164d0006000801704b20f2c53a83bf16fe05bc21583cd01121c243f080d304a61a6c077802d17160094561814303822eea016c25900574c5c0ff402581a603bc000801704b20f2c53a83bf16fe05bc21583cd0112094c0de80b7105a1d2c5d7402384b20004312801701360f3438d95688003096400b802307260002011c259167e0132000c259167e000200bc38901a5000656180890fc2034c126800100d62ebc5a3943d1786068420795d317160444055400f87be1dc45618a99037a3712002c24d03b5000e002800f09ee064400191cd03fd000e00180890046003c0c8800509ee128400b88ef11e6237401280030112001427b800f00460644ade821116a60d3c07a4025804a0f3c1e1809f009100965db808f10762eec012828f00a6036c1fe8b7f034e10ac0b9824d037e16b408580b4804b027c4cc8048802f000c044800509ee003c011819109422eec2478435002e0ab4007800509ee06442508bbb091e000c0448023086a005c5e1934f034e1fd49fb91a51715005e01f80170cca168c9fb4023801e001427b8258801f00142fe800786b600da002c0f900060224312800501da1cfc01387ed002e06440698be30ba61f9c05781a7000e035433a82471ed605b402b83a32601001e39f80d30ada29ec482890111ba23ac5ed815d01c2207406640058006022400280af195a001405780030112064425080070cea08f499d4007800a02bc0c8933f094201ec00380f7081e2b12003c005015e034c0c884a1267e16c406a856d00f61f6c3b88003011218940a181a704a2358420181bd120604f441b80c5165e0884266802f02f900160018089000a06440698007048e035420f81a700f20052003c00501a606442d587530006022402b85ef0af6241448088dd11d6001c00780d50b2e2f6c52981a701c2071c07b400f8cea160423a823d09f602142744007800a034c02b85ef120a23742bd81910006022401b8357018201eca0086a5049656f423581d0800b16ac00180890bfa056c66e8037019a02e435c800e800700b400280d500061cfc076872526aa17f405c8193004a093c003819700ea0d5c06683a300da04a40bc4007800617f4012802d26aa02e4127873f0326001406a87070e4a07b406681370aee1aec4924005805a000c39f80ed01f21f849aa85fd0172064c01285b7032e0334aee93090b821eec0579279037e13ec35c880c800700b406987e10e4a03e42bc8023015e1694001845b08d2119c00280ed0ea6574c00380d50e0e13f453285470ad2235c35a89411471001e0c88475017e383c0ce81cd27ba13ec02b854711a617ba002c46708b603e406985a50af206443128725020a069c53381bf04a22414480890311aa23ac41b8033091e001468781e907fa051c0be8c2d0c06035419f84fd0dc2151a002c48f166e299c48288d50b4a15e4052800703be00142a487bd09fa139c23a80d4800f299c4818837120223ac12881bf0b4a134c96681eb019a053c61680cf01aa205c27e88a50935001612883fd03be169c370854c800700b401e8043000600f401680f901a6008c05785a50af2064439295d3022e001c02b802b0bde301406a890501c211d446a854b187d000e020848f007a075c0168023015e034c07c85790c4a044c08187e10e4a01141da86f901da1d4cae9804b0d6a1aac3448687000a37b479d818f0e06000a002c147084214bc925858b114623ac00289010bdd012e3a985a5225a15a429789511116162a022c0e90079010601e862517fd00f601680f901a6008c05785a5032218943f08725034e299c0df82511202240c47588370066123c8e684cb018a07a40be8c2d01aa13f459a846b00e2139a019c1bf01a616940c88e770b1a035427d8475148630fc02b80eb2a620382011c02d01a603e42bc81910c4a1f8439284a10066132c26385c90b8e069c076820514ce4dfc482890305b624f4499811702fa30b406a8ac507fa008a019c1910942040459b80d30af21c9422d846908ce04fc0e7818b034638240d385a309f603b453395d3120a23542a3402d8fc21c9427b8033032200b42508b3702022ebc01e845b08d2119c09f81cf0316068c70485a309f606045e181172ba6012c6168603176e0e14098854700fa234402888d9043500f63128191175e128426584c7018a168c2e485c7034e2f0c12695d301562e2c9bf82db022e012c6168ac50a320c6c3b6402d8066064401695bd09ee07fa016c35b006e) (q (ReplayFast.packedGroup 5 0x340028001001e02e4556825b262e2adc0048cc719760224563954d0eaa4c341fe943d07460f04ab04009803a022400a800f000a00345569317156e0074044801b158e1d5400080b9130e50941e683fd045e4c3437080091d7e34c417c401d800200140078a450af6004405c924f120a24f40068aad00060d6454e8939156a2a0c60283af01960a5c56386e104661292007c3b5003a0004008800300d235b44cf85eb120a24f404480ed019a003cae986d6803b2cfc1d180691ada267c00e8025004f0d6458840258002096c0148088803b000412d80e9003a09143128011000601a46b6899f0bd6240445e8b3f1c0e1ef4157841b00160c243dd83a30df2022449c824305260a449eb8caf28d608ec1f480bd0cb211ac6818ba925322dea00ec41b001a000405d8b5704b60d645778987167e02241d183bf25322d2200bc0e904c601a420d95a3091a2f52008c0050002168c2d885a5003a005c0088ac6803b00042d88005006e0074011c35b0171007601b83b50039005e0688761076a2b02008c1430559003619a807b000a099c006808900020d3c1aa800f84c601a406080cd167e2c7412b83a3077e03b494c80e0801b00141aa8d6d017100160128089000a003400d800506aa003c00085b3004a0224002800d04a2000caf28903106e075c07680f7165e331c0be400f804a0224002800d081e005a006c33500f500160008251000616ccaf2890d112a1894002800d006e06ec478835b00460072006c025011200e40eb8025011200346638165262e006c3fa80050002094400185b32bca240c4998837120221fc56d9225035e0ff41178011004e1d549c9927b05f61b8475f91be801b0094044801b005900161d1800303ae18940178005001a003c00384ff0062108c01a82fb001500c6012808919f20c140188225242e4a0410e83fa806303b401280890002094400185b32bca240447580d51cf202bc1348c38801f00dc1ad81d702ca0e8c0be818500be003c27f400d8746001401280890002094400185b32bca240c41b81d7262e331c56d83fd004e003407b817d165d009e5c7808d14f100360138939004a02241d18adb07fa331c98b800d0422000412880030b6657944818837120222f448288dd0fce048408a8a6914d629bc539842b037a1d541368d0309ae1c3a006c02501120e8c56d83fd198e4c5c0008251000616ccaf28903106e2e9c17d925b001a29aa013c02500b500362bd8114800b009404486250fda009c0028f6b0036000412880030b66579448088eb0c4a00dc1ad800d015e035452980f6805f00940448241005b2d5c001800104a216ccaf280bb004a) (ReplayFast.packedGroup 4 0x1a001c00516fa001c0058003004e006c59d8bee8007002c0ba800306b22a72001c00b262e000419a8005000600241ac8b028013493c4818933106e240443f825b0fce1d5414c8a29165e496c7338403247a49ec064812d1c420d8c4318861105224b40ab86eb001250ba005c0050016003c0068003000a1c94631400fa62e00049278903126620dc480833504b601a465d8393053602241fe870910fe001400087e700062ecc4c88abd170e0a643aa8e671452037492d86e324f61b0c00f400d811e0222005c005011e0a5c0008335000a000c044800900160f2c00993388017001453840098e1210ac92789031266241449e8875106224043f3857f075e0e2c3a094c305065064361812d00e6197c5fa885710aa20a4496886f02b21bb41b4819b14510016004807b000a189400584150055002e00283b50016022400480370002003c05180ec8017005400283b5001e03b400680bb002200040018009006e0974af289031266240443f84270fce002c1fe84150fd603dc1d1829d0eaa1ab403280e9003a0f8c90d82fb015e4dec2e480190309007638083a306be0e0c9bc80e08017003400780bb000a0ed407680110002000c00480370c4a002c18280f708021fac1d180e901060ccc03b8184801f00240034005800a002401180368013))) (q (ReplayFast.packedGroup 3 0x3b400683c1019a001420780b901ee1d540de809301f1001e00180010892002c00080030fee001c1ec400b8112000c00580010e7e00341e580050349003600184490001002e00083bf0891002600195c70001001e9848000800b4dbc0004003806e0224000873f01da000c0c98209000a03e4ae984ff000e0e8c03a87e501aa1d4c3aa80af004203da003c089006e0824000873f01da13fc0c98331013601b472c807501a9001601b80b901120334000873f01da065c07c4003a6aa000600280f9000200140a440018006168c00380170b4600140008abd0b5216d45d68bb30ec20342001c003000a0a82001c0031272) (q (ReplayFast.packedGroup 1 0x17f431280590002337400140058002000c3f993090199000e00093550002000c39f80ed017216dc07c40038002000c92b80070112002400080030e7e) (ReplayFast.packedGroup 0 0x100760d6c00281870002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33972 : (runProg 6 (evenMask 217) (s33972,get4 s33972 0) p33972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h56 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R Z7260 u108 108),(R u1 Z3 1)⟩,⟨Z713,(R (R Z4815 u26 26) u90 90),Z713,Z713⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3595,(R Z7483 u116 116),(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5005 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),Z6040,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z6702 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7726 u108 108),(R u79 Z344 79)⟩,⟨(R Z1046 u22 22),(R (R Z5222 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,Z6188,Z2096,Z2096⟩,⟨Z3018,(R (R Z6875 u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4313 u26 26) u90 90),(R Z7852 u116 116),(R u79 Z555 79)⟩,⟨Z1344,(R (R Z5519 u26 26) u90 90),Z1344,Z1344⟩,⟨(R Z2263 u36 36),Z6446,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3201,Z7112,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R Z7286 u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z733 15),Z4858,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u86 Z1546 86),Z5858,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2538 113),(R Z6620 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7636 u104 104),(R u1 Z195 1)⟩,⟨Z940,Z5065,Z940,Z940⟩,⟨(R u102 Z1899 102),Z6078,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z6731,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3799,(R (R Z7760 u108 108) u116 116),(R Z401 u104 104)⟩,⟨(R u86 Z1119 86),(R Z5261 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2138,Z6218,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z6916,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z594,Z4634,Z594,Z594⟩,⟨Z1393,(R (R Z5560 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2347,Z6488,Z2347,Z2347⟩,⟨Z3226,(R Z7152 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R Z7350 u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z753 79),Z4900,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),Z5971,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6646 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7666,(R u65 Z239 65)⟩,⟨Z972,(R (R Z5110 u26 26) u90 90),Z972,Z972⟩,⟨(R u102 Z1968 102),Z6118,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2920 49),Z6767,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R Z7808 u108 108),(R u65 Z450 65)⟩,⟨(R Z1176 u88 88),Z5303,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R Z6283 u116 116),Z2154,Z2154⟩,⟨Z3097,(R Z7018 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z634 15),Z4753,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1426,(R (R Z5582 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u102 Z2376 102),Z6534,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),(R Z7170 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R (R Z7389 u108 108) u116 116),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R (R Z4952 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6010 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),(R Z6676 u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u86 Z287 86),Z3724,Z7691,(R u86 Z287 86)⟩,⟨(R u24 Z988 24),(R Z5174 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2016,(R Z6152 u108 108),Z2016,Z2016⟩,⟨Z2965,(R Z6832 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z3993 u26 26) u90 90),(R (R Z7831 u104 104) u116 116),(R Z506 u90 90)⟩,⟨Z1247,Z5456,Z1247,Z1247⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7047,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,Z4776,Z689,Z689⟩,⟨Z1452,(R Z5734 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6556,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7231 u104 104),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R Z7272 u104 104),(R u1 Z8 1)⟩,⟨Z717,(R (R Z4821 u26 26) u90 90),Z717,Z717⟩,⟨(R (R Z1522 u22 22) u26 26),Z5834,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),Z6594,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3604,(R Z7571 u104 104),Z178⟩,⟨(R (R Z886 u22 22) u26 26),Z5030,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6054,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u56 Z2764 56),(R Z6707 u116 116),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u24 Z356 24),Z3762,(R Z7730 u116 116),(R u24 Z356 24)⟩,⟨(R u86 Z1053 86),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,Z6198,Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6879,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z568,(R (R Z4377 u26 26) u90 90),Z568,Z568⟩,⟨Z1355,(R (R Z5526 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2313,Z6456,Z2313,Z2313⟩,⟨Z3209,Z7118,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,(R Z7291 u116 116),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z4881,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5915,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6630 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,Z7642,(R u1 Z207 1)⟩,⟨Z950,Z5071,Z950,Z950⟩,⟨(R u102 Z1906 102),Z6088,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u56 Z2860 56),Z6742,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3816,(R Z7766 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5267,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2142,(R Z6224 u116 116),Z2142,Z2142⟩,⟨Z3079,(R Z6964 u104 104),Z3079,Z3079⟩⟩,⟨⟨Z605,Z4733,Z605,Z605⟩,⟨Z1401,(R (R Z5565 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2352,Z6496,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7156 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R Z7359 u116 116),(R u65 Z71 65)⟩,⟨Z758,Z4910,Z758,Z758⟩,⟨(R Z1657 u88 88),Z5984,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6652 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z258,Z3697,(R (R Z7670 u104 104) u116 116),Z258⟩,⟨(R u24 Z976 24),Z5125,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6130,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2930 49),(R Z6774 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3873,(R Z7819 u104 104),Z460⟩,⟨Z1181,(R (R Z5418 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2158,Z6310,Z2158,Z2158⟩,⟨(R Z3119 u116 116),(R Z7022 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4760,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1430,Z5604,Z1430,Z1430⟩,⟨(R u102 Z2383 102),Z6540,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z7178,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R Z7395 u116 116),(R u65 Z129 65)⟩,⟨(R u79 Z790 79),(R (R Z4966 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6019 u116 116),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2705 49),(R Z6682 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3732,(R Z7700 u108 108),(R u102 (R u86 Z293 86) 102)⟩,⟨Z999,Z5183,Z999,Z999⟩,⟨(R Z2025 u104 104),(R Z6158 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2987 u26 26),Z6842,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4034,(R Z7835 u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1260 u26 26),Z5462,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),Z6410,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z7052,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4780,Z693,Z693⟩,⟨Z1478,Z5739,Z1478,Z1478⟩,⟨Z2465,Z6562,Z2465,Z2465⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7235 u116 116),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7276 u104 104),(R u65 Z19 65)⟩,⟨Z721,Z4827,Z721,Z721⟩,⟨Z1529,(R Z5843 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R Z6603 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3616,(R Z7614 u104 104),(R u100 Z182 100)⟩,⟨(R u86 Z902 86),(R Z5040 u106 106),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R u86 Z2797 86),Z6713,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u24 Z365 24),Z3767,(R (R Z7751 u104 104) u116 116),(R u24 Z365 24)⟩,⟨Z1063,(R (R Z5234 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2125,(R Z6206 u104 104),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6894 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z585,(R (R (R Z4395 u26 26) u90 90) u106 106),Z585,Z585⟩,⟨Z1371,(R (R Z5534 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2319,(R Z6467 u104 104),Z2319,Z2319⟩,⟨Z3216,Z7126,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7327 u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z745 79),(R Z4887 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5956,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6635 u104 104) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z7648,(R u65 Z221 65)⟩,⟨Z961,Z5091,Z961,Z961⟩,⟨Z1923,Z6094,Z1923,Z1923⟩,⟨(R u56 (R u24 Z2866 24) 56),Z6746,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R (R Z7779 u104 104) u116 116),(R u1 Z426 1)⟩,⟨(R u86 Z1127 86),Z5291,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2146,Z6256,Z2146,Z2146⟩,⟨Z3088,Z6981,Z3088,Z3088⟩⟩,⟨⟨(R Z614 u108 108),Z4738,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1411,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1411,Z1411⟩,⟨Z2360,(R Z6508 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3239 63),Z7162,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7374 u116 116),(R u1 Z100 1)⟩,⟨(R u15 Z762 15),(R (R Z4923 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5994,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3707,(R Z7678 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z980,Z5147,Z980,Z980⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6142 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2946 113),Z6778,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3878,(R (R Z7823 u104 104) u108 108),(R Z480 u26 26)⟩,⟨(R u24 Z1190 24),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2191,Z6320,Z2191,Z2191⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7029 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z4764,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1440,Z5648,Z1440,Z1440⟩,⟨Z2390,Z6546,Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7183 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z146,Z3560,Z7466,Z146⟩,⟨(R u79 Z794 79),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1788 u36 36),Z6023,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6688 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3739,(R (R Z7713 u104 104) u108 108),(R u15 Z314 15)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5210,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u56 Z2038 56),Z6164,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2992,Z6861,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4194,(R Z7841 u116 116),(R u15 Z519 15)⟩,⟨Z1280,(R Z5493 u106 106),Z1280,Z1280⟩,⟨Z2246,(R Z6422 u104 104),Z2246,Z2246⟩,⟨Z3177,Z7066,Z3177,Z3177⟩⟩,⟨⟨Z697,Z4800,Z697,Z697⟩,⟨Z1491,(R Z5818 u106 106),Z1491,Z1491⟩,⟨Z2478,Z6568,Z2478,Z2478⟩,⟨(R u127 Z3294 127),(R Z7243 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7280 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),Z4853,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,(R Z5849 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6612 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3632,(R Z7618 u108 108),(R u100 Z186 100)⟩,⟨Z922,Z5052,Z922,Z922⟩,⟨(R Z1893 u38 38),Z6072,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6726 u108 108),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z375,Z3774,Z7755,Z375⟩,⟨(R u86 Z1109 86),Z5245,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2133 u106 106),Z6211,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6901,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z589,(R (R Z4415 u26 26) u90 90),Z589,Z589⟩,⟨Z1388,(R (R Z5538 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2342,(R Z6476 u108 108),Z2342,Z2342⟩,⟨Z3222,(R Z7132 u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R Z7340 u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z749 79),Z4892,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,Z5964,Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6640 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,(R Z7653 u104 104),(R u65 Z232 65)⟩,⟨Z967,(R (R Z5104 u26 26) u90 90),Z967,Z967⟩,⟨(R u102 Z1958 102),Z6102,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z6757 u104 104),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R Z7798 u104 104) u108 108),(R u65 Z441 65)⟩,⟨Z1141,(R Z5296 u106 106),Z1141,Z1141⟩,⟨Z2150,Z6272,Z2150,Z2150⟩,⟨Z3093,(R Z6996 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨(R Z1415 u26 26),(R (R Z5576 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2369 u38 38),(R Z6522 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),(R Z7166 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7383 u108 108),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),(R Z4930 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6002 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6670,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3716,(R Z7685 u116 116),(R u102 Z277 102)⟩,⟨Z984,Z5168,Z984,Z984⟩,⟨Z1990,Z6148,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z6816,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3882,(R (R Z7827 u104 104) u116 116),(R Z484 u26 26)⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5431,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2211,(R Z6330 u108 108),Z2211,Z2211⟩,⟨(R u63 Z3139 63),(R Z7034 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z676,(R (R Z4770 u26 26) u90 90),Z676,Z676⟩,⟨(R Z1444 u90 90),Z5726,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6551 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7187,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3581,(R Z7472 u104 104),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4978 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1798 100),Z6030,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),Z6694,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,(R Z7717 u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5216,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6174,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6867 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4206,(R (R Z7846 u108 108) u116 116),(R u79 Z544 79)⟩,⟨(R Z1286 u90 90),(R (R Z5510 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2254,(R Z6430 u108 108),Z2254,Z2254⟩,⟨Z3196,Z7080,Z3196,Z3196⟩⟩,⟨⟨Z707,Z4811,Z707,Z707⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R Z2503 u108 108),(R Z6576 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3316 u120 120),(R Z7252 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z7265 u104 104),(R u1 Z4 1)⟩,⟨Z714,(R (R Z4818 u26 26) u90 90),Z714,Z714⟩,⟨Z1510,Z5830,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6590 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z175,Z3596,Z7484,Z175⟩,⟨(R u113 (R u65 Z857 65) 113),Z5006,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6042,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2750,(R Z6703 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R Z7727 u116 116),(R u79 Z346 79)⟩,⟨(R Z1048 u22 22),(R (R Z5223 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z6190,Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z6876 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4314 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1345,(R (R Z5520 u26 26) u90 90),Z1345,Z1345⟩,⟨(R Z2264 u36 36),Z6448,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3202,(R Z7113 u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R Z7287 u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z734 15),(R Z4876 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),Z5859,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),Z6622,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R Z7638 u108 108),(R u1 Z200 1)⟩,⟨Z941,(R Z5066 u106 106),Z941,Z941⟩,⟨(R u102 Z1900 102),Z6080,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z6732,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3800,(R Z7762 u108 108),(R (R Z402 u88 88) u104 104)⟩,⟨(R u86 Z1120 86),Z5262,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2139,Z6220,Z2139,Z2139⟩,⟨Z3068,(R Z6929 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4658 u106 106),Z599,Z599⟩,⟨Z1394,(R (R Z5561 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2348,Z6490,Z2348,Z2348⟩,⟨Z3227,(R (R Z7153 u104 104) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7355 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z754 79),Z4904,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),Z5972,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2576 113),(R Z6647 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z244,Z3686,(R Z7667 u104 104),Z244⟩,⟨Z973,(R (R Z5111 u26 26) u90 90),Z973,Z973⟩,⟨(R u102 Z1969 102),Z6124,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2921 49),Z6768,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R (R Z7809 u108 108) u116 116),(R u65 Z452 65)⟩,⟨(R Z1177 u88 88),Z5308,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6284 u116 116),Z2155,Z2155⟩,⟨Z3101,(R (R Z7019 u104 104) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4754 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1427,(R (R Z5583 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2377,Z6536,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z7171 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z7390 u108 108),(R u65 Z126 65)⟩,⟨(R u79 Z787 79),Z4955,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1736 u36 36),(R Z6012 u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z6678 u108 108) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 Z288 102),Z3725,(R Z7692 u108 108),(R u102 Z288 102)⟩,⟨(R u24 Z989 24),(R Z5176 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2019,Z6154,Z2019,Z2019⟩,⟨Z2976,Z6835,Z2976,Z2976⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z3994 u26 26) u90 90),(R Z7832 u104 104),(R Z507 u106 106)⟩,⟨Z1248,(R Z5457 u106 106),Z1248,Z1248⟩,⟨(R Z2236 u108 108),Z6344,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7048 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4777 u106 106),Z690,Z690⟩,⟨Z1469,(R Z5736 u106 106),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7232,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R (R Z7273 u104 104) u108 108),(R u1 Z9 1)⟩,⟨Z718,(R (R Z4822 u26 26) u90 90),Z718,Z718⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5838 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z179,Z3613,(R Z7583 u108 108),Z179⟩,⟨(R Z887 u22 22),Z5031,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6056,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6708 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z357,Z3763,(R Z7731 u116 116),Z357⟩,⟨(R u86 Z1057 86),(R (R Z5229 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,Z6200,Z2109,Z2109⟩,⟨(R u63 Z3031 63),(R Z6881 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,(R (R Z4378 u26 26) u90 90),Z579,Z579⟩,⟨Z1364,(R (R Z5528 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2316,Z6460,Z2316,Z2316⟩,⟨Z3210,(R Z7121 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,Z7292,(R u1 Z39 1)⟩,⟨(R u79 Z742 79),(R Z4883 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5942 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6631 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3647,(R Z7645 u104 104),(R u1 Z211 1)⟩,⟨Z951,Z5072,Z951,Z951⟩,⟨(R u102 Z1907 102),(R Z6090 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u56 Z2862 56),(R Z6743 u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z406,Z3817,(R Z7767 u116 116),Z406⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5285 u106 106),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2143,Z6226,Z2143,Z2143⟩,⟨Z3085,Z6969,Z3085,Z3085⟩⟩,⟨⟨Z608,Z4734,Z608,Z608⟩,⟨Z1402,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1402,Z1402⟩,⟨Z2354,Z6502,Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R Z7157 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7360,Z88⟩,⟨(R u15 Z759 15),Z4913,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5986,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6654 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3699,(R Z7671 u104 104),(R Z268 u22 22)⟩,⟨(R u24 Z977 24),Z5140,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6132,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6775,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z470,Z3874,(R (R Z7820 u104 104) u116 116),Z470⟩,⟨(R u24 Z1187 24),(R (R Z5419 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2159,Z6311,Z2159,Z2159⟩,⟨(R Z3120 u108 108),Z7025,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4761 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1437,Z5606,Z1437,Z1437⟩,⟨Z2384,(R Z6542 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7180,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R Z7396 u116 116),(R u65 Z130 65)⟩,⟨(R u79 Z791 79),(R (R Z4967 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,(R Z6020 u116 116),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6684 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R Z7705 u104 104),(R u15 Z305 15)⟩,⟨Z1004,Z5186,Z1004,Z1004⟩,⟨(R Z2027 u104 104),(R Z6159 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u26 26),(R Z6843 u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4066 u26 26) u90 90),(R Z7836 u108 108),(R (R Z511 u90 90) u106 106)⟩,⟨Z1273,Z5463,Z1273,Z1273⟩,⟨Z2241,Z6411,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7058,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4782,Z694,Z694⟩,⟨Z1479,Z5746,Z1479,Z1479⟩,⟨Z2475,Z6564,Z2475,Z2475⟩,⟨(R u63 Z3274 63),Z7236,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7277 u104 104),(R u65 Z20 65)⟩,⟨Z722,(R Z4831 u106 106),Z722,Z722⟩,⟨Z1530,(R Z5845 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R Z6604 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3618,(R (R Z7615 u104 104) u116 116),(R u100 Z183 100)⟩,⟨(R u86 Z903 86),Z5043,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1887,Z6066,Z1887,Z1887⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6715,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z366,Z3769,(R Z7752 u104 104),Z366⟩,⟨Z1075,Z5236,Z1075,Z1075⟩,⟨Z2128,(R Z6207 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z6898 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R (R Z4406 u26 26) u90 90),Z586,Z586⟩,⟨Z1375,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1375,Z1375⟩,⟨Z2326,(R Z6468 u104 104),Z2326,Z2326⟩,⟨Z3218,Z7127,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z7333,(R u1 Z43 1)⟩,⟨(R u79 Z746 79),(R Z4888 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5960,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,(R Z7649 u116 116),(R u65 Z225 65)⟩,⟨Z964,Z5101,Z964,Z964⟩,⟨(R u102 Z1955 102),Z6096,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 Z2870 56),Z6748,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7780 u104 104),(R u65 Z434 65)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5292 u106 106),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2147,Z6260,Z2147,Z2147⟩,⟨Z3089,(R Z6985 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z615 u108 108),Z4740,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1412,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1412,Z1412⟩,⟨Z2361,Z6510,Z2361,Z2361⟩,⟨(R u63 Z3240 63),(R Z7163 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R (R Z7378 u104 104) u108 108),(R u1 Z101 1)⟩,⟨(R u15 Z763 15),Z4924,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6663 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3708,(R (R Z7679 u108 108) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z981 24),(R Z5165 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1977,(R Z6143 u104 104),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6790 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z3879,(R (R (R Z7824 u104 104) u108 108) u116 116),Z481⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5427 u26 26) u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2203,(R Z6322 u104 104),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7030 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4766,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1441 u90 90),(R Z5656 u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u102 Z2394 102),Z6547,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z7184,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z152,Z3572,(R (R Z7469 u104 104) u108 108),Z152⟩,⟨Z810,(R (R Z4973 u26 26) u90 90),Z810,Z810⟩,⟨(R Z1789 u36 36),Z6024,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6690 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R Z7714 u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5211,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2039,Z6166,Z2039,Z2039⟩,⟨Z3002,(R (R Z6864 u104 104) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4197 u26 26) u90 90),(R (R Z7843 u108 108) u116 116),(R u15 Z531 15)⟩,⟨(R Z1282 u90 90),Z5499,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,(R Z6423 u104 104),Z2248,Z2248⟩,⟨Z3182,Z7067,Z3182,Z3182⟩⟩,⟨⟨Z702,Z4802,Z702,Z702⟩,⟨Z1494,(R Z5819 u106 106),Z1494,Z1494⟩,⟨Z2479,Z6572,Z2479,Z2479⟩,⟨(R u127 Z3296 127),Z7244,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R Z7283 u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4854,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1540 86),Z5853,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3633,(R Z7623 u108 108),(R u100 Z187 100)⟩,⟨Z934,Z5058,Z934,Z934⟩,⟨(R Z1894 u38 38),(R Z6074 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6727,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨Z380,Z3793,(R Z7756 u116 116),Z380⟩,⟨(R u86 Z1110 86),Z5247,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2134 u106 106),Z6212,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6905,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z590,(R (R Z4416 u26 26) u90 90),Z590,Z590⟩,⟨Z1389,(R (R Z5540 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2343,(R Z6483 u116 116),Z2343,Z2343⟩,⟨Z3223,Z7133,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7341,(R u65 Z63 65)⟩,⟨(R u79 Z750 79),Z4894,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1644,Z5967,Z1644,Z1644⟩,⟨(R u113 Z2572 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,Z7659,(R u65 Z233 65)⟩,⟨Z969,(R (R Z5107 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1959 102),Z6104,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z6759 u108 108),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R Z7799 u104 104),(R u65 Z446 65)⟩,⟨Z1142,(R Z5297 u106 106),Z1142,Z1142⟩,⟨Z2151,(R Z6276 u108 108),Z2151,Z2151⟩,⟨Z3094,Z7000,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z620 15),Z4747,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1418 u26 26),(R (R Z5577 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2370 u38 38),(R Z6524 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3249 127),(R Z7167 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R Z7385 u116 116),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4931,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,(R Z6003 u104 104),Z1712,Z1712⟩,⟨(R u56 Z2652 56),Z6672,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3718,(R Z7686 u116 116),(R u86 Z281 86)⟩,⟨Z985,Z5170,Z985,Z985⟩,⟨Z2001,(R Z6149 u108 108),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z6822 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3883,(R Z7828 u104 104),(R Z485 u26 26)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5432,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2212,Z6334,Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z7036,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,Z4771,Z682,Z682⟩,⟨Z1445,Z5727,Z1445,Z1445⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6552 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7199 u116 116),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3585,Z7477,(R Z166 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4980,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),Z6032,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,(R Z7723 u108 108),(R u79 Z340 79)⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6869 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4210,(R (R Z7847 u108 108) u116 116),(R u79 Z545 79)⟩,⟨Z1287,(R (R Z5513 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2255,Z6434,Z2255,Z2255⟩,⟨Z3197,Z7107,Z3197,Z3197⟩⟩,⟨⟨Z708,Z4812,Z708,Z708⟩,⟨Z1499,Z5824,Z1499,Z1499⟩,⟨(R Z2504 u104 104),Z6580,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,Z7253,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R Z7267 u108 108),(R u1 Z5 1)⟩,⟨Z715,(R (R (R Z4819 u26 26) u90 90) u106 106),Z715,Z715⟩,⟨Z1516,Z5831,Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6591 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3598,(R Z7486 u116 116),(R u100 Z176 100)⟩,⟨Z864,Z5008,Z864,Z864⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6044,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2753,(R Z6704 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z349,Z3760,Z7728,Z349⟩,⟨(R u86 Z1051 86),(R (R Z5224 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2105,Z6194,Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R Z6877 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4315 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1349,(R (R Z5521 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3203,(R Z7115 u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z7289,(R u1 Z36 1)⟩,⟨(R u15 Z735 15),Z4877,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨Z2541,Z6624,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z7639,(R u1 Z201 1)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨(R u102 Z1901 102),(R Z6082 u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z6737,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3810,(R Z7763 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u86 Z1121 86),Z5264,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2140,(R Z6222 u116 116),Z2140,Z2140⟩,⟨Z3071,Z6930,Z3071,Z3071⟩⟩,⟨⟨Z602,Z4678,Z602,Z602⟩,⟨Z1399,(R (R Z5562 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2349,Z6492,Z2349,Z2349⟩,⟨Z3228,(R Z7154 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7356,(R u65 Z69 65)⟩,⟨(R u79 Z755 79),(R (R Z4907 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1655,Z5980,Z1655,Z1655⟩,⟨(R u113 Z2577 113),(R Z6648 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z247,Z3688,(R (R Z7668 u104 104) u108 108),Z247⟩,⟨Z974,(R (R Z5113 u26 26) u90 90),Z974,Z974⟩,⟨(R u102 Z1970 102),Z6126,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2927 49),Z6769,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,Z3866,(R Z7815 u116 116),Z455⟩,⟨(R Z1179 u88 88),Z5309,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z6292,Z2156,Z2156⟩,⟨Z3110,(R Z7020 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4756,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1428,(R (R Z5586 u26 26) u90 90),Z1428,Z1428⟩,⟨Z2378,Z6538,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z7176,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R Z7391 u108 108),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),(R Z4959 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),Z6016,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,(R (R Z6679 u108 108) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3726,Z7693,(R u102 (R u86 Z289 86) 102)⟩,⟨Z990,(R Z5177 u106 106),Z990,Z990⟩,⟨Z2022,Z6155,Z2022,Z2022⟩,⟨Z2977,(R Z6836 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z3995 u26 26) u90 90),(R Z7833 u108 108),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1256 u26 26),Z5458,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2237 u108 108),Z6346,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z7049,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4778,Z691,Z691⟩,⟨Z1470,(R Z5737 u106 106),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6559 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7233 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7274 u104 104),(R u1 Z12 1)⟩,⟨Z719,(R (R Z4824 u26 26) u90 90),Z719,Z719⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5839 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3614,(R Z7590 u104 104),(R u100 Z180 100)⟩,⟨(R Z888 u26 26),(R Z5037 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6058,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u86 Z2788 86),Z6710,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u24 Z359 24),Z3764,Z7732,(R u24 Z359 24)⟩,⟨(R u86 Z1058 86),(R (R Z5231 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,Z6202,Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z6882 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z580,(R (R Z4379 u26 26) u90 90),Z580,Z580⟩,⟨Z1366,(R (R Z5530 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2317,Z6464,Z2317,Z2317⟩,⟨Z3212,(R Z7123 u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R Z7304 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R Z4884 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5943 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6632 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3649,Z7646,(R u1 Z212 1)⟩,⟨Z952,(R (R Z5088 u26 26) u90 90),Z952,Z952⟩,⟨Z1911,(R Z6091 u116 116),Z1911,Z1911⟩,⟨(R u56 (R u24 Z2863 24) 56),Z6744,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z7768,(R u1 Z414 1)⟩,⟨(R (R u86 Z1125 86) u88 88),Z5288,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2144,Z6230,Z2144,Z2144⟩,⟨Z3086,Z6972,Z3086,Z3086⟩⟩,⟨⟨Z612,Z4736,Z612,Z612⟩,⟨Z1403,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1403,Z1403⟩,⟨Z2355,(R Z6506 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R Z7158 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7361,(R u1 Z91 1)⟩,⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5990,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6655 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3701,(R Z7672 u104 104),(R Z269 u38 38)⟩,⟨Z978,(R Z5141 u106 106),Z978,Z978⟩,⟨(R (R u102 Z1974 102) u104 104),Z6138,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6776 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z3875,(R Z7821 u104 104),Z472⟩,⟨(R u24 Z1188 24),(R (R Z5420 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2162,Z6312,Z2162,Z2162⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7027 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4762,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1438,(R Z5632 u106 106),Z1438,Z1438⟩,⟨(R u102 Z2388 102),(R Z6543 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3258 127),(R Z7181 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3557,(R Z7431 u116 116),Z139⟩,⟨(R u79 Z792 79),(R (R Z4968 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1786 u36 36),Z6021,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6685 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,(R Z7707 u108 108),(R u15 Z308 15)⟩,⟨Z1010,Z5189,Z1010,Z1010⟩,⟨(R Z2028 u104 104),(R Z6160 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u26 26),(R Z6845 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z512,Z4122,Z7839,Z512⟩,⟨Z1274,(R Z5490 u106 106),Z1274,Z1274⟩,⟨Z2243,Z6412,Z2243,Z2243⟩,⟨(R u127 Z3166 127),(R Z7063 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4783,Z695,Z695⟩,⟨Z1480,Z5748,Z1480,Z1480⟩,⟨Z2476,Z6565,Z2476,Z2476⟩,⟨(R u127 Z3291 127),Z7237,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7278 u108 108),(R u65 Z21 65)⟩,⟨Z723,Z4836,Z723,Z723⟩,⟨(R u86 Z1534 86),(R Z5846 u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z184,Z3619,(R Z7616 u104 104),Z184⟩,⟨(R Z914 u90 90),Z5045,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1891,Z6068,Z1891,Z1891⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6719,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u24 Z369 24),Z3771,(R Z7753 u104 104),(R u24 Z369 24)⟩,⟨(R u86 Z1107 86),Z5239,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2130 u106 106),(R Z6208 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6899,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z587,(R (R Z4413 u26 26) u90 90),Z587,Z587⟩,⟨Z1376,(R (R Z5536 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2330,Z6472,Z2330,Z2330⟩,⟨Z3220,(R Z7130 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R Z7336 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z747 79),Z4889,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6638 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z7650,(R u65 Z226 65)⟩,⟨Z965,(R (R Z5102 u26 26) u90 90),Z965,Z965⟩,⟨(R u102 Z1956 102),Z6098,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2871 56),Z6752,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7787 u108 108),(R u65 Z437 65)⟩,⟨Z1129,(R Z5293 u106 106),Z1129,Z1129⟩,⟨Z2148,(R Z6266 u104 104),Z2148,Z2148⟩,⟨Z3091,Z6988,Z3091,Z3091⟩⟩,⟨⟨(R Z616 u108 108),Z4743,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1413,(R (R Z5572 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2364,(R Z6514 u108 108),Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R (R Z7380 u104 104) u116 116),(R u1 Z102 1)⟩,⟨(R u15 Z764 15),Z4926,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5998,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6664 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3710,(R Z7680 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z982 24),Z5166,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1978,(R Z6144 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z6791,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3880,(R (R Z7825 u104 104) u108 108),(R Z482 u26 26)⟩,⟨(R u56 (R u24 Z1192 24) 56),(R (R Z5429 u26 26) u90 90),(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨Z2204,(R Z6323 u104 104),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7031 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4767,Z669,Z669⟩,⟨(R Z1442 u90 90),(R Z5689 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2397 u106 106),Z6548,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3263 127),(R Z7185 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3575,(R Z7470 u104 104),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4975 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1796 100),Z6026,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R Z6691 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R (R Z7715 u104 104) u116 116),(R u79 Z331 79)⟩,⟨(R Z1020 u116 116),Z5214,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u56 Z2040 56),Z6168,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3012 u106 106),(R Z6865 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4198 u26 26) u90 90),(R Z7844 u108 108),(R u79 Z539 79)⟩,⟨(R Z1283 u90 90),Z5502,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2249,(R Z6424 u104 104),Z2249,Z2249⟩,⟨Z3194,(R Z7075 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z703,(R Z4806 u106 106),Z703,Z703⟩,⟨Z1495,(R Z5821 u106 106),Z1495,Z1495⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6574 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R Z7245 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R (R Z7284 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),Z4855,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1541 86),Z5855,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2536 113),(R Z6618 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z188,Z3635,(R (R Z7624 u108 108) u116 116),Z188⟩,⟨Z935,(R (R Z5059 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1896 u38 38),(R Z6075 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6728 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3794,Z7758,Z390⟩,⟨(R u86 Z1111 86),Z5257,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2135,(R Z6214 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6912 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z591,(R (R Z4419 u26 26) u90 90),Z591,Z591⟩,⟨Z1390,(R (R Z5541 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2344,(R Z6484 u116 116),Z2344,Z2344⟩,⟨Z3224,(R Z7134 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7342,(R u65 Z64 65)⟩,⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,Z5968,Z1645,Z1645⟩,⟨(R u113 Z2573 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R Z7660 u104 104),(R u65 Z237 65)⟩,⟨Z970,(R (R (R Z5108 u26 26) u90 90) u106 106),Z970,Z970⟩,⟨(R u102 Z1960 102),Z6110,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2912,Z6760,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R (R Z7800 u104 104) u116 116),(R u65 Z447 65)⟩,⟨Z1167,Z5299,Z1167,Z1167⟩,⟨Z2152,Z6280,Z2152,Z2152⟩,⟨Z3095,Z7007,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1420 u26 26),(R (R Z5579 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2371,Z6526,Z2371,Z2371⟩,⟨(R u127 Z3250 127),Z7168,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,Z7387,(R u65 Z116 65)⟩,⟨(R u15 Z768 15),Z4933,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6004 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2654 56),(R Z6674 u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u102 Z282 102),Z3719,Z7687,(R u102 Z282 102)⟩,⟨Z986,(R Z5172 u106 106),Z986,Z986⟩,⟨Z2002,(R Z6150 u108 108),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6826 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,Z3885,(R Z7829 u104 104),Z486⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5443,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2214,(R Z6338 u116 116),Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z7042,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,Z4772,Z683,Z683⟩,⟨(R Z1446 u90 90),(R Z5732 u106 106),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6554,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7220 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3587,(R Z7479 u108 108),(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4987,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1800 100),Z6034,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z6697,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3749,(R (R Z7724 u108 108) u116 116),(R u79 Z341 79)⟩,⟨(R Z1044 u22 22),Z5220,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2084,Z6184,Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u106 106),Z6872,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4238,(R Z7848 u108 108),(R u79 Z550 79)⟩,⟨Z1341,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1341,Z1341⟩,⟨Z2258,(R Z6438 u116 116),Z2258,Z2258⟩,⟨Z3198,Z7108,Z3198,Z3198⟩⟩,⟨⟨Z709,(R (R Z4813 u26 26) u90 90),Z709,Z709⟩,⟨Z1500,Z5826,Z1500,Z1500⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6582 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3318,(R Z7254 u116 116),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7269 u116 116),(R u1 Z7 1)⟩,⟨Z716,(R (R Z4820 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1521 u22 22) u26 26),Z5833,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6592 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3602,Z7488,(R u100 Z177 100)⟩,⟨(R (R Z885 u22 22) u26 26),Z5010,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6052,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u56 Z2755 56),(R Z6706 u116 116),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z353,Z3761,Z7729,Z353⟩,⟨(R u86 Z1052 86),(R (R Z5227 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2107,Z6196,Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6878 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,(R (R Z4370 u26 26) u90 90),Z565,Z565⟩,⟨Z1351,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1351,Z1351⟩,⟨Z2300,Z6454,Z2300,Z2300⟩,⟨Z3208,Z7117,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R Z7290 u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z737 15),Z4878,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5865,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6628,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R Z7640 u116 116),(R u1 Z206 1)⟩,⟨Z949,Z5069,Z949,Z949⟩,⟨(R u102 Z1905 102),(R Z6084 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2855 u120 120),Z6738,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3813,Z7765,(R (R Z404 u88 88) u104 104)⟩,⟨(R u86 Z1122 86),Z5266,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2141,(R Z6223 u116 116),Z2141,Z2141⟩,⟨Z3073,Z6944,Z3073,Z3073⟩⟩,⟨⟨Z603,Z4694,Z603,Z603⟩,⟨Z1400,(R (R Z5564 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2351,Z6494,Z2351,Z2351⟩,⟨Z3229,(R (R Z7155 u104 104) u116 116),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7357 u108 108),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),Z4908,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),Z5983,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z6651 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z249,Z3691,(R Z7669 u104 104),Z249⟩,⟨(R u24 Z975 24),(R (R Z5114 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6128,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2929 49),(R Z6772 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3868,(R (R Z7818 u104 104) u108 108),Z459⟩,⟨(R Z1180 u88 88),Z5312,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2157,Z6306,Z2157,Z2157⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7021 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4757,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1429,Z5602,Z1429,Z1429⟩,⟨(R u102 Z2382 102),Z6539,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),Z7177,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R Z7392 u116 116),(R u65 Z128 65)⟩,⟨(R u79 Z789 79),Z4964,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6018 u116 116),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2701 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3729,Z7696,(R u86 Z290 86)⟩,⟨Z998,Z5179,Z998,Z998⟩,⟨(R Z2024 u104 104),Z6156,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,Z6837,Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4018,(R (R Z7834 u108 108) u116 116),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1259 u26 26),Z5460,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2238 u108 108),Z6404,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7050 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4779,Z692,Z692⟩,⟨Z1471,Z5738,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6560 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7234,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R (R Z7275 u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z720,(R (R Z4825 u26 26) u90 90),Z720,Z720⟩,⟨(R u86 Z1528 86),(R Z5841 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R Z6602 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z181,Z3615,(R Z7612 u104 104),Z181⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5038 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6712,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z360,Z3765,(R (R Z7749 u104 104) u108 108),Z360⟩,⟨(R u86 Z1059 86),(R (R Z5233 u26 26) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2122,Z6204,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6883,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z581,(R (R Z4380 u26 26) u90 90),Z581,Z581⟩,⟨Z1369,(R (R Z5531 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2318,(R Z6465 u104 104),Z2318,Z2318⟩,⟨Z3215,(R Z7125 u116 116),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,Z7305,(R u1 Z41 1)⟩,⟨(R u79 Z744 79),(R Z4885 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5954,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6634 u104 104) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,(R Z7647 u108 108),(R u1 Z213 1)⟩,⟨Z960,Z5090,Z960,Z960⟩,⟨Z1917,(R Z6092 u116 116),Z1917,Z1917⟩,⟨(R u56 Z2865 56),(R Z6745 u116 116),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R (R Z7777 u104 104) u108 108),(R u1 Z415 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5290,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨Z3087,(R Z6975 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4737 u26 26) u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1404,(R (R (R Z5568 u26 26) u90 90) u106 106),Z1404,Z1404⟩,⟨Z2358,(R Z6507 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R Z7363 u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z761 15),Z4922,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6656 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3703,Z7677,(R (R Z270 u22 22) u38 38)⟩,⟨Z979,Z5143,Z979,Z979⟩,⟨(R u102 Z1975 102),Z6140,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),Z6777,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z477,Z3876,(R Z7822 u104 104),Z477⟩,⟨(R u56 (R u24 Z1189 24) 56),(R (R Z5423 u26 26) u90 90),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7028 u108 108) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4763,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1439,Z5643,Z1439,Z1439⟩,⟨(R u102 Z2389 102),(R Z6544 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3259 127),Z7182,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7464,Z141⟩,⟨(R u79 Z793 79),(R (R Z4971 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1787 u36 36),Z6022,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6686 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3737,Z7708,(R u15 Z309 15)⟩,⟨(R Z1017 u88 88),(R (R Z5208 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨(R Z2991 u26 26),Z6854,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4174,(R Z7840 u116 116),(R u15 Z518 15)⟩,⟨Z1277,(R Z5492 u106 106),Z1277,Z1277⟩,⟨Z2245,Z6416,Z2245,Z2245⟩,⟨Z3175,(R Z7065 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z696,(R (R Z4799 u26 26) u90 90),Z696,Z696⟩,⟨Z1490,(R Z5817 u106 106),Z1490,Z1490⟩,⟨Z2477,Z6566,Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R Z7241 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7279,(R u65 Z22 65)⟩,⟨(R u15 Z726 15),(R Z4852 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1535 86),(R Z5848 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),(R Z6610 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3620,(R Z7617 u104 104),(R u100 Z185 100)⟩,⟨Z917,Z5047,Z917,Z917⟩,⟨(R Z1892 u38 38),Z6070,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),Z3773,(R Z7754 u108 108),(R u24 Z372 24)⟩,⟨(R u86 Z1108 86),Z5243,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2131 u106 106),Z6210,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6900,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z588,(R (R Z4414 u26 26) u90 90),Z588,Z588⟩,⟨Z1382,(R (R Z5537 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2338,(R Z6474 u108 108),Z2338,Z2338⟩,⟨Z3221,Z7131,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R Z7338 u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z748 79),Z4890,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u24 Z1617 24),Z5963,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2550 49),(R Z6639 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3666,Z7651,(R u65 Z227 65)⟩,⟨Z966,(R (R Z5103 u26 26) u90 90),Z966,Z966⟩,⟨(R u102 Z1957 102),Z6100,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z6753,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R (R Z7788 u108 108) u116 116),(R u65 Z440 65)⟩,⟨(R u24 Z1130 24),(R Z5294 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2149,(R Z6268 u104 104),Z2149,Z2149⟩,⟨Z3092,Z6990,Z3092,Z3092⟩⟩,⟨⟨(R Z617 u108 108),(R Z4744 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1414,(R (R Z5573 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2367,Z6518,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z7165 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R Z7381 u104 104),(R u1 Z103 1)⟩,⟨(R u15 Z765 15),Z4929,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6668,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3713,(R Z7681 u108 108),Z275⟩,⟨(R u24 Z983 24),Z5167,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1989,Z6146,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z6813 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3881,(R (R Z7826 u104 104) u108 108),(R Z483 u26 26)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5430 u26 26) u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨(R u63 Z3138 63),Z7032,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z671,Z4769,Z671,Z671⟩,⟨(R Z1443 u90 90),Z5694,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,(R Z6550 u108 108),Z2401,Z2401⟩,⟨Z3264,Z7186,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3578,(R (R Z7471 u104 104) u116 116),(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4977 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1797 100),Z6028,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),(R Z6692 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,(R Z7716 u104 104),(R u79 Z334 79)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5215 u106 106),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u56 Z2050 56),Z6172,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3013 u90 90),(R (R Z6866 u104 104) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4199 u26 26) u90 90),(R Z7845 u108 108),(R u79 Z543 79)⟩,⟨(R Z1285 u90 90),(R (R Z5509 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,⟨Z3195,(R Z7079 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z704,Z4807,Z704,Z704⟩,⟨Z1496,(R Z5822 u106 106),Z1496,Z1496⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6575 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),Z7251,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,(R Z7285 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4857,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1542,Z5856,Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R Z6619 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z194,Z3637,(R Z7631 u116 116),Z194⟩,⟨Z939,Z5062,Z939,Z939⟩,⟨Z1897,(R Z6076 u104 104),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6729,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3797,(R Z7759 u108 108),(R Z400 u88 88)⟩,⟨(R u86 Z1112 86),Z5260,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2137,(R Z6216 u108 108),Z2137,Z2137⟩,⟨(R u127 Z3062 127),(R Z6914 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,(R Z4622 u106 106),Z593,Z593⟩,⟨Z1392,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1392,Z1392⟩,⟨Z2345,Z6486,Z2345,Z2345⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7346 u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z752 79),Z4899,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1651,Z5970,Z1651,Z1651⟩,⟨(R u113 Z2574 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3682,(R Z7664 u116 116),(R u65 Z238 65)⟩,⟨(R u24 Z971 24),(R (R Z5109 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1967 102),Z6112,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2917 49),(R Z6761 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R Z7801 u104 104),(R u65 Z449 65)⟩,⟨Z1168,Z5301,Z1168,Z1168⟩,⟨Z2153,(R Z6282 u116 116),Z2153,Z2153⟩,⟨Z3096,(R (R Z7017 u104 104) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z4751,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1425,(R (R Z5580 u26 26) u90 90),Z1425,Z1425⟩,⟨(R Z2372 u38 38),Z6530,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7388 u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),Z4935,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6008,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2658 56),(R Z6675 u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3722,(R Z7690 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z987 24),(R Z5173 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2015,(R Z6151 u108 108),Z2015,Z2015⟩,⟨Z2961,Z6827,Z2961,Z2961⟩⟩,⟨⟨Z496,Z3886,(R (R Z7830 u104 104) u116 116),Z496⟩,⟨Z1235,Z5453,Z1235,Z1235⟩,⟨Z2229,(R Z6340 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7043,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,Z4773,Z688,Z688⟩,⟨Z1447,(R Z5733 u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6555,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7222 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z173,Z3589,(R Z7481 u108 108),Z173⟩,⟨(R u113 (R u65 Z853 65) 113),Z4989,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z6036,Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R Z7725 u108 108),(R u79 Z343 79)⟩,⟨(R Z1045 u22 22),Z5221,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,Z6186,Z2095,Z2095⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6874 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4250,(R Z7849 u116 116),(R u79 Z551 79)⟩,⟨Z1343,(R (R Z5517 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2261,(R Z6440 u116 116),Z2261,Z2261⟩,⟨Z3200,(R Z7111 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z710,(R (R Z4814 u26 26) u90 90),Z710,Z710⟩,⟨Z1503,Z5827,Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z6584 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7258 u104 104),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33972 ok33972)
