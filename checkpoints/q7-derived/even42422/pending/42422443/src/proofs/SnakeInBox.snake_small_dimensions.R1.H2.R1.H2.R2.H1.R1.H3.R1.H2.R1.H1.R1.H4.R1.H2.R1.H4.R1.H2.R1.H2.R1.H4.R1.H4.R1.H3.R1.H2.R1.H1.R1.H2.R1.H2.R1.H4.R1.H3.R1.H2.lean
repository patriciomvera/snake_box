import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 7453376426261984362564) (lf 57349)) (node (lf 4362346525) (lf 8043735258429244735504) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 8265069188806141919290) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930661) (lf 8117233999950018412552) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3277149) (lf 13624270987) (lf 13624270987)) (node (lf 15906349197) (lf 8855419023669752184856) (lf 15906349197) (lf 15906349197)) (node (lf 8929206034056095482002) (lf 8855401038958056620110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 9298140883638609985564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817037) (lf 1004413777510744084) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1117024662070427760) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 1080983764853276712) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 14966882372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 8707709977384637136946) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3326269) (lf 9003056050843736145988) (lf 872488965)) (node (lf 352291) (lf 8264843990133075312664) (lf 352291) (lf 352291)) (node (lf 12249052438445024641036) (lf 136347495530560) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211047) (lf 9002812823478508863496) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3211625) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 1008892084880736284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 8855446081551400173658) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 8707745985290935238668) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 4295295011) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 837769590141796392) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995575837) (lf 1004413778987139114) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658288700) (lf 9002956945263654748180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 963865983540789294) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 14966931530) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 103366441533496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 120960372670546) (lf 13355835527)) (node (lf 126455515504774) (lf 8855220865286147522584) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695889) (lf 1008926169741606976) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 837755297698627612) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 14966390792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 95662008434734) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1135009369000722472) (lf 67624059232307) (lf 67624059232307)) (node (lf 9298167940976811344028) (lf 11946156082) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9335178535360133824700) (lf 8560136018197622521894) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 783705505100316688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 8855274924974350483510) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 15571083368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 9002956965054864048184) (lf 3178773) (lf 3178773)))) (node (node (node (lf 84122371432583) (lf 3277139) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 981868287690801176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 1117009263874179148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 7231790286609372577804) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 1466517) (lf 963856087936237596) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357895706) (lf 12818939916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 7453286327881157722132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349909) (lf 131954482479168) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 138546787221544) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 909830485197799484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 8117414162626811232298) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 9297996761853464100880) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 8855419040162426601526) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 6272523563778688778248) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 7748524327043827548220) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 9002920942854914785348) (lf 90119)) (node (lf 6509830169) (lf 8265123208911926280208) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630988) (lf 7231871349203642138632) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468971) (lf 9298167903037351002136) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 9298167932724164952142) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306045013) (lf 8560117989505461846028) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 9298275991627431346204) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 990873288258060308) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 8707745989688981749780) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 684626312492679184) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1117015860944044072) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 108863597101106) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 129755660517446) (lf 4630618117)) (node (lf 30239724199943) (lf 783709901133512728) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556295) (lf 1080977167783411776) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 8117396129536604045320) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 6862972507520915324956) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206597) (lf 9150666047623862812768) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8117477196528920117260) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 116553870016547) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 954863182198259752) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890978005) (lf 11409285162) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 134150351650836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 79169132494864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565911115702338) (lf 1116988373153087534) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927719) (lf 1099000918181838922) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 9002857885863061717048) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 9003002015344788996178) (lf 7305658333200028598407)) (node (lf 2751782921) (lf 7822239225953552613400) (lf 2751782921) (lf 2751782921)) (node (lf 1974497) (lf 1080987063388209216) (lf 1974497) (lf 1974497)) (node (lf 8657969261) (lf 115457848393736) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892968591) (lf 3309941) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 9150422815860589019164) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 860268902083624972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 7231871355800711905300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 107214866481210) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 117653516058664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 882810542673657912) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 115459861659686) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 8043564121643404345360) (lf 270363) (lf 270363)) (node (lf 14430036103) (lf 1008906378532094006) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 16376127604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 134152767569976) (lf 3293461) (lf 3293461)))) (node (node (node (lf 83572548509830) (lf 3424597) (lf 83572548509830) (lf 83572548509830)) (node (lf 12550758539) (lf 1134990677303099416) (lf 12550758539) (lf 12550758539)) (node (lf 118211795902611) (lf 1008926169741606988) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 81373255860236) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 16443220153) (lf 1116978477548535836) (lf 16443220153) (lf 16443220153)) (node (lf 138003542139083) (lf 1062954524816015372) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 6936804515414115024916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720660063086346376) (lf 138551552344128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1423205656064114716) (lf 1135020364117164072) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15101304993) (lf 12617244732) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 8707755008982864412714) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 963849490866372624) (lf 1269903) (lf 1269903)) (node (lf 58829040082955) (lf 102259682181178) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8117477222917199183932) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 120959433146436) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 9150666003643397701648) (lf 10805813401) (lf 10805813401)) (node (lf 59929625469003) (lf 9298239979323086733370) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 7231889363602151653384) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42332338626565) (lf 3539297) (lf 42332338626565) (lf 42332338626565)) (node (lf 91277957943849737030778894) (lf 819740897712603164) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 9150566961834990714964) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 103363488743436) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187332) (lf 107212853215260) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968320663) (lf 95662612267048) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 111060607123476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1135043453861691432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 13289119814) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 120958225186866) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8707809069770579001418) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 83567984312344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339913230) (lf 981901273039798336) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 103363220307976) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3309933) (lf 5301739535) (lf 5301739535)) (node (lf 4362412049) (lf 8855220867485170778140) (lf 4362412049) (lf 4362412049)) (node (lf 1098999269653364932) (lf 1564767) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 9002956940865608237068) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 119859854393384) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 1135007169977434152) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 1062972119015325738) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 9003056024455457079316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 963849490866176016) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 9150512897748741242926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 990907373118521426) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 129757942218856) (lf 13745036271621)) (node (lf 57727112241161) (lf 9297978751853001097240) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406352) (lf 1135039055815114816) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 129751499767816) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973577) (lf 3424633) (lf 1140973577) (lf 1140973577)) (node (lf 102816619585683) (lf 954848888547180572) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 860288693293219852) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 7305676346494193844244) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 13086851136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 136347495432232) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 12819300408) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8560280133385698639910) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 9297942718657935556624) (lf 221207) (lf 221207)) (node (lf 1908935) (lf 981884780365316150) (lf 1908935) (lf 1908935)) (node (lf 13282196222757368004648) (lf 1062972122370768988) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490073) (lf 8707908139066776682552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885804043) (lf 3490135) (lf 2885804043) (lf 2885804043)) (node (lf 1053944579064422538) (lf 1080947480969445400) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 1080987063388209228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9002677717688710758412) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 2007229) (lf 8265096193911231774748) (lf 2007229) (lf 2007229)) (node (lf 120410684874907) (lf 860280997248581652) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 9002839851673342902292) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635262088) (lf 1080980466318344227) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091067) (lf 1080980466318344232) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 1062972120223285308) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 134151828045866) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 1116971880478670864) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1008908577555349562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 120958896275516) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 8560280149878373056580) (lf 1204363)) (node (lf 15100813465) (lf 6862891440528599253016) (lf 15100813465) (lf 15100813465)) (node (lf 51132458639373) (lf 117653516156992) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 6936777487219280986120) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000833945388945089052676) (lf 3260771) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 927827290380107804) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 9298239993616737894484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 7748515293456293724172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 95662008287272) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 1008901980485435432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 1062972118746890278) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 115458653700116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129505521677) (lf 702640711002193936) (lf 51129505521677) (lf 51129505521677)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1062972120894373958) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 7231970454783723536440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 134153975529546) (lf 9597689991)) (node (lf 127005338427527) (lf 1080947480969150488) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714439) (lf 1135023662652096576) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 7748515291257270468616) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3408241) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862459121680) (lf 819740899189112860) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 9003002017000365523092) (lf 891787499385962504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 134149814779916) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 131954482479144) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 963872580610506792) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 1004413779524010034) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 8117396146029278461990) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682637) (lf 1116971880478474256) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 8855446057362144362542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 14764728412) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 111063023042616) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 9003056064037875679324) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 9297996766251510611992) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 963886874261880908) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 9003001974662858768392) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 1515699) (lf 1116978477548437532) (lf 1515699) (lf 1515699)) (node (lf 67626072694859) (lf 882810539720867852) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417144) (lf 8117333085738890510356) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84122774184073) (lf 119859854393408) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 119852807847976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 1098983324787834936) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8560090984400371990570) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 837748699823554576) (lf 778263) (lf 778263)) (node (lf 1613961) (lf 8855364996966898057270) (lf 1613961) (lf 1613961)) (node (lf 16712081641) (lf 1099008064269221996) (lf 16712081641) (lf 16712081641)) (node (lf 3473693) (lf 107764756545596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10403029131) (lf 3440987) (lf 10403029131) (lf 10403029131)) (node (lf 15906201741) (lf 9150512885654113337368) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056162730178) (lf 1135039055815114828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 93467883945996) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 860290892853379092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 8707709960891962720276) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127827) (lf 1080983770423492698) (lf 6107127827) (lf 6107127827)) (node (lf 2072765) (lf 1008923970718318632) (lf 2072765) (lf 2072765)) (node (lf 843811) (lf 1004413780731969604) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 7231970451485188653106) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 1008885487811264528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1008908577555447866) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 8560280145480326545468) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 108864805060676) (lf 90117)) (node (lf 6509830173) (lf 8855391997673941401616) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 9150539925943575281722) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722662989) (lf 8559955857719852957704) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 129754989936780) (lf 9298140881439586730008) (lf 129754989936780) (lf 129754989936780)) (node (lf 1744981) (lf 8265123242996786741326) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 7453313345080875483148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496403) (lf 1116999919636250640) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 8855446047466539712540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 12819005460) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 107762072190996) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 1135039060579942512) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1117012562409111592) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 107764085456946) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9003074065242245660740) (lf 1409359877)) (node (lf 417827) (lf 8855139800492854706200) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 138546787221568) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 6936804508817045258248) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3228009) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1080949679992406044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 9298167939321234718810) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114389) (lf 9002893890470824935436) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295441557) (lf 4496818216) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023607) (lf 100059853537320) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 945860936517435434) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 120956211920916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 783705503087001616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 981880382318706734) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1004423676739420234) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 8117414170323392626744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 127557442535506) (lf 11208417415)) (node (lf 126456052375686) (lf 6863008534118911098904) (lf 126456052375686) (lf 126456052375686)) (node (lf 16175079631) (lf 1080983764853276736) (lf 16175079631) (lf 16175079631)) (node (lf 7584211053) (lf 111059801817096) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 3195253) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 7822257242551085383708) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248573974) (lf 990866691188293640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 9003056020057410568204) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 107214061174830) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 5100797992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 14966734898) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 107763280150566) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 7600842263873569800208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 9297996782744185028662) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 15839256684) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 120958627840056) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9731907719) (lf 3293523) (lf 9731907719) (lf 9731907719)) (node (lf 12550791339) (lf 1008889885857677336) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222074355730) (lf 1135023662652096588) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 7305577262904345001996) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3506557) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007219) (lf 981870486714155036) (lf 2007219) (lf 2007219)) (node (lf 121510733439179) (lf 9396019212) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 7748434233061047418900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 136352529055808) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1008919572671741992) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1004413780195098684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 8560136020396645777450) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 79169937997840) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 8855446061760190873654) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 6789032397843495747592) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 108864268189756) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 115461874925636) (lf 155655)) (node (lf 4362346513) (lf 9298140877041540218896) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 9298140900131284402234) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 91268592222216) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 9150666008041444212760) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158341) (lf 8855401042256591503444) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 8707691942095406694412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187346) (lf 85764591607836) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135802102669479) (lf 819750793317302312) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 1004423673115541524) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 684626313297985552) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 1135030259721961512) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1098986074036666436) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 8117459203021131530290) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 134153707094086) (lf 4630683653)) (node (lf 56628540203047) (lf 819738698689347608) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 1117005965339246656) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 8707691939896383438856) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3195245) (lf 1140973579) (lf 1140973579)) (node (lf 4362461201) (lf 783712101364776988) (lf 4362461201) (lf 4362461201)) (node (lf 121510330671253) (lf 9298240000213807661152) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147507) (lf 8707773006888699510796) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 116553870237736) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 1008906378532012072) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103322218715) (lf 14966669354) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8560280123490093989908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 79169937801232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953868503918561476612) (lf 1135002771931004974) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798631) (lf 14094426194) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 7453367412465659838520) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3244363) (lf 127558113624156) (lf 1122313)) (node (lf 7046766631) (lf 8264961083723387158552) (lf 7046766631) (lf 7046766631)) (node (lf 1843345) (lf 1117015860944044096) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323242088) (lf 9002956938666584981512) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 9297996768450533867548) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 1004384090159480844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 91269397528596) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1080971125435793466) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 119852807749672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 127554489745446) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 8264925050528321617936) (lf 270359) (lf 270359)) (node (lf 15503777927) (lf 1080963973643763766) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 16375513183) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 8560280143281303289912) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 954846689524023320) (lf 15772115115) (lf 15772115115)) (node (lf 133605361361107) (lf 1080983764853276748) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 8117234002149041668108) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3408255) (lf 5570453523) (lf 5570453523)) (node (lf 1515669) (lf 1134992876326453276) (lf 1515669) (lf 1515669)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 7231952420594004721684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278484) (lf 116561319460940) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1423205656265465884) (lf 963886874261880872) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1153045214564941984) (lf 14966816828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 111062083518506) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 981863889644290064) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 927843783054721082) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 7453115184498247565320) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 8707773033276978577468) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 127556503011396) (lf 1138823)) (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688525) (lf 9298276008120105762874) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 7453250292487068925960) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 837755296490520604) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 8855446078252865290324) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 8117414146134136815628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 1008892084880695324) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 927837185984806952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767885) (lf 1004413778718703654) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889558125) (lf 8117477200926966628372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025421) (lf 702640709391581200) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 837765192497971246) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 13288333382) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 127555295051826) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 120959835799626) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 927825091356852248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 1008922871206674496) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 8117414143935113560072) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3342701) (lf 5301723147) (lf 5301723147)) (node (lf 7583834153) (lf 9297942725255005323292) (lf 7583834153) (lf 7583834153)) (node (lf 990909030104334484) (lf 666607518017028104) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 123158389325864) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 102258876825640) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 1098983323848310826) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 8707628905994274553894) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 981863889644093456) (lf 121506572230797) (lf 121506572230797)) (node (lf 14228693186) (lf 9298086850338686091310) (lf 14228693186) (lf 14228693186)) (node (lf 15638257863) (lf 1062964968028889170) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 8707746009480191049784) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666164741) (lf 3457357) (lf 134155988795496) (lf 22541666164741)) (node (lf 3825541129) (lf 837753097870065688) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 1135043453861691456) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 133602945163411) (lf 981870486714056732) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 1004403881369075724) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 7453250299084138692628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 113262784528448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 138546787123240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 12348809272) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 8707854085975643488294) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 819734301314039824) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 1080963973643862070) (lf 1630345) (lf 1630345)) (node (lf 136905372803303) (lf 1099000919389798492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 9003074058645175894072) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033385995) (lf 3539287) (lf 5033385995) (lf 5033385995)) (node (lf 1548459) (lf 1116976278525280280) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 1117015860944044108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 6789149493632830849036) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 13086752803) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 8855392004271011168284) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675210) (lf 765693306889125908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1117009263874179112) (lf 12685107357) (lf 12685107357)) (node (lf 827427) (lf 1098983325056270396) (lf 827427) (lf 827427)) (node (lf 9445859000902036996286) (lf 8707854088174666743850) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 1134986279256588304) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1080966172667019322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 127555966140476) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 8707854102468317904964) (lf 1597579)) (node (lf 15100813457) (lf 702645109048705048) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 119852807848000) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 7748434226463977652232) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 855780147877691534) (lf 954848888546983964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509764628) (lf 8265123247394833252438) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549875) (lf 107761535320076) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670547) (lf 107214061027368) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1080959575597105192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 860290894329774122) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 8117513229723985657876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 702640711807500304) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 95662612414510) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1004418179181199434) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 7305757431078695960632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 8707854105766852788298) (lf 10134560903)) (node (lf 127005875298439) (lf 1116976278524985368) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 1008923970718318656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 107761266884616) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 945830694914506760) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 8560280119092047478796) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 136352529055784) (lf 14429659287) (lf 14429659287)) (node (lf 136351858475160) (lf 1008908577555300392) (lf 136351858475160) (lf 136351858475160)) (node (lf 139103053717661) (lf 1004418177570586674) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 7305757421183091310630) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572181645) (lf 1134986279256391696) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 9298167915131978907694) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 14967079004) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 8117477220718175928376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098481635332) (lf 3490127) (lf 9003074085033454960744) (lf 9740061028098481635332)) (node (lf 1400875) (lf 83567984508952) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 981901273039798348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 8707908112678497615880) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956873) (lf 3219847) (lf 9731956873) (lf 9731956873)) (node (lf 1548467) (lf 1134992876326354972) (lf 1548467) (lf 1548467)) (node (lf 104576584825608357357961290) (lf 1004410478438940684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710125199416) (lf 8560054943508725055508) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 101715094462613) (lf 123158389325888) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 123151745384488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 882810542942093372) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 6936804527508742930474) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 837748700628860944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637979273) (lf 8855392018564662329398) (lf 15637979273) (lf 15637979273)) (node (lf 136355549880550) (lf 1099008066416705644) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490077) (lf 8117450201319434911804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 1548429) (lf 8855392002071987912728) (lf 1548429) (lf 1548429)) (node (lf 8043744303020015894674) (lf 8265096221399022469198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 107212047908880) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 8855401011470265925660) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004410478975811604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 9002857866071852417044) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1080987063388209187) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 1080981565829988392) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1004418178778546244) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7748479285549995622450) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 1080943082922934288) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 1080966172667117626) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 8707854098070271393852) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 9002902928456405270596) (lf 155653)) (node (lf 2214797329) (lf 9298113855443775946768) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 9298113878533520130106) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 9002677715489687502856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3375457) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 8855446074954330406990) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329415253) (lf 101164465455116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944596496389) (lf 107212584583192) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 9298167905236374257692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 9932890132) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 5756068777307456864272) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 1135026961187029032) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1062957277017636932) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 7453376416366379712562) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 120959567364166) (lf 4630585349)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601103884) (lf 954876376337989696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3309929) (lf 10537279629) (lf 10537279629)) (node (lf 4362461225) (lf 1116978477548240924) (lf 4362461225) (lf 4362461225)) (node (lf 117112149942421) (lf 9298239996915272777818) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 108861046964236) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 13086752808) (lf 14295474325) (lf 14295474325)) (node (lf 31339772715033) (lf 100060658843688) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 1004418177033715754) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 127553281785876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 819734300642836496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 1008901980485582894) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1062960569982378058) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 8560136028093227171896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 129756465823826) (lf 13355901063)) (node (lf 1035927981531652230) (lf 819738699360550936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101190289) (lf 1117012562409111616) (lf 15101190289) (lf 15101190289)) (node (lf 7584211049) (lf 8560199052099731406856) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 3228021) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 8264979100320919928860) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 1044909887320743944) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 9003074034455920082956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 113254932676648) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 1062972119552196658) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 108862791794726) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 7822203192758487072784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893165191) (lf 100060658925622) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 15838576735) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227925) (lf 127555697705016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10268778631) (lf 3342675) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 1080947480969347096) (lf 11745452171) (lf 11745452171)) (node (lf 120410953392339) (lf 981902372551442508) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896979) (lf 7453151215494289850380) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 16443138197) (lf 1008892084881031196) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 14966423564) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 97866467393556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349897) (lf 138546787123235) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 1080977167783411752) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922144) (lf 945860937725395004) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 7453367404769078444074) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 927820693310537744) (lf 1826977) (lf 1826977)) (node (lf 43435877294091) (lf 9150593966940080570422) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255266891) (lf 6936606350433440595976) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 8117459208518689669180) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 8117513256112264724548) (lf 155659)) (node (lf 6509830161) (lf 8855446040869469945872) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 8855446063959214129210) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 8117315064743311228936) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42332338626571) (lf 3490145) (lf 42332338626571) (lf 42332338626571)) (node (lf 7449468967) (lf 9298239960631389061144) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 8265123246295321624660) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 7231970430594467725324) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981044251920580612) (lf 85766403588124) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 837765192095219752) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 1062930883168428052) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 7748524305053594992660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 8264825971336519286800) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 1117024657037197352) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 111062620389426) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3522881) (lf 115462277578826) (lf 1105927)) (node (lf 56628003266567) (lf 837753097467265048) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322848423038629232654) (lf 1135020364117164096) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110620845065368920025317422) (lf 7231970428395444469768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973575) (lf 3244397) (lf 1140973575) (lf 1140973575)) (node (lf 7583834159) (lf 7600842270470639566876) (lf 7583834159) (lf 7583834159)) (node (lf 134705007206549) (lf 9298276029010826690656) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910023) (lf 116561319460904) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 1080963973643681832) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890977949) (lf 1004423674591936554) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 8707854076080038838292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 927820693310341136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512599404548) (lf 1008901980485681198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 7748515317645549535288) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 129757136912476) (lf 13745036271623)) (node (lf 31338833174537) (lf 8855256894083166552088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974417) (lf 1135030259721961536) (lf 1974417) (lf 1974417)) (node (lf 132507192107241) (lf 120955406614536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 85767007764508) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 860280996711710732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122665) (lf 6567806583544469602324) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759285257) (lf 5100797987) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 123151745286184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004413779926663224) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 129753513033766) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 8855220860888101011472) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 1116992771199598646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 16376389748) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 8707854095871248138296) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885787659) (lf 3408215) (lf 2885787659) (lf 2885787659)) (node (lf 15771984011) (lf 981868287690899480) (lf 15771984011) (lf 15771984011)) (node (lf 120410819158163) (lf 1117012562409111628) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 8559955859918876213260) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 2007225) (lf 8265069172313467502620) (lf 2007225) (lf 2007225)) (node (lf 138003542139035) (lf 1098983321835044876) (lf 138003542139035) (lf 138003542139035)) (node (lf 1121531563521933496) (lf 7748461254658811691028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828746454143238280) (lf 131954482479180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548475) (lf 981901273039798312) (lf 1548475) (lf 1548475)) (node (lf 843877) (lf 1004423675799896124) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 127554758180906) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 1008885487811166224) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 954865381221597242) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 76974940848136) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 115461338054716) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 129755526299716) (lf 1204359)) (node (lf 15100813469) (lf 702645107438092312) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 113254932774976) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177963) (lf 93467615510536) (lf 16175177963) (lf 16175177963))) (node (node (lf 42333143932933) (lf 3195235) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971431) (lf 85766202261532) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 9150593983432754987092) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 8707709956493916209164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268876947) (lf 1080971123422527516) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 954858784151683112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 12819152934) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558077) (lf 8560199058696801173524) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569883) (lf 6420169578360718196752) (lf 51131384569883) (lf 51131384569883)) (node (lf 565315) (lf 837765193303277614) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 14966898758) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 129754318340146) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 127556905664586) (lf 2617368583)) (node (lf 100617059360903) (lf 954846689523728408) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 1080980466318344256) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 8560136001704948105224) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3211631) (lf 5301723143) (lf 5301723143)) (node (lf 7583637521) (lf 6863008536317934354460) (lf 7583637521) (lf 7583637521)) (node (lf 1098999269653364884) (lf 1004384089891045384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 131948911853603) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 102259682132008) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 1004403883919212594) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 6936804525309719674918) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 1008885487810969616) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1062972121699680338) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 134156257230956) (lf 22541666230281)) (node (lf 7046897705) (lf 8855274908481676066840) (lf 7046897705) (lf 7046897705)) (node (lf 50033618231379) (lf 981897974504865868) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 8560280116893024223240) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 1089973376620322962) (lf 1008892084880932892) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978123) (lf 860290892316508172) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 7748398204264028389396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598984) (lf 116561319460928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 116553870311464) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 14966784056) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 8707908129171172032550) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 819734302119346192) (lf 778267) (lf 778267)) (node (lf 15637995657) (lf 1116992771199696950) (lf 15637995657) (lf 15637995657)) (node (lf 16175145191) (lf 1062977068226936936) (lf 16175145191) (lf 16175145191)) (node (lf 3391773) (lf 7453367414664683094076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3359067) (lf 5033517067) (lf 5033517067)) (node (lf 1400973) (lf 1134990677303197720) (lf 1400973) (lf 1400973)) (node (lf 133605092909203) (lf 1135030259721961548) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 91268860657676) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 116561319460899) (lf 12013723795) (lf 12013723795)) (node (lf 2007189) (lf 9298113862040845713436) (lf 2007189) (lf 2007189)) (node (lf 8191345281055680184474) (lf 860285395295158292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 103364025614356) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1117009268907638868) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1135023662652096552) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 1099000917242314812) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 6936804531906789441586) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 963849490866470928) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 1116994970222854202) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 6124985639985762959368) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 129754989428796) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 9003002007648207601732) (lf 1597587)) (node (lf 1008894837687255184) (lf 702645109854011416) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 59929625468941) (lf 123151745384512) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 97865662087176) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664260774) (lf 963856087935942684) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 8855419057754612645974) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662549) (lf 8117450174931155845132) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 107214597963816) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 1116988373152940072) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 882810541734133802) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 8560235087493820203028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 927837185984954414) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 13557555274) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 7453331383668640809016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 8707908148962381332554) (lf 11208302727)) (node (lf 100067236438150) (lf 1134990677302902808) (lf 100067236438150) (lf 100067236438150)) (node (lf 1843407) (lf 1080981565829988416) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 8117450172732132589576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 11289668611578869858322) (lf 9150404801462079504412) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1761367) (lf 12818907144) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8707854071681992327180) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 138551552344104) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1080966172666970152) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 11945893938) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 103365233573926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 6862972500923845558288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 837769590544482358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 15570821224) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 8707773031077955321912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061028098951421958) (lf 3162451) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10994736881380318601250) (lf 927825091357048856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 1008922871206674508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 6272559594774731063308) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 12685041813) (lf 927827290380402716) (lf 12685041813) (lf 12685041813)) (node (lf 104575551798932480008470554) (lf 945860934504169484) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554793) (lf 7231925398996240449556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094462601) (lf 131948912050211) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 131948912148520) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 882808887433527356) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 101166478721066) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 8264979093723850162192) (lf 1319067) (lf 1319067)) (node (lf 1908873) (lf 9150539923744552026166) (lf 1908873) (lf 1908873)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 8707746011679214305340) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 1941693) (lf 9150539907251877609496) (lf 1941693) (lf 1941693)) (node (lf 8929188018558074372242) (lf 9150539936938691559502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 7305712370893166362636) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 8265123215508996046876) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 891817739512496148) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1080987063388209219) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 1135024762163740712) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 13154902084) (lf 876611) (lf 876611)) (node (lf 8658067521) (lf 103366038880306) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 1116971880478769168) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 1116994970222952506) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 7748299118475156291592) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 9003002003250161090620) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 111063828348996) (lf 286725)) (node (lf 4362346521) (lf 8855401004873196158992) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 8855401027962940342330) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792429645) (lf 6936723444023752441864) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624500363) (lf 3408225) (lf 13624500363) (lf 13624500363)) (node (lf 3154468903) (lf 9150593950447406153752) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045651) (lf 9150593980134220103758) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 8117396131735627300876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 107212584779800) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 9298239962830412316700) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 14966489108) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250203) (lf 8560172037099036901396) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 684626310882066448) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1080987063388209192) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1062957271447494724) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 7748524321546269409330) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 127556637229126) (lf 1409392645)) (node (lf 30239724216359) (lf 9297861658262689251352) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1008919572671742016) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 101164197019656) (lf 7449960527) (lf 7449960527))) (node (node (lf 85771571798154) (lf 3342697) (lf 85771571798154) (lf 85771571798154)) (node (lf 3154452497) (lf 1134992876326158364) (lf 3154452497) (lf 3154452497)) (node (lf 134704470319253) (lf 9298276025712291807322) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863572) (lf 111060070252556) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848893111279762) (lf 13086851112) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 66524279136297) (lf 927841584031383592) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121531399715726983244) (lf 12819185706) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245805) (lf 129752305074196) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 837748699420753936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 1080959575597252654) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 1062972121162809418) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 8707709980683172020280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 134154512400466) (lf 13356032135)) (node (lf 3825541159) (lf 819738700165857304) (lf 3825541159) (lf 3825541159)) (node (lf 16174932113) (lf 1135026961187029056) (lf 16174932113) (lf 16174932113)) (node (lf 7584194665) (lf 8707773004689676255240) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 8855274910680699322396) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 1062924286098661384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 6567788569145960087572) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 107214598045750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94902964506261946789871642) (lf 116553870213160) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232471708) (lf 860290895269298232) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056879) (lf 111061815083046) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 7895990169053459496976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503909063) (lf 954863182198341686) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 15839518828) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 129754720993336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10268844169) (lf 3391829) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 1116976278525181976) (lf 15772016811) (lf 15772016811)) (node (lf 133605092925651) (lf 1080981565829988428) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332435) (lf 7748299120674179547148) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 1548473) (lf 1080949679992700956) (lf 1548473) (lf 1548473)) (node (lf 121510733439131) (lf 1004423672578670604) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 8560090972305744085012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6789122479188201341064) (lf 138546787147840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1423205656265465914) (lf 1117005965339246632) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 17248821469) (lf 12819333180) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 107763548586026) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 954842291477413904) (lf 1269911) (lf 1269911)) (node (lf 50032947060747) (lf 9298276005921082507318) (lf 50032947060747) (lf 50032947060747)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 111063291478076) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 9002956971651933814852) (lf 548875)) (node (lf 6510092321) (lf 9298167898639304491024) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 9298167921729048674362) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 8707610875103090622472) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42333143932939) (lf 3514795) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 783712100156768284) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 8855419056655101018196) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 7453331359479384997900) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 107212853018652) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 95661806960680) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 1062972117538930708) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 7748542319452104507412) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 8855121781696298680336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575929) (lf 1135039055815114792) (lf 4362575929) (lf 4362575929)) (node (lf 133056612319426) (lf 1004413780866187334) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249050849) (lf 115460666966066) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 8560235117180634153034) (lf 1006706695)) (node (lf 56628540137479) (lf 83567179005976) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339945998) (lf 963886874261880896) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 7748479262460251439112) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3260781) (lf 3154255887) (lf 3154255887)) (node (lf 7583686673) (lf 8264925057125391384604) (lf 7583686673) (lf 7583686673)) (node (lf 134704470204565) (lf 1826879) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 115458116829196) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 117660831105064) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1116992771199516712) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 1062954526829281322) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 9003001981259928535060) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 954842291477217296) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 1080959575597350958) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 14966997074) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 107764488110136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666164743) (lf 3375437) (lf 134155183489116) (lf 22541666164743)) (node (lf 57728185999399) (lf 9150404799263056248856) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079569) (lf 1117024657037197376) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 127552476479496) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 927827290380304412) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1004400582834143244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 7231889370199221420052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 5100822592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 131948912050216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778327) (lf 945860937456959544) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 134151559610406) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 9150368766067990708240) (lf 778273) (lf 778273)) (node (lf 1630405) (lf 1135007169977516086) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 1062970465587028060) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424537) (lf 9003002001051137835064) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 1008889885857775640) (lf 129205167055019) (lf 129205167055019)) (node (lf 133604958691475) (lf 1135026961187029068) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 8707529812508821061644) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 1548437) (lf 8043735265026314502172) (lf 1548437) (lf 1548437)) (node (lf 138003407855819) (lf 1099000914021089292) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 101165002326036) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828750302635278472) (lf 1008919579315667022) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107357) (lf 1008922871206674472) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 1062954528037240892) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 129753781469226) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1080943082922835984) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 981886979388473402) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 8117197971152999383048) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 9002956967253887303740) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 134153572876356) (lf 1597575)) (node (lf 10805780625) (lf 6715317487938654404632) (lf 10805780625) (lf 10805780625)) (node (lf 59929625468997) (lf 116553870311488) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484331) (lf 8117333079141820743688) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 85767007567900) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 7453367388276404027404) (lf 16712114419) (lf 16712114419))) (node (node (lf 117108257235091) (lf 95660598951971) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 963865983540641832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 14966636582) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 8707773011286746021908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477269) (lf 6862891436130552741904) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281824) (lf 134152364916786) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 129755928952906) (lf 4765048839)) (node (lf 127005875364007) (lf 1008889885857480728) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 1117009263874179136) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3285391) (lf 5301985295) (lf 5301985295)) (node (lf 7583834129) (lf 819740898383806492) (lf 7583834129) (lf 7583834129)) (node (lf 1098995421161226388) (lf 1004410478170505224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 129751768203276) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 131948912074792) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 954865381221548072) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890928797) (lf 1004410480989077554) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 101166210285606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 1080943082922639376) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 9298140893534214635566) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 14765514844) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 108863999754296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 8707908158857985982556) (lf 9739988966106397196292)) (node (lf 7046766601) (lf 9150422813661565763608) (lf 7046766601) (lf 7046766601)) (node (lf 63227757764691) (lf 1008919572671742028) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952557) (lf 8707854069482969071624) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685090995) (lf 1080949679992602652) (lf 12685090995) (lf 12685090995)) (node (lf 51133398212635) (lf 1004406080392364044) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164280) (lf 93468420816916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345582600) (lf 117660831105088) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150620029082) (lf 117653516156968) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 1062954527768805432) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 97867943788586) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 9150404794865009737744) (lf 188431) (lf 188431)) (node (lf 1908933) (lf 8265069186607118663734) (lf 1908933) (lf 1908933)) (node (lf 16712016103) (lf 1062977062656868447) (lf 16712016103) (lf 16712016103)) (node (lf 3440925) (lf 7748515319844572790844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 1941675) (lf 8265069170114444247064) (lf 1941675) (lf 1941675)) (node (lf 133605361344659) (lf 1117024657037197388) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 8560036924712169029644) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 107212047712272) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901268) (lf 8043744272225569259548) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9224371956933029675162) (lf 860288693830090772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 8117414150532183326740) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 1548445) (lf 981902372551442472) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 1004411581708681284) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 101167015591986) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 981863889644388368) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 954865381221695546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 134153036005436) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 106662426919046) (lf 3277117) (lf 8707908145663846449220) (lf 106662426919046)) (node (lf 319523) (lf 8043483061248158040088) (lf 319523) (lf 319523)) (node (lf 12249124504285601153092) (lf 131948912148544) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211051) (lf 8707664918298619166728) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797112474236461060) (lf 3178857) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664260750) (lf 981870486713860124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 8855446079352376918102) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 8560172032700990390284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345173) (lf 107214866432040) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 1135002771930857512) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556749) (lf 1004410480452206634) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 8707809040083765051412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 954858784151830574) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 13556768842) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 7748479288848530505784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 9003074068540780544074) (lf 11208351879)) (node (lf 126456052433063) (lf 783709902341521432) (lf 126456052433063) (lf 126456052433063)) (node (lf 1974479) (lf 1135024762163740736) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 9297978754052024352796) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 47834326425623) (lf 9127583752) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 9003001976861882023948) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 95661806960675) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 1116994970222805032) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197329564) (lf 12819251250) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513899808129212) (lf 8117414160427787976742) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 783705504295010320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 837769591349788726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 15570108511) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 115461069619256) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061028098951421956) (lf 3195219) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 10994736874783047434250) (lf 954846689523925016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 1080980466318344268) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 6567707499954620760076) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 16443220147) (lf 954848888547278876) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357961242) (lf 1004418175020449804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 7305712375291212873748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520954912905) (lf 131948912074816) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 136347495530536) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585320401457348640) (lf 1004410481660166204) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105535) (lf 103365502009386) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 8855274904083629555728) (lf 1319063) (lf 1319063)) (node (lf 127556637982856) (lf 8855401025763917086774) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449976939) (lf 6124949611188743929864) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 9002893916859104002108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 1941645) (lf 8265123213309972791320) (lf 1941645) (lf 1941645)) (node (lf 8929206032956583854226) (lf 8265105228598277226574) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 97865930522636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 9150566931048665137180) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555817045) (lf 909808494965243924) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 1008926169741606952) (lf 1564735) (lf 1564735)) (node (lf 942115) (lf 13154115652) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 8117414167024857743410) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 1134986279256686608) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 1135009369000869946) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722712141) (lf 81372987424776) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162419) (lf 9003074060844199149628) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p35394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c2b251999d963cf40cd8e74a32f18c4317858ea32b0e2c09c8312a327152c3c0856123231b448c7c88911a3234c4684a458a96080c28b8560945729148c78a2f064628aa8c7c32f06522c8a522c331064e0cb4522518da31a24141978924a31b0cc41968906a09302940e24e039c6a37c40cd8e029bcb3794824819f03423772824ce01033637ba6fcc5b50bb537966fc8de5033a38ca756c40d08363ab280ecf2f203a1234824518b872a00ac0869137075d11f633e847c965f00f4703801f042602e40bf81f8949f2cbc527518987460e7425b518782fe028c0de51858f1a186439d4fef8aae1b0c1e384cc9df73bec7f7848d1fbd460e10c816a88fb03f423e49099276258c1958908a3030e842fc858ea2ff161c00b8242a2fb154c10c878f0ad50d5e1c48356a2f707740f381669c0f00f40344df5843215aa5e6c5e300da160412f889d0ff3208c3fc4b2f979a0cac1908b2e979b2d441928bcc94cf381c6fa819b1bbd293e5278a3b063e299a8bcc0f308fd45de00b8068a2eb45b48b85173802a01a28b8c03d048545be2aa855708f145b62de85b90ee545ae13183548583088c16051698422059a8b3c3a301e611f28b2c70106ad2ff66108ae906be2ff28b1c5e30442433a8b0c3a308f9457e30b858ea2bb22943d8c8830f6141b63b6876b20d9456e2da823e86b30e241ac515987121c041ac42a1871a0a828abc5950ba1455614e91538c7218dc2c743ab872a0eaa8a8c22100da098221cc3df08720f32755ce85029a39a274bce971d563a742068ebc9d573a5c755840b1d41453e2ca83ae9d57104474bceab1d52105c74b514d8ec21d5c377514b98d631e42818c70a2931de439051478276132a80dc413081e406a8a2c029227d450e0ee81e702d14506110807504c144fe2cc83b09073220c41c513d83ba079c0b747c991061f2289dc3310d1944e61ca8419033a42bc875913790761f2e41187caa26b105c20c8df2911b160c2c2870c8fab1e241af820102f60e0c4428887111a23a4470888f10221f5441590f5034e417415d8101063a0bda83cc5bf20f144ce2da910aa2631d9c3b18761046e0c6c0f782a2a25f1df41c845638a961e142b141b5814a028c0da803f003d0afe1108663067e0afc842825ca1a7165c869512d8ffe1f02895d10b0f161dca372c6df0dca1dca894c07504bd1ffe46c87fea24f0aa415989be82e3163c349861a82db05b40ef8170a24b048c25d512381fa1202181c385060544863d68832a23f00941d6511d873e010406483cca2370c1c83c5119803e41fc1698316a22f01f42015115830605fc20147fb91d21fea889c54b0ac60694888c887221f23843ea510d827605ba885c6fd0df6163a884c07d0809441e2fa84010e06163a882c6e30bb5440e37f85330e7d44060bb84e0a1ff01f420350fd8e0611ac27b50fb86fa1d0287cc82b21ef223c44650f58df205ec1a550f387121c243178772a1e3154c29b856aa1df15541c4870b0ee543b62eb86e6838f1a7c39e41c5838a07740e350cf8b02433c30850eb892e43a6073810ea1cf0cac1928bc4a1cb16b401b83bea1c7085c0b750e18106161c2c18271030a007a3d6c8db0f59437e2f08fb8a1bb037405346f18e021dca376c6f10eb21bb286dc78d0e71436643588e90f99435e38b841d0c2143563cd8830a1a71c6430850d19eee0b8477750cf9152236444950cd8e2e125434750cb8bc21832864ce85218f103c7dc50c58bc618323e3c21102d51e8e41b87a30f8e043a861c3ad0c22430641a88ad919a22b285fc2871eb942f684b8fb8a1771c6434750b98f46231c34750b78d8e051418b50b581a6026a424c84911b220c2859c0d31c4d42c60af815903f142be2cd802b092e0ec2856c48f01d2043a855c6c7028a132a854c20303b615843ef88e91109429e45b87c6a14b1b743708772a14704c435781550db223563e8888f11a9428631a82a0a13f1bfc27b50978742425a84ec5b521370c24309c0430485183e309856f0c1d42662f084110c21425e2fc808708093ba684b8efb05da3ba284bc2f105ce3bc284ac70906a9001e00380052129424607780ed03f11fa684887e8a0c30e3414f47438ab218ec21d41b5835e06d405181f901da41823a0c7410eae1d0a830c0a7003e06bc0da9060a12b198c160508982720ccc0b34845910621123f8d0890fe120f646c88488f371e6c41e5093907a424646c889e90a722f4429484d873a2132847c8d90fe1423600380030bc6097a7b2c5e30bc23d92430c7a310c122862d183bc8f3f1e7c45048038f46200a41fc79f107d422e3d387f6a113236445447eb91b61faa426c4af07650a6e1c6829a8f4f1e9c426508791b21fa2842c8010fe723343f9508391161efe45e87bea10304fc0a1801ea0ff050409e801ea0fb04dc09a801ea0f71bfc0c184f6a0f3011c1215077902223a446e507583be079c0e15073a0e63ec42078fbaa0e7104c20c8faaa0e305fc0c18406a0df41bc7de841b1f5541be20a840f1f653f5620d8fd4a0db06c40db81f8a0d707840f481c2a0d341a474a84191ff541a620d84171d25419e3af875704d20d62832c75f0eae06041ab5063a0c6258447d82af1285418e831894505562402831c2ad056e23e2830c04303f1417e82f8eb70832413282fc41b082e3aca82ec20f0721) (ReplayFast.packedGroup 6 0x226291bc21701c548d609c8316a40b188c9025233817a48c61319060a45f18143bc852502ee1bd41f18723242e1382916c72311cb1f74472522b82f61382914c1e103de05a2913c1390631489601e8240a44716d412052218262055290fc18309f14876311842ea43705dc28892198dea138290bc82311c548561088121037d484e0c6870b09f1484608381a6a41f0d3412d9060a41b02f4830520b8a7247ea904d0f923d1481e09c816aa40b02c421752038352480688891e8a3ff1bfc27c51fd843615aa3e8c7d1105547ee10a856aa3f305dc37a91f788aa137a8fac63520c147ce31d9060a3e316d48b851ef90c220da8f6c6f509bd474e311864aa39f07bc0b751b3a3d2468e391919f918e221a3fcc7f90fcd46360988152a2d71ea44425155807200ec0fc514f8f4a1f928a2c1db113944fe0098068a273166c8e7512f87821332894c6f51179449e3bd911f8a3a47a288cc6350539444e40c8890a20f1c842cb872285330e3414c51018a16468a5e6c22117991f5628287d4a1db0e2c88c50a98a9642a2861c3952185072e35781caa1d70e348aa50d78406444a2b0c7810ac143362cb90cca0bb165c86b501b8712474a527c553236524262a6919e91e3105480d48ef88364512476c025229d23ae8c6890891d30e348b548e79456293a470c2b5224d237e1c0912e91b70e5489f48d9872a447a469c02b227123362f39128917b153488048a1872e2282447c3a1220d220e01590ea90fb1ae487641c78f16071a15ec22305790976110825c84c30884130425f8442097a1fbc39907ed0ee61cb83b8877f0e5c1df4305870a0c12119c21f046508c610f823087e70e641f94301870a0c021a4c38306910a461c382908587088c161482f870241721c8c38107210eb61ca83ac87530e541d443b1872a0ec222fc39b08bd0eee1cb83ba877b0e5c1de445b8736116a231c39b08c511761cd845c89bb153426e44e18a9a1382217c551085d136e2a684da8fc720bc3f1482d905e20b240cc82f1031203e417880e83b7223c0ed47db911e1f6a42dc88f10b5208e447887c8fa3223c3e8401190460042410c82310411ef641187bc8f67208c3d948079046201a3d2c8830f491eee44187ba90c7220c43148bb917a22ea42cc8bd10b121a6469886890df234c43748c791c2237a43bc8e110ed219e470886690a32384428481391c2204a44cc8e911311ea647487a890eb23a443a486b91d221aa42ac8e910a920464748810901323a440448b7916e231a440c8b71101207e45b881e90972334425481d919a20723fec8cd0ff91ede46687b68c5b236c316489391b2224a3ccc8d90f31217646c885c8eab23c43aa48b591d61d5244ec8ef0ea9226e47687549133239c3aa462d916a18b22c0c8990b01225e44b8580912b22542c04893912616023f3c89d0b011f9644d858083b71f940ed47e38fce076a3efc7e303b51ea63ef81da80231ea400847a58f4a00423d0c7a100211e763ce80108f331e6400851eb89560eca1a7c383069d0d1e1c1834686970e0c1a5434d87060d3226fc54d09bd13062a784c08987153c261442d8aa210b2218c55108610fc61cc83f087eb0e641fa43ef87320fba230c39b08c147a62a585608abb152c2ae455f8a96157a8e0c555238146d610791b4a3370e248cd509f8aaa427a6fac5531be9451e2ab9146a2cb0e248b25179874645e288dc5bf2235479e1068562a283179c8a051158742445288bc3a1222d448e33e9122a1ff0e8487f50af872a42ba878c21521e143d61c190f4a2130e8488450e5872e439287ec55521f942861c690a0a12b0e2484a507b8a6641ea14ec38d05390a8e1c682a28877156421d44f38aaa13ca1d9c39d076510261d0840888070e8420144018742100218ac38b06290c661c5831886370e2c18d4479874611e21adc38906b50d561c4835486a70e241a944818746120223dc3a308f5133e2ab84ce899b155c26644cb8aae132a189c38b06250c5e1c58316879b0e7c1e6440587421012203c3a1080d11fe1d1847e898f155c26344c98aae13222b5c5530ad513ee2aa84fa89ef155427b44f58aaa13d227cc55509f141c61d09070a37b0e7c8de51b7866e46da8b7c3a322dd42ae2ab90aaa16f0e2c85b512da25a043a8f2c03f0481478e0a991e191121f3e46987ce853f08f412185b9053d477e83c82430b6a0f7a8eec29b018a02f403451db89ce07e23f0c7e103b5476601583aea3af043c89b83ae90e3223c438480b91a6202a8eac6350cb5474e1318352a3a306040de51cf8d1a47361d791cb907223228e4c0e72315471e3e488c8a38b00fc8dd8240a38708640b751c18316427a8dfc03d008e0f7a14cc773053207e28dec0470b7e0f328ddc0c50182007a1d7c395075d46e62c38017048146de1c586bd02720c5a8dac54b0f1215828d9c5350ad5419e0c49066a363120c23e91aca35f1e2428b8107148a44448d351ada35a123c2458f02a35b3c6424b900aa3571bfc299873c88fb0e8c23e51a982763fba8d3c20106be46960ba81a6a01b123c80641cb8f02153c8cf845510ea21dc47488e1110a21b40e58560a34705d42a7919f08aa21d443b88e911c21f4c43681a70397072c26051a18f02145c52282031122069c3eec82f0fb9467e0bd86f908aa137a8cec21702cd466e38083548acb)) (q (ReplayFast.packedGroup 6 0x9d46688d32999b333467482d91aae0b6c6b782751a5e33461c78d15048e0e349d94ccd84fe333416c8cd0999b0b6c13b8ccd1a2a0e3466a8247050e0e3c5874d859b16166c2cb8cd904fe36126c5cd8b0b320b8c676827f1bb1362e1718d8aa77f006405353bd87624eee860860ca7730d8c5de50bb891e198485d53b789161a329dac6cf0d194ece1438b0ea0bb178c82e53b18c8e4ebe2d185cea70322c43dd938e9a2b34541c5838d22b64e029d6c191014d448601283af224201629d2c38b071a456a9c0d381274a34529d5c2eb02d14ea685c8842a74f179c3fc9140a74b4d0c9bb83dea747160c30d53a186f2186a9cfc6a7273b162430d539b82624bec9ccc8d502a52f7618f8bdca72f17b4884539589c611e28e4c49723914e4e019814d00b54e462c1859d2212109c1de538f80da026a9c6c42711414e2e1c4838d271317e40438270a70f191c2e7487190e222729c2c5e707e54e063af838b0eda0ecc1ec83d727024de437788e71aa14e0e4308842a70307c40f1812302d14de63af838b0eda4de29bfc551016e076a9bec05b0f5e4dee853810c8f3b20fc3ce537986761a8c373537787160e34122c5bf008e09129bac5d90dcd4dce20084030b06004c12253718bda43fa9b7c48307654db600980a6a6d710cc84b43b98b460ee29b4c4e321fd4d9e03a85e707e94d9633886a6a6c712a41d9536187120e2c9afc0fd0cfa0b529aec5ed0c354d6e84282c2a6b3198c0739357058220143ff87c911820434197868ca6af0c8c1909356a277198c0739359058220143ff87c9118244ec0865359864a0c9c9abc10d238e1a329aac6470c194d4e19f93518bc645429a7c5a3269b00cc1df534b8b46455a9a4c66b01d6117a9a3c75f0eda1baa9a2c6630d194d0e1c5838d268300f411e533f87061bdc44c467b88ea133a33bc67b0ced1c8e37b8722a56b007c8dd92b4a67b024c0ff81a88d331a648a9533b843204ec2b5875909994ce635786d0a4ef02dc93b533788363c0a99ac13b02d14cce3c086d4a6631d643b4865aa65f1abc09884c2a65b063438584f6a6571e2c34f86eaa58f1dec96353298f261baa993c0b90176007a992c1750dee0d2a991c37522b14c86362831aa63f1dec28191e8a63b08342b2531b8d6a04cc18253198a3a06a298bc1310d5e130298ac52524594c4e8cf8724a45b0d8c91652cf86c64b3a987c8891116234445d930f0db14c4688991e8a61f1d44325530d8aca3a5c407c80f11214c2e83f801f058e0c5a984d08109994be610181770a0a480a82fc32925f13a5e194812f0d620c12478ce9711e2417c80353078d0e464a982c19f034239a2981c145099d4c062818a26a5ff1bd48d952fd8412055297dc6af0da94be609792e2a5ef05f40de52f581f603dc0fc52f388da150a978cb3d171e496455152efa06e3adc20790149603146428d850116014bb623284c694eb29d428c851d143929d653a851b144d4bae09281bca5d3417c80852e7a46a04e416e816aa5cb146428d851315e94b8e3c0924d84124932970c18106de06f296fc18106b14b760908168a57f04cc95f52db8df248aa096c18102594b6609986b503b6203418152d7818a08d41504117822e007a0a7c465099503460ba838303fe03440d180cf01a61f7c3e7814e81a31f5c3e987cf0f5203440a752c18c764b0296ac1ef0635449e1019126a5a71bd439152d1a576069a967c60524594b3642c888aa59705f408d81bea593051426652c7a3d2467c3904755901e1d525d8c0b1015e2ec28d9c77b23654b168dd82a0a5870e8c1d084f4a583032415052bf8d6a0c0a95ec18703f1239647281a8a5771f6c40b522d82ea1bdc91681a8a57301540ab52b791ca1c8295ac26520c14ace09d912ea5630e0c40887a9069604a415d8316a55f1e7c44a52ad88ca42aa8f9c0c923e54aae04d92a98f7a20ea953c7a50fed4a963cf8832a5471c241358358a4eb0e2493a52a1a2aa007a94fcff71dea125c7ec529da2aa01a294dd19f23d1055e101810702ae291294cd10f03514a5e0c1852d03854a564378888a527041c0d2529190ee221a947c1a9251b1f6c415528b8ec648c2944c86b110a1592943c23505a2007a905c78f241504b61319158825704b409582c110061e8292bc17524ad4a160be817f003d4a0e09d84cca4af0d8c92b485790ee215a940c2110242450c0de4157a3c2055a93fc7590ec21cfa93ec7bd116549ee35f8772a4f30f8c93bc62b085d49d638283570cef19dc3b95273905643dc2b2525b8302496a938c70906b149be108816ea4db1d84265526b8dfe14ac39f526984c648c40f49158a4cf05d41af81a8a4cb07fc893862986c618a2931c2bb0605498611a83190ed20a8a92fc77b23d1497613187570eb60d640f49230a4b7098c918876306b149660ba92578dee0d3292ac72324a7231c41352519046137a927c113003d483e05481d3241d49362b291e102a922ae3cf88aaa49714ac2b552498df20f8c270524784ce17ea3e8c3910fa20552922d07f0631490e05b8430a4831c2c27d523f820e054a91ec0a1003d48ee27d84f908ca151a91cc6b50d6704cc26146298dee05d41c1851d0ef6080c2a58885110e204488788c7069a0d2c0d381a90e461c84883806d0bc6198c07380930c1a22a484787ff1126097c16086b30c52) (q (ReplayFast.packedGroup 6 0x371c04f89711a26319468f8daf0cc22ba268fcd8127be34ac1ca8c650b2208842f18daf05ea373424588ef1062224c68cc5a50b463252689c97127be2ba46958d811b760e54248905d218223ba574c2f51b9925c6045875d0ede196c0fb855303ca15641ec940085730a1c15c41998aae15642d285a31a31027e0cc8d07013e00a48f58d80813f25c404f8dc695130bbc6b8409f8332341c8f58dc115d2164c6328d13013e35e46bd8a89073219841778d5f04ee347c11093a7067e0b8469b409f8d02022c0fb81f30eba154c0f2876b0ab2027c207845101c6019c17586e705c20c5c4738d4c9a4303ac161409f8d021dbc3b281f703da0bbc13b906106b234846cc8d8f013e358a6cccc65091636ba6c7cdc10b261a0463283b1107620dc3de88b71b1e198404f8d9a9a4301bc0368d209b1f026c04e8d230d1e0d945f982af1725344e0cc8d070116154c0f281ed0aaa0bbc30c853d25d6150a574cd07033237043b7875d15d2196c8f593e91b5236340378595081e18642a985550a7a150c241819107624aa404e4ae98332341c4b88d1315d24fa46d44d7585de35d2574cd8f081e2ba26c7d1eb27d23632574d3e9013f37042ca806f23d6154c2ac809f08a2120c06692ab0761027e6e0859518ca2ba441d87bd013d344e17a8dda92e3341c0cc8dc112e2344c24184ab095a36a46c78d8c9a27463417a8da892e31dbc3ae85fd0cb637042c881991a0e31946cc93551b36344c1cd86610c8e0ecc6bc841b09160ec44b88831106a224c45685e30c1e348438c82731ac54d566e0918d8b22178420a918d0f7a22cc9aa518d882a01bc2a98555013a064429f4d999b3217846d04d998332341c25584831b8216446328d991b3635e41cd864708364eec4774d998332341c25584831b8236046c7c4150c8e4ef22a0c1910e1e15026bbc5a500620944118409f8aa615542ac853f08a20644066809e9a6b0bbc39d4d199b3246f468c4c6589424f52574cd811b4237346d7848b27cd06660cc8d0689af2ba42828c7283334fec6dd84d71b4206649f2875d0ed61b9c20985551b5e134c63641999b764fec26b8da108264f946e085570aaa34d46bb8dcd0d9a36bc2698d8f033231942b2855503320c7444487cf26ae463453653578aaa048457181a105de35aa0ccc19904122b8c0908a6c9b1f154c2aa8c689aef37343b28daf090e4d5a69acdcd0d9e3552689c5570ab216942d18d13237a363a22cc459076e1e62688c2e105d634d2544c5570ab216942d18d11237a35da26bca891b01135626b84d522892a263b593fb0eba1b9c6dd8dc11b9a2a2436782eb1aa932562ab85591a2e46f46ca4a8995123732648c5570aaa4f5a544c0290b2a154c2aa8491151220dc45b94030962324464a85030d21500e24885950aae155407984810cba1a32a00c0e308a14ff62a985550a164ff29ffd16f1b5d4ff628b8c68a7f70bd468353f989a6346a9fbc71d19ed1e8e3d183aaa7eb15542ac9116a7e7234444d53f18cc22a0c85653ef90c21e8292cc2090f0247a440cd18f0db119a633187cb0b360e5444180e70d1e1a340fe81770cd20b0c160851109be0d8c097887910fe202c40c87e31d2e00d492c50a38662428a9f6c5e10822134c1f753eb894645ba85cd0b9106d4fa639985530aaa12b429e53e7881e0ec29f2c4a527a94f8e2c484809a93352441d4bb7855a2eda9f0c2ef0e7d4f7e2aa85590813021c2fc8408816b1d1c8f440b3816602d43cc53dd91a21b629edc5570aaa4f4a544c41907612a0e8e3868e94ff04940e04a1f943e2a2453f851d15052a26282851115114f661438230a7af03cc2404ccf8aae155407280e901ce337c667867d09014f562ab855527a945be338916ea7ab03cc23d4d338cc6039c1d78831107620dc3ff87cb1a654f4e1d19122a7a315542ac93cf8bda1002392c77b0e494f36385818d06b14f2e1b2836314a54f262cd88c111921ffc41c8007075d4ef62f08599277919a633486f705854f1e2a585150d0e15848c786d4a6030dc48b24a1f943e4c0451053c58f221bba378c78d0de14a9695285cea70f095c9c353c3806e08c29abc45309fa4d5a9e0c19b21594dfe37f84f2a6af13cc269841318b54c0e2698c5a9bb31c6c57a4d8b8bda10126c2c5f9080d35ce02680969adf01bc20a809a9acb14f40c185469ab7060c27d4d4f80de17846a74d598b4600cc1de4d57a176066c46487c92159353e20a83f29a931f2c0864d4788360eb23fec6c726051fb6134818906a50ae611882b90ffa1fb2699c8b71a5f0b0c4418d2386c61a3a68ec783072233a436a4d1b81d619ac2304cf9a6fe227267bc40d0bc21842006c00d058533b6143825c99d320b446b4cdd916e22ba3f3c2c3100e1f9a66ac7ff103500d610f8071006a00425e1c5890d4d2efe1c4838b177a2f0c1b28ab495732ae45e2835f177d33362698460999333341708d8526c20b6c16c8cd51992352467b8d4f1a8e00ac24b91cd2175336641c83ae9993335416d8ccd05c60b846c29361199233646ad827519a23472664ccdd199233e413a8cd119e133763af85fd0ece1cec66e8ce11a2a09d46748d1b0e32091c1c78b5299d303a43308497005634541c68247050e33a49ab8b0e99d30e2c1c68b0a99bb33746b2827519a2348a66ac2d905b60b8c6768d731ab2) (ReplayFast.packedGroup 6 0x45129ded09d03f14eee01e803b063543963c082090ac9211620688d88fdf1fbc42290e4a76b202c98d47d1840e1f42939c20724e54e9e4168390a627083c9895393a3c615929c3c20f24e54d5e0f780e2a1f346d487c882ea4e71e24939882ea2bb457402c53558d9e4152992c53708a14c663ad87690dcd4c4e40c8564a6070b8491a52ff8d621b62973d18f0ac94b769f986d8a5b302f414d52c9911622ec32552bd852a18f2747ce8f081a3a32957d2af20b94aae2078e94a5531eec04b503f83ba07a40714ec5a04640fc2078ec4994b00940188d77194a0162952c21303794a5e21a9108a51304c492652798cc6039c1615267a54a0eb292dc21301c54926073809ea3f305f407f4971873625c28c6c48f27e145d61cc93a6a2df153c96c50ed8b1a43b2861c5992185347e35f8d1ea297164c9da51238b324fda665c02b199543763bb93c69aaf165c6ab507b881a4ef282ec591270d3a5e28192fe9ba7080c98c4dd186664b9a6dad34322e9368e2d78af690cb080c4324d9b80524f9a6ccc59523b11bc61c486f09b1f009c9e04cf78b3233da6bdc0b724f135d61b9925a9ae705ec9244d718a1647e22b0c54b0ac135b629093fc8cf71afc33d4d6386c64c92096c3750259357e10a92969a9b1e3c52748ef872a23ba476c39511d9233611088cc905f1e244174d3b8aaa41ea69ac59511b134c603685e304bd34b627184069a570e640378d730f31347e2c69081003e0f242664d178d8e4b22689c5af0b621dca675c53119d50c0e35883029a23098c9e64d0b80f601dc8304cefa3d24b342184ceb88ca3332673c7850c0a4c4c8934cdb8032037c0dc80a6999b060c27b4bd184224b7257bc5e90b1d010602081f895bb02c42164a6d8922125c7954a1f866a08fa118c5a504612616103815291370e7c2df910a90cb14148f447b38402082c10389848f4f145c79146678bf2021c29984068ccb021427584068c8b1d6c3b187388bcb1e2c373457f8aaa4af22a4c6a30dd9134e10181a6895f080c0d4442b8402499a1dfc78125f5052e24e83b2813f198c16040998f020824944931680e732541cb81e503da15542ac85c301324fac0398ce51b5e027c013810126c606fc6dd819d02960efc6d093df08064f44695806b1b8e088420e809d15c62b7422c87b4877f134c2098ae28297154c2ab855515c22bdc2808af880e702641d980730b2209fc6e34073813232549fa8da127d636bc03983971a32052c33385e50fca088c1718d42829702642578d07192a4d8c6dd93f51b424fac6d784d307b23304011803300e622940748483195e1a0468c854902961184432885f04ae1ecc41f85d10b9e4e4c1df86af0efe1b5432293f282974fac6d786670cca15c42578d0726c636ec65786811a3207cc0f2854907b205a466082570ba2173c3bf86451136234436a814d143d01ce04c93eb1b5e12bc68380e909064d8c6dd93f51b42134c68b8c9510c61e9c66693f908ba15ec2bf80731b8e4fd46d0839707b2330401980230f4a01d413c8d2a80e7350c9fa8da109a632bc0f981e50a92155420893ed07ea10ac03983d902d23304536814b029a4b646aa830717a133360748ccc8133170c0cc82e30132360466d85952316039467380e901ce34ea673c5570aaa19c4240409999ce360466d8cef15d2165401583af10661e7c41d87bd1b76342c31f809919d60374672806d00de34ac9ef8da0813318fc0158ceb019a0374672819d08320262677cd8119b6165401583af10661e7c6778d0b9a3217342e7833105da3552677cdaf1b02040467784b31b7615543238dc715124f446d04cef99ce345c31f803d0ede07dc3238dc70e66186c2c185ef20c20902675c5530ab21142673cc95076a170c1ef4cdf81d219ac8c583250581233e43588ce99b74dbc66d8d81092e373266dccdb09064ffa66dd36f091a360266bc31711cd287e2a981e503da155417886a50382287a669c07b21b9332e24693e6995b00ac1d788310ffe039c1608e972315329e41a88ad0c11329684387aa9923088414388cc908f1ecc4234a89890a102c9814897912e1f9445688390c121a1c1d441999a0e2a2413f8199151206ec3b2875d0aa6155429f8543095a34d25dbc73b0a852a2604f8ce483331d943ae8ca7195a4f846568ca703320bd45448ddb1ba61c746ba4a89976e1c5c38d8a88976f374438c82ef1ad906666568ca7013e37043b787650eba07b432d8bb70332339c6e8827b04ea191c6b68d2d06b23144608838f067e34425dbc76f03ee1554652864719d609d48308bb7188d06662ab855519a6191c675819904f609d49fa8d711a62369c665822107320e8c89193e5192235146c4865d067e16549d34cd38aa6155465585012295332e6d384d31b6932b66858ca71a1e027c6658dc10ede1d943ae85530aaa156488b8d01082209ec39f865b0c8e452a653c09f1a0e0bd465382ef1b821d943ae81e503da1dac17082eb06ae1ba413f8cd7038633bc66986cf17f9329e653827f19cd329e17a82ef0eca1d7439e8cad081637043b5855505d61ba413f8cdb19ae33bc66993e50e361b3c66f84d3194d32b69e882ef1b821d943ae85530ed615546d18d6305ea0bac39e8da90dd2353438d86cf195a1404653497181d619ac3f3409f813e4f444b88d0695d3127c8b749719b82)))) (q (q (ReplayFast.packedGroup 6 0x265e4cb899906c62762a9dc6050e4541de83b9256aa7314d439e55378b6e18f2a9acf991f4e10347ce48a78f96229aa85c7832a1552b6a568c22932f0d841b28996aa671d8c3ad853529ed54c610381fd133154be2f4861aaa5b0db41ac5433841a50caa95c50315a554a61078564aa4f1d8c3ad827f04f61ceaa92c8c70e3d03d607a801ea107420c8f455238ec6533c8cb5521a0fa05ba40cc7811031547e1e08d16aa3b03f423f551b8ec61da41b694b9858a52e41ab52cf8ef24b3aa8cc481096d545e07984b0aa2b178c8a755139c62034c7485511859219fa690c6631a41543e1bb811903790a4605b8290aa1b05d4257550b8eee31323e8cc1f15ce2fec5e9835f0fa154261b682c50fd91f4609787d081eb1dc43b780f501f1541e1b98282aa0b1e1c1c855038f060e42a80cad517e20d8c62654ff8a0a306aa7ed4fd15d62b061b08ac0a9fb507c1af8bfea9f703cc09354f98ec61d6c29794f78d4a1cf2a7ace911fce103c7ec4301825e0c02a79c5b7079953c62078f08a9df181474b54e9a9d213eaa76c605236553ae3c0878318914f763c193dca9d313e42368546a9cf3f1c3238fc4a9cb168c82e54e3841e080c1048a1aa9c330743028c4ca9bf3d341438f6ea9bb17cc13854db8426029407154d998920824532535783be4d5aa6bc0bb02820122a6ac1071869534e6288ad706c62fcaa68cadb0a0a311aa67c3790d364612984d46326115336357949aa997298c0fe8ad4887310e42db83dea9930a0c1ab8270a7e3080c9f854c78a4a144463454c58ec61da42c6867f08de007aa46c5872919530e2f88404a98301e403b81f8a97f12941d954bd8a362d529d3d3a710e5527e83e949f003d52ee16293012973079c18b54b78032049aa5ac6cf209d52ce28c91e8a9630cbc28d90f8a907041c291877b290552be1979498a0ef41dc39152018a2e50ba6e9c51d2402374aa56c5111835444e10181752822444c1a354ab8a36435a8d0d1e303a24682666c531199952a634d867ea343041c8d04819a8661abc40c54a7a94a1ff41cf9152a94b0e8c8a954a38eb61da49ba54a186be4402a4fc11502cd51661999458a8eb11c433f4ce984020d9446f8ce928e952762c285890c79526e2a88d730df251fa9f9c1fd27e60e42a4cc107040e0d9429188df27e720a441587cf0fb64fca9ccc12f0d624e6286cd0d9262d525e29790fca83b1a94a0e4cd599aa0da2a4ac317062a05041205493825e478aa48c11f02d9523e35086eaa91b162c31e4971844625c28f0d1e123d1522e0839398a91314a42b5548783020dbca42c2c506ad1b5e8c786d6a90707f48f48889110e1f3c88793f3a7e6054aa40c8dd0e4151fe43b88b4a8fb0b6c39d547b8b5e176aa3cc681096d51de1668356a8eb1ddc34386d4a557145c08381518abe47840a84feb9fd64aac7ee54738ee21dbc8488126a8e33c9c3238f24999b11ac666546f8c8e4052a36cfc71f5e106c742546b85da1ceaa34c7630ed2119c34e867ea8cf11ac33f5465824605b2a31c3a3073e131aa30c145063642aca2fc3a30cfa163aa2ec3332469516e164831689831ad409987630ed221bc40584c0a8b30b2491a5457841250cc9e18888a3c7082408391e314891d1609782090e89515619a86e8a76b1d6c3b48697066a1baa99bc6f902f6137a95fc3cd07bd21ae27e84ba901311c429f47cd8f9a202443584c189824afc22982bb0cfd1d169da85648db73c9c99b8e688daf1b6c3a286d6a76b493444482492769514e23384c6a8a3163ca27c467215551163bd9444a89b0d8437b944b8d0e1c82a24c0cb03f1511e1018998a88b14642ae44af895e157aa21c41d1d35505e2669417098d4b369668d7aa88335cca1fc8571af550f6104812f285d50ee5d48687173d0d2637b8348a4e70cbc93954398ef64932392c51904121c92a1bc31d0ddd50d6299921ea7334e6436a54338f021592a18c019002a032aa17d1e30abd50b616289a6a8570b1485b5429828a0c6a94dc4151ca11c9694d8724a84f04cc2605425820e1a1c9cd53c3825e1f3c468815504ae4bfa9a7c209040a26d2257d111095d211e019934f108e01623f7c7ef27851d561c286b50eaa4c6aa11c1dd09ed508622a84c0a83f14741b290f8a83b14ec39e541b8a6a12eaa0cc2092809505e09f847ea82b0b14980541383a2435a181c12f0605482615d8302905f1e24904882ea61b1e04104930ca8231e142b2540f825e054aa06c7850ab9502e1f18fe6a81300cc8aed15d275d501e35883290db150163c292c90ac9500e72786471ca141be3c4924c81f303e40fc48d591aa05527e7d06f1d163a042068e829c8f1c7438c8fce9c8b396c72284151be137cea018e47081e37caa01c40d1c85500620688daa7ff06340c2847ea7fb1e040aa88d50da94fee0a28318a107420c06b53c38b5a4f0a9fcd03d1d82103c80f53f784020d9446f53f590ee209a0e4c17711ca4b4a0d6c8751ae506ae0d581c903594fce0e881a6a7e314748939111035944768de911d05354fb600083aca7d30c9c5e553e7969e0c8c59647d18f061f429f2c33114c94f8651c8b4f06422cb26bbc04704811fa62d28d770fd2173a5efc131025e2f7a9efc6b121b93cc63d580589e0f3c1c5368f30a7bb0e449ee8828a7af1d6c3b486eea78f1ddc9e0c6b1025e) (ReplayFast.packedGroup 6 0x3fdc7ec81a700a654723aac2632a591d163b1875b0e7a13f42af888510ea22243e78789270e152c159861d1576466cad294f91b462f7c54082490eaa2bec3a28bd91ae62f0257dcc811ae6301a55dc2b3270e1e24ad28afb0e8a2f6c55d91af17812bee6458afb235e301aad2ca2306be29525efcbdf02a9568e5e4832514c556465e5832514c9202677893571012566ca3d83591f8a095c7134bb9ab220a941598bb8a99b0aa496485cb17511fe62f387f911994eae159919b12fd2026778903f08824d5c2f4837905d653649528808a3b7258cab885cb12c1466e159938712960d7c48a4ca9995230346428ca1193e31c4a7594cca1532c3c93b8b4496cf2d9c93b8b1c86b30d6410b8ef126ae4eac05c435986f23bc43b1875b06b220be39d86a50d4251ecab49559076644e42f9828286b320bc2f4957928f655a41ac86a529d2476a1acc82f1de24d5cabc947b2ad2550cacd876304ee40fc1ac84410bd20de43ad873d09fa466c89c83b3283a42a28cdc7630eb60de439e84fd105e3bc49ab957928f655a4aa1959b04ee40fc1ac876f0ed202f496c829929b6089483c81fb07be47ac17b82bb1f4256748cd9580aa871da4aa1559b8ed2239c4759543a8b60c642dc915ea1535674ac680bb161e2a545a78b33169a2d141c2812f0f0a05d405b90a8a937566c5ad519b8abe22244058301164656849c34b6b92762494aa18932905f0de4778861d0ed20c74a3582ed05b20baca6c85fd0bd209dc8cd84fd207e4d5c22092a51442202419a85e50b8616bc1e8863d099a568c5b594f9105e2d345c3949b16b520be9648b4f2b1620ba5b5ca2116d65672404c2d905da1d8c3b4947b067655a418d85b90c7a163c11a867f1012052c1ef55a3a5b245fc8a9559d946e28545178a2d06be4e1a5b5cb6b169a2a845b78b872b0256725b5c55f11122dac59184c116912dae9c387892b4204bc2608b6b23c62a72ad0cb2106be2a42aa1c90f2a86247aac4d5891699527e51c8a2f055a28a205dcb2316160ab459640b9842e038c05c80bb017a5234a4f559f858a466a964c785259247a2a4dcb6316762cac5bc8b7f07021e1c35a949aab3b1e1c7aa559b969a2e1c5c48b6316762de45bf83810efe5332a9bd58b169d4af62dc92bc9bbf37c41278ddea7e728c45a1832116493d5608393f29cb72d7c5a183231649383e7aa8e5b049e383a7aac259049a3d52a3ec7630eb60b8ca3e546b8ec61d6c173946aa403080c0839200a85f0824a175511842e53ce9ab8168a94f312c1938bc8a8d32d3459583231711470610791c0a70b2e345a79583065e489c51c51c184062a528cec07527093eb68e08d8a857f179c15f4ef1889a03343b48ef12a4e1a94350947b01420ecc7d6827505ea0b8c96c8315291a46744738f371c4e3f147d78f5d194b0a1c652519da0fa4672778c2ed2a4d31ae58a8b47055a2dc23aacbfb18d62f4c63386f90ea93bb65188b5f065e2d0a775ceeb1de2122c776544f81d212348c54fad8eb60de43b1944f0e7e549c350947b0d4a0ecc0528faca89f549c350947b0d4a0ecc2f48279289e4b6489c544f8d4251ec34d85b92ad22bda8edc3b322730f7c22095369f8322dc3fa4fb58ec61da42dc82431c8254448a948098ec61da431d915329e619fca3488089f5b16e42259569237e10e406c80df048639048ed94a7289e14fa725c93b123a0c8c4924e418b72090271cc025227132961288ca49c0b381424b848d1f8138167da848f1f5937f671c8dfb1bfa122c7024e399c72125c2468e4a9c7339042478e38aa3314bca8c5599894253eaacbc8b72b2b198434744af840612baac9c2a9147d5646624958f85522e92ac6d58921f2562c1568a8f06be2c32ac5cb3d06be2a8aac4cb87055a2c62ac3d587128a25841548942928b0acc1528944ab0f24e448d82ad124956163b1875b0e761a6c8cb5583a7ce2e32ac0cb4d15420d7c59d557f9e6e3f141288e26aafb1a842f2557b8b22166480955798eb61da4a4755778056547624b9138a99719f4a8e4a219442532aa46c44129195436101950ca9c7141462d539b820e4e6a1acc37106b11f463e88a70a7330ca49cc54cba9c6532a8edc7710ede42ac0a291daaaeb1dc43b79573a5ea11ea78dcf1b09163c12a6aca6529aa2b5a269c1770a0a134aab8c90712c250644ad54d98ec61d6c17382ed0e7952a63b18769295150761bd87630eb650720a8ca6529b20542ab7c0f1024d1e9e08387a697c307f49494a81993a2f845408321098155b6a5a904aaad73fdc3678ff2aad30e7c1ce83de9443538c103820114412b16ab4836106ca2b12ab4cc0f06be2c12ab3c0fd096d5596131956383020dcc1ac52178a1a485aab0c37904c60b348cd555f8dea05dc28884deaabb03cc33f555b90a2221aaacc3790ec61d6c39d94e98d36454a609c14f0a852c260c394e895932c241b0836515912c26584835f1825555e2358546a2070df488155558f024b9c1df5553932e27caaa8c75b0ad614acaa6554f83ce07bc044907caa9b17c421a8400aa9714bc39c5203841a480aaa4c20324ae4c4628e877b2621551e3438515258d551675c84152071485e3be83611ae6485c39152038126146c901554386be49caaa0c0370465235609888d525f554fe09281c4a423148c908511f8eee447aa9ec10102a5)) (q (ReplayFast.packedGroup 6 0x44e629d8740a1c31d8c3ab865aa18f175488550bb8eae1d843734fb58d423d061bc87408223174c885407380e63702085c111000a042a778c5830bd61b942ed4eed8066191c2c8825722b93a6674c8787056e26ec4d389970e453a665a98d5716661de439148bf87c6188c3bc86050a1a1bd432588bf1046216c2708e5b83a610ba6bbca8f15460ab454a4c2d86c22a4a5f5cd65254a151a525c32b063e292a567cacf17d60d8c6164d57952a2d4c1b18b32960f0d845834ac5958a5402695c295180d337e3c2877b18a133366508cab0a222c0a654cbb92b11327e12382551e8132762cb90ba991b009c6ab4bdf84d22f7a645c1bb2b3132063c0950a98db0814a984c678efe53aa61dc6fb299d2f6e360945a86070ca41814bd98d7e514a527c219149d2f56315924296ef1b04a2c4b6b8e0633325b3c6ff28692ce636393fa965f16fc6bb4af78be24a5a33dc13f0cf5225e1ca889694fb008469544d58a9a1352539c48d19bd11661cb84588fcf088c3f3412b825e04aa21cd5690871260672d8a7313023082539c31f065a2f524c0c32717891f46015907a8177014c3b1875b01760de439d830d8d4a0eca0a8c32b065a29f2029c0bb00a60544abc80670ed2113406e844128fa0de414185f3257a425c18a88e71f9e2f6c0a880bb00a6037403395790eb611341ee844106f20a0c84b947d0ed217cc95e831511ce3f3c3b1873b05ea1a6c031804b2ab2163c8709301254a0c322dcc2b3055a2c42186d4e706190ea677683a9130230821d4c32d0662296a1acd0c107510c363e88c768177112c029830d0c320544abc947b00ce012c3b4835905c609dc18a91dd11ce02ea26ed0111d66103c81943598eb6112c029830d0e661a6c30c81512af20de42fe80670ec61dbc30e87691b6a16e4a5d8af711d6037417a81c509b90c363b1875b06f21cf427e861900a60544abc947b0bfa018c033876904fe09dc22580db08820c348ee948d06b2239cacd83152616079c1708089254a0f845108a7315f7091c12a8f4a94e718743b493852b12527c964855f110a21545b386cf065e3d3c9d98f7086b3014c13b861900ce0c348ee844b02a255e4a3d804b06b202ee7e28f5d1e6e0a1c1259589293e02ec82f8b1c86b309dc0298067061a47743ad844b04fe1d8c1bc873d09fa18640a8957928f6012c3b494bb062a0c64170812903ce4a943a28358861b014c031806707b20f4c22080e101b61d6c225827704fe1d8c1bc873d0c3217f40a8957900961dbc3b48db52976345c5398afb061a0bdc597941d23565534aba8fb51d0a3ebc8638bda965f1874a3984a11f6a137626e8b6a95f71da4a5d8e4104fe1d8c3ad873d28f617f438787710ede07e4aa1831728b652941708afb03223f247e28e851f5e3bbc7df85930052463257dc61d09ba2ce2539c27f0ed223acacd8fb52616079c04484e32a99135e26b8c6c93030cac539415182a21864a35415182a251aa4bbc977152d25e660f8bfb06be2b9a4bbcb3506be2d0a417c5f1080120267f9824b1e7918f6ab09152839705740fc41518882014c13b85e90ec61dbc3ad81510b5e51ec31e83351b6a4b620a8c2e70ec60b64029827706aa536427e82eb05da09fc22580670bfa0c74025861d0ed255f419d83d31a2e072c603949d063604a40f3813d254a0f64a8c83591772202441794d502a10d66a4f95892b1a30ea0e5c05300ce1da4abe833b29b20bb41e98d1705f20b9c3b182d904ee0d54031844b0bfa0c743b8876f0c7202f496c909b01c207e464087692afa13f4025870f0ee21dbc30e835902fa50742998b2f16ee476c1598afb1302252c4bb8979039625ca5bbc931125a24ec48f892f039624ca1acc61d167213748a98fb50cba139c1ac853f20a63e4c80984830b362f6226ed3ab23b50d66510817309fa114c27384dd06b22bee1c082b3195113762af8889110a1f3c43a8afb09ba172c6148bf3183e35cc62144dd988a308461583e309b92bee15990f92b4a05540988c6715f6327259cca2109fa18745b5959d1f6a139ca4d855f11121f3c0aa813116922ddc54e87d5167132061ce814b1f6930ee9718b50975f0a945d74c07807a39025fcc1e709ed2f96287851b19192f8e2478e9897bf0624a9646918b3600ac24b91cd0d212dae5b5890497b725b449382b312a12f669e4868e976b0a941598bb480a71d8c77880530c5e18d4327903f06f2548ca3e801b29912f261bc9184950f0cb45434a8186462ca2029c44b00a502e616c831a80a70de43b1875b00a602e439d8a8117830bd40b64abba94e0c7c1968be4950351ac05ccef100a602e47788053067251ec2f482170fae44e4a6c82171de247aca79482f855253341018aaa90130a9415990f915620d7c5cb47d7817a038a3e6c35f17f11d167e284c184963cda029c3791de21d8c3ad8053105d0d6662585cb1891069e2dc823e80a70d641bc8ef10ec61d6c3b485e910121b2c350873d207e4d5c2209579063a0cd4abe85af07ae0f4431e84cd017a038ca6d81fb0eaa014c2e184fd0bfa1d8c30e87692ae2368c0d38c1d1792298c56a8c3b184e2fc409786b5098221e46b98c410a5e30cc08387cd02a5069e30e855f259222245e584c11879014e15987630eb61cf427e874512fe2f8c64f8a85160630346d184c102ea0d7c32e87d71c62) (q (ReplayFast.packedGroup 6 0x340c1778d670052106c38c85e1218500462cc839507120e3401a8d27271236742f0840d04ea338401488ef00de20c441d8837107a1f2c45b83f51a9e0044681885d0bc2345410f8cb106fe027c69f93611b561984074845f2b2a136422c88930d1a0434357932f0e2616a4438409f8ffe087c33180e711261e64117809e8023345410f8cb106fe0b8469f8663112616b42d285ab0b5236446de83d5197a00c400880eb02f21a3434787770e221c5c928889c806b166468a8035076236ac115841b081a105c6708d9d1b6e01f40dd80a7019a037465e80310492448201ac5e30b3232c468a837f1a060d144778035045a34fa1a2cd030bc616641d28395196234541bf8ce1199234fc33180e7006a42bc2068417287636ac1a288c1193a49ea1a2c21f0ffe217444990e30586346c9a485ad0b560d1491586e30d6500d6073866300560e5410f8831107620dc3ff88930f9600d445b809f058616a4441810d0d1a1a3c0ba834503fa4f1aa1dc0e70cc6178c2cc83951a2a103420b8d9d1b6e01f42718403086636442d687e7067e49ee13d8d66876303cc1d8841b081a105c6708d9d1b6e138c2509369211b162423f43b18b320ec468a422b8b32345411583b1a8760ec4143908d211e22a493d543b906a22b493dc5e321a60bbc6b3422b845a34fc07584530cc6178c3408599074a0e5468a821f071a340c25b802b215e20c441d88370ffe224c3e588b721c616942d58883021a3274346959504560bec0fe86cb27ba50ea116c5e30b320e941ca8d15043e0b849b08cc91a0636ac014806d11de03a433088310f32423c449822d1a6113862ab927a839b0f8c37c817b1ae6138443d81cd10b210ba1a3c175068d578625d8d2d096d577e1b68d108fc70e1409787e2abbb078c0f8816890cf079c1ab449ba3d2126c4338886abb714041f184e0abb31b04164831a89c347a494884e0a8ef1c14a3b553b8ef254eaaebc0bd25b241840fc86390c25575635086ec9dd71af43774e059c0a3baaae9c951003d574607590e2980f1da46038318975f17b420345b98b722d0c5cd82a9183d16e62dc8baf16b9416e2cc85950b36416aae7d5c90c3557362ca859b20a5572e7d78fbf091a3bba9f2c32d27c92a2e545832b189d57262c185daab8f161c2ed55c58b16186aae1c377050557068559078ab7f345c5978b3881f30e2c09e80f92b7b1af418b55bb858e0c4aadcd285037956de8cb865a845308a43cc4ab59a2a0e241c58a93044e2ad2a45c22717894b1e013819b013930061b18be897af3c9c80a848d20892636103820b131917468af873a8583178c308423395be318c28e8c5c8017169417d824f0ba2227c84387ff0466002c160496f81a63bb243bc0e9091e21b633084608ea7061c07f474f8a3a080c96347498306085429681c08dc721dc43646958d2a163a0ecc38d0c721dca0e1c213014a070a0eac2df216d073e2a8854b18f62bb44b7854d19061a043a781d5039e1d240ec86e317ae19c42c787530d4232225ebc54f0a96154463f90ab17ae56dc6a94753a56e0d741b18c0104d64f320ecc5510a9631ec643854f18fe1a043a981cf03b21d24083948b063a56dc6828bd705ca42daadbc32516c556d60408404ab6704ecad8c21102d156be171835691cb239439052538e42494ca8155adab12163c1fc84f8ab570c8c674532d8a8e4cb2ad4c18d0e160d5a6c3cdb3091a361a897c6bb225d569e45490c4a56f148c95b9210aac30e84ab055a5867205b2acec18b030e007aacdc46517b24bb426487610d86079c840858f07fe13ea92ad25507214a369468390ab1b1bfc27d5241831a4902ac4c7030e0e163a22dc59b08b555e604284068d7f16c435f858eaae31a1c644556980fa029a1f8c5510a9a0fc2ab0c5ed0b1d556613f8ce2aa3300a4a8c884907590fde2a8854d00ea179c1fb54358f2250d2aa1c015024d0fc6420879b109620c41f88003075954662a8854d2a3147be2488db88a4f15342a5852688b7122c1d791ef0a9a153c330845aaa6301f400f45278e2e149aa8ed38308b90176129805c87df15442a685e107dd0ee62a8854f0771546603783f0aa1700ac24683ab23de11762a6854f01d21172a80c0f3003d53e635d9146a9d700cc1dd54d986521742871c66b0581018603090e2a52b008402c44c3a8224a5426154d58f2637d2a67c7190b2e182a3fcc2210ff153361c586bd0ee5532630a858ea147081402a90a29b0b021c6c254bb8d86133295dc17524ae4aec99e52d182ea4b4492b53bda77a4282784cf2d1e12102c78b54a78026030412190a0a937425ca4684048ceb19e433a8772899f1afc3b98679099d52360609060a8fb16d412154738cde19b43b9546b8e020d6a6aac1192375134e1b284d29aa335546a881f8a8b71ae435b858ea8b33efc7e4848b1f5d514e3639283165e0ccc59c54358d761b9aa0ec5d92789229e453810e97f72cd41598bfaa7f7175c88553b38d3e179298ec78526394eae3c58738a70b1a4c2f244778d76133202fc47709f5017602f800100b94c062cd88830cc62a0a971d2bd163626dc1558b4e8b7716ec3b952bda57a0adc15689a2a57b2c3c15789a8a52f044c1c691bb03f205fc9275243803e46ec01e82a0a3b72d444dc82b7171947363388478a33707840f480a52a1e4c9a8aec5f50801) (ReplayFast.packedGroup 6 0x144c57755ff8a3a080c8d955fd8f261bbaafdc4e50e1957e628c851316e933be3bd80b70c5633ba25cc4ef097157de5878bd5168957d62f485eb0ee557ce5a182ab162157c6a0f8992a8935304a2455ef85b22afaaf6c63f1bb20adc4d55461878e1b1ca304cb199620ad41598988abd72d4459f8361172157a634d939e9427284c1588c50abcf2d2c5998d731689579615989e6abc70ac462455c1a2a6163c2f79060ab430ddc0e2498f931e28e2649caf3186a324ca0f8c98aa2b0cd437654d38eae19faa28c277241950ee393872b097550a6396873109754f1e35e932aa7071e2c3774c118bd217bc9064ac7a9a62c1c563836518212c1e1af8b06a6e34b04a61937093f70acc15889fa9bb3278c6ec8b42a6e3425c14e498f931e0ac45324cb1930e28bc15b8a3888d311a409fc13f19614d5603f80810bf51a4e349858ea5e74d548285297822a05aa508ca1123b549ee108929702d5284650882b5056627c2508ca110562313a915c1e102d5280e501922b16e149469609096a4570ac461a51c9856a0adc5a340c1871a030404281f8a2bb0b9c141514f9e4e125c82a5123a246453c82982ed1f89453e24b8f24a2470bac7e24e75849639d25dacbb5173e0aa461a49c5938a0a9c15289e6938b2e7c15889c4a1c7151c2a190bf89c612da857d2f30a8d2c2658485429c37166c8e44a178b12285a6e4c39f078e51424e6c8e11b9227326ecc2b5183d270615882a51381372615382a513dd27364e682b1174d370e16390b69b7b047c3e34db780560eb26d5d0bf1e6d359e1cf83c7027e359a6cec2770539364633182c29acf132c23a858e9a9f00a42ca85a524cd34fe05194b69a4f26a419189a49a0733b479482ef1fed33b617a82f11de91ed682982f11fe5003619f800d04c1097e014806d01361ed43de908f1076097c2b783ac99c31ccc9ae4cd1965e41e48f990b72379332682890530e323fca65ec0bd054132c635d84ca97cf176c7e24bbf8272184a005c66300152afe3639428956b09ac384835a942f099c875496f85da0b8c85b48b3ab8246f2438c2ef0505136624f84d890db00844b748638bea13a420347f19b0a47cc20147b9810210dc20146e389d245722fcc24322b600fc83045ab88363e0c2d58ee5083a47ac7c845ab8f7217e41d98027082a16ac24e86e30b521fc41ec896f1c351fc62d18597072e01ac07486611f1a0f640438e1d1eae00cc11095148dc70ecc2d584a91f2d17e61d9841d0dc63e3c43187f10bba0ecc0138415083a0e6c07487b9006616a47c88f8d0b22168c25485f91f2e3d5c330822100da453a3f8c7f1076616ac24e8f8e8fe310747c887f110c70f6470e47f1876612a40748483082a1ee40198f971f1a16a420384050b46134421383bd270621b23dcc3cf1f111b8e24e8f908b5710747c845a987ae3e4a26cc6710763138c23f437f9ffa125c7ed43458d4e0bda117c2c5236d08b630887f1228108ae0ba83630351072628881c882f305e4114c9bb056e2d4a0bcc2b3056a27ca008c1791a7e00441708d02802308ac6b380111b6e05e469f93611b561d9c3af81e303d604040cf848903820b8c6e4873d096a3762008c22902f234fc0088d7d03e207d43af81e303d60e2c3b691eb068908a600893631af905e60088d7d02f247ac68a81e303d607c40fa817905d6354417d876d0ebe0bd43758dc90456359c3b3838b1b6e1cf438d8be7179e0cb459841798456359c68a821f0ece0e243af81e303d60e2c1c68d0301ce05e46db81c1033e08b4693938904ee09d46ce8dc30e7e33841cc806f0e3a009c0d08abf156608a43da422d9a2a0e241c6837e82f3340c07380111afa08ac6b38d15045a09d49b183b31a4e3724241849d067e198c6d582c3100a200443187f31a3605e42688dc326e232446ce422d9a0608ac6b381e303d633840de819b045a08ac6b38d1507120e3411782771a4e0dfe19f8287155108be6e48d671a2a1d9c3af838b071a370c39d8719154e2afc1138ab2845b340c1158d6719c2066c0f181eb037a34540f8838903ea0e2c1768d5102d60bec50b8ab7065656820d0c06f0342104c04e422b83e207d43af81e303d60e2c3b682f105de0b9c11740118022370c13e837f1a7e08b4681822b011600446e182771a4e0e240f181eb071a359c0de819b067e2ad4554437f845a07c40fa875f03c607ac1c5876d05c60d1616c822f9aa205ac37588e6845b00446e182771a4e0bbc6b381f103ea078c0f582eb19a23542115c0111b8609fc67040358caa186a008c0111b9200d41718d3e806b00446e480351a4e08ac3fa880305e2359c19f8d1503e207d40f181eb05ea0bb46818d5101ce0bec15e422b806a349c0088dc902f20bc46b341798bc6345404fc33f19d900d60088dc903c607ac01a8179013e09d417a81bc82f300a413a8ce0813f00446e482f5006a359c1c683892712367468180e704ea10342f08ce100de066c04e87b50f721ef441e90a711660fd40878cf722461344241870f0a8a36da01ac01105e23722008c011091636ac9b08d3f092e340c2488db70d0217f468a81f10ece07d43af81e303d60bbc39d8d67006a338413a81bb1a4e0bac19f8d5105f62efa01ac011092e340c2458dab05de359c38c93611a7e166420d80351b3a4e2c69382c10fe24d4a01ac011092e))))) (q (q (q (ReplayFast.packedGroup 6 0x1474101877b1ae24a448f441cd8e1e0734ae288f310ae113c47d48578122215c4a148f38e1e0734ae28091128623cc223894991f6215e1538924839b04b442b88f3039a111c4b048f392b6080c3bd89510a4a02444a183a10746254c8f48885110e215488788c71af649dc4ac9241129208ac20a872290af04b44ad82030ef6254429281910e1e006c1ce83a1074623ec05388f123d2150c4439241221e17344a441cd8122250c157844111f504b6096844912c104b60488943055e112c47d4091812204b40e6891112d2215c4b08cd912ea252437b89510c0a57fc479497599b20734096896910ae2584b1489531222007400b801b07420e8c920897512b13366048812d039a25a448880bd06ba0d8c4a4923304c60a6c3b18355058a45fa4bad22f2ba525ce49689730b9625d25b3c0bb28a10736048844b003a005c00d95d312b658a44a9812d1222146c04888bd129205d410180bd002e161c1cf83a1074611344b086230f0a158c443910f039a25642d386ff0a5e13ec4aa81dd01760a8412187fd12ae2d9c3eb804b00ce241c09892aa96cf080c04580dd21ae4a4c0809089120d22f605d9232825b024405e96290742084c4a980a50fae35d44a488bd16ce2564096884f12a213f429c8d7312b621d4442844d00ce258448382090ac504b645e812d2416256a096d62912a622f430c89610c4625443c2812c917b215cae28091117a25644b4885712c21de4b1489530c4602f46ba8949014a213c27e8951039a23ce225895a917b024442b8213014a1f5c05e838d073a161c1d083a30aaa356c0c181f90ec62544ae283dd00ce0a8484d914d11d63f3a42bc44d0121213e1ce83a111e225423f2c30b04851d1e3b4829c8d671e042ae46278efe172c85145a787420e8c9bf458d8dee57fa26dc6f706c657fa214cebf01a63962048c0910c6a58ba1d3c263050506b690e885711790246048895b089258ba048c8fb2c52254c4a8858d073a0e7c1d083a3041a3aa427e809112b249044a481ad074e25a43bd86f723d2221c88788c709b610a42d389630b9a244429889550d4e1a1c38f840d20091736049822a8b4f58bc2ec962f035a58a44a984db08521d4475484fd11f608341d389690ef647a444388c7111221bc1d183a10122256492089490b4e251c35996228b4f1af42e644db9d5213f447d962912a608341d389690ef647a444388c7110a0e8c1d0809112b249044a4962f0aa24cfc35484db12c6169c4ab86b5128e17642e6c7910b9a17f48ea45cd8dee1c7c34094548b4f1aa4a3144db873e0e8c35886af128e1ff44ab43a787460e840488959248225241c185551d5213f447d820d2c52254c4a8962f016215441c6878d1a761bfc29789110ee613ec4aa809302ea07740f383a712c61e0484190d7009604040838169120d0e9ea6686bb128e255c099916b0abd06b675484fd11f60834b148953016206b43a3842f10aa22142af41ad91f658a44a989511d5213f4058820d016a06b421185fd01222564b17801b07420e8c8f48885110e2154887842f0ea20e9c4b48d3b014e3a9a1d3c3a3074249044a484fd045624442988d5b12aa1d5c8ea85c30bb24c1c4b141adac52254c47d80b112a2083475484fd016a02444ac962f11e60e741d083a3012624445b385311ab625a44aa86f30eae1dec8f48885110e21544638add085e169c31381ad0bfa106c8ea83dd01a638da0d6c63f07260e841d1841f0e3e0e9c24586870d0a224c818889f0caa173481740919d5213f447d820d0ab658a44a989512c5e02c4479839309a20f8c0d685fd016a108c20f80910c3225a429e877b263e1bd42418885110e215443a88c715ba10bc26d871f0b4e189c330859b19b21f9205ac84f10a6215444580b5085d06b6b14895312a23aa427e88fb041a58bc05881ad277a47a49618884a77b1dd43c091d50bb2258a961d62912a60f8c42a8875085e35cc3a68949117a098ca838910835b3aa427e88fb041a58a44a989512c5e02c41c6801b0116029c0dd81b9036606b48ea85d907ba258c3c090832c4a05a40b681f303de4ef2754c8fb2c52254c4a8962f00360e8475480a72c3a256428083e3206506b6280962912a61dd43ab91e92aca22140d689489d5358a44a9839d074223c496189590a020f8c7548093122209f413b906b23e94b0e1d083a32482587496184f3129224440f486ff23ea25a412d9548ac6758744ac562fac5e2492096d62912a60e8c69d812d12b2252428081ccac6314b4b0e5623ac46255ab17c961056a23ea391c3630e4558b630295d2ac5318ecb14562b92921bd49208958ac530e7c1d080c90875589e0f381df0381589647d890700aa249247cd62505620a9447c562591ee0aac48d56238d76518a820d0412022122c8275621873e0e8cb0fc13b099158760c192c28e8703243a1561b8422047c0e05619858a56f2b0bc5850ba656daa40c6f51ae21ddc3438875290158560be8119038150d62ec9434919f1abc1979317119e1b52b09c209223e203c1815605ac0a2d6ab08c9f905623072b07c331065a29a2b06c3612a8d57b6af68b5c89df1dcc2779608ac171cc439587729827304c2a3507786c641da4e0c9c117360a9c4f156098cea11faaf9d5f31355581e3ca91faac0b2a5ca0f8b60ac070b1418d560186c21c8a577c5010a36) (ReplayFast.packedGroup 6 0x24601a83dd0121161e2cd8597202902463da858704f609fc048839d07420e8c80990352086414466495cd20a633dc2459597115d1ed62c3827501220e841d1868105ea0b8c260903520861ed47b68f251f2603a419f91410cd64d6a44bc18106a521a6176839d0746572c43488f9091a162c7f648698b1633b22c3c0911d6a13061ee803481230e7c1d185c3117a02447528eaf09823a142c386ed1d721b3c12a893a8b0f168c2ca82f505c639a473f848d01d236648c5883110661ffc3cf8a7329b25742260c0350b0e0bb417588fd039a46248b88e751259024645e827f04ea09ec480809105da0bac0e69189125a07348c488f50b2a0e7c1d083a304963d1c7a68f451e923d3c76585e1081a191c2d18661112e55da048c03511ee130449c864729be21a4048891a8983095426048f781ba446447b490184f609d413f83a122fe46e4142809111fa23cc43489011eba0e3c7af486990d23f1a480c5950c8e23fe466840d211e569a47ec03505da0bac1998335039a46248bb844d12e522f62e18393073a0e7c1d083a32006401c8058e9b0b4609fc13a827b202a3d9c7ec957b0c8e22f48dc828501221fe41c786611f5e0bb480b48bd873a3d9c7a1824b050e24e488c891a8d0b46244b544638a9e153423144dda5de1a1480384151d350fce26e88bd200e104c74d43b781d60eac418883d10ba1e641f983b7269123ee9d6810e88b31984347885d107a1ffc11180eb1a360b0c9a484591a4646749684685881a1a1247cc39d0b163f6247bc8f9002d22f620584191d4d219e3bd8dd2908b02ec906468588363a9a2c5c38f002d12fe162831506261d8443340538b32211201ac017073e0e741ef84bf11ee1a142c582b3128a240405e844b29b625fc4b689150a3622f401a88fb270e0d7c4a58053246123ee129838f1c9a1cdc71848bd873e0e741ef84bf11ee1a141598901128a02f4a6d891512da112c4bf83a1117a094c71d8e43081a394245ec7892a522244416938727ee0d7c4c188bd12951a162e18449089a1764481868511fe1e0400b832d262523de25f82b1002d23ce7dc838f1fcd23ae1ce83a10746401c245902c90af0e3c0d5484f8b32183486088d88d0b1aa4357946311f912fe1cf839d07be170c25f8449089a176449988f712761e04a19888911a21a1435487610da21b64340831d179224f4475868702da048c4964685889a23dc2248933041a0e7c1ce83df0bb224ec2e19463125e206418e8e4b11d64c0c0b644bf924e0e7c1ce83df0742571c49c801710ae1a1435e884f0b4e571425f92ef04f621a61c78ff48d0b0e7c1ce83df10ae005c49c95c7124e24748bf8685109e0adcac38769197a23da42bc39d0b0e0e8c88282eb096e0734496484f873a0e847d78fb90b4e1034ae28fc68d0b0c7419089052c4205b489e892f02020bd4170811f02460bbc35a890f125a1a143fec7610eae1baa342c3a1074613ec1ab89312942247a2d3c78b291d12fe49386051279126609c83372385111e2d69540839b0e741d1812da35a405c794848d208d00763b0873a80371404a20401790ae007400b801b0882574c096895b0a96215c0e689690122250c1c383a312a618ac05b868512b234ec2d3852f088e244427e895502e60774101855f11122214443886910aa1ea48878431085e1ff44ab8131097e04cc483894700ce422408081a5081e12623fec39f07461ff4b1089748d0b04b44a9895b10ae02444a185011af62154442844d281a2582223c3a107465632138c6a50e8107360488943124a07346b882a711f507360e689111292111c42782710a6225541bb868712c60e841d18d5b0eae1d840c192410d023aa2223c68510ae25444a9844711e525464ac8091128640144a8485790ae23ea4a4c6851ae6213e66c895b039a244427e85032c6509c634285fd19b2256c3bd81cd122202444a1884f0122250c138894891e7007400b801b2c5a2582138cd711cb21a142fe8cd912b61dec479870f0122006c2c583a10746254429e92411d7e09c44438283118e0d743904e598d0a0734488809112863964298895112b218144b08f1f11f6111c4a99005a59a3afa78fccd912b607344888e590a6225644a8809112861dec10691e9110a21546bd89530d0a181421f89609cb31a146b9c5fd19b2256c3bd81cd122202444a1884fac3a213c4ac8d7111f6083415791e912c2221442a8e5912a11a164a88d7312c20734488809112861a14b0e89591d7e221442a8e599af610fc4a946858e1e336434284d10a7a25440e689111d7e049472c4ebf99b251144ad4e5999b2256c28c877b11e60e741d18887118e51e438f468599b2256c4a885190ef6073448888f307420e8c4ac92411ab614c40c187610eae255472c91e92366221c1ae8851118e1c7c34086870d0a258c754808b03761094abb848b04fe3c7a754c1cd12221c3c0488017073a0e8c75492a5037a084403496251bf93aa600d858b04e20a0c01a82eb0dd1396666c895b1ae62584106844d11f535ce31f80912b0d35c60e680a51221336622481cd1222336429b89510e1e2584ae2860512aa0734488839d07420e8c5eb81bb25dd33664a881cd12221c3cb0389612b8a18140e689112c6225642868091074240ec1f18953088611148314975928e04bc48348f387420e8c37b962a889f)) (q (ReplayFast.packedGroup 6 0x250c0e351b98666481a8d2c20d2a8d46861919502a33f09ac2c7435b86b607e414991e492c314c40c18960a337028c47146458c8a4caa8ccc17723da4fd49fb4645a7661a7c3728da30c8911860748460a32f16d42d991898092007a8bfc6ff0e7545de2918c74852318ac1485175a2d6196a8b7c7790c0a4b4a8b5c7690eb61ba28afc4a122cd454e294856b03be053a467c37d038916ee2da86e1214a51cc2fb858e8b6f16dc2dd445588aa233a00bc01724f5452e00b95c08d27005c3495141802e585a89dc017258944ce00b94e8942f005c50b512b802e540234ac0170d2944a600b95308ba3005c2e8511f802e56b288ec0172b11442e00b959a8d7f005c35f50ed802e56da875c0172b39435e00b95b8a1a3005c92150c7802e4a12851c0172335422600b93fa8223005c0885085802e516a6aac0171aa9420e00b9244a103005c863507f802e532283ec0172a4103d600b80f4a0df005cac25063802e553a81dc0172a45368e00b8da28d33005c34c5031802e4ad2817c017264d402600b930aa00b005c9274117802e045a7f6c01722a53e3600b92869eab005c9504f49802e48f27a2c01723893c7e00b91969d97005c8754ec5802e457a0dac01703693afe00b91329d5b005c8954171802e05c2754c01722153a9600b907e9ceb005c83e48e3802e420200fc017003d163e00b858e8b0f143431186050ef21bd42c388e30e3d396e84b87f1105e523272cc13120dd392e33c84e50901376607386630fcd026e0f5809a91eb1df447a48678406219a664c7811991073628681cc9ba71df4b004d9b86ea49a26b9c40f2a3135c637f954a91c3238495e42d1830a0b4269dc3352c31348e3c4952880c304dc030498d841e26320c3c13d2b75017e0c3805e99f31adc9c24cdf8f12337a1b8c3712b3d33b600b91ba8cd315343344ce7870a4f0266cc3252785332e10690828e4b1dec3924cc98652515a095c223025532c60fe9210994f1e048d04be58c465062539c77d2899293e28c8ce6940708848ba49fb870a45ba4c7c6c121d9260e2908be492ff07f488f497582fa543a4b9d1f3223925b629981c292d705d499e49698f1e49aa182c79521e10a36358812f070e15340bd81db27822034146830492c7060c298921492c3084409081c092b7120c23f495982621dec19886af27fa4bf438d91e09213142c48441ad87c606b24aac7dd12a9255e27e960692ab080c28e889124bd254e10d8d4c92a3120c1d995ca92970df4824494983fa4c446b1463d802e18f2168c2d106b5251e3c092fe928b18eca61468d8cc64f243464943802e1a7c3b093fb0bc924f60dd9568857300cc2d68249057124ee2ba8ca69273193c32b947292671ae42e04931840608040ff89ec925f080c28d8093210524b64e692e2924f13ec27a86ff0a8d249600b81ef0186031ca80816a923f2dbc54d8b47283e2dd248eca03239257944d7491b9bb227ecaf649159962263a488c59b075d243e91881e92035241e3c8937490d31ad44344905aa3648ca481c7630e79240635e831891fb1c041ba91848dab1ac419186d491f341cc74348f78ec21cf247ad601233e46d2479cec51d5a402420a8ea291d71bdc107960c88b3154422c48bd8f060cbc7aa48a1814e0a0a434c455284d201e05d8cbc8f6b08249c946858f1e293a2f3c593275222822e7c213014a1f5a2c5c32d283d161e42d882307c6396c90c44c186c6469222cc62b19f10e8ea928886874319ac2e7439f83ce05aa1cec0bf08750e4e31192c8839b0f8c89441a18d7a4ca204dc1ed0ee502462cd86632ba2201c46593b6806b1af418a4017873a00d400b82ed05e2026a00bc3a3073a00d480583a1200e405c33080171fb2024413b8f670b9e3e0c16c809a812300d41ce8fd90746402c0489015191a3c0c175809b91f23eba00bc39d006a405c048827d05ce0bbc16d85871f5e07347818f83002e00de0139358806b02441d08029006a00dc7f3827d05e20b9c17782db206e40e47dc81cd23123c447c68597227624b201bc03507420d7401b903905da23cc00b4037806a024401488eb0b360ebc2cd803511d60e8c1d0902d0cc2024441d88370f9622dc6c78f1105d63ee48a595950d1a40d438c86cb206e1954ae340358122103c01b803505d6068201ac4c10122103c01483ad013600d413b827d006e13040488393073e0e8c7fb8fed1fc63d7c330848b0442179c6cd8831211e224c46685ad050a46e479e41a1839a1a1204dc091005220ec3de81a100de103c963809b013a07fc41b88b7106200dc260839f0746162c7df8fb71f92122c22c90d0806f0bc434084c1012201bc014808b07260e7c1d182e305ea1ed46818fed1fc63df4074848d1996088c418883b0ffe1e643e595d1006e043c17c917f23311ed617a82ed05e21304048806f081e1ed43de883b10d2366a3dac091258e162c77745cf81d615be19f82c3210a4502260c0910052103c03784c10b2a15cc2b78393073e0e8cae69043204e0bd41718f251f2612341db4035812201bc207802907260e741cf83a3006a15bc2b9859b0b324154814904505ea0b8c5eb83b71f2900d601a809100de103c01483ad107620d43de88ad0136432c15b8016806b0244037840f00520eb441d88330f7a1e7c04d803507ba41441cf90290b46005c15882b70b9d) (q (ReplayFast.packedGroup 6 0x155e02c92748aab01648aa429980b20a622a9c05922d9150602c8db4836b01640da451180b21b92223c0591d590fa602c90a486f7016487941f980b242420fbc0590ee507ce02c81f883db1ddca2541e582ea1bdc472419984020d7c94691a682cf0a9415389e882ab4214375407396020fa202cc37b02ce07dc0f981e503da0f4c1ee8d951b8234642ca80591b5e0664a27848d1b3220c441990870f3e055403982ed1aa2093c8ab8329088d05566e6837b091616546cc883b106e1f2c45b854080b3059c1ee8dc1195e0dec02580591b76154c2ab855508a62ba463293db1b9a341c6a1802b092e36642888663106220ec41b95770ffe1f2c45b86cf0cd24924441905f025e07f464d90d902a915061bd8497005604041d280591b76154c2aa8453215a565425b85408a230dec02c8dbb15d24f6c6e68e1b1a850fb601e922286f736041ec816685f716b444941678a220bec1f681670a221d743b586eb0ae215641bd45718ed614443ae81670dd633041f681f30ed6239c1298317145e0b6c53f455983e61dac1708cd687db14440f981e502dd0bee0fb81f303ca07b46a841678a2207dc0f981e503da35442ac80591b762ba428881f303ca1dac17a82e302ce0c5c6a18cc11a0e36bc1bd80230ae2360424683ed05f629222b8c3b30ab3330428881f703e607940f68d5100b236ec57485591b5d15b61968ac88ab301646dd84a9095a2a2428884830ab200c41268d0706f603a49be45598a2201646dd84ad09522a245ee848307db0e6c2aa85591a0e0dec64a80e9231600cc08685730ae215b42cc87c11b8e1e6c42e8799279e0ef423083ed1b4114463b78d810a2237042ca876504fe0bac173876f19ca15642aa93cf151206646b58da1081e01bc1d6883b0f7a4b1a3b2c2e705da1d940f282eb03da06f462d476585ce0bb43b2875d0e7601646dd85530aaa14f42a1876f05d6155c2aa89f727a60b8c25b49f78322120c2aa8559222e1dbc28881991a8636046e38da101ce10343d1476f83e6079417581690a2201646dd876f0eca07dc3ae85530ed615542ac82ed05ce1b9c4fb873b0766150c32d94db264927de16c82e705da0bac02c8dbb0eca07dc0f9855303ca07b43b585550ab24f3c13f83b304ee06f424e80890676150c33f80ff06363b1411d801e8a230f5c4fb82d905ce0bb41758c6f04fe1d743b2873b151201646dd81f30aa607943b585550ab205a45db833b03220be418d91170a7a37e4241863f196a333c67d8cb70a2133ee67d8d01081a343a65bccb721d1333e69b8d45081a34e265bc7c1214e1ffc41b9249122234da65acd431b02341c07387a298df0b9c0f282eb03da06f44fb82d905da2ede02c8dbb0eca07cc3ae855303ca1dac2aa816906760c6c6fc8655176d27de17381ed05da0bac0fb81e513ee06f40718c6f00b236ec3b7876503ee154c2aa827720c224b45e4854298df0bb417382eb13ee01646dd855503ca07b40de85530eba1d945db49f78eca1d7413f873b03ee01646dd85530aaa150ca6d876b120e27da62dc0591b761d943ae85530aaa2eda5eec0591b7612a46c04a89951200ac0128cb4951333ec0118cb694ff0e3c6b5437b83ee07cc0f281ed06f527de3b781f7125a09d483049838b0648923d1c02b0f451f46347857b21a514466c68ddb0fa236a21bdcd51198205346834231865a2f7202cc05906f20ddc288405980b213f40f281ed046229fc28842318eca1d74a7b405984620dec02c4509a9fe2b321bdc4fd03ca07b41bd8da68a0727fc28189f689ff2d842818b5880b301642a9855509fe31a463a850918b90dee27e87650eba15542ac837b024a1cfc9ea93cf076636046d78a891b4113fe4c1851509fe31ba4c1cc630a06316a3d5c1310f69144602c85530aaa0fa463a8c690a222b921f4c3e515d6140c57143e58a0a1474637423180b215544c1821f843e145ca71421f95c613fc56f405980b235b46d04059881636041eb8d6d1b42102c6c08059079e365202cc05907b2330202ccd891ada36842098dc11af20fa4039819927d6008c128821f00660e642a9855908a2033402c87ab0f36421c6ac823107ca1e6466780e904f20a1c69243e9833237040198d6d1b4235e427e802302020e6468c85530ab2373422883b30b26033425a93db04ae350c02c82230cc6039c3d587ad112a0fa43cc4d899ada36842088dc69adb4f446b64d799b1215642aa8d79080236826c4d0ed081610443b7875d1b120f5c32d50ed882609fc6724da786f607026bccd790b06162483f4d798eba35b48768d791b4e102c6c44d79882e10446bc50ed8b120f5c8764d6d8aaa156488b8dc7083a33924c1c5530aaa260c5788ae50a0e2bf24c1c5530aaa35b44c18c5c89d311fc33886fb0e7912e627484b89433491437542e9a79628641b08a1a83ab0ba40ea52878d6a509a942c36121f149ee844957c8397004c041806902ca072a935c2f12b5d49a609195a4a49f146487c52458d2e163a921c2ab05622c6291ecb2f1a2d486633185970e32178c34788c1211e1ffc006445f81d2123422f48db8b36124420b87172172236a8ccc511233117360ff85250b99485623284c8a42350fc0e651ed9cea05a208dc46d023612ca020c045008147962eb858ea3c30634385836d29094726108917b03794716063801ea377) (ReplayFast.packedGroup 6 0x60c0f5523f83fa48fa0f5c1eb013606049ed5381a70243127ebc497091e3f5a9fec76127f9533608a801ea6fb18bc318937ca47b048c1d943598b320d6430645539f024af42e044ef9a2a154a25cc1f709de19d425c94cc911b48f455f44f5a1d613d20c4c585031213b400f8185111954ae0f380891d4954a6280851b153d53de28c94f6aa4b11f40964189831606243865523803e362c02f52919b16548494881f2aa4343acabc551996a60c945e7550f966e2dbc5a3928516e9541e51b8b4d06422caa594cb4706422ca26ddc5551b752bbe162945c843f087c6348c5d0a162b9210fcaef043d52f6a5e8a970a262a6aa5ec517297954065bf850f154153fe3b286a6a9ef149455044cf899e52ec2c752e38d864b8a48fd6051685162e631891f182e2b7c630858b18b953c65af8a31164a417c5ad54e98d0e2d1aa71caa515220c8c54a4045808a04ec1e640b981720c620fcc1f90ae212daa6fcea51cea0ceaa6ec5850d4d5366198832b15b153362fa870c9fff39d400f81f902d53cee01980311e753e061c5858f257a15cca4a4a87950e298a747cf811d1d3f5636381452bde0c6277ccef91ffd3e0620a8fd49df33f7477c8e1b1f0153268bf854686a30e2c0a286c703e60d440fb54c596622d4c1918b90a9830b6c1738316a963051436396029c97392c25b54a38b621b22513c2e9144d52863c6873aa91f4cc49e254858d264c62a3cc33106522692a3ad2bd062d51ce95e9234a45707bc915510b8976442c2a152d5a5aa4282a31d2bd0635347e2fd858e8cf7347c6b3867aa8b7555c2a151058cee4412a2bcb3b0dee2e2aa2ac01103ed51363bf86d897df05dc5f7544b8eca19d425b54498f2647f2a1fc40b206d509e35d85a6a8331da43ad86eaa5eb16cca5d437b871207dc1bd92f4a81b1db40f884cca7fb17ec35f53fb823a007a9f3c76127cd4fae84286e6a7d31474a9553e78bf64af29edca7f0e194f563c6865aa7a3421448353ad80224eb29e5c5c10b1d1a56317869529454a460099290808301041e653c98cea45828bac79122e907d60f181f501c54f0e75a86cf1d7133360398ccca783094c1238e0a837f084c0df53bd976e23c29dbc6b12b55344e06f80d903e50b461688d12a75b4af40fb4059858a01629d4c335248a1ba29c9d319270b0e3414e9061007e4c2a9c1c03f04853c860098f20a6fb491498c53759612007a9adc78b0de14c7e98f8986a65718d41c68791210a07da993ca972a922cd298fc32113494c4e1908b30a6232a9c5a98a3d17222e2ca588b60a617154c1214309843a0cec18481f2a60f124c62d530398b6125c80e52ff81fe007a97ec5eb25eb1c142c744e189c21b0c2c741d383a624ba977c4971d714b8e1e385c0a34b08348d2874b21b94b4e1ef843f23794b364f689d313e24c344c452c584122622755ceab1bd93c5e88e94749d63123424b8eb09ccf3984738848b1ccd39bea788f169ccb3984737840d1cc94b0e24b849520214af636286c10b1d4ad673a81f2a55743ac27c52a18c7218dc34a9318a53b17d40fb426f84de163a949c5ef0b1d4a4600c8146a51b03fc676527584ae36ba933cea9210d492e10881bca44b1d7c3b8865a908f008c4234a839506043a8ecc01103e542c68588e50a39b4214374516daad63e828abc9d9003627aa005c6cf0015455681f92a4a26f421c3b09382a1e702146c550efa12e1372876c78d21021cea874c1e903c235540de47e58b7a1f92837c78d20de196a86cc549076542c60a68f26a1233e848488e30a15b46f41ef50a5924e14fa848c14d1de9421e3508f558f161cea797cea503e53c8600a90d09e3707a4785c1e103813c063b087570dd13bc611c801e9d5b06e40d981f28cd319a4877853c9bb7008c7764dcd8f5e429c0854dc7a3e611426e0c257281136ee0a381f2888f42142234db5887611426d7c59524cd36a60b2815d0ed5369e0b2815d03e5091618382449b4342149e24d958596007a6c6d0c703e53626078801e9b0307a40f780fe8e733aa439c47c79cea1f1a6bcd0eb09ed35b605d84469ad7022400f4d5193960a944f64d45a98a3fb26a1c69502a934e604280810dc934de15982a917552c5e1558b16845b178c1164d25a23a13e268cc2a705622e82689c189003d343e0c48cd7830a007a0d7c15902be1dac66b80a7035e1552683c13d01fd34061c5813903e533ee9e694ca99cb04546764cd78ed640140534ccf8f1e492a0f6c52303d933069f3832d27d132de10c813b02d532d6021803f03e532be24f91cc88bf198422f400b8b26002a64dd321027a120264ad195167211f2637c59b23b1319624b8883226e244262dcc5b18ca3c842488f0098cb12142438f0a98b73c6c7974bdd8d3a452a041c08303e51d3e37b83630e9d2ede20284030bea13da580c29529b90d6e1e984cc80b301641ad404180b20102574c059253916ee02c85ba8b6f01642db41cb80b2072a322c0590c8924e602c8938818301640604a8980b2512253fc0592be913be02c84ee93ef0164b0448e580b2582a00bc059002d1dce02c95d683b301640ec40f980b203e23b7c0592ae5133e02c84ce8ed70164a60467580b219d23b2c05928e51d7602c8ef08de30164a6646e580b242c233bc0591a2519a602c86f08ae7016433b457180b24bd22acc0591ea9)))) (q (q (ReplayFast.packedGroup 6 0x4772b38c2b313d9599e2a982772cce47768ee892cacdf02eca97510ba632112c9bc84bb096e59bc2b884e71b77442c6dd566f8c2e55063c5954095eb03f49af8269003d2b0e5618af506c22b429a5c1e30379424e849934a91a73a447ec8ef51efa3fdc4698ff095f72bec3a2566da6be0bdab35caa3171e2e1c26d8b3cacd33fb415056678b723046608920d0176186ab32c32f1719598e96b9030956335dc1528ab0acc335dc1548aaaacbf408424a9018ac072b9c60f8c71283e31e2af9c7612c05477670391dcab771474546559da68600f49a080bd053d549611b858ea9e34af4841537d9d4a0c4a9b3cae718f20d9460f530797fa25e42e589769e9b2cbc2df897298bb17841ac4c5989065492535d05104963d322a9c43f0aa6425c1ec8a6b07ba567426e844d07ba3164224913f00960ea4703965b0e8a53c262cc44d07ba29ac99895f294d709dc2a946e7982e317462c8e5914d5154e1ee85530f224df42a9879107ba18543738da0a117233484593668aa756ec88c9307089a0f74025913f07a60f642a9965b0892239c3a2946d29e1154eb2d843f0892362c32b864f11ce1d142a994f0acb7420c36086c520fe4cc2983d30706753d1e7a3824b20694c1e226806900760f74b2d9331260d596e22686152cb5154e30a855311ce4322addc44d1c0d520650e9310a19343247d7530183be06f222ac78308a924960f08924909f106c42746958c621a52632c02b18c90f9628d83e4a2df14348b746d58f061b5208dc53102351d76292875c8e0b125c98046f98e0a56ea02fc70300bd13be11284ee851b1be414652b783fa4ada22cc38708b14c3e3bf930e909f178c4274773871a1dca47fc59911fd51862859480a5a3518468b47f987321fe295dc36325a11d761b192ba8bd317a43ae47e984a21fa2b2ec1b903662ba2a45d07f1e3e17025cdcb9b29162d0ab2dc33b257a57ce19d913f1c0e537c05c4c97992e147c5824af1a5ca325c57849c1938257cab2cc2ab1529595e53a958d0a3614641958aa6acab0cc44f85653a16e08dca2f56519f8e3f247d08f7724323d7210fc21f1f85352610891870f8d0eae0158d490755593e051801eac9b3b5c24b8f70ac97404480b84951e0559267ec8f67202e405490c8f82846308c45e38327186d072e03f81caac8f339491555f5938a57d2b22c4b7097614c424055f5968e26bc1558b14aa9f57d45ad46738ce6553a873cb4b161e2ccca208b44948f439c5235643866a56f2b20cc4d183a147c619563f974220645d4563d984614745664aaf955e247ab0ecea5062d2a1e543961c955f2abc988563ba00a492ab1cc4fb09f212742a3555b883e556c8f456378f3220c41d7563587e6162c559929e99bb33743055307a9820a0a807c489260e403a557d4f7155e43e4599950d15292abe5508b4d167605d45575633865e2a52b18c12d2c4958be95e8318ac5b0ea448f562b8802100c2c1962980260902b12cb73168e0cbc51a56238c9a194c2da8f80ac430cb41958a78950f2a1c1958331189558765a68b89065e28dab0cce4d04ae412ab0bce3304ae3fe28d1d45724a928768d18a1c89cf151c2a184e7096d5836a6b8f48aa8b1e046294c89aa8a41525ddcca319122eeca208c0ea4a71ddc9294a6189f61274692401b94c2294c5318a3f00362972af7d0c10c15437eaf790df1f8d582e33a84ca95032dcc5408b46ac130de4843560584f6499a7ddc40d1f75580679b82491c4d57fea9081f2a6270cac174931295672acc56255f5a64e2d82594cb291469432e6b7927d219557be7d78e851f8e3ee42cc80290c1a49f46b74a4794b60c7c5234a4986560c7c52455e58f221baaaebcb5b270e2d0a50cc5d30ca618548428a188dd31e4437454fd8c2a368280ecad9064e2ada7d2cfa504ae388a639cc7317fa4e1c61044cf8276133c9414ab3a9fa4072554cab31551574e79b8fa11f8a092c6164d579e6a092c7d244cf8eda133a616cd571859571e5998b2106462cfaae2d2551699566e4c0891eaa33546453453138656566c52c4b99a62628f2559c2a506ca0d7c5cc4aa9854a2aa41b08ab29aaf355c1b2835f168130b65538c2d1529325e2908525192d2abe55793f70402149494755c185960d4aaddc2cd06a956e637b9254a93331d4572949918b949563be9254955f2abc1528aa0ab6f3f9c7fa840d1fb156ae2068fe6a2ff1d048bf853eab3f56acacf55afa23a19fa276c4ed0a85528e2c485f7294607da68fcf1f1a3d565e28a8c22a607082452d51418f1a450432d862f290940765f48acd06c6308a806d01d2606403462d52e58ab64b94acb55ad8ae23d22ad5c0a105d647b2ad3c69d20fd392e72584baab3f085ca7944e58a8e139425b559d8f224df2acbd5970465566e1af8a26ab2f145428b8aeaab2b1464ac6851b15660a94553558d8a32146c56d5589a146536a50ed1b32bfe082450e51a38ef6468ca22537da6fa196a373d08505da1b9a1d1c77b074647a2ac3c79126fa1b9c32d86b70d7241faac2cbeb209155ee6118a5b159a55ec60b557d8a32144c61c557b8ef6055aabcc2bb1ac555ce2988fc2aad7038406d81f289c313840fb55578f2245029d9d085276553ce17594f2aa9f19c407f554b8c6a069aaa3d0850bc9550684293eb0e4e07daa98c08508054f6e65a824083d7) (q (ReplayFast.packedGroup 6 0x26e28dbd1b70d7a0b94375559384aa393a7a5c6770b1d3cf6b1788e69c1755fc127c24f1e96382a126ce31049a3cf2127c24f049a393a7a5c259049a3d2a6a7d46d1c4e3cdc7e28e851f5e09446a75587881a40ca73bc98713720cbc4d44de3a4e2163a6efcde31bbe09641268e768bf316d42fc55858026063c65a556ba57a0c52744d49522b538e63308e388757039c1d545f7a3ca0fa62f985f707d139ce68b94989bc73a246f182511ce5559e84387610b4d542630984cca93f32d49115499a0f2184c23b44c9a15641e426384c90b7a184a0a1d5bf047a2cbc11f814329754eee6168ac72776172c56ccad917ea0d8c629540daa12335c1a953e39f2a41546328f26a60357a498053cb8d4242ecb044c0597fe308c1af8aea958730145618c3906c62fb29ddcc2d158e172c56453019fda1a9c806c61720194776a4c8a6e980b2b0c1b2835f1809475e840837929412776507836113b90a8e7f682a304ce4af49e5510b836e06c45745073a1d654c2622cc2b17523114a208bf4a01f11f462d4aad8c4a188c5564c098a1e31041af8c0883d707ac0de4ad995922b62806c72d0e4e4eb2031c1e7260100ee1ee803b01ba018a01dc0630076403413f8275291e4772806c03b05da4c64ac396749dd71a8c25d403b87b200ea741c76927cd00ee03180dd00752fae01591d69483527c5f58a41054a2992737d2e31d5100ee0318069007200f489f8e6f0076239c13f827523ba0a6c91289c1014e59747e18faf082e3f1a01dc069007a00ec89f83192cb6442a737c06300d200f401d833b017209fc16c93312775316e8068c5b092a403a0b8c72709de05c2732c7931dd52fae159959291f341cc47c8beb08163a0a2face651cde105420d8efe8be312dc25d95e109c64f8a203d29d080d14462f885f50a225722783d41928f51a36783868d2cbd42fe85f84baa6e352743b2529d8be24a72169c2d306354a4613192d8a137084c970429983b2426c14c4d2b807a34ac378930a99f333e47f69540a39b03c4ab35173a8b612da864d525165d018e1ec80629ad7191c9f04beba0e63a02584c5372a7d29b659982ad161925b6a7b93108d1b3c1c536849320b1154e3c591cc81f329fc30d40e18f161cf206dc3d31b69018e58480f900c6036c07083dd0896110484b828305e20bbc1bc83770dda438ca3692e904bf595c54340e180c62faa06dc063161203e42a9913f22e6381c4968a1719da4dc4a7883dd1f9e097c4734063961203e42a9967307ba35ac9ae95d501f2154c13b96731822112c654827d161235ac9ae8441279e018c2f6952112da2ac428d8a211b1600641f080e101b60f74b3783d30bfa43243ba872d0e62556c7e188e705f2561417081272096413c7c895cd09061b3c34650c9a6ba4f3c37f85ed275a503400892909ad7038406d844b07ba59bc031827704fa35ac86486ed0a920bd43509680a193036c86488e7071654acab590eb07e6150c30b92bd11c95036a0684e09ad725d48638d6a94a30cac18f8a50ab3b00648b04b27964e4f820aac6a10f160552885c7692ce936ee9b8968497d7137407c4b09a2160bac17382ed0aa60f4cb33833501f20f7485d9319210e59d4031844b01c2036c22090d722ba425c4788beb09ce2c249bc8dbaa2170bac17385532cce0cd407c96732cde154cb39844b00c609dcace82ed07a60f7407080db1266435c885967126ba5a065f583f2ace333e47625375a1d613e40449374acd31e4c228566786760bb417382eb0aa60b649dd844b00c6038486b95850882599c07c55858aa60e2c07c82772cde30445588ca90a36561430b92bd11ca3fc4b30ceb303363c8aac2c0db07164d74ac24d778c2e4af4b324ab1956259841598d76accf43bc8ae566581762392ac2d52b2ad6139c1f94863a986218c0fb557b8a660712635cc6b182d2e665cc9518aa4b099ca92475385b60bbc3a9516b86f244da545c6bd2011097e868916b2cd103e61ec80f8827f04fc51c9665169d04fe9f28a8a81f303e4b33813f0aa60f749eb8769148e55ec06684410b720ea41428fc51f5e3a147e3825f0c8e3d7484b90deaaf7012c50880691c0e00ec57d80b911ce539cb414a478896246a07cc553027e599c02583dd2ce2152437686a105ea0bc4b3a828301c2036c225825b0b725614919826521a2553c07c8a472af559c61d483dd027e599c2a98fc51f8e191cb3a80cd0882437c2dc90972419580e171961c88130bbc1708409050555ee48f9603056655ea635c2b318bd04fe17682eb027d2ed615a9670827f0f6409f46e7976a31aa09fc2e70aa65a0418e966705060f7498c967500c6038406d85b9071a40c43738571027d10262049388ad0b3614ad49388ad030f64b404ab195622b5ab40c2e72cce154c14182ed05d65a02b41cb2d170e417c51c568187a60c7419d838b1a2e1b9a9ddd3bb12591b9e025891b0b72018c07080db0896099400f8571096e04b43734409ab521022abdd57b18394eee8b9913f00d243443b493baacff16142ed5047890a411a593c2ad16160c845144a3394662c9c1908b4496532ca45a9567d86c22cea594c2ad163d29265948a49178e0c9452f567b966e2d1c1b08b74acf32d1c5ba8365153545ae34b916aa7e7291c9f956778e861142b3ad13f22e643444964c7198e20acc60e567384ee) (ReplayFast.packedGroup 6 0x38f2860d2ef1cd13ece71d80d31d3527764ee89ec979318fc8348fb31c4e3cdc7d78fc51b562f22834c65501a93f764da89a913764a144d34fbd936a264c4dd84db134d3eee13f80d49f6709dc06a4dbb810e36ea745c1bb014d3a1e4d4938713693a064d489b52be226ea6e1c9a913260d944dd4dafa1820eb26cacb5b16c22a5c26d8b349a9f07bca954bdf878e4bf42704bc98b2a1fa24c8cbc91322106420d8fcc93233a2c20b8e86927741a47468fdd083a3f6a205c40b1d02105c7dd440b9f663f342058fbc90af0eb449d8dae88730ba456292591591093e5ef8d9506a9035612780d507be4b4c8df8b2f20f218d46e1903086470aac1918b0a849f10e48e790a102da040406a9331244e4f14226844907be10fc1da8d4f29222604091824f28d2349ca71820d297a157c0498885110e215488788572bed10e622480d526624f1422683df087e0ed47058d4f11ce2ce418c81ef0282428421c8e77150e196c10687750aca221442a89912bed353e06a863f1f8a353c7138fc71e6e164413a8dab0fd13ec64d490f9136909c629a82709f57028c8414e819f6210447d54e098ed6029a5e4cfb31f6210747404b179d522f2252ec2b9130d296658b8b4893230ae4197835881ab112406a492795be305c1af8bf68d7f4bd42c786bf2c1512f6b12815114be0cc461b44098cea11e210fc21f0656595210fc989065a2642079d62114b9035606a816d239e597407985b5043e46dc11f865123ea0fa425e421f81aa05b409183b3043d0ec62b6955286f718d4b31421f81aa05b4091811501e616d45df816f042259748e7913d089a542417a82e123ae087c4938b77246a1b241bd843f0812151c47889c0843f03540b682f523ae0b8407985b52cba54240918bbf02de08448e7913d07622ddc91a91670d920dec21f84090a8e087a493c5b5089a51f411f843f002618d48fa86592792425c4c080a715b24ef2364d52523e90ec606a816d0246045407985b5177e05bc108965d239e44f4226947d047e10fc009863523ea19649e49097014e2b6410fc9271f9e087a079c5d901e50dee3b48761089a4af41a280a681e703540b681230766194407990df14b203540b6811f0246040489e85d523ae0ec432c854706f630b436482e123291b26a719469298a566c28e93f101164ba21bdc36d28ee0dec25f86c8876329648eb90df01aa05b408f8123022a0404b2e91cf227a443459c8e0903f6538ca3494c50eb21d5c28e91272506221c1e4910f003e13045ef95c681e7296406a816d024604548e790a12cba11347d78fc92bea12442458fc31f7e19649e4867507620f4407950dfa7825802704c13b1c120f44b0f4e098baa19d44fb83d10b1e447491d83ff231129665e080d490c71c5c7fa484f848e094c70440d58bb2035225ec7910ffa1bac37890852b0a08fa16ecc2d2a250ae651782ab1451046e16e82df10c5035606a8a8711ce0ae421f83d707a2194432c8d17075212f408d84dd212e0a0c1bc837705de213a08dc44d1cee239c00885d50b86296403e9097222e442494e80a722061aa4187827b02360bdc7c0c1190369046e008868129fe046c7a291f506b21e048c8943294b3239c2ea827527ce07dca8c9495058e0b84171886398b2392cb1244bd81aa0ea447383d11a2e196432883d7087e113415c8e77150e061c9fe83592866222446884bd09ba425c141840906f20ddc427c2f12cae438c97444bd8baa239c0c393fd1f0212f4170949506261d841a28ea4897b09d454387810b12239c00885c3097a01f494e8ea50d520c4c36882e3236217c4b1244bd91ce175468f93e7223a0c549e982e3096e58c21accb5105562c721a2c07d04da17ea15cc0d511ce004422693c1087e0f5c32c83a904a638ec728840d0836105c7218ded1c9a445c03e910904f624f443180a70b120c3c88185310689035600885d5089a18fc7138fc72cda10fc1eb83d10ca219647d78fb7004a12f406a90df1eba213c2fc85e304f63e841ac96712a3247d468593e7257a0c3c0f08f450f72029c84a96150232440c15c967a86b3113431f848320f60d64ab98fb88573138cae540d58b8618fc79b90df1eba36ac88c82b9163a2c643f780d5103112f67db8011097a2964b2f8a171e6e27043f7840d217a36aab36ce2700221754226863f04923cdcb369509087e0f5c328865921be213c2fc827b2ce254648fa8d0b27ce0c3c7a287b9014e440c08c94ff05ed59c612095f5002a4db49e481b512a1437e84b82751d0a51b406990deaa13050c26486352a121d64262965eaa13050ca84951920f159b67e38e27089a18fc241843f07ae3ebc012859920f60ebc7dc8835212e22b47ae884f218a55ce88b807d082e55cc05355198c6a4b5ca8c5667808e420aaf7c5992bde0ebab2fca591a2e050cac2c2670bf1542668b9508aa33402400c9030a7fb18d489d44678d3a119c25b49fb815e27ea10fc16d0246087a56cc53f2792249a079c13b099e4a0cb0f804927fa03cc136801e94b3163c35f8675098d289eb3684b6909f3ebc7138fc71d0a213c7ae42e985d2289c534835f14b12b265648ad897330054ac24a51aa3229445cc4045808a0f7aa5dc13b1a2e52ec12143e987d249128dbc791236d59760f181f102dd596e3b086b71a3d57a61e88db4a39f07848e74d279a4e))) (q (ReplayFast.packedGroup 6 0x39bc27044398e6645f20c7c27f157a10e40c7821929e52af655e892c9d4733949144abd957a226c0c74d9b848600fc8a54abd831e0ccc83c83de913709dc17592290535063e13e818e8faf38040698e6a88eb37f40698abc831f10e4225892d031e11d450b861a88eb11d431ecb2f07bd11d61768474898b086c3eb4475831e10e413b827f05d60b64262833b08ea08d4a0684bb2b423a8c225891c898b1e4c19a90bb272511d60c782251a2a10e419d830b01f3159c07c42bf8c7a366a14cd1f31b0a1d0a0c7c3790872063c14c844b12590a661ef8617071a33e419d92d104ee3bca0c7c439087a1e3c22583df2416185c5978dc9223622cc83c90ad26ee16fc44d9135050a23a426294a508ea0be478b8295120655342b48299031e01e4a5b8a47123a4a7c5f190171ece401c15f8f82993716149e98c9aa6ef0f7c3c790ad26ee226c270443984ee10e29fed4f52bad35966b2963b0a8d06c60d89542a5fb4e749d195612a5e10ea1bfcc5b25fa0dfa557cc2d155d4bf67078c2c887309fc21c528d81464a3289ac7270e5a1a6c89a4f81844a34547c0528d842240148f65237ab1a58f25cbcab106be48dca9b82a5172d48de1598a6ca38b4a1c5a44ef39e9a3bca77bcac7185a05e415a89969dd3124c2488ee89de73b2c2c28972991f12447794a7f9d8a3aa433f4a678fda3bda3d3c53b119d10e697e923704fa4714647843905d645543738ca914822ac42a387a688730bb491b8c8f04fa0bac8aa8a21207e07d48e292fd0bfa0c7425d84fd26ba186c9d192710872287c9468c2d158a2b1c220862525922ac4125825714cd10e63cb8a7f0d524a349dd8438a51b53d42dc4c8fa38a24b2618c29b03d207bc946474783d207840de42d38e8e0b4a500ca0118620adc6475255931a49528d1d24f234548de1759229246e48a419983df20f23d8614d892c994b3cfc7198fdb1ec232947fc40f1853a3b2c14d87690ec633b4078955ca7e333b483053e7a05e48da9e0c0811b154bf630b82ed2a8e4bf4175833b1766544449642d39d960a6c0f782d319d94bf630b92bd238a24b41ef9357165e02e28e2cc111b8d470610e8aad12592ece8f98aad042e1142556c7d71b8d18963118625159e2ab41b28bb2a15b10f485651b1965e08f40d3803f0875372683c8dc9237946ae21d80c3238913b65e8854309da13940b081f292071d6c481517b8a6a1e3c6a6941b096254e47dd81df023a1bfc37d8fef090145a6a94950091ef1d6447b5167a6420cea7d6cfad279d44d62778ec49fa719947e950698eda132a0d8c1b7036207ca33cc72b0cf257ea6bbc38b1aed411e9ae84faa08352a47f6501d8cee176a73bce771fe13eee754873c9def3a9418d4a059872326415b8a049cdf1d8c7374ebf8cea459a758ceb10a4614845b04eb1954e147c54b4487890e4102751ceb11cee4eec7514eb19fe24eec8254ea3a0a6124480945e581c23afc2f244879d4612442434ea3a08e405a73bcff709223f62733cb8b2cfa2d32274d1ab09d1383e9e694cb06aa0d4c33c93fe86ff0dfc77b4ddf8a26565a578c5cb261d08ce57882328bd317a430d418986aa0d4c0c492fc8edb1d843b4876d09c133ee199803a97bf0e342288bdf0e85121e243900a99df33ec9af4be3a182103c788849720712f7e2f684372bfd28961968a24979f0b14577876106a92eb660e8bad055627e23e6cc1d0f9a2b92544c543279a2aca079d62118560cc4079492b837206cc544460d9b5e18321c4d1351c7e10746f3411ba2d2472206ac0d523620e2206ac3890f22046c2e980d50c9a185483f90850dd659743b24929889a18fc54d892b135e24a45b78b7524ca2cda27dd11d09f52b6673b82f68713046ca488388957b399c7588be31d452a0655e94e2846308c454043898712186406a484f952a024c4d443898892046c226884f179e03542fe86150cae193c98f89811a4e5314a3494e329ee449c049888710a2108c1f0811b20d2113430a931f298a51a43bd8d271302538c04991c10bfa53dc91695c7071205b489e83df020204540918bdf15b24f025e7c84f1f7611348598e80909f41a408d8fbb089a377cabf884f1c1e09dc30a827d22324c7c126898115762af45e78419012645ec37c8761291610fc1da838f19dd383e9988e0f244e106c4c04abda03a0cb418f8abca78b27cc28e899899df27cc4df899913ca24c467753c18a4a349c0ff877b245a52ac9f895c702ee0e3c9098b4a976f07cc9e48081176d4b9e3c092e70da31e0436853bd87f214fa9dccea90e752f3e5e7824ca2f754b41aa82e122f54c7e95e9226a5eb349c7405239a4722d225e7cac90ada0c9c80e93b9179d45a605180839cea45a203fc07f0105378e2ab8de2956f0c9455b411b8892046a859d0b31d094bbe3bb94249cef11f4702421f843e39da91dc44d1381475e0698e3ca36f425c14141eb8d4a436a08dc1eb023646c6a7e80d49fa710dc0f94e479c8e3f4c38d8fcc9487290c19583251779290e529831f148546464dd89a906c2269a705c6b92cb52f2677b814d1c65286698f89a883ef4a7487f41eb8236286406a418798b6292208dc0d5179241a44738615257a0c541648f1f058a0c640ef86190bfa061c59c838b1c1609fc32b81f70de6046c8c882e103d546461d48a872cae30b4a4051898836) (q (ReplayFast.packedGroup 6 0x475c74e4041abba01020f8cda32bd101068a183df266a0102022c0f9008a07c41089491023e019413f90d683e309fc0f88aad008a0854584897504ee0b5417086e50f1e14e471d84e9186224b216ac21512ea0bdc97095a105aa14e49ce4aad84fe07c4022821512ea09dc55682e1175e185c29c907528e92ebe9ce9066955b08544ba8d5f230e1d1c5d7892d1a9e1384930801e83e301140f881191faa09fc13b803b125a33b45569061036e240a8a5c5850d825252833c92d20c733b4820cfed20c13f569ce93a303e2011408c892d19da452a67cd2d7046a1da484141f1808a0bdc13f81f10f4e55ec1d994cb125a247467c88e71c093ece03290d6836b089468a81b49b8f019400f476d8eb21db26cdceb1046533e616382c914090116022827718fb371c4964c619bf259fc7654c0394522c741978b0e853f46fc14f4aff8d0e2842502cfed2cc5280610694468ebf146c2808afe831f024c5554045831e011407c81f185ee54bc37282c72cc624b2022c045031e03e4372827f04ee0b84a97935d1a9e0c5c3ac856b03c207c2372c7e512590116022803b23d6063cae783df01f209dc170861b0a83334450b892c808b03e40c7804504fe09dc9ae8c74808b063c9d1939d2b9e03e42a0875f008a01942fe8123022a0ecc00f9067140243ac3728ced125928068bc8545090e10f4561916d1402281463e8c61186e485c6014045808a51941d94045843210f402245419bea10f407c818f2b9e08649d1827f04ee54bc9ae8cf918ea011408a8065206224b2022c04502dd063e3c780f9031e45f4395852b0c2e10f4200827f04ee31d483182e1238651cc2a08cef81e224b2623c77f0c952686196832713a5063e0c78d4d2a66078413b81f1a0c224b20c7cd9b0c2e03e43c782770766063ca7d94591239063e17b8c470eda367467789a10992131c2c785db03e20f040c7949c9b3b56fc7ea96532155366e30b80f90f1e239c6cd8d4d2a7214d48bd81df0dfe3c5ca3a93d305c212d26cdc61711ce4af46cd82e1296e58726cdc3b3097a239c23a812d2b7e594c7ea4cf987b247ac0b64c75a0c6460a23ac2f704fe0ecc23e803b097a11d410f4c4795b22472122d2d11a2e09144464c31a08241824f0d4c718e926861e384c6932f554c4cb89e106be26825d9d4ad159929fe62391ab15b513860bf808883e313840f8936120d1239668590611e36029a2f2caa30b5f0adc54a40f981f20cd449687e50c2e42142d78379120617946ce45af813603e419a892d0fca0e3430b8cf9210a23942d782d9029629fa487c2b72b151f9630d93a3273a366c50b45ef84c61be47f682d9121d03e607c82eb013609dc16c83b3186224b207cc09b01f20bac199827f04ee0f641128d1524520a7c09b8169176624b2169d0790e8646c2168c6f9281a08ec2c740f986760b4c30d85ef0bd64e8ca97935d071624b414e906125ae47cc3f2830703c23d14168845101f209f47d94c478a1e14946234fb39236585413f8ef7156b3a447f384131fe10b4e19d8c8f125a0de413b82d323e608dc7d9845085a30b4455a51ab8a1a2b4a7d9c78f1d5254e20b4c21902d13d0e10c9334942705e45098b8e9e2f0f3c68b4db5879e46ac2284c8f8766026a5efcc2d1fe1126e28a849a91ef0f3c6da47f991ee29fa3b8c0110ced1a2624a8c8e852700442b840f5a68608f414985712061026e07a93a3013642ec176827f04ee09f430d82eb007617ac19982d902ca0194127824321ae470232ed0eb09f510261328f16852f00442db40f581ea0ce492840f581362f7c90590bb08121dc4928815d02ca382404d90bb125a2f7c928917d013642ec21c840902ca55446678fb30ed24a0c032868502c61dc43b1875b050a3fb432e80f519f64c2c5088a47123a2f8c7b38f432006401c80b85ad0d121fe207ac6390ee2072c14b87690e6615a4aba80f514fd102604d90bb17be1e3c7d9861724a2058c0b284390d0a133c6678011123a1024096517b8d4a45ea928c03b01352f7e7d9809b217600ec0ae816500ca2f7c49650bb80ce00ea856c69b1d893ece1e9809a9ec328842fe84fd143a57127a8c78f23f938ee29c906a99470b14af98354913712c47b084808bd339541248f5088f7127c9b2409b813617a20c7c29d1e2e25cc3b48d668137026c905809b089609fc176892d0136063c30b827704fa42ec84480e10a564794175941b23e6396c23d889b123a246c48a8ca317c63d0c1248e3a99472f8c7818fb3020e264a23dc6df01c214ac2eb82eb28360cd416c867f0486526400a847a8137026c2f44c7598ea143c6514c31a15a30c28e0c92d1dee30c494f90ad123917a60c780110bd13a8e75182a0a20b09dc6a780b8813709fc04d81f5031e441436f85d71ad9446e1f995d6a20b110481f935703ea37e42ed947b2cfe16c47f78cbd11ca0bac882911b1b1656747d6511ba3fe446a882c4bb285250ec882511b88f21b9c1768c5a9ec3545c25d409ba2360df40c782eb04fe09dc3a381c50e561cc404d8f610bae1b7c9d288e508a218ec50f409b8bb651ec2d8867701364d2a88dc27704fe063c85d8339238142ee6fc947b053a24b275fd2512711373624380111d7d016e6e6805aa15b3b2c2378f1799da0a6a737d61907e63652588ca8f01262c4255ec479025907e60fc964489c3) (ReplayFast.packedGroup 6 0x4d043b083d30b810226374801b007609dc0b0840508921854061808905c2056409194750766151c9a0830922da39dc4ba8b7281131ba400d803b04ee0584202827f00ca185417b837f07164af48dc8139180e402416381dd03c2022432b83d909720b72202d64723e90dfe17b935f07b20b72184cafb18590b7609684b72be9058613b801b0076019437482d9048a19540b0429fa2e6151a122c3530fda335a0b0c01b0076019413f816302ca435c16c815d063a09dc37484490c2a030c0b0863523ea47cca4d93f103d203fc857844907b212ecb1a4161803600ec13f816302ca057467d831d04ee1ba430a80c3268200ec03290d70892012c32b864f087e0f641e984cf02c212ec12284052a4200640088bb6848b0914616911a848b20241f98ab282c3150c87184e526ea02a40b081f1985a4ff20b0c809132e2b245628ab319020ac449782a71555006e37484490035056e0b0815b023e382200dc6e90c2a030c13b827f003607c4170829f048a4f341aa88970fda150c3b0961d11ce0b5685985031f850916374861504ee006c0f8829f01860b54122429f85c2048cb2e91cf28e60ecc8fa80d522b60a7a16ac2e1020209fc2fe83a911ce2a1c6ce94752ad604a40f780431e9a47d491183df076612ac0929657085109160f8801b048a048ca488547186109160f886e90036185413f8277018609143268189024a04641d993f101aa588c49441f18dd2195400d82f702da1ba413f82770c7e030c0f882c50df24f3416588e720fe3c7c83182dd27a60b54ab181c50ec21d5c33484b7079e3f248598eef1f8a389c7428fb7004e164c6e042dd82864b8a16ac54305ee4f4c25a83b315b227842c541f180360bdc374861503e21db46ce935f0992131c1e780d483e3006c17b816d0dd2185413f80c303e2018c122847511ce368c95e82c9017241fc386865709dd09167d090b31f8a389c12b919083e3006c17b816d04fe09dc061818911ce0b2416390630dd2030c30a827f003605b40c4818f91ce17f450e896d03e106267d090b3132d006e374827705d6006c91491f504fe450c92582d92bba0ccc18e80c3031219541a9827f0bfa09141a985fd0cae193c0c7944a83131ba413b82eb003648a48fa861504fe450c92582d906a65774199831d018617f483f85d5031209162a383b305aa13ccb0c41898baa17f432b8189031f063c16e8fbc831f19e4562899715920ac43c0818f246e58620c7c20d074a13f424e8a89031e0f84aad401b8dd21854061801b0eda0cec68b82451ace0dea00dc6e90036030c32a861506764af41d982d905d60c7413f827725a6299c18d910500c6438c64b961906fd006e13b83090df2161416c82eb063a1ba430a827f018617f432b864f0caa10fc9bc8675289612d41e784fd17b20cec95e93ad1a7e1bcc381888f0e8e47d450589dd0b6e270415382b101a6311400d8bab17422e944ac8e3086131ba430a907f0baa4de478f82d905d60c7413f8277018617f432b843f03120f3c19d92bd275a522c89882d104761c346d190eb06124f0453a81f12c321f5c5628ab5175929d624e896d14ea063e2db89c1054e0ac40c74a75932e19e671882571fe516de64f8e90831312ec25b83df0b6e0f2c0c48678925317e419d80d48d1326944d789b5135226ec4dc8d270d62083c86e42d58a8e3ef44948eb105a913ce1d9823325ca2b1455d8fa505d61a247748fde810b13dc2798085087e10123ebd59514ea48dc559927318e507c63eb81f0943b087c12a825305620a9c7018aaa92db13f42fe8c2d2622195c32793ad0de63d8450e8a868faf3654616896c885307c4b0b8ac515920ba4198942e83e33ef461681f085ab10a43eb849705a90dfe1bf950e93bb3f544f689dd175a49545dd4fd5a0ce3f5415289d0a0cf26fc4f2915713c53f5694282a51379282e7ee8a0b175a2eec59d8b7f16c6485c5a64a0b841a157c4428875141e0aac5058b1e941f579c5a14a0b841a157c44388c70556374c58649f982ea0d3a281c5031412283c4fc45039416140a507c50d141d325e11992e52c82325c8ee4e9d9c9a034c7594a27acc6289ca924d4f8a362e2a69fc54328b656ba513c46f1a0d282e28c8501141507c60f88e32836b044c0da46e9818601120f8c0d31d25030e3748d3f0186185c3c580f91a85030e74e861b0bd6175c9ce92932a5e1ba41eb809b01864ca43c986bd270a24b2061d34707ae175c9ce929326ba186c0f884511a9e07a40f081ef018e030ca4f927112024fec5134e9d81f21bb2374c6e91a7f18549e846e981f21ba2677cd3f1d151ba63748cef04ee0ecc17b891d125a13a40964cef8dd21bb4a0c85d704ee0b8473c85f919dd39e635e9495291a5872374c6150bb242143744e3b85d201544cb4da38a6254fa6abc617088d292e52595a29a87421437785d71a85353e1e89676993f39fc73c8eaf07423a9a569cad50a022b4a618cfa11f864b9456249e19f863a1420c8fae89c31d1c27043e587ca27825d7c44d2cdd2a2e19a8a8a8cf317ac33c4b09814a426a1dbc397076d139637f84e480b30e2c02c428d86520a32530d11d14c117ce2f994a2955b1af49d44959841225624bacc9f1aad188655d94688c3f009493a417f837a4bdc8e4817f1b8d14e630f86211125135635884d489d303f433e906285ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104480342878c0a3d4c1438f728cff358c52a41f989763ab447181f88cdf3acc826904b1c9a21b4812466988824afa32ed4c90a7d194e3ad87630e75019e09a929680c3019c03046518e021e3c39d421785ea421499440618ca2018410b816f026a3d249f343cd957e4c841e645c18e821702328c21700ce567a327c2b3159919366338b8d0f0a2e221f2cdf307c917ce4bb95d68bd70c1c11a95ad0cfd17a65368b3c812338bc0488e2c8b834eec3468ac280173e8c7bf8f3f1ffa002c7fc45bf9f3e3ea42458f988b6f4aa43fb44af99522ac427984ae8b1b416c2c690210b2e407a2c6c5910b26408a2c5d46f2025139e84a84e68adb105ca1f44eb89d654c22acc9431ea915067478fea8a13166c85c441d883a3a7c76084171d75107620e901f0832415a20ec41d08364062281d195130651d2279cab10b72146c65444ed883a104c81b44e78df2163a272cf4926ad13862e584d7855258fa267cf6d20a648647c944c78ab61d7c26b44b98ab6142428d8ad2878b26341e243cb931a0f2c10289ec893b0d4c0f481e7212a5034168804889032e1c5ad8605171511d64d589b70c0a26ea237d08121c1119e29881c4853f176414f43cb931a0f1453143c7a7d2534214fd331120d07c6314897e81eb0b7407a83cb066611242ea8b170bb20bac25b84bb05ce0f7432886592bba512c2c78467053e09d42f983c703e1119e85f8466853f577491484bb0bf60a7c27695b3026a59121e5c2eb079642fc16e8467887e425c88b915c879703d42ea8b170bb20bac25b84bb05ce0b6431f848305ba1124328865907a20f2c13a829f032214c419d838b1a2e512c24080e508ce59249f1840d0b322fac788429f853e150c2728d1e87970a0c19d838b2896163c133834589ba27020f8d1a908ca2c5c2a140f5887e112417584b709760b9c16c82dd20de43840f88333068a096c13a9097078e0a7c2738f1f01e90f1e94082111f6503d61ab84dd2a9e0c7455986791012059403280f4868b07c416e90e1244a4cc4173906f087e112416c82eb22ba0f1c1a284b7097611bc69f8211014606cc2ac8040878f0b740a49225087e18fc24185830b0a46a488483c702ca057470481912c8a03941e58467ac921e8c7938c5d1e210f2eb2495cd23163c9c2068f10878f0b748d490e106aa05241ef830907963bcc94689c1078e30b477c95ab2c910f1eb248a6b081a3d1a0f8c2dd05d61124173906f2662241c21f82d9063a00ec19d83df078e09d484b846706124c84533812900c611d40f8446786760bac23390c90b1e02e413694de878f00ec1ef82dd05d612ec173906f2662241c19d90e1087e12dc16c831d22ba0d5404583c708ce0d1678f858f1a3e0d1485f840288cf16242338dc9079a050405c43c780760f7c2248309078e4c8464d92d5025214c455784758cf22b241748e3b158a320492644398bd2095c1258e0c8853105c2068f1287cb38fc71b84151bcd0f56b20957d182e377cb2043c5841a4b121d8c9b50a2a26ea1bfd1f527060a7216ec27d00350b561ca83972001093e3d98a1a83b3152c2a7855118fd074e0088764831307bc5ed40db83a6480a061c2a717510216008867480e701948f6401b803601cc30b87270e5a021406380c30872186489a92c108a1031e349908503b1030e03980850036186406393010076006c03987270e5a1864042838d203a031c06188e70c2e186439991350d3644cc960957f1d96526c13c95ed076623e2063c01b0d4a01ca042c0730c3224b2039c08500e6006c9cf939d27464a4ca9780c305c639e43724085810a006c34e807327464a4ca9782e305ea031c251892d0fca2f749f881e91a0d031e00d869d00e64e8c94986a32b9e186c9ae80c305c609fc63a803b0a820f7a042c01b00e6186c2f5869d27464a4c35195cf26ba54bc06185fd08a2031c13f845105c60bd484a80852a7e4aac0c484a3049e00ec49280da849f01147374189896623dc6c08db4810b127c04240c7818e0f1497e40858cba150c03184e105b901ce00d8189010a1764329864d00e508ee3bb871e810b006c17a801b0312030c30a8da129ba1a9c1d9837f00762ddc032824326ca19b48a384490cde35242a38277010a101437c804517be25d45618997158a2aa41538d1917462eac2278aaa8313006c1d8801b0186093c426818907b205b20c7c23b2011062601d801b0d3a41fc061824f0c2a36842548449109a09dc171827f2a7e0624473956b046e0b440c7418980760624ad482d4849f006c12783b18baa569a127c01b01860dfc21f803b0246352430a8da100ca112402585fd04ee0b8c202824f28e608f41ea83b12ba62a044c0851b0c410ec61d88fa30e8a30b21eac4fd2ba60ec654089810c420ec461695c70b1a53121d8c975076215b45648093159e32040588cca86ff03541128d15061224e483f43098baa16fc1ef42dda18e4bfa0bfc77711a90586a7b8d4f154d030e176801a811311ec07f4073802253fa022c3e500e62b94582850d15f9006e061801b0c32011200dc01b00761ba413b8161080a022437c824f0baa41fa044c01b007609fc0b0817f0dd209dc20284490c2a02242ea83db0ca60f5432684cf05ba048c2a383091cee57d2184cdcd15850b7617b945f05b905fe108811f02fd093e01d80650df22f3c127907f1e3e) (ReplayFast.packedGroup 6 0xf5c349870f0322032c17194cb05b20124ae48df92c5e239c317cfc91f5e3efc3178eee80930df40318747038a078c02490c7254a1b7e00d956683c71e2c2da93a524ce3aa42e8801b0d6e5992065c3d70d260df40f18df90b6a1a8493380cb05ed078e1be81c500c61d1cabd83d70d26012486390d7254a078c3af82f701961b7c8b385da8dbf0bdc36f90870df61c3448e475f8e5e1ca4350901c81c70bd41be86930f46194c08c81b71bf21d7c85d80e28ebf44ec49641b7a112421a071c69305ea047c3af81b72146038a3d1c11f00761d96ac482dc8ebf0df487d906b120609dc830803b24b624b23a2c72f0e521d947a5469386fa1e3430c90810e7e14ec1d986928e3f099c9c246938baa1a4c61d858e8d270f741be9081230a1e3430c873f05da162421f85d5220603549d2869304ce396c68f4693889a1a4cb1583448e1b505c55e46e983d205f48cb4693889a06e40d980a327b60354574803925691a260d3915b0cb510a678484291e0a104477f45399dc2103476e44618896006a076c0ed1a250fae07480230b461e6c42e85391126356423083eb016610ba337ce1f1c321c64710448789064584243462f8056166c8c640f5889a03d2304d0852bf917be0bb91f68bd70f8c90245658b861bb21dfc2dd0cb5014609885eb0ef608242b2888910de4cbc46880990d5e4a2440c87ab077e43740288593275e03a445345eb80aa0cc4a1c45c18cc6039c541438b8716239a2aed0891ea909862f1826089c3138460e820714dd1386107930289ab1a946b843b187624ba2267c5971002200c3ff88ad0b02230430484058b8a1a2a1d8c4cf288640521a4c44d069217044dc4349889211343658405130e0d2432d878d043e26d4872888910163a1c740835d2322419415d82c5060626921a4c44d089226d4202898721ca221442a934f076226bc1a493310c3a18cc31a89ad13462f541c380b724ee0ed43c089b1099a345c9768129134a157426a89b2880b101422683b1135e0d244d8813b2662053c4d9914708a64a0c22489b513520f4c5e889930a0a46647d889bb06ba41ba202d331089a0d244d8928302761b2c22489b5063a349c91a92272b7e0b1402391d5080a269c00b878d04b6264caa489ba87631b2c2268449136a4cc42f583b1063a26a46939235058a269c47584e08bd717ac1d8c44d0892120c36590e11d0e0d7483783b10d123f74a438e808bd71134365821e8abb1e042ae888911a22694a3c905f128e211ca1e45c1889a0d244d887912aae196c317924528690d26224844d069213864dd84d98f1a40ec32d4349889a17044dc89b50f021abc2a7933121c21c3c270865b1352136469189871112221440588110bde26b44d585190bd60c74693923515de0aec4d3919106924cfc12d828923e6268a2f7c44d0b821c3c270865b09b2261c99890e1089a26d44d48d23110a2224405870f135614642f789a30bd60c746939235058e598a2f5ce810bd63f722f7c855136a26e438787810d5e153c3158d7b267e26cc4d391e10bd64bd22e0d0e1089a1e44aab865b23aa18cc31789a3135a45044dd85c1089226d43bd8695135657e42ae8889110a21bc42a92771af60f844d98d5b08a64a1c55689a48b8311348a089bb13261704226899313764cc43c8844d135250dc9fb44e1889a18d44d183870c3a26ec870866f0bde13844c9466f889a43dc22489b5288a26aa2f7c9b90d5e1ddc2a7880d113a1bdc4d385eb830226e4a43836f134a349c1ab81332411138622689b90d5e26a43be863513460e1c318861d0a9e4cc427085eb113a0c7469386f7285a5252270c44d09c117ae22693f70b8320ac270d0f7224e11244da44d9889a26a410381490c7e1dd43ca8791136a26e410f8d230f562064aaa8e591112008c2c9886f28124cba26bce271f6e3f144368fc6899f106420b8eb6895f15c426c449d8a5211948a9856b0ec2508a212c71d0c21032e30c809a807300e4065405b8046016a18dca7f17650c2e0ff80930349037e91c8b2280bf017c052837722a902e659d8b63163251045bf405f888202e48ae909705ce4d5c81f82d90896037c212844d061602ec3a0870d063632f4b31853f00be5492185c4410172457484b9357207e0b9c22580df084a1134386915d05b211342f7831b0a8e170446940df8172110422582e7079e109478b831d05b2457481f935707660c6c0308a21089a03342dc84f3195219bc06f8693172e12742af852f110a311442a88750616283a24ecb97185a2b1c9dd84d6863717bc133826506351096030833a879b4c345924307899e414206fcfe31fea3bd47f98ddb1c6102e616c80610676037c44682e704ea018419d80a129be344c18380df0882112c18e844d019a0f7c59783cd0172328c37495d9264200543ac876109d617442f885c1192e3292185c4e1174e30a46bd8c42860f05cc030833b0116112c18e83a5079e3c5c183830b04ea0ecc24e848300c2288422685b9148213cc65484af0abe2e5c44488870f9e214421284cf0c8e2d3c61e825724410c1e16383072c190c2e050827507664b6490682351a89037e05e80df04ea4b64906830b0ec617aa386c4dd0b710c6e95e831b1602289a2f5c5eb1fd91bce3ac94d28dd33a0c18d46e58dca4c14b3046e59dea3a440ce8ff08d274594ad485428d1b)) (q (ReplayFast.packedGroup 6 0x13d402283d7001610e461640f3a3ea33449118e4120de196c21d87750f2a2884b288a87043e0ea4b2b91e9110e443c0798c2d180606acb2c40f381e602c41298cca90fb00440d747179c8e3ea47d187171f4d20762c182dd089a186a3b3d1c726891cf619c873c8383084492592f71b8e450a03cc211038207148a1807902fa371a39ec2110e6f05ac73a86f386ee461a35fc211023e0ce40b5850184220dcc8c38e7489ff13fc5c5850d16b513fe28084fe896309fc22684b10cfb0f5c04d44b183c602e485d873706f2240c35f8757207e11041eb84b10e7a525c33e93cf06ae23e4379473d87ae113476285b5197a27842dc46bf81720de448186171f761cf42c287670dfe42ec9ab83d70d7e226a39bc617217620746a18736903b185c85d878b0e6f4d5c030844d1bf23cf20fac59b0d1d02e63958731017213bc13b8d77108a08fa05cc72b0e62207439b86171a8607d429d853500c2288429784fd21761134220827f04ee4d5c81f92d92c5e4564473957f0c9a16e405c91e9110a21d45078b9721f107d685d844d203a09fc0fa481d889a026c1eb88098c2e1cc403093eb1aee0cea3facf070bb64d1c6ab47e5a1d611fa3e6d3d72a811bce07c8fa089af135c195833117e9135e52b832d14a5085e164914a823b2ed450640f1847224b417082ef05d60bd40808a1701e255ac12d8263042e135c47394192276046408e86f289af24b417a80f104ea08e413b82eb00760bbc26b46f394a2245401d8c6d1dee093450c8d9b27c20adc54a92bb1665085e49682f501e209d411c827705d60b8450b956b00760bbc10b88e709af3f1c79b90b31f423f247138719049226ea11cc92d05c20bbc17582f500921f3437984d7047209dc13a92c1212e0ecc18644d78de609d417582f5125a0bbc17087cd047252dcaa1803b05ba0074804907928fa44dc47384d71d091bce17a892d05de0b843e68239296e0b74450423985c20bbc08e913b27e240c413b826704721d049dc858f09421bca3e6cfed12065664a54473ba51623a22aecfa504aa094c71a41d79f4a03e607c8449103a20241af873a81f32074404835f01f21fdc52d41558c3241ba07cc155063a052440e87e5180a0d744bb81d715720cec09786a10f1603e41af855d0f9a1e248f18bf70ab221f430b82dd210a35b41c68d15044e2e522aec7e5180a05540a481d70aba0cea0ebc81d112e1fd40aa833503ad05560aa889d089a25e44bb82b303ad227640e87f5112f0d7c40448478562276a3fac7f51235075e5fe844b03ad202640489db12ee0ac45f4480990122fa240fc2dd0fca2d9c60241558fca301440f861702a9207e3f28c0506ba559a40ecacd103a266c404c44d1011207656682b112ed2036350878b22fd20264bc82b312ed1fd6224873b81f2075c5fe40f98fca30141ae86a10e76421c8c280e10c2e42142d3833501f259941c68b9b1a291576350835d0896157416e93ca8abb112c16e855c8e771f94602876124f5075e3e687e5180a0d740eb86190f1a40ec32d85c30f1a42041ee873b0d020bb417a816d0fe9075e4bc87cd0f021b2c4a68acd17d2253c3f28c0506ba25dc98388090d02246c0308a5b075243945788889110a17f42cb88d110aa21d43a0944d09fa1ab435590cf0bc24b6c60d852f124e478c0eb921d08823052404c6cb260e1f343fa87f780c2246a3fac6cb14b60ea407147e58fca2b0456647e586ca30023ebc44d05b91ece24b8c6e8f4f13ec2a147a399f645c2212c417084902761d6809d10691d96132898f2a491d7eb2382a08e8b11046c546e989c6361230fc6470b22187c2ba860c8db706e4756815d15d11b5eb0d803a8d2736a489f466799f608f204ec06d0fe61edc4569351013a0d8c1604369a6a60cfc3fa881f06d118be01580291ce1154e37e92468717029449541c3ab0e4132024c1e3038601241be870f032245ac2a986930a7614cc31782f70cce0ea4473838b097a0be485b8caf0dae3f648058f832ba2200440e838f06d51b5e5eb841b081a1ba42468f110dae1b6a374ceaf205a1b5e05181b303721ee479746678aa60df431782f70d2614cc0e181910cce0be485b8caf12a23efc7bb8eef1f5e03a4ae8802b2259199e349855306fa18bc17b87290e5e01240f1866720de00ec36b91551235199e2a9837d0c5e0bdc34981e30e521cbc0e1804906fa41bc36b8fcf0cce0a0a36bc0a504ea24b489993848c5f1a4c299853b29961b5c171855303861c3c0c8862e8daf1a4c299853b2996154c02481e322d6070c25e82e302591a4e0f1837d009241bc2a9894b119e482c228827523e624b22a9c1e30aa60bd487d45538092078c1be906f0aa642ec008910a8aa7482c02481c303c606ecac4845107be10cc186c4dd123505c63c581710aa5078e16e90bb0ec9070e1be81e305ba029418691eb03860f6481f430d83c60b74052869283c70c340f146938f4e0eca0f1c37d22720eca089c65327a9038e36b90e48197044c8fc404986fa0124052801b01c60bd406540e381961a841be86930092029406580e301465724a3d85db1bf21d14b1383dd0dd207040f082a11259038e1c6892c803b1d6400e40cb80920df43a08653014a1a4c065892d053a078c63040cb84ea0126024837d0a7654fa024c3dd06fa038c03195b107a20df407180632af6) (q (ReplayFast.packedGroup 6 0xbac79487e705b2000c1f3853904ea198c38c8597000a3bfc7678f65067e003450188a911821014a674005881a3b4c2f1800d1152191ca67400381f613f401682ed05d63ca43f387190b2e0b6413a81f500060b0411688a9116233d476e908f107a20e469a8df71dc223348ce90bb000a0a1421380a7007206cc36d4005a1761a4a001ccf31d9a3b4c76783950cc6088c38c85970bc233dc26790cf115222bc2cf85a1107a22dc347868b09161b342e385c510ae000c002800707ea36441c2834128fe4cda116c7190b2e178c16088a9001b423c3ff800c83eb3b9c78a8edb067e08b2006c663001903ee17382ed005a0bac79487e705b203ec1d9848304ea07d2214c7190cc6486446785e11da507d677292191dad07ce32381f324320f5c77341f387ae3b6a07dc5fd0e823ca438c842904ea2d8407d82b3184503ee79487190bfa10a43a08b6118f211344ff80fb1dba3b3477082a711fd03ee79487190c1e22bc45b85970cc61a3c2418510805b0bb41758f2911d2198c11182e704ea00b41d983e10fce1c642cb831d0a2213f407d92190d1e3b3c67888c1072a1ffc42e843b1daa3484ae88d1b2692134496d911721fe21e421985dd10163b4444985ad263503ee17582ed04ea2354b2682ed05d63ca446a848b00fa0b9c3f3802d04ea23a428886630e32165c2f1833f11f24da42718589222e1ee49ca847f03ea10cc4718cdb01f607cc68a85ad19f923e61758f1891ab0bac17682e70fce00b413a88e90a220ecc6be84a48a230ecc79487190bfa1d042888c5b1c1e23547828ecf067e2ffc28985210a0e303c5658749181523562488f2291a73cac12b8e008a231c6490c8c631db2105c767402d89061f9c17682eb1e5209d446988e9243200b46788edb0c7e144446a48e985d60b6477248d5a1fe0f5c85f48d385b209d417682eb1e521f9c3238ee5005b120c03e87190b2e198c90c868f119e230446285dd0f36217445690ff2212183c2688d1b1daa138c278846b08da3b6400f8417005a3b3c1e7911f27223b42467c59719ba1a3a453c63f12350bee1cb82fa8fcf0bac1738ef48b031a3c8e588ec83eb088c1ca85810fce22dc072895b03e9156634f855891370744443910f17c121de01194088af30cd44804127923a2bfc50940ed81da049a1f3d0350822412c81a840d07ce404a2b7c0e70cc615ba1f3c3e707b2393a1f3d1eb206a3c941e7902726c6052c1d98483208600cc011839901d2414c44d879b10ba21dc1f383e30f3215e41de489b81d2008c3e088c1021a32740a68ff305ce3f123b5c13b0ed6226a077c5670e5e151a02ec14d00b903b607780ed277d227613f96048cf7113444e46678b1219ea317c6551b4102e639980b88bdf142c2f743cb8a2a18ba065c135019500f601e8666830b0614ae043c58796156c1e242d587320b5211ec2430b0a410411e48a1841e156c51080611401215e2c888568c1b16643064323865a0c8a44ec27718211c0e3819522913701840534897a68634aa431c18d0e1654b240fc69f27551c5e0458cca8dd718641bc89688cdf0864a44462f8412497a090c1210f8d187e0fe81ff040226222dfd3190cfa50622a9cc510a3a2b5a258c8e711f105c630c82dd02e2026c2a983b30d4a12c22a9c1710aa60b7403081e32176185c13f903f08960de418e93b30676505407c86790be5154e30c8c8f02e3154c30c85b906f20b7403081e32176186430b8807057e30440b8881f04f20ea47d284c50be515c613f903e8aa70b7430c8baf0aa608942da8df91a2a355a2a9c8070b7113d627a87870efa31e227acc1f0ef2308a252c483025a10ee9b484e30b121ee423f8cdb0ae110e687e911e876f10548654343883606ba192c41b0b324e0204ec62f0836027217ec5ed09c634b4aa6801913ee1cc432b935c84731054788403f844a34549b6803f00863ab2078c1ef062e4e0a04fc141062502462f1809e80ef18dc2a9400b80ee002c04882391425024617582e1012203c403b800b05fa1af4b0e94b7125a342c17fc75b0c6e350a17ec70f04f609d417582e1012206d4078800b1dee002c17582e101220b4413d82f522da2842168cdf92b9255aa122d633154906d684a82d1097d03c60518f8126f9024617082eb00ee00ec17a800b04ea09fc13d8101036a03c411c892d20f247cc0798ef714260914681809110c638cc7fd825327c2181448d40919456040427e91eb191602443378f791ef6122c71c409194562454636809114324f8451982b70ef2154431180b116462ccc54a838505fa0bfc37b914506864aea048c253064a0242122cf751eb61c5c7d385e30446388c7cd91eb127a322c7cc95351f3a3e7c2df802500ea0eda0dac07700163e0407841af804a187a03bc2eb05c20bd4005827500ee04544968f0727e101de17a86ed00ed03ce12280c50e7501de43e827b05ea002c13a827f227a473c1a9892d14220a6c830916d036a194c77b400b85d60b84005827f00ee4cc491a8011035e48f406a81b526da477a03bc00b04ea047c08a80770b6a3d148fa936d244501de005812305d60ecc43e80d48017002c175803b024a3e041d980d480170bac13a827f05ea002cab487911c161baa005c03b05ea09ec17582e104ea09fc0458101014e55a49b687ed00ee52dc24180f301aa47ac2528f410892) (ReplayFast.packedGroup 6 0xc1cd8661191a3e240e08e7f0b46458c13a8f56869b0b647c982d9009a0d3470e41f9837201f4271936908761ee42c481f8869b0b647c182d905da3e5c00184970046165c1d788330f3e02cc38c8581051f15dc82e407185b20b9c0388f7c81670b641738f7c80e30b64001802d009a0bb47cb8f93016601c41e78e1d03830b641768f97005a3e547c485ab0b4639fc13a8f570c8e41742f188ab299d01c67c185931f2a01c47c840b385b23e4416c82ed1f2e164c173802d0e82013400182eb092a1c6c0cf8c6315d6071425d83cf04ea3e5470e8f891eae168c32390c511564172038c417092e36dc41b88b7106a22b4043402f98ca386c0fe87ff24f205d4924866301ce088c24b802b072a02cc1a685e3112600bc0e0859f19cd00be01780710f3102ce3588385025e039c111802b072a205440b8813101623440ed88b5195a501c059859f0c82177c147862c868b335493c43418ffe49e2037c5e100de434c93e92c680eb0cfc03a826080d3125c034430d861a067c0cd8ebc861b3a540ce8ffa860f3fe482c871920ad0bee1838ff2845b009c116416582ca3a42160ce311ca61c64728422d804600ac6f341f59fae3bea0f9cea3067502762cc809c83831f8c46b940682cb3ae438c8eb681eb0ac448740cb97562d4c15389f28137592c9618493209d021e38c85970fa101361ec802d05ce0b6417682eb009a021c85d956900fa026c06581b3030612ec3f895f4819742ecab4803b04221b5c07a80cb22520576008855481eb00ec85d807d1a5a138c2c491170fe2057407a892c82bb138c9ca92b3087a007429e409ba17655a4241812d0022026c21d86d6813705f4278908d20e1021e0268087005a4572043c2e705b200ec6c29097010e5a149c5815d02ca2514064857f21a101a62cd80e70cc634ba026d0bb005a0b9c17682eb00d24a7c026809b05050136176804d00d20bac173929f00060b6413a81139f06405c803856f1ecd01a6026802d05ce0b64176806904ea5922034c04d217600b417382ed05d60c3485d8d7d0506072c01d806904c618d479083dd0382112407a811304662b0c6b28fda80d342ec1a2404da17600b400182e705da0bac034828303e6013404dc4dd013600ea0f9c03b253e2f8c04dc9c104c609940e080f880d342ec016800305ce0b6417682eb04ea01a4241812d253e125c8a7964d1c1e3e5c81c833f081a2fa44238b3480d309d401d816502ba42ec1768069125a24741c691f3224a4c94704406984ea00ec0a490bb005a000c17683dd01ea1634afa918b0c6a03949f8404d80563f9c7fa907b081a229a01ed0bb00d100b601682e705da0bac13f82dd089a42ec8aa903f0cf6026c1eb8461007a3794558402d805a001a01cc509122100b601685c300960b9c17682eb04fe0b748aa903f08c219ec01e81f2805b00b4001802305ce0b6413f827707ae39ec7ac8f630336034c073936f021e1f143db809705ba01ac03787451ed500b6001827f00720f5c01682d905da3e4c2bd80230cc60cfc7619151033601b406985b6805b00b401cc2e707ae3fca016c2d90b52000c073833f0586201440087f3005a09fc01c402d8f761f241108023033601b48a88097021215f402687a4800b164c016400385d6000c0028f26805b1c6c2488580800b0b74226809b04fe19ec173802d207e112c1759155000a0bb401e915503e7113407dc6e5156100f6226880902964d7440e87a6805b0f6400182eb1e4e001e3eb809a800b001432a867c800b000c1758f2680070bb41758f290b2e1f9c38c8003007a106c01480051b5e183a002c2eb0bfa51c431f82ed05d63ca400187e70e3200b401e80070052236c20d83a5000a165c1d68837116e1a2c365967f0bb616c42d984831e5246b479184e30e19001e2cb868f239623ba001c02d000a000c17682eb1e521f9c38c82d901f6398472f80071cba0f3c1ec90970766398c6ee842707ae120c01985e71cd903ee17580fb07b23c0a07dc2eb1bfe0bac07d8f0305da0bac79487e7000e0f3c1eb8ed705da0bac7948597005a1f9c38c83b309061a3c460885d000a0b9c16c80871b0a5a146dd84d11a3607cc235846d1de246020f9cf0d10da3c7207dc02d000a0bb41758f290fce0b642d58edd0e32165c1e783b31dbe0f5c241839700663b9c2f385a3084e458c84b8ecc805b0bb41758f2905b200b2002c2ed05d63ca416c8005005b198c772400585d63c4417585fd000600b42fa82ed1e521f9c38c859705b20e642f08611115222c43dd80fb1cc23b740378223000a433c6fd859d07a61e8c77e82fb1d9103ee17682eb1e521f9c38c85fd000600b42fa85e1007a00a4861403d85d6000c734402d80060bb41758f290fce1c644748663005a178479485970766120c34788cf118a22b430884150c8e00e61eb8eb4805b0bac7884007a6de4862002c0212169000e17682eb1e521f9c38c82d9005a03ec001814b076609d424181f308523b8477185e10cc2233a001c02d05da0bac79487e70e32165c17382d9000609d400280071dc23b747668cf7115222c48478839119a32441428ec7007a23646fb4007845a3b5a002c539000a178c90c8483067e198c38c8597001a206c45488c106ce533c345863f0d9631842ed859d140625c478782b31c1e29b2002ced3081a3b3a001c02d05da)))) (q (q (ReplayFast.packedGroup 6 0xbb4175901100d235f413a84a5022501a690c82751ecd017e38c8597092a067c2e0402d805e00e4026800500e2198c000802d05ce0b6417683b304ea120c17d87190b2e0ecc241868f11861e7c323905d0aea233a026c005005e01c40168275009a0cfc7b7404d80d20ecc24182ed000a09d40388039005e000c000802301ce013401682eb24f220143ff87c91182043c0c890510b264d143658f6f002215bc81b805f2ad101a60028039000201c4026802d00060bb4175858d0012125c034806b00de49e440287ff0f9220e4460888311da4d140c88dd50d96017c053406f80e200e4331802f00060d141b18c6480d300e40018497005e0004011807101ce088c016806f00d200c403a87ff249249e417c833f04ea3da483c8f3280eb20c43d94069872a039c11187990f421f04460880300d101be1ca80332c6d00260169014800b00b4037800300e20004017803900120bb42c69015000a066c073849717d50016331802301ce3b047508497000a2fac1d78345032e20c438a922d068101be01682ed0012163403880390cc600bc00182eb0e32009c1a28e9a804f1c640cd802706d201bc382809b025a401c3748f6680df105403740579152533a004c00300e200e400485970766120c000802f0e32198c34788c5115a230c3cf80271d6a191c82e8575299d002601c802f00060004011802d00ae052c03a8eb7208a066c6c787c50f861edc3d680d304ae025c004929480eb00b482840578766120c01c802f000600040118071005a0b9c186904d0e3617042c9905080a70d244db403985da00e480b83d705da00e480b83b30906014c000800300e2039c111905300ae0f3c81540578b4600cc1cb802310da3bb482e8eb9019a227c45287990f9201ac47d4053805a0bb482a4039805a0bb482a831d05d60bb40018071000200bc01c85990046039c0298beb075e066c4188eb9211e1ffc13a8f71067e178c03a405380ae0c7417582ed000601c4000802f00720e940738223013604b40838053106220ec04387bd1ee209d43748eb914fa40e2029c0110b320e9446c80530836024481c405780220c7417582ed000601c4000802f007216641d2802301ce462c04d812d00ae40e43748f71010e1f04084819b0123129486040878bc60cfc84787ff00eb097415e828505f2456c0488f4e80af000c03880e70b32462c17582ed000200bc0118053106220ec84787cb00ea04247b8819b04ea430201cc3a50072448c04d801100ae40e420681ae80af0e9409686e91ee2129404e8eb88073166401180e717d60ebc0cd88311066414c75c87ff0f3e09d47b8833f051e0b0a017c2e705da3fdc02b82e7005e00e202bc02d05ce3fd2017c02d05ce3fd41eb802f00020b9c1e78ff310da3f8a017c2e7005a3fd4000807100060b9c043810b07ae015c0838d69005e3f6202bc10b07ae021c0c8859700e2000c000802301ce0b9c17682eb069a0dac1e887ff24920be41eb802301ce088c16a8057053d0dae07386cb253e1d9c08640578046015c3d7929f26f50d363e0929f02190b5670d8e8c80af03342268df91e76015a14fc0a726da01ac03e947d05aa3cec3cc410b853e0b9c74882751ebe0f3c2cb80710cc6000c000804d005a0b9c16c82ed02164334461879f1fe63f8c33c93b08217178c12d83cf0766120c08582fb0b2e198c111838d255d0a7e173803985da0bac94f807100060004173834d1ad200be2cb8663004600e43d995770e261c44418802f1065042e1cb839b1fca052c7f04087810e096c085802d05ce0b6417682eb06d60f5c14f436b810e000c000802300e2039c173836b07660f3c241810f0f820e641cb8fe28733178c2cb86630446224c1c6cfe30b463fca1b5c10b069b0b9c7ec429fa53e5922085c07118ca000a043c2e71ebe09d47484001805a0134728804d05ce38c4038804d005a000c17382ed05d6021c1a686630b2e1c641a2810b0002379c0cd802706d212547088e3d0dd20f940378e3680031c642cb86630766052c24187411bca071490c868f004e170457588c11bc237bc00084110f3637ac1eb83cf212e37c49c68de88217000c1a680710cc61c641a28087009a042c0cf8275053e0ecc0a584832432385a14fc29f1c790d16015849700710a7e13a8d7d1c2248642b78483087638da085c34d0e3201c4026800318ca042c13a8e11067e0d12085c34d0e32165c0388663010e0134016800305ce0bb417583b3029609d4241874124321a3c70b88c11192232c46283450ffe1f2441088ad2492042c1b5909905f20524709833b071a412414f8a12871b2a9cab482b3089a2c1a1a6c04d05da394a0e0c483076637f2043c071009a000c1768e531c92123c64692191bda09d470a4027804e066c2e04071809a0b6470e807107ae021c16c8f82816700cc2d6824927b1021e16c82e71efa000c16c82ed1f2e125c01181c10b2e0ebc418885d0166117c41a88ad106e22dc3cd80710e321a4401c86cb0af615dc1a6934d1f0e021c73e95ef19ee109431f8f851f1657249b440878836021a1a6c3d100e102ce2a782d905da3e5c00184970046070403885c3063a02cc38c869100721abc2bd865f1a7a57bc321864925b9070616c802d1f2901c616c802d1f2a0b640268e1d069a0f3c038814b05b202cc7c98f8f05b20bb47cb87190b2e) (ReplayFast.packedGroup 6 0x1844738ea517b6113409f83a9014a09d413d808b05b258740da8769241a0b5216cc13f11ce0b14163906305ab290455882bd03fa18143bc922d09ae17a2161c27f04f600047a0927f2c05063e2de818e857b34dc594429f889a018452081fd007609349f08b270c0a1de40e48b4a851f1134558806114a2149452081fd007609bc12693e1259e17a2137ca5106c6290c616425d8c6a155c2ea826f1bc5093e3eb935c81db0044076423383fa503a111c3030daa0aec3408070841f0dcc02b41f3865e540a0d6c69b0b1d044600882111b19042e00c8408802f005c3fb803b0002005c08586cb013a06b4088826312360ea4111920d1686307c31c85cb17cd06b600b809d0b9e246a088c20f04b607cc01d81110002005c08586cb049e09741118b43183e296c5f481ad2226332415d82d11789088e08586cb0752005c088824f03e64e1a107c03b0222005c08586cb013a47cc22880bd29b60a3c107837902161b2c1d480170222093c12e81f3013a0a141198223283e449c60f894f14b62fa457885cb0c02038c92c950d2a921a0c3568bcc851f042c3658017123607cc01d81110002027496c820f1bf21572107c3a90be507ce01d8111002e042c365809d041e17f416e8171017a536c0f9923304464d9cb16824f09c218742e592c8841f083c1ae803b002e0274141826303e6246a107c35d0076044400b810b013a09d48f98451049e02f405081f325b21cec1128f8d041e0a7c986828e853f2f141598bd2841f042c1e68a3083e7027405e94db01f1044600b8a46821f0db439d40178002043c22682dd02161b2c4c08111002d043e04e837b013a18d496b844d00320b74087875920110446112810f0f1a1d64224844d021641e4088961103e6278c4ea89ff041e33244c5928313ea55547e38719270d07ce1588bc51992296c9418c192636203ca19411193562d6c5b08b25041a4c34518928316ae5554aeb87191f8d005e087878d0892027431a810b21420a740f780c504b6098c000865900ea2d0c5ad8b3516c20d849939273002e28c2087c011013a18d408586cb0cb617541ee83d7021e428450b80d503de163c2b9946303e5043e04e843f0c6a196c1eb83dd0c7e00040878fc71c4e3ebc012860d0bba1784a4d8fb8821f042c365809d075226048e78b770d91042e085810f0222176448d426185c603c2088c44b058613f422682bd0142044411990bb013a02f4a6d825d09ea043c1278261053d0b0e22682bd0142044411990bb013a02f4a6d825d09ea043c16182d5049e088c130c20106ca018489390f9110a22449f98811105a3a9413042d5a892043a161c10f28920a7e22690bb013a02f4a6d825d00c2296c0fe8c1f022208cc27a8285049e088c14f809d04c60db40c2c1850df2418a15ec111089a08cc85d809d017a536c12e84f500c2043c14284c5207e4d5c270824f044647a44428891102220b41308c1f14b60a7c91987630ea90a7e8f48887118e443c442881101f22fa437b817509b655246b1822b220e45246588d311f824d12130c061089a0d941c8831d27e656f469d82bb1ac62fea119c2331845088e127825d04461474119425d84c22a5a127cc7116b508ce63c82b316c1088e91b8c1c822709dc7da4111822202ec00881110216043c04e920d197a099c2da84468223043c085809d123618d42e9811126564d6c133837e821f2d7c08782228217042c5af8113044727f41588c208227042c5af810f889a043c63b410b82160274089844d00c202f401d822300ea097414f824f057a08cc080954318e2138497282610586305c61183cb110e443c2608be92466098c3ad86390c6e2ab411e42c384c20acc1958c7926ce520c62f4233889a08cc130c64f15cd08ce2a3826111a608cc9729176857b0184226828e853f112c089428f94e20acc52d4261889a041c635425d80c200ec2e7809c849f044c030803b04460274950920d017a48c407c80010359088e089844b02260184518803b013a02f4a6d8a9703fa2d845ad851d049e088c5aa9127020e221c88784c1166a247c18e951b27e5093e030803b013a02f4a6d920d2462096caa74223a5420272089c91b013a1e4431a83be8217042c08981978f1a186432d41138216044c48d8197013906b6139855c832f483413b93ca8217027431a810b022731dc5af810f85663082085c09d0c6e18e4a42410982621162079c7950cdd027691d85b8812f048c8c14091823e3522043c01100c208446a4800b02b2401403f828280eb000457d407180020bda037c4911e5101ae030844d05a2239a034cc171872181461a405f8a1e06b202bc26301e5013668b8b2f296100e62258546805f1b3c79440278c3e31b4127400f8d624cca006c44d077d00262da8e88800b19dc377400389923d32000c00507ae00040068008800300e401780030002008c03884970b3634ca006c0710072198c01780030e32017c1a2800300e200bc01c8005009a18fc01387190b2e198c19f85e324f2003440088c10fe61a2c13086cb001e176c2ce8dd8809b00e40178071009a178c0068056809b000c0388039005e1c64331805f068a013202fc3d7000901360018071007200bc013c2ed05d63d9c13a8597004e3a6a016c44d00c228e2002c02d0006000401c80710cc600bc0268719068a008c02f800505b2)) (q (ReplayFast.packedGroup 6 0x153448888371b8a367c440841b0a4e10cc6dc84e318a913c66e5802908b636b2003c27f000e13c42f683cf07b20b74220844b26ae07643b684cc89e3001c6e5827f07b215442a6854b05ba11041e7844b26ae40fc64181d91fde13ec530847708e23b1463d9571190d001eaac84f5002e103c6cf827d000e354c6b484f1071e36fc6e584f509e2001c12a86cf09e6364c21986ed0aa230aa27ac27d1b96001c6a58d5d071e13c46c186cf04aa1bb45a844f184fe13c427a4509881e367a27ac5510a9a152c16e90bb08820f44225935703b231ec90a8c8289e7424c1dc44f184fe372c6bf91ef19c6122c2418017081e367c17e8dac89c343541dc44dfa4862d341538ba489af117407493ee899f103400b44c990c21172257c5991a8d12962a8854f29d50fbe20683ee892b110416e44918ada1a3480a41c383864042218c85510ea10c43a684de891f21f46a4447f80ca40143e3446b863a0ea49f986bd283911861f28259088d117e030803b2b110ba61749313156d1166030844d2b220184226832b063e2932223c3e727f1058e1bb808680e7004c0394087826e111c032806105ba058c043444780023522214cced04ca10a221dc7950cb510a673a91d8826f047cad88137228608441bb928d03790d6e09d835b2219010621e83d107a60102034c6e7123a0a14034442787660f7a212c1132be9075e18e949082e70de45bb919f179d05461d6912a822711343738069822601a403080bd0076536c0b98379108a09dc0d481d7101a05420d4c84500c200ec0d441d7908a09dc40382bf06f202f4030803b29b611344068441212e0ecc13a80011bf23f3c0eb417380d2044c05e80610076536c0b9844d084a29ec1958c92884b044c159806882e705cc030803b017a086ca6d835d1586344492e842482e7018401d80bd29b611340d4817305662bca0d4c275098905ce03080bd0076086c26280a10116418414d875b084e47f427e81731d4a08d487591d882e70804030844d14921dcc0b981a9221e209ca8288df1931109e05e90610eb6018401d821b29b610962a2856a822701a458a811308962dba089cb550ab602f4030803b29b6109454d8a35040e11345b887870a36158c4438891118e20b41c884bd1492044c5ba860522de136c5b691e1166d044e1bc81131aee2032212ca9b2cf20d7c15f8b36881323c400b43eba8da005a1eac779262901a622580688227044c422406987d630dc6198b9f017a0f5456880690c7647cc919825b17da1024aa48c38881310248f9406987d630dc5cf80bd07aa01a4422840986f209dc40643d5a176536a034cb9f00d230921d3c36d074d01a62268c352176018452f8c3304120f5403483930b9e2d1c2a3825704aa000471443eb87d62e7a203ccfb06750fae3658061080e30bc25e8b4707d6112c61943eb80c2297c2268c350b96082440c4099841204c4357877f2822130c9268889110a00cc468885502621abc10484c301321dfc97d88190f56493433085c900460fac79844078002018436584bd089a30d42208c250c4642ec3bf8a5f168e172c2258c33080e0824a029411178e2224442942b216e23444088bed05761b642e7874b00d22b444fc825b1089101e6648c32869705d41a5440596e22d1c15b89ae802300443b543f5802210ea002c011000907e600881f887d300446d342fd80220bf21e6c0110f990eb60088d38871700441c5407f802201fa1cec011095d056e008815a836300440d8439b80223f4a0fbc01103ed0e660088eac871b0044a4f436b80224f221b4c01117310d3600883e8868b00442034341802235b219fc01125390c36008937085f700447ff42f98022344a175c01119690b9e0088ae8839700440e542d580221912161c0110edd0a7e85d8e06852b053c2328bf8851f004414a85ba850f00442fb4247857608ae340810100e106d628e8203224e4444115406f892601ba0d3c011293a19d20c3c2af056e2c3a01cc00104f609fc13a80a1014a06d40c382470586069c2a48038834f069c2eb844b223a151c351801701160004a0c920d050e456c91181430d7a3a945ed80152c3a479417085fb07ae17c2143c28f1d4a2402123d3cd034e1c04b0441a78896150a0c3c017036a42ec05280a104ea09fc13d808b00c211347da82e714a2061c37c93cd05b22ac429281a7053e0e3c12393e1050e2c3a123c253048e38320d3c017089a2ac4292806114824f3485d907922b6069c11f858321fe0e7416a8bc9071e0bac12982551ca90bae5878a3324222d2a16ac00105c20bd47808354830f005c85d808b00c21134000818705ea036416a823d2a860bac17bc2ff24190bae5288ab122b609bc29283072c2e35ac7fd42d5a5b20a3a0c3c06114a2005c226818700e21a8c34b8a4905b2147c16a8a40830f0b8c9af84b50766061a173c01700021af47528a8b1a76420cb0e823505c20b8c52082d5265213ca16acbc9185a2b1c12982bd0c0a395a161c1b504fe09ec0009566836b09d400080a100c2239c7528bdb05b2113409f90bb04fe09ec52081b505860b5417082e32162007432390831bf23c940a6940285ab01844738ea5217658740358313003a33449b183de836b09d400080a100c2239c7528bdb05b2113409f83a9014a0b540da42d99fda483216acab10a4a0af20dac0010142) (q (ReplayFast.packedGroup 6 0x85c051818f1a3d0cfe22681b111ce0c3c13b90e1290e0ddc9c48275165e012419f83b32a7e12a410f831d01860d144e092f322da1c64644433f80760f7a187c31d11ce04660248377046a18d43b2837b218e418409e8119058e02260448f0a8363012418e803b07ae03540d8839d11ce0ddc1878635046a0dec8638765027a0b1c0448f1b20c10c3e22683d7063a0e7416e837711ce06c401d80d50b6a090410b840f050600fc1d4803b063a03542da844d042e163c10f85c30cb211241e28a8701d60cfc354830f00e21a0497380c2881f00ec18e80d50b6a113416e918104ea13742354345ac1e28f41978b52847f1e243bd9544836306c418e803b07ae03544738125097a16d408c8f4506f6103c10b86c7062241b417a8486836300ec18e83d701aa16d43c8812502323d1420c823f2a9651f430985f9294e06c47c08267210a4cac88e8277068a102220cc03b063a0f5c06a86bd081f04641bd82e100110fde525950687eb04c4a1043f18e521cbca2a43ef85760d2a0ecd29903b10cde19b849907ba39921cfc1231c9507760ee839e81230ddc04843bb89be35444da4321945a0c8459043b989ba005a1d7c0132ccd0e5657b8394874314645bf439d80021f5c2ec948e859b0db41668070872f08d45454395a8aa44741a2435999021b62044c08900e10bce1ca839720050bae84b91f481870d6415880c2800f001c3f142e5800e339a13cc007267d034600380d083f3001c95841db800e1f7a0ecc0070fc1073e00381da8387001c3d44087800e2262024c08700020122043c37d010d06fe6c4961c833b47cc72d409b85d6090a037d64b013601bc791419ba4da35e2076c78528264802075c491038501ee30a862e800f001c1e8807b1b25001e075804b0002001c1788dbf1ad2354c2318257071e34140b6814d145d03ae03d8d9307a632fa046c06110f901ee0df80eb076a0f7c03d808d0a72341203dc19b037e01ec0468dad1b7e0ee422d88410906124c425819d01da0fdc6e282791a5106fe0df8dc503f20ed404680070aa215342a582dd014a028424a8061089607646418a7708ca4c2436181ce83f306fc03d8db304fe02320dfc3dd01d606fc6bf859903f2120c03d800705ca122c1d788310f36129465d849f19850b9600384ad094e36c20dfc0eb1afe32fc0768599094a1e6c41888d9082e01ec6d6819d811a36e41fa8d9e833703ac6bf40ed8aa2153c2cc840d07de0fc441e83bb10624fb2075c00700f60ecc2518dac80f7001c229807b26c636e44268d0507b212242648cbe80f735fc046800701d6120c24684851a0a36e40dd82e501da0bcc6a080611ad23a2c49e807b1b3e0e8469440eb8336117407580071a0a0b946a0419b90be20fc25283b9197e0f746df408d800e12740cd808d0ad206746d6808d08960b74231849719c634146e2841b2a15067627187b90739066e2318d0519c6125c2888dc51b720234003849d0bda155c8fd819b092e338c2a6854f0832067456f8ae3052a2b820cdc4970336124c6dc419b88c63412046c54d0a9606fc0468afd0aa2320c671844109e631a2046c01719c6023424b841b0966066c6e284e1000d066e67184970836103c2318cff1b4a066c13e8d60811b06fc2a8854b15da0234220899c811b338c24b854b037e2b9420d855115da244c2a78af90966118c01483a5072a0334046855d05ba0f042718d0d1b66365c6c384d708b600cc6eb83dd198d12ce27a8061088206fc231849719c615442a58aed18ae29dc2598419020e342227ac4f5037e152c16e85270a122b9227acce30a22125a259c463092e0e942a8854b09ea12cc63d450988c6338c686819d1b9d06fe0df8495002e125c2aa8ce2837f118c24b83a519c615442a6854b1906142462b841b037e138c298853318f6093c6c38d0c837f15442a58c570a9a320c0c184630a4e06fc3eb84508a13152c2a8849719c6142462b455d892e338c207841b05ba369224ec49719c6142400b4295893a1d6414a45578e5a195c30d455588363712293c49719c6106c20c8dce89e7024c50442958eae0a5224bcd7f08c6125a278c43d0a5a100a24bc00707b20f3c1eb83b30906128c2788cb3197232eca8e849689e334146c984c9894a210c2648dac89c31f5c670449787721294662446385ea001a075c66b01d6118a22dc4e11b310376371856728a9001e06e845b092e03741e78d930b46001c6e285511ab21e6c44f905c892f0f6465f445b81ba0f5c6df40dd81ba35fc2798db903f3105c00b40dd9afe13c46e580dd197e009424b8d0503f2116c3d98dad1062138c3cd9117094a10cc6c94497997e00946e5845b1b5a322c030800a891700940158cb283f3001c6e58dc51a0a367c01584970a4d037627880dd1b9607e424584971b5a341443e8c8a83f3001c6e284f101ba372c29c8d050056116c2938dad03f2367a29cc0dd001507e60fc95688a4f0fbc424940089e313c467145118836005a27ac5510a9607642328c7a89e3001c2788dc489e7001c6e244f189e20f3c1eb83d91b2613d46df44f19afe13c41e88d93005212bc418879b09e20f742528cbe89e336fc6bf802909e213ca27ac86d197d13ce6c984e1095d13c62788dcb0b3635cc27980071b9615442a691ef1b8a367c271841b08663152279cdcb0b3635cc01480070aa2) (ReplayFast.packedGroup 6 0x43e20f3c37700e106be03d800282bf1d446234159a88a1814987407f807601940af815900fe53320aed3d71265051e72d9372822f0eb408b40f780ca343a06cc2c900e102ce450893115a901f625b93d300e1010e3bc808b03ce0722018c60525921b3c3924025846a1d92010c1e919da19cc13040038042000c71390bb004900860108fc70caa02ca010c0031c4e0f640108fb90bfa11340018e27002e51b4ab4827b091e00ea012c0170006389c01283d91f5d0096012803105ba3f1a018c3a50bfa103420b946d1f723f0c03e84f12ad100960018e2707ba0f642288fc51f5e02cc2ca8fc7002e51b420684171f723f0c21b807d2ad224f40d981b90732064423f8eef02ba238c752814701ee0394ae58bea8043133c7d74003804209bc00b8003004200c47d7840d082e010c7dc8fc304ea01f405384f118f9000e0188faf004a00840018fc5009618fc22680d50caa046413a8fc724463d742f1860d082e00fc7e1403180060f5c7e2402180063f140108fc70caa0112010c0031f8a0f5c2fe83ea8007170c11094e70b8600841108fc70096095c02990b301b208847e380311e6e170c0258faf07be06bc2068417165e3ee47e1807d26d61fc42718002806316940188251044a170c02582211f8e539c2c8905d0fd222946d587b104ea3a1485992948443170c05940d99f8a0f3c7db82751eba178c2c8827b1f42191ca7288a3115a533c3058fc90e3a4d8c7e140b380420b72021c0212176389c22680cd008a11041eb8fc71f5e00940218e8528da12bc41d87bd271e35bc85e8f5c808700841eb8faf089a01147e385992176389c1e88fb700660bcc22080cd002e105c2068fc31f7213ac8849097222e0be42ee8f5d09c6010c1108fbf1e6e36ac12480b30b5a1fbc89087eb08ae2252010c0d9004109be13f8fc681b342ec0528fc51c4e018422680cd008a112c22080d91f8e191c12b8017154628e45c38b6503fa146c2af8fc3110a215413783cf23d63edc6ed8eee84df389c7e282570c8e0f7c7d783b5081a2f547dc8b1b15ee4dac8304021a1763f14713844d1d0a00847d7804506863f1a010ce851f8a42ec7138021089a033402283cf1f8e3bb47db413d84de0ba46164043808642742da9223048604f43b2831e85b337e414bc1192445037621e80dc842b506483041bda22a08543a4911703790a564479531080620bc9aa91d884fb35340ef8fef0d4a14d43c7837b0e71093e294829483c71e2c6b841a79f023554150417189fe2d641d08b8481f70f9c82b406fabf22e2c28f8b6e808b0114000806f010a09fc9ae801707e60f5c86c404580de573c13e837b00de1e5c16e93a304ee42ec042827f2b1240fca97935d1bc63494022961917bd0386a6b80b9827a1392037c0010c2e4e8404280b902e203ec1eb80e100de01a2070c0fb07ae185c16e80e1215903ee0b880fb034e185c16e855704ee42ec24a935707660f7c0708ec50ce20c3433684cb12e5069e30b82dd0aae09dc85d849501420ecc21380e11d8a0c34336866712e503ee13f82dd010a240ca2880b903c603ea0b8c0b905ba078c04286a5120609fca2880fa81730b740f1817104ee42ec24a808506f609fc170903f28d602e41eb884d297e240c84f8fad241a2ad45cb81a70972302456941a78dda3f0cab68c4481730b7485d827f26ae185c03082e128ea05c424a808501723b140d385d70799069e13f88e713c1038685d85570e4e0a5a05cc27f26ae185c03082e128ea40fc17a86fb0b0a078c170827f0c2e03843fc94fb21fa1004258408586f60b7403090bb0882078c04291eb034e1cc439580b9052e14fca5b95430e063b120d3c2dd217602141bd81e30a8e12842a193a304fe40fc823408583c60b7485d837b010a1ccc9ae85432746151c24f857109f5021616e90bb0882000412787310e5602e430b83b3052e021417e93971b164d5c00990690fea19a2042c24f05ba42ec398872b04ee02e41d982971d8a078c1bd853f088209fc81f90a5034e021423892d912e616fc6fc83de852f1dc414b83de849f0dec16e90bb03c6150c9d1854705b2093c2b88a6085b30dec0f1854305ba09dc13e93cd0882000427e90e304fe4e74030837b144209dc2fe82d906fe2b1456386252592170c37693ba86ff53d400b437b88960b72187cd2713420c3a1a6c123000205b219fc3970bf10c7ea3e92232cc60dec83193b528f5098616780708233196432a83dd07ae0354224843f0baa098408c831f239e05b45df926f024647d417782f50cba425c204431f84c20f741eb80d5063e046631a844d1a1609d405381190bf10c7e32a8017087e0f5c130863528da13741d888e71cb6526c84b83ff09c60dec752875305050c661c2838107062ef2130c0010632174c18f86bd2bca0d348fa826122310c7e18c85d30c6a0dfc1a687fd04ce4caa18cc635089a1e441df42eb85d6487a187c9b913e20c7c4eb4307a8be51d2125c5d921b1079e302801681db041c28b80ec831f2064125931a80f70c740d8818f291e063c18e807a831f1f5c473831d031e00ec06a81b126620c640f381df06ee3eac97583b2831f1f5c0d89331067e0c3c18e844d043e239c024818f2b8601f457b961d20120ea421d837705c600fc54380c3068a1464a5a8306831f0cfcae181b121c20cfc18e88e7061e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d020f1d1d905261f920d1c6ed02ad062e10c8cce83070f8c56e416183fe024c1df4121876207dc075406f82c201240b084fd0316048403781830a3e581c5094183824201bc22480688243048428c818b0346078c0c187910bb21a54006418382c2049427e818b024214640d1817103c62d344da820b030610fc1bb82dd1e360eec87082ea830701e4543815703062dac5a685c305fa175438384391a4a33ac84b8b792ac61abc73393dc80f3049403c41e3969a07f44da41a3824214340c58161034606540ed8b4a832b04940f181951701078e09282b7032a26ca0edc1250329068e4ab8160832b0ddc3a44121831605844dd812116a60adc1828b8e8243062c0b084fd02e22d4c1148b8f02422e2c1f58a3d032a0c7419781b10a92055a0cac9bb05562c7c31a938706ba049413a831282432e2c5a989bb12c625841ae82ab163e18d49c3831d1a1604820c5c45f02c3062c0b0844b031605840d181db0316149428781951709076e0c58eb1153614945ba4195831605840ca81a3952a264c15b8449154506560c585251376024c0b0819501e6284a0cacb531376134422b84fd147a06540f181a302ea2d041b69213279a076c84b41e3937602c45b481db8886284a0d1c131070207fc0e781c303b620ac3e9886f03e6068c0ab81010d46109c25a8b3108a64a1a0cac1ff06ba30b40ca8d112b52478458f82bb166229444fd418b89fa116c1388521080a45a45b78b4d031626d40f181fd856e2e1a0f5c2dd1e81078e37f861903d5062e0308a3703fa1bfc0f186170316071c8428281007640fca4b82d4831709dc2268b87169a1e1c0308a3702ae2a1c22e8495031511765a6909f26461174ac093a683c72d340308a3703fa078c0ab8a870882062c84f91ff08ba425c4399323105a56040f9418b96c611345c38b4d0f0e018451b818d031656041c88829105621bc42d845d26fe0f8484b94c324ee483458c445d88a6119498b8b78880b09c4287852106f611242258b8116960adc4d9437b88961e3c224837b09aa1012138c2711536141c54f845b154213f47a889930b5e1bac551427188b62a844a98993152a0adc551861906f209c222dc4fd0a3654a428994bd0dfe116c50a8463103e055c0f58aa308ba58cc0ab8a151216243404c8a9d08ca42ac20b44638c32285416e86ff08c62a7423284f726fe11048794463819a2a8c2fe890b121a110454c8be50b86185c9d98a9502ae0cbc04c445b89fa54a428d94bd00c2264c37f845b08bb1a9486d85e488b7018416e4457970a093c5be4437aaf201c21fac5ef0e960fd2213c6bd0d460cd4994411b863a01ec08f811a84c309846fc40a981521c5c3a344198a4a4fdc1b2928e882f239c19dc33b00051036226802d169e2a8ca578b8e87130e246f791891cad01e61bb807888034bec8c78560844f26a411389be87ab4bcc00140c78f16031a1b8c36d07a905ce0b98aee864b047c39e40058d720012014c02906490bce38482f283c71a7c0f141f3840e07ca03bc61700ed0c4e90688e4804b0004012425d86f21b7a101c1390a05056e030815a83530b14189415782ae2e345a882ad163a284407b8b89081a06a4021415781ee11245c440f788022a9407b8b9102ae2cfc12e8b8d0dee0d8c101841684bb10045528157167e05d407b8b9106c61dec22684271371055e0ab80f70802030c4dc844d0085055e07b84010086113412e89b881ef055c07b8b8d16a20ab415f8b1c84d70dc436286c1233d055e59f815716a1065e16992c082af1004552817501ee2e341af8157137201845af851b21f20ab418e88e7163a2114012880682af156c07b864d0802109c55240f78002055c5a88401154a1e2422689b92076065c07b8b3f06be10da07bcc3b06f20bf495180f7227905ce362817282af11344dc878d08022a9451d8b5108322dcc8d78b3f0e0240ec0a988e706e209ac9d641538f12291408385170406055c069815288332d443c4844d13721004552841906ba0dd459f843782ea109e9018b5e88332d443c486190f1a1004552820309aa1a942638b8311fa47a43ea8b3e88031004206441796be103e28c94ec881b2e345a88a11055a018458e803b0b9d10060248b91089a00044dc8b5116be030c200924f012201ea200c35d2bd6074602b8d7505960314b2790e8834b1deca5941539112221c3e7910f02a607440d243f38a2e480444d855e84bb033450882dd04c647d40f4836d0eaa497412e90e080872e445a88aa506ca08043be8b8d0802476c03082ad00762c7426280170116010c2928605245a0fca200cb8d154a2d445c88b89056e26e403084010c0a0ea4a0f4409820a4d62200cb8d154a2d445c88b89056e26e40308365040258b4a77924f09b62e0c47391e1167d0fce59f95df17050fae1bb953e87ab0604162901a879b049458440458fae01121dfc60507a90eb600080028743082c1028a64852f0a5c06a4385889a01121bfc02700d2284c1a18355152a2a8c15b899286ab148c95d4343934e2ccc15b8b3c8643160c11b956a863f290c1908b32861b08f414d42fd8baa163a17cc541002d0bce135835485d31e44b34426f8c6a18c431996292985002635e836d2a360b1425f94b9246600248a6426186f2559a070c0e1120109462d3878b0d420de43b085b10ba108865c38b4f2a6e) (ReplayFast.packedGroup 6 0x1c4db8b4f019e2e3c00d8b710a460d949fb882b0fb606ac0b8c09316b903d60318b4f019e2e3c00d8b71020232dc19993b71659033e0318219000e26dc5ae8093032200441bc8e91017e54da031c063171e006c5b88b870a2e001c0c88001284e033cac180bf0441033e0318b8f00022e1c5a7801b16e2145c8da8887221e221442a88110f12064400389b702e642dc59e9537057605d421582ab06960d1c87a892d2406033c3a6825b211647cc2178b64817f0afc4964063970e449c448882d00c60c749fb8b4e80c72e1c00389b7126a07fc49b9265167a006c5b8942b165a018c22994f902ae560c9ef4063a24e221443a955f005b2e0400380be803703d4031801b171e00b45c38b4f02e204fca0f417181ea006c5c78b4f005a2e1c0318007136e24dc49a9127283e560c4968629167a0db41318bce81eb2a8c07a8a390422047c00d802d06ee1bcc4b0817103060c743e34183969e006c5c7802d170e001c87c8361125a2cf41078d7525c20b2c062964e81eb2a8c0318149082e018c0ab8b4f005a2e1c00d8b8f000e03d459e813186e224b207ac36124e5018e00d8b8f000e26dc0168b87041a2d7403781a5110e443c0318aa30b9a2cf40e380bf1701018e0168b8700362e3c5ae8b4f00c6047c10886bf167a0d84927831d0e6d018e5a78007136e0aac58d8a3906ee04940988b8101ea018c8cd846908ee0f24b2741318d4604940f385312bbe3bac25a83d72a2a4d7a031c4d1000e26dc0168b87041a006c5c78b5d034a221442a8377024a0c940318a3901ea44bc23b8b65076a060a07ac6a3000e26dc0168b87041a006c5c78b5d034a22244058b7b00fa04c418283d70a91006e0168b87169e1e2400389b700360d741be837503922a8a00dc01b237603d200dc02d170e03d434f853b154614bc5c0817715462d7400389b7169e1e24901835d2a6e1c0400d8f5483932cf40ba8195a4062d7207acb5d000e26dc0168b8701ea28e40378b4f00922a8c14982ab2a6e0afc58d40f58002000c0a4813e805b0bac00389b716ba03d45a7802d1546482c8788b8f0eae10f40ca8b6509a20f8c1558b1b2aca396c59e836106ee3fa2016c00703922d3c1c089b7147208145ae8483005a024c1bd827d087a2e045bd8b6502ee04c405881d9006e24b207ac5370a6a03d20e4c1630d0a03d60168aa2806f064400389b7057e03d2016c007038e2e0429482dd171e071c5c0803716ba00b43038007090624b4aef8007136e024c4968b4f171e0d94749877d03fe2cf40ba85cd0eba079420c87d30fb2096c40887bf23e6358c1778b651cd602c49ac802301ad071e00389b716ba2d3c5c78365032205dc140933d0fa6204443a81cd16ca032431d91f32462096c9784037800e2d745a789b704f600dc0c0cb3d017f577c496403781260d943be81ff0b9a07943e986811022002c21b402d800e26dc5ae8093169e0d943be81ff03922e04294904c800f2d3c0c08b71005a254c0168b8716ba01bc003802d0dfe00dc05f818116e2018435283791e82071c13b813f10c60882016c0bf15460604016820700c203345c7844b170e1474893941f110e4f84887821b1702478459e966b0e9e13044a485970811086e8938887118e443c44288750a3a0d943be820709a61bd474b92f92436041488383b6806f02fc551818116e2018401b8235088a14d4294813f16ba2d945c78b8127ee4fd40e6403789fa06045b88b87006e14bc5ae8007970202fc5518789005a46d40c08b710d4a0de43ea8b3d057e2c6c0bb888910161f3c448820705aa0e3c10d810100e20aec1628b2d000e0a2c180421b80c200ec0168233068252aa01bc061017e2a8c5c384fd236a22444168b8f27ee00dc09f40bf8092086c59e818116e202fc109c213014a4b2c030803b205e536a05fcb8f0dee1df40c08b71005a081c03085370a622e1c5ae8b8102f6576c5b280bf0076536a10dc181079a2dc20c0c33b165a0c4c5c3823502ae09ac9058b8f0d0e086c0168399167a521c1b78181058a1d5c3b1870b06a62e0422a8b7b21460d421ccc313170e08d40ab826b24162e3c343802d00c204fc10386f706c20bac929433b86262e1c11a815704d6482c5c78687005a1e0c030813f040e1ac49cc8d1d02020d845848b3c84d700b41898b87046a055c3c18061027e2a8c20681070f1e2d740378199167a02ec380945504d60cea189c02d00c21e241cc831d27c2117c55191af148a2cf44448885285621bc43a831316f50e66016855b040e42ec5ae806f08be2a8c1108107283e0fcca1e8b8f0683022c596903f28290c4e01681310f1201848d783f523c62cf45c091e127c108d62258b87006e000c5c38037062608d45b84313806e0e145ae806f21f20d742ac8b8f06ca117c55142358f1200b419a845f165a524c5514037805a018418e93e10d7a169c5c7870f0ab6052401d83130906000c1c793e10012562459e966b154605d44a4874f0b2e1474433803704690c4e0a4803b16e2000c9f080092b122cf48d78aa2860b0c7419a86a3165a01c435a926285d701bc5ae42d5852628e493990f902ae0c749e393e085271e241008061136e47a44968887057e443c5ae896b16790a06066892c84e31adc2c2834104b908d68d39111236908a60098235210507f6010839883ef506414e41f38406)) (q (ReplayFast.packedGroup 6 0x113465480bd0fb6018451b845f1542010c5108199165604bc0cf82bb021e515c59d81751962073c08982ff241d067e0308a370602358c112929116750666225844d1952117c550804321761af411480b91a76590ca2b83ef1675062e2258061008642ec226831d07ee1af4654814b845202e4b218bdb058e2a2c1329062821b0acc0824043820a117c08687790896010c5a68ad51896172c2208c27183a188c45f86050a4a310462388b9118e1c8c5f895df2b1d010e082844b089a0acc654845f020a0434030844b150e2a849fb8827118e0d94510844d08822d8c240962d245e1494021953b16fe344459d410d88962e2c1598c4c820b112c2268cab18921df422f8b0312f625f40308a85004642ec003832b27ee20ac41288270fb6208c40888c717720a941c28441190a005c29281cd1942577c6069257033210ac6e9825b020a040c045806d083645740278e2481d3103c00b40e78d0e08ea02ec3b52bed016e0008032808701bc1ae836d234500ce7e882571c55008e021800100060ecc1e7838507ae42ec0668017032a06841ea8023095600cc037904a80670e141ea90bb0006065422681728047065401186470b221b3c7298f2910ee40aa011c1950766120c7278f25204e008c02e814d00661ebc02d90a7021a039c0748f932086052c0c582db033e3fca0d0d0bb07ae010c000800303460656129959280870004021418b9c9a3c8c825904d1bb64092021c3b30952005c1c283d7089642ec03082130d4a1a8c021800304be5862021c061089a001c037804303160d14302904c83173f2c3238fcc830712a42a341818072000a0bdc84d0dd905ce323800682630c5ca3a964324fe2f0a036c06d254e34c2075c03b01d6339401d922b01d70a6c8208b7723e10296103812f2a7a088a04dc3dd00022f0404d80a505e201141418697050d029604d83d70002000c0b9817b1bf20bc421f828321de11aa04dc1310002000c0d8809b1bf205ca04dc1310002000c0d883d70dc21b742eb8045014602941ca827505c61a5cb0e93f301d624b40d981b901363b2a098c00107ba04c42eb839d000609d41788039113a0bd417184e7122a3bdc84841318002000c0b983d707ba00046fc8039026105ee32a8df882e7105c1ee83d70002035417182d082e32a54153899882a7264400b413580c20ea2098d36d052d04ae1eb80d48023086400841178126106207fc12b069d03464c989b50a3a26ea067c6c70999018e08f95b280b304d407f40379436289450a402d8a8e045c871401b83d2078491582e6800f00b451c80d1165a04bc0678063154601645a793e1006e00b451c801b16e2001c4db820511be20ac87b83cb170e20a43e78985020210f43a48b5d16ca06f4a058b8081a3033c01b802d00362dc40688b870a2a2d3c87c831d027e006c5b8803701a22e1c28a80631546016400386bd169e24b41b88229167a23d42fe80f50506099454540f581462a2a068c0cf00c62a8c02c8037000e26dc0168a39040a2d3c3be80d1167a1bdc17580f5063a04fc35e93290d021a5c39088dd102224b47f6920f03f205ec5c08d5f034e1d2207ac0370dee2d3c3be8007136e00b451c820500362dc446f8827118e1c84539868102ae0cd40d040d180c62a8c0038130819f00dc5a78361167a018c5518059000e074449640bf8d96105a031c03700c60d945a7406380b200b451c801b16e2041c77a8191000e018c59e892d2ade015a031c037005a28e400d8b71169e52bc0ab877d032252dcaa18523020e066454593e080b300dc00389b7005a28e4102801b16e20d741bb836d169e2a8c59e877d020e148ca5781750dee0d54260819902ae096c3e9831d27c224b48f986bd16ca02c40fc4037971e0de45c78059000e09745c780491546006c5b88059169e00b451c8107000e26dc18e8335165a04bc49680bf006e034459e4059805a28e400389b700362dc45a78b8f00922a8c09f815702a62e1c496803705ba22f44b4850b170100b60168163154500b600389b70322033c0168b3d02ea01645c3864d2a6e065202cc02d167a018c5bd80cf02ae1abc00d8b71032254dc02c831d2b0604e407a8b81220204048c140f581ea033c0ab8b4f0f0606440169537167a001c4db81ff00362dc40c58b8f0a4605c40f240f5819e055c00d8b710d0e2e3c0c580cf02ae006c5b880592b060644016953704322cf40318b7b0d5e2e048808101237101660678157169e1e0c0c8802d2a6e2cf40318b7b0d5e006c5b88007136e07fc1c88ce910562e3c411818b12122e02016c06316f6006c5b880f5171e01645c3844f0059016607a8b8f00c62dec06781570d5e006c5b88219169e33a41b2831d2b06518409c8aef03522e043b085bd031a016207ac007017d033e19c8007136e07fc00d8b71019e2e1c28b855f126e24d407a8b3d0c5205ca07ac339000e26dc0ff801b16e2018c5bd80cf170e145c2af888910de06441178b2d10d24a1c5c0845304ba4cb2067c0f5063a53540318b7b000e26dc21e833716ca2cb40588133019e05ce12e8b8e819f001c4db8b5d01262d3c1c084fd03fe064400d870f06ca151406781d881eb0ce400140cf82ea0602031c0630432033c35d833906b5033e03182190276006c0ab80cf063a560c65b8d1716ee1b1cadf90ab075e33940f140cf81ea) (q (ReplayFast.packedGroup 6 0x27aa074c00908a1039e34392b681c303841d980d50b6a026c58b40e1808a1a948768154819b01141ee906e817b011426c40bb808a0d2205cc333013102860229330813302440d74095808a45d2047c12d097901b69e692df0a8501ae0228282806f00dca6c824480c31bdc0f6405da3e6015e01292c0809f591c83040398462000a018c339006205b41ed90d8806305ec1ed9269076500a62e68016804707d477a400980c2002405d80290d42008c8068416804700040048379088200a43508023000600e409a90ef050500a600483790002000c00483850e82110401480610046239c01c813500620f440358d1705c2316425e852f00f900c601190bb006246dc479846100871b3c0ab4031804646dc2234029801209c412895d50013117c018805708be00240188aa700c2112c510804f0052010c02e8017185a2a4c37b840e80af11345584031870a0004004805708be013c0148031185a0af402ec263030900c6030800900ae00c45a9804f0052010c85d82ad163e0174528938680bb1af411480b92c8615e41638f49004a0a0a02bc0170086015ca0f831d06ca449c44588bb08be01842258031144200a43c28605149e103c340874d0aca192a02bc043224e222c45d888510ea215401487850012008c85d8441168a2d0c31181cd0c0a192c5a584db0b862cccaef805d07bd00c622f8043001200a4027805701ee2d4c0308a9500da023c51790e5110a21d428e844b144211045a280170c4607340188b4b23c230b2047c0f700c228bc8728887118e221443a8a950a3a023c3a586af1692025400b8b470c0a039a04ac441168a005c95681cd1695023e0308a2f1242248c225844d0f2e288401180cd21ba2d1c04c83851692005c3638145029e304c090406d945e439444488d10a3a239c59196130d6250f415d822b2665015e004804301ee013c014845f00c201b451e834524e6439415e8c2d1112015c3e7880b11a20b140528b3080db002402180f7009e117c030844d00da30b41b28a15065e4394558888900ae1f3c40588d1058a0294548406d8012010c07b845f00c211349398a15283e0c745158a4100da241404a406d8086018422f800901ee49cc50a9127110e231c887888510221474a0f80290f0a008c85d86f711d6358c8d39107229200e41169358809f010c014800908be112c030835d06da2884027806d0142023c37b840f2c59023e036804f06ba00240218061011e28f2050c061012b28b4047d27301ed01b622f8061089628841b6835d008600a4004806c809f117c030844b14420db41ae804300520024027806d9666016e5a986f7081e2d0a027c04f0086016c8938887118e0d7428e941f06da00a485d806105b609ec9ab9643063e54ec00b405b809e117c030844b14420db41ae80290012010c54986f701d1013e004845f154e0db41ae80090086008c85d806105de0b6c178827b147a2d049ab91af2c862dd4528886b21f100a6004844d000d0026021845f0046112c85d8061089a033400482851442016c0478c5114ca2b5c4ae895f0aa6449c44488851016204404a802917e60db4131805725b20aec162822506022f2a014d127110e443c26d9549036a13042fe825b011600a4116810322ba3894027806c812b0184226831d08b204fc35e82290172590c69d82bb1ac62fca047c0a100b6010c226800919be117c030844b144242ec04791e921f2221440880948143016c004845f089a0d74563923304c61be47f6409580c2113418e8459027e0cac35e822914462a3405c96431a760aec33f408f80b6010c22f8061089a02f402d8009089a117c2258ccd2bbe2b1c9c3804280b742ec04785c304aa191c1c2805a811f0acc0048095011e314c0218c230882038405080ed04ea0184534844d19be483496c8639072e29443099079251211dc61f40ed80120acc047809518a6308c220845f00c2010c070808b15b629a4142825301da044c13a800105ed038600480e104a60eb2070c44b070a117c01190bb07120f942a3909722ba0bda04ac2b308be018422580091442010c00b92370c0a110496483930e9a18748d99233159d023e021844d0012337c22f80610d96172c047809505660cc450d9127111622ec1d4860509b6192c529861d2465025602185cb01c2023e2e58009050a010c22f844b00c2583c1598a6912ca259c56d90e501c64c3c44488850b2e1f3c468881106b21d2c35586ad184617fc449881b11821a3c65380ed247e0d9c04a808f03262f3407f40e182b2005a004c45f00c2112c510804300121e1422080e123d2222c45d82b305520af400b8105173a18142e191d281c3117c0048043089a0af428e8ab0817b0cacadd8a22801302f422f90bb00c2113407081df020a175c086915b143e1af4a4a8009158e53041709091148104362bc84590759038600080bd217604141e8810d01c21164001410d820a000485d838d030240fa082c023217618f403a40bd889a018409f83ac808711041c2844b089a32a422580432176018405e831d07ee1af40a540bd889602f46138c4d08be2b545a681052176043460e810f0b86016a087c5250c461de432588bf1172310446395df0e462fc2086c1050896538405ec44b017a04345c540bd88be112c0868aa103164fdc41288111052202c41583650702041415680010896) (ReplayFast.packedGroup 6 0x439c12280f303ca1a1c110402982ea1bdc04381ff000a01840ab8777055e001c05782ab1246248451781f1050a110c5a2862b05ca2c8c06287d30051031600281570eee20440428d630d5e0aec4468020810f0014030815706ee0db41bc805d036a008c01a8783016e05ec0628087043e0942062c885224d02de22481e2810f00140ab8811010a358c35486b1057651740de4061841e07a41bb836d06f2021c03082b11556032c5c980b708920a1205bc941127e4992030c08706f20db41bb820f06ba00140d381a1034607440a5832d27ee20ac41390f71046231c0308425016e03148938284818b110c12781990352073400b40b783424fdc41590f7104a0804002814b0f0601140a786af04f21874893819f0876170c9ee408786f20db41bb835d000a0a9415380cb02e206c408187770dee05d404381670d5e021444288dd00c2081405b821b050a08c42b040b7854e0a941078443032602dc0798017242203b205bc2a505020424086408786ee0a940b8836d054e06c40ba837901961bdc00281030eee083c1ae8087050204340628205018e0a14221824f032603b405b828d026a56fc16b888c818f0a0400281030eee25fc444800105b6336485b8134818b1ddc0734087854a0014153810306f2032c3bb836d03620ddc0b8835d0002021c110806111ba021435894530269021e09d8005012e048c14295bf028605b4118823b026a0f4c11392150a863ce2042c6f7070e2044043828924ad01765478a95055606e201acb53163e0aac0a2402396662c3415581ae804329640e74005873a00140f1401996920adc0e74005800200640118021018e00d4002807500ba25bc8de40358d2e0b7c0ea8035064254944b94005873a001c06386bd00461a5c7f68229037e031401086f1000a07e4aea803b24ba424412e822d01ea0714755808501a6500a063c0c50042006483c80eb25820a2a00cc0c7000a00ec01083df074a0062075d3d70dde4e1413390848033011401093d7018a00643c98e650e3e182200cc00504e2008c351839d00d20084aea827d03f24f5c01d86810006065400387792806053424d801907ed031e0118021142e057492240c580424532023cff30cf205cc7fa4031858e001a002c021229a011c8f992c1004600141338237248900160108023008e4b048f98267000a1dd4063843d04c6096c1ce82d320f200c41ec935d0122005c66986a301de031420e4005800a4912023c02300424f5c8a680470f263994002938504ce4912023d647073a0244010914d27ae008c150923120c2096c13380c704ba011c01888970eea1a8c06282731fe5031613e80c5000e0a5c6cd82c70c8e41da062c255000500c601883de808f0f4c8de9079008e05b435d81be804700843764019872e0064b314021873a008c13a827704e600842da828f04c2009413e9171018a0c9400182c102ca094c0698234818b0e7401085b500460094309917128fa099c842828f265209dc130827304c6096c12e80c524d207e40ef909105c20af2062c39d04ba38c4062816d02de04040fd82cb04a6000a062c39d03f2550c84840218046099c8f2802304e609dc13a826304ca096c1ce85850d2e499ca0c82a103de03148748021299a4fec12e810100fe38c41498249049a3cd2011c02305e20b6c0fb85d701d61adc078821481d73fb482085f90d7a03c2011c04505b20a0c14d80231fda342c19f4023873a0b6414d80450506559c2eb80eb23e6162434b82cd00e20f5c27495a5059e0b2445993f10c2639cc3ad8d4300d20b54702802303fa04f214dc29b1d960b760f7802085b30bbc005806a85ab403c034418585aa0414159818485ab0ac415a8c3c859709f400382971b364aec163c5af03710af6a3e83690ffa479435b9466821b04341538a3e855b18fc074422380de2d0a017c02f1ddd023e1b5808f0005082e16c80d48237046c00141bfa06200640df410f8416043a08ec11d0446578a004c00919dd05c600481708037002400d40d180120342113c009044d07ae00481ea852f00241a1429380120dfa145c00905d102ce00480b2850f0024a18428580120eea013c009004d032e00480ca80a7002402942818012187a093c009024d00fe004803e84fb0024509400b8012002a08ec009023909c600483c484d7002423a425f801223da12ec0091ded09460048e80848b0024427423b80120c3a11ac009143108ce0048a5c846300249e2422f8012370a116c0092321087e004821e845700244cb422380122ed2110c0092be9087600492cc82cf00240b341cb8012072a10dc0091261084e0048a10841f00244e64205801227120fcc009122905e6004817883eb0024ab441ed80123a620f4c00911c1078e004892c83c300249df40a78012029a0efc0090439074600489bc839f00244d841c98012268a0e3c009135506f600489a4837300244c941b5801226a20d9c00913bd06c600489d8835f00244d341a9801227220d3c0091329068e00489d0834300244df419f8012272a0ccc0091385064e00489e4831700244f341858012281a0c0c00913dd05ee00489b482b300244c3414f8012271a0a5c009139d051600489ba826b00244e9412180122662089c009133d043e004899c821b00244c44105801227a2081c00913e103fe00489f281ef00244d940ed8012)))) (q (q (ReplayFast.packedGroup 6 0xdc13a800b0002318401981f9010600c4083802f1e49011e006803704ea09ec13f800b000a008400080710536318402795270c723fb416682c904ba45c402340318062010e006804315ae0ac40894043856a0acc0904031801a00c201bc00d04f6002c01b8749076601a409694cb03cd00de0068275018603a2019c00d00d100b6a6295492b8d008e0ba8bee801b000400b8003001a00dc011800d0086170c0168259006621340b68045011a031c0a68159089201bc74e807b017a060a021c02d001a0234022863f00860f5c75a825301a6014a021c08d008a03142234037811a011426e4033811a011464486ed008500b60068023011a011405d4023801a023402283d90771003621f800c802b019483983e9050e02946e3400d8002003484b840301020332006c0cf005a0bbc0b69097019e008c001802d01aa09bc00685d90bf20bbc17882db0cb242dc10590bf002a023a006c0a1001a1e4401988e7298207bc83080208067028406a8309237e05b48ef81bf048100b60018023019e0d741788449013200ec032907307ba01e4050809507a64a0c1bc8065009600b406584f7246a054425d847c8047033c1d98449013e000c84b808d008a570c01982ef05b60bc404e801707660f641d283e107ae0284a3288e7043e2a1c01b9657062a5304049826f03de3aac011842120c229e45d880b4819f425c046806a813f01143c684d4807b027c01e40cb8c42260411d8a81047e036a046c0cb0076032c0008099011a48ac66980cda3ea0082046c08d0197000401086351a16000c053805100f5031e73482391e4d031608c8020818747cc01040b9808a02e205dce43253637b205cc15b09ba02e475b8ea7082247ac75940b989ba13b405c91eb209902e620a91eb206502de1f38eb501f6104c81e40b38cca0e6cada91d8815f0ce42a440a581020fa202fc0b100bd004e0099543043241f2043c0870002575204ec0010495021e02281b68023058c0084085802633e2041c005042501e602290e080eb17b414a406d864e063a030c36303c90176002812680a3047c04140358c0a2992019c21b1142043c059402988fa457c0384023a7863a12010c001004200cc15382af000e0114028933121c20aac014892112461124142806102aa00d4a5c802324ca026402e406180a2008401982a7055e001c022802920de00140108033054e055c1558029055e001c59186b1008a014421f8b45013a01bc2248285041a1e048f4888510aa35ec5a590a907c21fec444880b0c56438401a8279004656a4909806d031a490415d825b04d203f41818291057208946e394912c720352028c09b004200cc1558029054e0abc003800500c200d4022801707ae0f7410580790026029c1228164806700cc1ee80750116014401981e300c200d403c805d045e0214224816d050a0344080895503550216028803303c6018403c822f00ea00a4119800b212101e604c81e280eb078c04c803303c601140148283087e0144030822f07ae027484b854080c300a403040518066008401482a5041e014407f8061819a0382028c20f01320084152800502061ddc028828502e2449c442888911a2011401985c30052000c129823b2b7e059c3579339010a1a040d882c107da12fa028c449041d0136198800280670014028810300a206d403a8b2f044a01843bb870f00a200840148005041e011499880790cf2021c11d804d00661e5438c871d050a0874a4880b3250610040b34087805201843878075041e011403c867926624384a5c8099045501e601d809903e64d0417182c5045645b2030c051005206d4107815501fd014601082a50176078a010c00500a20084000814b03420cb4001405180020084028807507ba008402880750256078a028c05100420014597806122b6488c0a080790b8608341588253019e58fa03cc021056200a40f1806107da000403c811b155501e6014806107da38c401082b103c6456c00080e10196085c1b18b93058a0bcc17e406183c601149988b2f00a2083401082b1000a0184129825700aa58fc9418a3e80c3008415881e3087e2e74058801700a200140618781008a00a44978aab0092032c28c8ccb01160a0c84b806104aa0eb2030ce4507b2111a028c0b7050901360228688801f439444488d110161e04194812f0606003c12387b48043018401a8b0f03d2072405b8b19041a00140ab8029010e027403781a511121f3c40588d100f228a46018051014a4a14010804d161501e60308035161e02dc58c800502ae0724106809d034a224441681e3087e021c54780290422047c05c8b0b064646849ef8361084a2c3403c91d10a0201cc1c5404d809a2c32043c061006a2c3c0f480b71632246448b81c9000a055c0149265283e2c3418e8c0306462bbc162876106ae080c89e406183c60114014846f2942026c8374029800a0d740308157015e03140c8817500520e0c0e481ff06f2078c58780350f06021c58c8443162602c400b8b1100de045c0ec81e5063a300c0948687012e1092043c06100520de401a81e91232245c0e480c524ca02ba014c0af018a00a404382ab06f2032a062c06106ee0172057c06106da008a014c061010e0abc1558923124200a493282848053018404382af000e00a419e81ff032200140ab877705560d74221801700de) (q (ReplayFast.packedGroup 6 0xae00b8b5300722d2c01e86f5003a001c0da802b06ba156c022820d0c0a0abc0288f2d07462c3c064863b0e8614f40628681078201f201ec00f152a001c0da91e7110a21542ad8045168617ac30282af168a2c3c064863b209a03140dd84dc80732d4c01c801700772d4c0078a95000e06d4015835d041a020c30282af161e344459986f7024a53a41d14039803a001c017c04516861814793401d800e156c156810100560d740078a95003a28bc1089187000e06d41578b0f019239d40398110803b020c01c8b53003a001c0da91e7111221bc0228b43005e18149978b49078240a201cc00f00922a52017c3b516860074080800f152a001c0da91e7110e21445a98605055e2c3c3a183e10846107c04583a5053200ac1ae81c5008a119c2718bd7168d00762ad8050801f005c2ad8051003a2ccc0ba8007036a479c443910f061604041578b0f032209140178b4b005630b4428888910de0d74022808300720f841fc83fb0846108430183a500762c8c0078a2f289e10cc8e2961f2566138c93f403b80560d7401d80c9086600f468b809b00e2578462c8b46807b163c11b82a280771a6c06c403980560d7403b8743076a0f041e180df035a03642c7402f803a2ccc0158007036a479c442887510aa0d7402292db07c200840128b430bd62d1402b8196803b00ac1ae8045003a0092015c039008a001c0da820d004a0074599802f00720114012802b003b06d40038263003900e61b68b33000e06d4106802b005f012402d402b9666001c0da8785152a05d49018016803b0abc587401b86e6098c01240138d620c9c2e5944c801300041bc803905ea011400e8009007200ac2b4801b24160b8400c9235002644f4033400980360ecc02280390056482c00d8379005e002417a865105f2137407c4039800200f400d802b0ad200ec1d9852b007200fc0968379010e12f4001403fa99642dc161818908f100e600d802b00760ecc2958039025a532c1bc80708073006c1bc8087007100ee00d83b3007500f600c816c807700ac00b803f0e66002c26e402f805600fc017801d01b900ae010804500160de43a0878f0e7e1bf40d68001010e006c1d982e302a60c848be88e6804b002c141401b8d4a011429a8f40803300ac1768003001600ac17683d9008a020c365809705e20bd400d8019019a00ec0a4809103ba080c8ca8d01027248d4a39901b004a0864741807f1b8e016401e813124fe120c236809f158a3bd449d806a813f027c19683c70dca412c2e5808e813f001c37282c6807b00fc23d403b853e00f200cc02b05da006401d409785c600aa03fc3fd00a101ae7be83ab1fb100ae035802b07b2000400d803b00fe04b4010801916ee02ac64a407f805600ca035c07f05b100ae015807f005609cc038803b07b2473425b84bb005609cc0328dc715ea072c1368265027256fc6038097073e02bc03e93ad0a5e027a015c06b05b6011401580010076006c010806520c20c343b4923480d7002c03540ad84ce099401294f081575494820402d863a05b408a810128ca44f4022813700160bd4177802b04b60084002808300621d7c1d384290476028c0ff865304320ad406a402b801621c200cc0830042591c022800500ca0384186847f1cea533412d82630062460c00c875f000608ec0518621056a00b41bc91330ca5006603280212c8e038417d81fb1b8e0394a668e75230611fc018830d04c60f4c12194bb28fa1674001831901060114002823b0146188415a82b70032034c490892316461abc98e813328e2130c0ba888503860f6405880ab015a162c1de802b0f39038608582650479019e010964700ce0bec214823d021502be93483dd015d036e6c2819c801b00340c240d5801a0b2a003c00d000d034e006829681a300341d0405d801a0172067c00d04f9033600682d08197003408e40c7801a09aa062c00d04bd030e006967e817b00349f24083801a020a05dc00d03f102d600695c8814f003456340a5801a319a051c00d198102860068df8813f00343cb409d801a06ca04cc00d185102560068180811f003456b408d801a2f2a044c00d189d02060068c4880f700345f94079801a310a03ac00d12b901a6006895e80a70034532404f801a30f2023c00d18a100fe02487350e6607d48db804903ea1cd4399803f0b06199414180470e5249ac75f403f80921cbc01781d30e6a1ccc2c79181007d011e397802f03a60fc439487350e6613bc35281ad23020124023852b0ad2013c01fc3fd007d013e0a3831100e9011e00693bd01d100fe0538282805f003421a954d0a5603a2005c00b00920784010800b005e09d49f886992a4d00d6006803514d1002e006827504f609fc005803f0042001402383d900023184041827d02da45b41ea80170e32181409f8fc8808f00fc13d804f008d014600680e8809f09d4010803f005e002c27484b6808f002c038403f807e00bc34e827503c2418c010403f805e1a7435182e304ea09ec005802120c641040be81ef011100be13a827b04fe002c01780470092028c1d982e3002e008400282ed23e60a6ca6e8bc30d4e442433682dd2c3a08f48b8803f00a2239c2054047805e09ec0538047009e00bc01091331a15013e17187ed001a0972023c1f5002e0ecc13d827f2b6d00de006813e805f00340028021008e) (ReplayFast.packedGroup 5 0xcc0048089014a01a403a8081012a003c00a8011009e007c0518027008e4994227807b23c201e2013c00f0012020404480a500660054008801f0146009c5bb831d009e1abc28b8095041a01141bc802104aa0094042919304ca1a04a6681eb005200640e0402784a6007e0278033002a0254a19888910160834001801d866601b40464015812a02f495c8052802300240408089012a50cc442885500d201d48d4813b075a0c740518b392856050ca8f8d17215601ec04c83b524ca02c4216804707c201dc1834009802e10f4004400d812a011c04480d100661a1c00e40098022058c0028009006e0eb2004c00d00120052008c005001a0024007843d002200560078083019e0ad42e58193117e03b2008c31b012a023c023809900f2022404981ff0eee02c40e6817707c621e443d887f11a21efc42988590fba035c211842f267a094c12b87510e321b4a006c011001a020c05f90ab08e211cc50280208023003410c801100324432008c00d002201140138015003e138c99d83cf0761007e09d82192c3e0f24a66819b07fe02ca00ac13b23520864127843d1e8601cc00a80c1003e11cc1d980412c3d009e006813b0032009a006c00d0105009e0b480b92385003600680270012011400782b5001e172c36580ff03161814343905120aa030c353400d804e003410c802b001214a46fa87570eb6020c21e8031001e172c0228123237201cc017909709f200d46699142806b23c41eb80b6805f003c2e581790c0a149482b802128fa0a72013c00d043200ac0048045012a023c023804f03fe024c29280270a5237d43ac843d013202c401780a700f60e0c0ba875d03b2096c09980251ba20232017d213212e218a013c009008e00ac0478525012a024c0ff803301061ddc343806100f6577c010400d800a00ac00480270a52003200ec00f012a00dc0298047009e01540bf400d81060114007800d012a00dc029808f008e01542928003080e3932006c00f003a003405d86050c4e0484292904c804f020c007802f00ba00cc3bf8027056a010c00680bb043e4e6a017c027006600dc029808f008e4bbc027402b8106076c2968163001201140078001009a297c53480350a3e413200eca6901fe189c61f400f800e003c5a6800916a6088c015801d16962d0c302852d008a413200ec017000e003c5a6800916a618140158223008a00745a38537209900760078b4d00122d4c04180070d0e161c00e402b801e2d340048b53000e06d454a8b4302c2061c59995df16961bd402f801d887a2d12007c223001e2a540248017003a00ac00381b5055e00ec06d8b0e803b001c5a9801d005d))) (q (ReplayFast.packedGroup 4 0x55c19782070036071c063822d01a601bcadc400f801e0022009c379001202ec0438157065e0eb2008c2b1001f0adc003400d8012005401b82b7043d00260028009001a032c007400d80220034022800f0f0a004c10494111112221446888110106172c19882b51992038c15488190db2062c09a8687034204143a580ff06f2012401282bf0242096c0d889f90576000485b401381060034008800f0b9600740c5801f0d66005c444888b11a222ec011801301fd008e343860502be1b42009c01d001e0034008818b0176007c35982a9034222244688013026a01141998379015a009200fc5150a2e03fc0248120803b003415a800e802b00640eb4011802202ec007808306620eb2008c01906990036044800901020054027800d0022003c00f809528662224405820d0039007e00c9464802b0034008800901120294040813b0002000c6de80a3011e1b1ca8f92ad15de0264011809501624ab468b90ab00f20ed422988650a0a10c444240118112009c007400d801202240528081012a003c0198011011e003400a8047003e009e05e83ac803f145408f821100c604ec025806502d6044418e80a906ba469200ac0110092023a006c011011e0124044804f0d5e004404780330012020404a820d008e003486e811f04220c7490380a28023) (q (ReplayFast.packedGroup 2 0xcac05d400b875a003418e801902da0bd4004800b008a0bbc041803122da0d7c008800f01a500461d38020801f0024018801105660d7c04e4007800a00840078013028a02ec0048157065e081c00a822f11be209c463822f028a001c0e380c700de45bc0f695df01ed005600780450042004c0a280bb0012) (ReplayFast.packedGroup 1 0x241ee8003000e002400080050142437a001c0010012001405080b5263e00b40014009800a0eb400580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35394 : (runProg 6 (evenMask 217) (s35394,get4 s35394 0) p35394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,Z7733,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4884,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z5683,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2764,Z6744,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),Z5048,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2135,Z5825,Z2135,Z2135⟩,⟨Z2965,Z6972,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2350,Z6140,Z2350,Z2350⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4724,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z7586,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,Z7767,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4917,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1946 u40 40),(R (R Z5723 u96 96) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2811 63),Z6817,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3794,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z5069 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,Z5863,Z2169,Z2169⟩,⟨(R u90 Z3004 90),Z6999,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z498,(R (R Z4209 u84 84) u96 96),Z498,Z498⟩,⟨Z1400,(R Z5235 u84 84),Z1400,Z1400⟩,⟨Z2366,Z6320,Z2366,Z2366⟩,⟨Z3200,Z7162,Z3200,Z3200⟩⟩,⟨⟨Z691,Z4767,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5458 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,(R (R Z7638 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R (R Z7833 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4963,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5743 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,Z6847,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R Z5129 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),(R (R Z6012 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z7034,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4327 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,(R Z5257 u84 84),Z1454,Z1454⟩,⟨Z2397,(R (R Z6431 u44 44) u108 108),Z2397,Z2397⟩,⟨Z3228,Z7350,Z3228,Z3228⟩⟩,⟨⟨Z720,(R Z4804 u102 102),Z720,Z720⟩,⟨(R u100 Z1796 100),Z5595,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,(R (R Z6680 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3412,Z7677,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z172,Z3703,Z172,Z172⟩,⟨(R Z1048 u22 22),(R Z5007 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,(R Z5800 u102 102),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6891,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3875,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5159 u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2319,(R (R Z6082 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3108,Z7099,Z3108,Z3108⟩⟩,⟨⟨Z603,(R Z4544 u96 96),Z603,Z603⟩,⟨Z1504,(R (R Z5284 u84 84) u102 102),Z1504,Z1504⟩,⟨(R Z2477 u44 44),Z6503,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z7440,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4848,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6716,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,Z7699,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7747,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4894,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z5698,Z1923,Z1923⟩,⟨Z2774,Z6769,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3760,Z244,Z244⟩,⟨(R u24 Z1133 24),Z5053,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2143,Z5834,Z2143,Z2143⟩,⟨Z2979,Z6979,Z2979,Z2979⟩⟩,⟨⟨(R Z480 u26 26),Z4116,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨Z2354,Z6155,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z7135,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4740 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7789 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z934,(R Z4922 u84 84),Z934,Z934⟩,⟨Z1989,(R Z5729 u96 96),Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6825,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R u24 Z1189 24),Z5090,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2179,Z5869,Z2179,Z2179⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4225 u84 84),Z512,Z512⟩,⟨Z1404,(R Z5240 u84 84),Z1404,Z1404⟩,⟨Z2375,(R (R Z6331 u44 44) u108 108),Z2375,Z2375⟩,⟨Z3209,(R (R Z7166 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z695,(R (R Z4773 u84 84) u96 96),Z695,Z695⟩,⟨(R Z1733 u36 36),(R Z5462 u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2607 49),Z6628,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z7642,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z7839,Z139⟩,⟨(R u24 Z976 24),Z4984,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5747 u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u24 Z2874 24),(R (R Z6869 u44 44) u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z5136,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),Z6030,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z7058,Z3068,Z3068⟩⟩,⟨⟨Z565,(R Z4472 u96 96),Z565,Z565⟩,⟨Z1469,(R (R Z5262 u84 84) u96 96),Z1469,Z1469⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R (R Z7383 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4808,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1800 100),(R Z5604 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,(R (R Z6686 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3418,(R (R Z7681 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3710,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1057 86),(R Z5011 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2113,(R Z5807 u102 102),Z2113,Z2113⟩,⟨(R u49 Z2930 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1327 90),(R Z5163 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨Z3119,Z7107,Z3119,Z3119⟩⟩,⟨⟨(R Z613 u108 108),(R Z4552 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5291 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u104 Z2495 104),(R (R Z6515 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),Z7459,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4853 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1881,(R (R Z5654 u96 96) u102 102),Z1881,Z1881⟩,⟨(R u113 Z2727 113),Z6722,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7759 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4901,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1932,Z5706,Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z6783,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z260,Z3764,Z260,Z260⟩,⟨Z1155,(R Z5060 u84 84),Z1155,Z1155⟩,⟨Z2153,Z5845,Z2153,Z2153⟩,⟨(R Z2991 u26 26),(R (R Z6987 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4148 u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1387,(R (R Z5213 u84 84) u102 102),Z1387,Z1387⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨Z3182,(R (R Z7147 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z671,Z4749,Z671,Z671⟩,⟨Z1629,(R Z5312 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2542 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7806,(R u1 Z91 1)⟩,⟨Z940,(R (R Z4928 u84 84) u102 102),Z940,Z940⟩,⟨(R Z2002 u40 40),(R Z5733 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6834 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),Z5099,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2183 u108 108),(R (R Z5935 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),Z7026,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4236 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R Z5246 u84 84),Z1414,Z1414⟩,⟨Z2381,Z6344,Z2381,Z2381⟩,⟨Z3217,Z7171,Z3217,Z3217⟩⟩,⟨⟨Z704,(R Z4778 u84 84),Z704,Z704⟩,⟨Z1737,Z5486,Z1737,Z1737⟩,⟨(R u113 Z2622 113),Z6659,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3672,(R (R Z7846 u44 44) u108 108),Z152⟩,⟨Z980,Z4990,Z980,Z980⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5751 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6876 u44 44) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u24 Z359 24),Z3860,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1273,(R Z5141 u96 96),Z1273,Z1273⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z7073,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4520 u96 96) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,(R (R Z5266 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6474 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z7392,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4812,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5620 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2671 u36 36),Z6696,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3437,Z7685,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3722,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1075 u81 81),(R Z5026 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,(R Z5811 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6900,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5174,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨(R Z3123 u108 108),Z7117,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),Z4661,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1533 90),(R Z5295 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),Z6528,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4857 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R Z5659 u96 96),Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z6728,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R Z7723 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7763,(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z4909,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1942,(R (R Z5719 u96 96) u102 102),Z1942,Z1942⟩,⟨(R u86 Z2794 86),Z6807,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z269,Z3771,Z269,Z269⟩,⟨Z1174,(R Z5065 u84 84),Z1174,Z1174⟩,⟨(R Z2158 u44 44),Z5851,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,Z6995,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z491 90),(R Z4195 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1392,(R Z5218 u84 84),Z1392,Z1392⟩,⟨Z2362,Z6288,Z2362,Z2362⟩,⟨Z3195,(R (R Z7158 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z686,(R Z4757 u96 96),Z686,Z686⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5453,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6596,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z7633,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7811 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z962,(R Z4934 u84 84),Z962,Z962⟩,⟨(R u104 Z2009 104),(R Z5737 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6842,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5118 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2187,Z5995,Z2187,Z2187⟩,⟨(R u127 Z3049 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4244 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1436 90),(R Z5252 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2390,Z6420,Z2390,Z2390⟩,⟨Z3224,Z7339,Z3224,Z3224⟩⟩,⟨⟨Z712,(R Z4782 u84 84),Z712,Z712⟩,⟨(R Z1786 u36 36),Z5503,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,(R (R Z7662 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3684,Z7850,(R Z164 u36 36)⟩,⟨Z990,Z5001,Z990,Z990⟩,⟨Z2096,(R Z5796 u102 102),Z2096,Z2096⟩,⟨(R u104 Z2902 104),Z6880,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3866,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5146 u96 96),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2312,Z6062,Z2312,Z2312⟩,⟨(R Z3096 u44 44),Z7078,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z593,(R Z4536 u96 96),Z593,Z593⟩,⟨Z1497,(R (R Z5280 u84 84) u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6490,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7420,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4838 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5629,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2690 100),Z6710,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3455,(R (R Z7692 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3737,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1112 86),Z5034,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2130,(R Z5815 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2345,Z6126,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7126,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4700,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5299 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2517 49),Z6540,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),Z7578,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4872 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5676 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6737,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,Z7727,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z7736 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4886,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5691,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2765,Z6745,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5050,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2136,Z5828,Z2136,Z2136⟩,⟨Z2966,Z6974,Z2966,Z2966⟩⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,⟨Z1364,Z5187,Z1364,Z1364⟩,⟨Z2351,(R (R Z6150 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4728,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7768,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4918,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),(R (R Z5724 u96 96) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2814 63),Z6818,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3795,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1181,(R Z5070 u84 84),Z1181,Z1181⟩,⟨Z2170,Z5865,Z2170,Z2170⟩,⟨(R u90 Z3007 90),Z7000,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4211 u84 84) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1401,(R (R Z5236 u84 84) u96 96),Z1401,Z1401⟩,⟨Z2367,Z6326,Z2367,Z2367⟩,⟨Z3201,(R (R Z7163 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z692,(R Z4769 u84 84),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5459 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6616,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7639,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R (R Z7834 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4979,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2064 104),(R Z5744 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u24 Z2863 24),(R (R Z6858 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3843,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z5131,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2214 u44 44),Z6015,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z7035,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4328 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1464,Z1464⟩,⟨(R Z2398 u102 102),(R (R Z6432 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3229,(R (R Z7357 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z721,Z4805,Z721,Z721⟩,⟨(R u100 Z1797 100),Z5597,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,(R (R Z6682 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3413,(R (R Z7678 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3704,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1051 86),(R Z5008 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2109,(R Z5801 u102 102),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6892,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3878,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5160 u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2326,(R (R Z6083 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3112,Z7101,Z3112,Z3112⟩⟩,⟨⟨Z605,(R Z4548 u96 96),Z605,Z605⟩,⟨Z1510,(R Z5288 u84 84),Z1510,Z1510⟩,⟨(R Z2478 u40 40),Z6504,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7441,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4850 u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z5647,Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6719,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R (R Z7700 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7754 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4897,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z5701,Z1929,Z1929⟩,⟨(R Z2775 u22 22),(R (R Z6774 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u24 Z1135 24),Z5054,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2144,Z5840,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z6980,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4121 u84 84),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1376,(R Z5209 u84 84),Z1376,Z1376⟩,⟨Z2355,Z6156,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4742 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6566,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z7601,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7790 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z935,(R Z4924 u84 84),Z935,Z935⟩,⟨Z1990,(R Z5730 u96 96),Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6827,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3811,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u24 Z1190 24),(R Z5091 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2180,Z5870,Z2180,Z2180⟩,⟨(R u63 Z3019 63),Z7014,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4227 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,(R Z5243 u84 84),Z1411,Z1411⟩,⟨Z2377,(R (R Z6332 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3211,Z7167,Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R Z4775 u84 84) u102 102),Z696,Z696⟩,⟨(R Z1734 u36 36),(R Z5463 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2609 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,Z7644,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R (R Z7843 u44 44) u108 108),Z141⟩,⟨(R u24 Z977 24),Z4987,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5748 u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2880 u40 40),Z6873,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3849,Z349,Z349⟩,⟨(R u90 Z1267 90),Z5137,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6032,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,(R (R Z7063 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z576,Z4504,Z576,Z576⟩,⟨Z1470,(R (R Z5263 u84 84) u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4809,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1801 100),(R Z5605 u96 96),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2665,(R (R Z6687 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3420,Z7682,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u86 Z1058 86),(R Z5022 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2115,(R Z5808 u102 102),Z2115,Z2115⟩,⟨(R u49 Z2932 49),Z6897,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5164 u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R Z3120 u108 108),Z7108,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4596 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5292 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2503 u108 108),(R (R Z6516 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4854 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5655 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z6723,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7760 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z6785,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1167,(R Z5061 u84 84),Z1167,Z1167⟩,⟨Z2154,Z5847,Z2154,Z2154⟩,⟨Z2992,Z6988,Z2992,Z2992⟩⟩,⟨⟨Z486,Z4173,Z486,Z486⟩,⟨Z1388,(R Z5214 u84 84),Z1388,Z1388⟩,⟨Z2359,Z6264,Z2359,Z2359⟩,⟨Z3188,Z7148,Z3188,Z3188⟩⟩,⟨⟨Z679,(R Z4751 u84 84),Z679,Z679⟩,⟨Z1659,(R Z5443 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2543 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R (R Z7808 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z941,(R Z4929 u84 84),Z941,Z941⟩,⟨(R u104 Z2004 104),(R Z5734 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6835,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3817,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1200 24),Z5101,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2184 u108 108),Z5959,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4240 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),(R (R Z5247 u84 84) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2384,Z6346,Z2384,Z2384⟩,⟨Z3220,Z7305,Z3220,Z3220⟩⟩,⟨⟨Z706,(R Z4779 u84 84),Z706,Z706⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5487,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2623 113),Z6667,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z155,Z3675,(R (R Z7847 u44 44) u108 108),Z155⟩,⟨(R u24 Z987 24),(R Z4991 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2083,(R Z5752 u96 96),Z2083,Z2083⟩,⟨Z2896,(R (R Z6877 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u24 Z365 24),Z3861,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1277,(R Z5143 u96 96),Z1277,Z1277⟩,⟨Z2300,Z6056,Z2300,Z2300⟩,⟨Z3093,Z7074,Z3093,Z3093⟩⟩,⟨⟨(R Z588 u44 44),(R Z4524 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,(R (R Z5267 u84 84) u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6475 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7393,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4827 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5622 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2678,Z6700,Z2678,Z2678⟩,⟨Z3451,Z7687,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3724,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5027 u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2122,(R Z5812 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6920,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3930 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5175,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2342,Z6111,Z2342,Z2342⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨(R u86 Z1534 86),(R Z5296 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2513 49),Z6530,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3263 127),Z7484,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4858 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5660 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z6729,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R (R Z7724 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,Z7764,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z4910 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,(R (R Z5720 u96 96) u102 102),Z1943,Z1943⟩,⟨(R (R Z2800 u102 102) u114 114),Z6812,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R Z270 u22 22),Z3773,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1176 u88 88),(R Z5066 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2162 u44 44),Z5853,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z2998 90),(R (R Z6996 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z492,(R Z4196 u84 84),Z492,Z492⟩,⟨Z1393,(R Z5219 u84 84),Z1393,Z1393⟩,⟨Z2363,Z6306,Z2363,Z2363⟩,⟨Z3196,Z7159,Z3196,Z3196⟩⟩,⟨⟨Z688,(R Z4759 u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5455 u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6608,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z7634,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7813,(R u65 Z116 65)⟩,⟨Z963,(R Z4935 u84 84),Z963,Z963⟩,⟨Z2029,(R Z5739 u96 96),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z6007,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),Z7031,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4248 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5254 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2393,Z6428,Z2393,Z2393⟩,⟨Z3225,Z7344,Z3225,Z3225⟩⟩,⟨⟨Z715,(R Z4783 u84 84),Z715,Z715⟩,⟨(R Z1787 u36 36),Z5505,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z7663,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3686,Z7852,(R Z165 u36 36)⟩,⟨Z1023,(R (R Z5003 u96 96) u102 102),Z1023,Z1023⟩,⟨Z2104,(R Z5797 u102 102),Z2104,Z2104⟩,⟨(R Z2907 u88 88),Z6881,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u104 Z386 104),Z3868,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5147 u96 96),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2316,Z6064,Z2316,Z2316⟩,⟨(R Z3097 u44 44),Z7079,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z594,(R Z4540 u96 96),Z594,Z594⟩,⟨Z1499,(R (R Z5281 u84 84) u102 102),Z1499,Z1499⟩,⟨Z2454,Z6494,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7423,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4840 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1860 100),Z5635,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6712,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3456,Z7693,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5039,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2131,Z5819,Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6943,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5180,Z1343,Z1343⟩,⟨Z2347,Z6132,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7127,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4709,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1545 90),(R Z5300 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2518 49),Z6548,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7582,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,(R Z4873 u102 102),Z758,Z758⟩,⟨Z1912,(R Z5677 u102 102),Z1912,Z1912⟩,⟨Z2750,Z6738,Z2750,Z2750⟩,⟨Z3536,Z7728,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z7740,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4888,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z5692,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6747,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5051,Z1129,Z1129⟩,⟨Z2141,Z5832,Z2141,Z2141⟩,⟨Z2971,(R (R Z6977 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z470,(R Z4056 u84 84),Z470,Z470⟩,⟨Z1366,Z5189,Z1366,Z1366⟩,⟨Z2352,(R (R Z6151 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4733,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6562,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z7597,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7787 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨(R Z1950 u40 40),(R Z5725 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2815 63),Z6819,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3799,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u24 Z1187 24),(R Z5071 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2171,Z5867,Z2171,Z2171⟩,⟨(R u90 Z3010 90),(R (R Z7004 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4212 u84 84) u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1402,(R (R Z5238 u84 84) u102 102),Z1402,Z1402⟩,⟨Z2368,Z6328,Z2368,Z2368⟩,⟨Z3203,(R (R Z7164 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z693,(R Z4771 u84 84),Z693,Z693⟩,⟨Z1712,(R Z5460 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6623,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z7640,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R (R Z7835 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),(R Z4980 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2065 104),(R Z5745 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u24 Z2866 24),Z6860,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3845,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z5134,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2229,Z6019,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z7036,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R (R Z5260 u84 84) u96 96),Z1465,Z1465⟩,⟨(R Z2399 u102 102),Z6444,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,Z4806,Z722,Z722⟩,⟨(R u100 Z1798 100),(R (R Z5599 u96 96) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2652,(R (R Z6683 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3415,(R (R Z7679 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3706,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u86 Z1052 86),(R Z5009 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2110,(R Z5802 u102 102),Z2110,Z2110⟩,⟨(R u49 Z2926 49),Z6893,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R u90 Z1324 90),(R Z5161 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,(R (R Z6084 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3115,(R (R Z7102 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z608,(R Z4549 u96 96),Z608,Z608⟩,⟨Z1516,(R Z5289 u84 84),Z1516,Z1516⟩,⟨(R (R Z2479 u40 40) u44 44),Z6510,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),Z7445,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4851 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1875,Z5648,Z1875,Z1875⟩,⟨(R u49 Z2717 49),Z6720,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,Z7701,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7755,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4898,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z5702,Z1930,Z1930⟩,⟨(R Z2776 u22 22),Z6775,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z251,Z3762,Z251,Z251⟩,⟨(R u24 Z1136 24),Z5055,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2145,Z5843,Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z6982,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4123 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1381,(R Z5210 u84 84),Z1381,Z1381⟩,⟨Z2356,Z6163,Z2356,Z2356⟩,⟨Z3175,Z7139,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4747,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6568,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R (R Z7803 u44 44) u108 108),Z88⟩,⟨Z936,(R Z4925 u84 84),Z936,Z936⟩,⟨(R Z1999 u40 40),(R Z5731 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2829,Z6829,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1191 24),Z5094,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2181,Z5871,Z2181,Z2181⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4228 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1412,(R Z5244 u84 84),Z1412,Z1412⟩,⟨Z2378,Z6336,Z2378,Z2378⟩,⟨Z3214,Z7168,Z3214,Z3214⟩⟩,⟨⟨Z697,(R Z4776 u84 84),Z697,Z697⟩,⟨(R Z1735 u36 36),(R Z5477 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R (R Z7844 u44 44) u108 108),Z146⟩,⟨Z978,Z4988,Z978,Z978⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5749 u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2886,(R (R Z6874 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨(R u90 Z1268 90),(R (R Z5139 u96 96) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z6042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,Z7069,Z3082,Z3082⟩⟩,⟨⟨Z579,(R (R Z4517 u96 96) u102 102),Z579,Z579⟩,⟨Z1471,(R (R Z5264 u84 84) u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6464,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4810,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5606 u96 96),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R (R Z6688 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3718,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R Z5024 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2116,(R Z5809 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2940 113),Z6898,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5168,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2331,Z6098,Z2331,Z2331⟩,⟨(R Z3121 u108 108),Z7112,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4612 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5293 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2509 49),Z6520,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4855 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R Z5656 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2732 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R (R Z7718 u44 44) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7761 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4904 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,(R (R Z5717 u96 96) u102 102),Z1934,Z1934⟩,⟨(R u86 Z2783 86),(R (R Z6788 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z265,Z3767,Z265,Z265⟩,⟨Z1168,(R (R Z5062 u84 84) u96 96),Z1168,Z1168⟩,⟨Z2155,Z5848,Z2155,Z2155⟩,⟨Z2994,Z6990,Z2994,Z2994⟩⟩,⟨⟨(R u90 Z488 90),Z4180,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1389,(R Z5215 u84 84),Z1389,Z1389⟩,⟨Z2360,(R (R Z6274 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3190,Z7149,Z3190,Z3190⟩⟩,⟨⟨Z681,Z4753,Z681,Z681⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5445 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R Z7809 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z960,(R Z4930 u84 84),Z960,Z960⟩,⟨(R u104 Z2006 104),(R Z5735 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6836,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3820,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1201 24),Z5115,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2185 u108 108),Z5960,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4241 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),(R (R Z5249 u84 84) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2386,Z6404,Z2386,Z2386⟩,⟨Z3222,Z7332,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4780 u84 84),Z708,Z708⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6668,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3680,(R (R Z7848 u44 44) u108 108),Z158⟩,⟨(R u24 Z988 24),Z4999,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2084,(R Z5791 u102 102),Z2084,Z2084⟩,⟨(R u104 Z2897 104),Z6878,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u24 Z370 24),Z3863,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R Z1287 u81 81),(R Z5144 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2303,Z6058,Z2303,Z2303⟩,⟨(R Z3094 u44 44),Z7076,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4528 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1495,(R (R Z5278 u84 84) u102 102),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6476 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7395,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4829 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1854 100),(R Z5623 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2679 100),Z6702,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3452,Z7689,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3733,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5028 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2125,(R Z5813 u102 102),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3946,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5177,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2343,Z6118,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4668,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R Z5297 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),Z6532,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R Z4870 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z5661 u96 96),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z6732,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,(R (R Z7725 u44 44) u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,Z7765,(R u65 Z32 65)⟩,⟨(R Z810 u96 96),(R Z4912 u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1944,(R (R Z5721 u96 96) u102 102),Z1944,Z1944⟩,⟨Z2806,(R (R Z6813 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),Z3774,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1177 u88 88),(R Z5067 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,Z5854,Z2167,Z2167⟩,⟨(R u90 Z3001 90),Z6997,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4204 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1394,(R Z5220 u84 84),Z1394,Z1394⟩,⟨Z2364,Z6310,Z2364,Z2364⟩,⟨Z3197,Z7160,Z3197,Z3197⟩⟩,⟨⟨Z689,Z4764,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5456 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6610 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3319,Z7635,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7815,(R u65 Z117 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4936 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5740 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,Z6844,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1256 u26 26),Z5125,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2189,(R (R Z6010 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z7032,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4252 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5255 u84 84),Z1447,Z1447⟩,⟨(R Z2395 u102 102),(R (R Z6429 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3226,(R (R Z7348 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z718,Z4801,Z718,Z718⟩,⟨(R Z1788 u36 36),(R Z5587 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3697,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1045 u22 22),(R Z5004 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2105,(R Z5798 u102 102),Z2105,Z2105⟩,⟨Z2912,Z6886,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z392 104),Z3873,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1320 90),(R Z5157 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2317,Z6078,Z2317,Z2317⟩,⟨Z3099,Z7097,Z3099,Z3099⟩⟩,⟨⟨Z599,(R Z4541 u96 96),Z599,Z599⟩,⟨Z1500,(R (R Z5282 u84 84) u102 102),Z1500,Z1500⟩,⟨(R (R Z2475 u40 40) u44 44),Z6495,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4845,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5636,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2700,Z6713,Z2700,Z2700⟩,⟨Z3458,Z7695,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5040,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2133,Z5821,Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6962,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4028,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z5183,Z1344,Z1344⟩,⟨Z2348,Z6134,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4711,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1546 86),(R Z5302 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2519 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3268 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4874 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R Z5678 u102 102),Z1913,Z1913⟩,⟨Z2753,Z6742,Z2753,Z2753⟩,⟨Z3547,Z7729,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R (R Z7743 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4891,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z5695,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2770,Z6768,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),Z5052,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2142,Z5833,Z2142,Z2142⟩,⟨Z2977,Z6978,Z2977,Z2977⟩⟩,⟨⟨Z472,(R Z4080 u96 96),Z472,Z472⟩,⟨Z1369,Z5191,Z1369,Z1369⟩,⟨Z2353,(R (R Z6152 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u127 Z3164 127),Z7134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4734 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6563,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z7599,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z7788 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z922,Z4920,Z922,Z922⟩,⟨Z1977,(R Z5728 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R Z6824 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3800,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u24 Z1188 24),(R Z5072 u84 84),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2172,Z5868,Z2172,Z2172⟩,⟨(R Z3012 u114 114),(R (R Z7011 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z4220 u84 84) u102 102),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1403,(R Z5239 u84 84),Z1403,Z1403⟩,⟨Z2369,(R (R Z6330 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3208,(R (R Z7165 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4772 u84 84),Z694,Z694⟩,⟨Z1729,(R Z5461 u96 96),Z1729,Z1729⟩,⟨(R u49 Z2606 49),Z6624,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3326,Z7641,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R (R Z7836 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u24 Z975 24),(R Z4982 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 Z2066 104),(R Z5746 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u24 Z2872 24),Z6861,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),Z5135,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),Z6023,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z7055,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R Z4428 u96 96),Z562,Z562⟩,⟨Z1468,(R (R Z5261 u84 84) u96 96),Z1468,Z1468⟩,⟨(R Z2400 u102 102),Z6450,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3234 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,Z4807,Z723,Z723⟩,⟨(R u100 Z1799 100),(R Z5601 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2656,(R (R Z6684 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3417,(R (R Z7680 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3708,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u86 Z1053 86),(R Z5010 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2112,(R Z5804 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2929 49),Z6895,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5162 u102 102),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2328,Z6088,Z2328,Z2328⟩,⟨(R Z3118 u108 108),Z7104,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z612,(R Z4551 u96 96),Z612,Z612⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5290 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u104 Z2494 104),(R (R Z6514 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3256 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4852 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1880,Z5652,Z1880,Z1880⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,(R (R Z7707 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7758,(R u1 Z14 1)⟩,⟨(R u15 Z768 15),Z4900,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,Z5704,Z1931,Z1931⟩,⟨(R Z2777 u22 22),Z6777,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z256,Z3763,Z256,Z256⟩,⟨Z1148,(R Z5058 u84 84),Z1148,Z1148⟩,⟨Z2146,Z5844,Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z6984,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4124 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,(R (R Z5211 u84 84) u96 96),Z1382,Z1382⟩,⟨Z2357,Z6164,Z2357,Z2357⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4748,Z669,Z669⟩,⟨(R u24 Z1617 24),(R Z5311 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6572,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3293 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7805,(R u1 Z89 1)⟩,⟨Z937,(R (R Z4926 u84 84) u96 96),Z937,Z937⟩,⟨(R Z2001 u40 40),(R Z5732 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6833,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),Z5098,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2182,(R (R Z5934 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u63 Z3024 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4232 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z5245 u84 84),Z1413,Z1413⟩,⟨Z2380,Z6342,Z2380,Z2380⟩,⟨Z3215,Z7169,Z3215,Z3215⟩⟩,⟨⟨Z702,(R Z4777 u84 84),Z702,Z702⟩,⟨(R Z1736 u36 36),(R Z5478 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3355,(R (R Z7647 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z149,Z3671,(R (R Z7845 u44 44) u108 108),Z149⟩,⟨Z979,Z4989,Z979,Z979⟩,⟨(R u104 Z2076 104),(R Z5750 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2888 104),(R (R Z6875 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u24 Z356 24),Z3858,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1271 90),(R Z5140 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨Z3086,Z7072,Z3086,Z3086⟩⟩,⟨⟨Z586,(R (R Z4519 u96 96) u102 102),Z586,Z586⟩,⟨Z1473,(R (R Z5265 u84 84) u96 96),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6470,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4811,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5607 u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2670 u36 36),Z6695,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3434,Z7684,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,(R Z5025 u102 102),Z1064,Z1064⟩,⟨Z2119,(R Z5810 u102 102),Z2119,Z2119⟩,⟨(R u113 Z2943 113),Z6899,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5173,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2338,Z6100,Z2338,Z2338⟩,⟨(R Z3122 u108 108),(R (R Z7113 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),Z4636,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1532 90),(R Z5294 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2510 49),Z6526,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4856 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5658 u96 96),Z1892,Z1892⟩,⟨(R u113 Z2733 113),Z6727,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7722,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7762 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4908,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1941,(R (R Z5718 u96 96) u102 102),Z1941,Z1941⟩,⟨(R u86 Z2788 86),Z6789,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3769,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1171,(R (R Z5064 u84 84) u102 102),Z1171,Z1171⟩,⟨Z2156,Z5849,Z2156,Z2156⟩,⟨(R u90 Z2995 90),Z6993,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z489,(R Z4193 u84 84),Z489,Z489⟩,⟨Z1390,(R Z5216 u84 84),Z1390,Z1390⟩,⟨Z2361,(R (R Z6276 u44 44) u108 108),Z2361,Z2361⟩,⟨Z3194,Z7150,Z3194,Z3194⟩⟩,⟨⟨Z683,Z4756,Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u96 96),(R (R Z7626 u44 44) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z7810 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z961,(R Z4933 u84 84),Z961,Z961⟩,⟨(R u104 Z2007 104),(R Z5736 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R Z5116 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2186 u108 108),Z5992,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4243 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,(R Z5251 u84 84),Z1430,Z1430⟩,⟨Z2387,Z6412,Z2387,Z2387⟩,⟨Z3223,(R (R Z7338 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z710,(R Z4781 u84 84),Z710,Z710⟩,⟨Z1783,Z5502,Z1783,Z1783⟩,⟨(R u113 Z2632 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R (R Z7655 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3682,Z7849,(R Z163 u36 36)⟩,⟨(R u24 Z989 24),Z5000,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2086,(R Z5792 u102 102),Z2086,Z2086⟩,⟨(R u104 Z2899 104),Z6879,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3864,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1315 90),(R Z5145 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2304,Z6060,Z2304,Z2304⟩,⟨(R Z3095 u44 44),(R (R Z7077 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4532 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1496,(R (R Z5279 u84 84) u102 102),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6486,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4836,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5628,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2681 100),Z6703,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5032,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2128,(R Z5814 u102 102),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6929,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3984 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1337 90),Z5178,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2344,Z6122,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z7124,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5298 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),Z6536,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4871 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z5673 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R (R Z7726 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3602,Z7766,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4916,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1945 u40 40),(R (R Z5722 u96 96) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2808 63),Z6816,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3793,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1179 u88 88),(R Z5068 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z5857,Z2168,Z2168⟩,⟨Z3003,Z6998,Z3003,Z3003⟩⟩,⟨⟨(R u90 Z497 90),(R Z4208 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1399,(R Z5221 u84 84),Z1399,Z1399⟩,⟨Z2365,Z6312,Z2365,Z2365⟩,⟨Z3198,Z7161,Z3198,Z3198⟩⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z7637,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z7817,(R u65 Z126 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4955 u96 96),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5742 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,Z6846,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),Z5126,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2204,(R (R Z6011 u44 44) u108 108),Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z7033,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4325 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5256 u84 84),Z1452,Z1452⟩,⟨(R Z2396 u102 102),(R (R Z6430 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3227,Z7349,Z3227,Z3227⟩⟩,⟨⟨Z719,(R Z4802 u96 96),Z719,Z719⟩,⟨(R Z1789 u36 36),(R Z5589 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R Z7673 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3699,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1046 u22 22),(R Z5005 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,(R Z5799 u102 102),Z2107,Z2107⟩,⟨(R u49 Z2917 49),Z6888,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3874,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1321 90),(R Z5158 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2318,Z6080,Z2318,Z2318⟩,⟨Z3106,Z7098,Z3106,Z3106⟩⟩,⟨⟨Z602,(R Z4543 u96 96),Z602,Z602⟩,⟨Z1503,(R (R Z5283 u84 84) u102 102),Z1503,Z1503⟩,⟨(R (R Z2476 u40 40) u44 44),Z6496,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4846,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5640,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2701 49),Z6715,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z7696,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5047,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2134,Z5824,Z2134,Z2134⟩,⟨Z2961,(R (R Z6966 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,⟨Z1345,Z5185,Z1345,Z1345⟩,⟨Z2349,Z6139,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R Z5303 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2522 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),Z7584,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4875 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5679 u102 102),Z1917,Z1917⟩,⟨Z2756,(R (R Z6743 u44 44) u108 108),Z2756,Z2756⟩,⟨Z3553,Z7732,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35394 ok35394)
